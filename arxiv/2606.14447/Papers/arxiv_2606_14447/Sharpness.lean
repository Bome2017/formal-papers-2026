module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14447.Lightcone

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Sharpness of the Radius-`2p` Interaction-Graph Lightcone Bound

This module formalizes Proposition (Sharpness of the radius-`2p` bound) from Appendix A of
Mithilesh Kumar and Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`,
`main.tex:1230-1258`).

On the `(2p + 2)`-vertex alternating chain with cost matching `E = {(2r, 2r+1) : 0 ≤ r ≤ p}` and
transport matching `E_new = {(2r+1, 2r+2) : 0 ≤ r ≤ p - 1}`, choosing `β₀ = 0`, `β_e = π / 4`, and
`γ = π / 2` drives the Heisenberg evolution of `Z_0 Z_1` through the exact single Pauli string
`U_t† (Z_0 Z_1) U_t = - X_{2t-1} Y_{2t} Z_{2t+1}` for every `1 ≤ t ≤ p`. Consequently the evolved
local observable `U_p† C_{0,1} U_p` has support containing vertex `v_{2p+1}`, whose
interaction-graph distance from `{v_0, v_1}` is exactly `2p`.

## Main definitions

* `sharpnessCostGraph`, `sharpnessMixerGraph`: alternating cost and transport matchings on
  `Fin (2 * p + 2)`.
* `sharpnessMixerParams`: constant layer parameters `β₀ = 0`, `β_e = π / 4`.

## Main results

* `conj_xxEdgeGate_pauliZ`: `e^{i β X_a X_b} Z_a e^{-i β X_a X_b} = cos(2β) Z_a + sin(2β) Y_a X_b`
  (`main.tex:1240-1244`).
* `conj_costEdgeGate_pauliX`: `e^{i γ C_{ab}} X_a e^{-i γ C_{ab}} = cos(γ) X_a + sin(γ) Y_a Z_b`
  (`main.tex:1248-1252`).
* `sharpness_interaction_edist`: exact path-graph distance in `sharpnessCostGraph p ⊔
  sharpnessMixerGraph p`.
* `sharpness_heisenberg_pauliZZ`: exact single-Pauli-string evolution
  `U_t† (Z_0 Z_1) U_t = - X_{2t-1} Y_{2t} Z_{2t+1}` for `1 ≤ t ≤ p`.
* `sharpness_radius_two_p_bound`: Proposition (Sharpness of the radius-`2p` bound,
  `main.tex:1230-1258`) for every depth `p : ℕ`.
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section ElementaryConjugations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact transport-gate conjugation of `Z_a` (`main.tex:1240-1244`):
for distinct vertices `a ≠ b`,
`exp(i β X_a X_b) Z_a exp(-i β X_a X_b) = cos(2β) Z_a + sin(2β) Y_a X_b`. -/
theorem conj_xxEdgeGate_pauliZ {a b : V} (hab : a ≠ b) (β : ℝ) :
    (xxEdgeGate s(a, b) β)ᴴ * pauliZAt a * xxEdgeGate s(a, b) β =
      Complex.cos ((2 * β : ℝ) : ℂ) • pauliZAt a +
        Complex.sin ((2 * β : ℝ) : ℂ) • (pauliYAt a * pauliXAt b) := by
  have hU : xxEdgeGate s(a, b) β =
      Complex.cos (β : ℂ) • (1 : QubitOp V) -
        (Complex.I * Complex.sin (β : ℂ)) • pauliXX a b := by
    rw [xxEdgeGate_eq, sym2PauliXX_mk]
    exact exp_neg_I_mul_of_mul_self_eq_one (pauliXX_mul_self a b) β
  have hU_star : (xxEdgeGate s(a, b) β)ᴴ =
      Complex.cos (β : ℂ) • (1 : QubitOp V) +
        (Complex.I * Complex.sin (β : ℂ)) • pauliXX a b := by
    rw [hU, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
      (pauliXX_isHermitian a b).eq, Complex.star_def,
      ← Complex.ofReal_cos, Complex.conj_ofReal, map_mul, Complex.conj_I,
      ← Complex.ofReal_sin, Complex.conj_ofReal]
    simp only [neg_mul, neg_smul, sub_neg_eq_add]
  have hcomm_XbZa : Commute (pauliXAt b) (pauliZAt a) :=
    commute_of_supportedOn_singleton_ne hab.symm (supportedOn_pauliXAt b) (supportedOn_pauliZAt a)
  have hXX_Z : pauliXX a b * pauliZAt a = (-Complex.I) • (pauliYAt a * pauliXAt b) := by
    rw [pauliXX_eq]
    calc
      pauliXAt a * pauliXAt b * pauliZAt a
        = pauliXAt a * (pauliXAt b * pauliZAt a) := by simp only [Matrix.mul_assoc]
      _ = pauliXAt a * (pauliZAt a * pauliXAt b) := by rw [hcomm_XbZa.eq]
      _ = (pauliXAt a * pauliZAt a) * pauliXAt b := by simp only [Matrix.mul_assoc]
      _ = ((-Complex.I) • pauliYAt a) * pauliXAt b := by rw [pauliXAt_mul_pauliZAt]
      _ = (-Complex.I) • (pauliYAt a * pauliXAt b) := by rw [smul_mul_assoc]
  have hZ_XX : pauliZAt a * pauliXX a b = Complex.I • (pauliYAt a * pauliXAt b) := by
    rw [pauliXX_eq]
    calc
      pauliZAt a * (pauliXAt a * pauliXAt b)
        = (pauliZAt a * pauliXAt a) * pauliXAt b := by simp only [Matrix.mul_assoc]
      _ = (Complex.I • pauliYAt a) * pauliXAt b := by rw [pauliZAt_mul_pauliXAt]
      _ = Complex.I • (pauliYAt a * pauliXAt b) := by rw [smul_mul_assoc]
  have hXX_Z_XX : pauliXX a b * pauliZAt a * pauliXX a b = -pauliZAt a := by
    calc
      pauliXX a b * pauliZAt a * pauliXX a b
        = (-Complex.I) • (pauliYAt a * pauliXAt b) * pauliXX a b := by rw [hXX_Z]
      _ = (-Complex.I) • (pauliYAt a * pauliXAt b * (pauliXAt a * pauliXAt b)) := by
            rw [smul_mul_assoc, pauliXX_eq]
      _ = (-Complex.I) • (pauliYAt a * (pauliXAt b * pauliXAt a) * pauliXAt b) := by
            simp only [Matrix.mul_assoc]
      _ = (-Complex.I) • (pauliYAt a * (pauliXAt a * pauliXAt b) * pauliXAt b) := by
            rw [(commute_pauliXAt b a).eq]
      _ = (-Complex.I) • ((pauliYAt a * pauliXAt a) * (pauliXAt b * pauliXAt b)) := by
            simp only [Matrix.mul_assoc]
      _ = (-Complex.I) • (((-Complex.I) • pauliZAt a) * 1) := by
            rw [pauliYAt_mul_pauliXAt, pauliXAt_mul_self]
      _ = -pauliZAt a := by
            rw [Matrix.mul_one, smul_smul]; simp
  have hexpand : (xxEdgeGate s(a, b) β)ᴴ * pauliZAt a * xxEdgeGate s(a, b) β =
      (Complex.cos (β : ℂ) ^ 2 - Complex.sin (β : ℂ) ^ 2) • pauliZAt a +
        (2 * Complex.cos (β : ℂ) * Complex.sin (β : ℂ)) • (pauliYAt a * pauliXAt b) := by
    rw [hU_star, hU, add_mul, mul_sub, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [hXX_Z_XX, hXX_Z, hZ_XX]
    simp only [smul_smul, smul_neg]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexpand]
  have h2β : ((2 * β : ℝ) : ℂ) = 2 * (β : ℂ) := by push_cast; ring
  rw [h2β, Complex.cos_two_mul, Complex.sin_two_mul]
  have hcs : Complex.cos (β : ℂ) ^ 2 + Complex.sin (β : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  ext σ τ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(pauliZAt a σ τ) * hcs

/-- At `β = π / 4`, `xxEdgeGate s(a, b) (π/4)` maps `Z_a ↦ Y_a X_b`. -/
theorem conj_xxEdgeGate_pauliZ_pi_div_four {a b : V} (hab : a ≠ b) :
    (xxEdgeGate s(a, b) (Real.pi / 4))ᴴ * pauliZAt a * xxEdgeGate s(a, b) (Real.pi / 4) =
      pauliYAt a * pauliXAt b := by
  rw [conj_xxEdgeGate_pauliZ hab (Real.pi / 4)]
  have h2 : (2 * (Real.pi / 4) : ℝ) = Real.pi / 2 := by ring
  rw [h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- At `β = π / 4`, `xxEdgeGate s(a, b) (π/4)` maps `X_a Y_b ↦ - Z_b`. -/
theorem conj_xxEdgeGate_pauliXY_pi_div_four {a b : V} (hab : a ≠ b) :
    (xxEdgeGate s(a, b) (Real.pi / 4))ᴴ * (pauliXAt a * pauliYAt b) *
        xxEdgeGate s(a, b) (Real.pi / 4) = -pauliZAt b := by
  have hU : xxEdgeGate s(a, b) (Real.pi / 4) =
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) • (1 : QubitOp V) -
        (Complex.I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) • pauliXX a b := by
    rw [xxEdgeGate_eq, sym2PauliXX_mk]
    exact exp_neg_I_mul_of_mul_self_eq_one (pauliXX_mul_self a b) (Real.pi / 4 : ℝ)
  have hU_star : (xxEdgeGate s(a, b) (Real.pi / 4))ᴴ =
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) • (1 : QubitOp V) +
        (Complex.I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) • pauliXX a b := by
    rw [hU, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
      (pauliXX_isHermitian a b).eq, Complex.star_def,
      ← Complex.ofReal_cos, Complex.conj_ofReal, map_mul, Complex.conj_I,
      ← Complex.ofReal_sin, Complex.conj_ofReal]
    simp only [neg_mul, neg_smul, sub_neg_eq_add]
  have hcomm_XbXa : Commute (pauliXAt b) (pauliXAt a) := commute_pauliXAt b a
  have hcomm_XaYb : Commute (pauliXAt a) (pauliYAt b) :=
    commute_of_supportedOn_singleton_ne hab (supportedOn_pauliXAt a) (supportedOn_pauliYAt b)
  have hXX_XY : pauliXX a b * (pauliXAt a * pauliYAt b) = Complex.I • pauliZAt b := by
    rw [pauliXX_eq]
    calc
      pauliXAt a * pauliXAt b * (pauliXAt a * pauliYAt b)
        = pauliXAt a * (pauliXAt b * pauliXAt a) * pauliYAt b := by simp only [Matrix.mul_assoc]
      _ = pauliXAt a * (pauliXAt a * pauliXAt b) * pauliYAt b := by rw [hcomm_XbXa.eq]
      _ = (pauliXAt a * pauliXAt a) * (pauliXAt b * pauliYAt b) := by simp only [Matrix.mul_assoc]
      _ = 1 * (Complex.I • pauliZAt b) := by rw [pauliXAt_mul_self, pauliXAt_mul_pauliYAt]
      _ = Complex.I • pauliZAt b := Matrix.one_mul _
  have hXY_XX : (pauliXAt a * pauliYAt b) * pauliXX a b = (-Complex.I) • pauliZAt b := by
    rw [pauliXX_eq]
    calc
      pauliXAt a * pauliYAt b * (pauliXAt a * pauliXAt b)
        = pauliXAt a * (pauliYAt b * pauliXAt a) * pauliXAt b := by simp only [Matrix.mul_assoc]
      _ = pauliXAt a * (pauliXAt a * pauliYAt b) * pauliXAt b := by rw [hcomm_XaYb.symm.eq]
      _ = (pauliXAt a * pauliXAt a) * (pauliYAt b * pauliXAt b) := by simp only [Matrix.mul_assoc]
      _ = 1 * ((-Complex.I) • pauliZAt b) := by rw [pauliXAt_mul_self, pauliYAt_mul_pauliXAt]
      _ = (-Complex.I) • pauliZAt b := Matrix.one_mul _
  have hXX_XY_XX : pauliXX a b * (pauliXAt a * pauliYAt b) * pauliXX a b =
      -(pauliXAt a * pauliYAt b) := by
    calc
      pauliXX a b * (pauliXAt a * pauliYAt b) * pauliXX a b
        = (Complex.I • pauliZAt b) * (pauliXAt a * pauliXAt b) := by rw [hXX_XY, pauliXX_eq]
      _ = Complex.I • (pauliZAt b * pauliXAt a * pauliXAt b) := by
            rw [smul_mul_assoc, Matrix.mul_assoc]
      _ = Complex.I • (pauliXAt a * pauliZAt b * pauliXAt b) := by
            rw [(commute_of_supportedOn_singleton_ne hab.symm
              (supportedOn_pauliZAt b) (supportedOn_pauliXAt a)).eq]
      _ = Complex.I • (pauliXAt a * (pauliZAt b * pauliXAt b)) := by simp only [Matrix.mul_assoc]
      _ = Complex.I • (pauliXAt a * (Complex.I • pauliYAt b)) := by rw [pauliZAt_mul_pauliXAt]
      _ = (Complex.I * Complex.I) • (pauliXAt a * pauliYAt b) := by
            rw [mul_smul_comm, smul_smul]
      _ = -(pauliXAt a * pauliYAt b) := by rw [Complex.I_mul_I, neg_one_smul]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hU_star, hU, hcos, hsin, add_mul, mul_sub, add_mul, add_mul]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [hXX_XY_XX, hXX_XY, hXY_XX]
  simp only [smul_smul, smul_neg]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (pauliXAt a * pauliYAt b) σ τ = x
  generalize pauliZAt b σ τ = z
  push_cast
  ring_nf
  simp only [Complex.I_sq, hsq]
  ring

/-- Helper: `costEdgeGate s(a, b) γ` differs from `exp(i (γ/2) Z_a Z_b)` by a scalar phase, so
conjugating any operator by `costEdgeGate s(a, b) γ` equals conjugating by
`exp(i (γ/2) Z_a Z_b)`. -/
private theorem conj_costEdgeGate_eq_conj_exp_zz (a b : V) (γ : ℝ) (O : QubitOp V) :
    (costEdgeGate s(a, b) γ)ᴴ * O * costEdgeGate s(a, b) γ =
      (exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b)) * O *
        (exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b)) := by
  have hdecomp : (-Complex.I * (γ : ℂ)) • sym2EdgeCost s(a, b) =
      (-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (1 : QubitOp V) +
        (Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b := by
    rw [sym2EdgeCost_mk, edgeCost_eq, smul_smul, smul_sub]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hU : costEdgeGate s(a, b) γ =
      Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) •
        exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) := by
    rw [costEdgeGate_eq, hdecomp,
      Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy])]
    have hsc : exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (1 : QubitOp V)) =
        Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (1 : QubitOp V) := by
      have h1 := exp_smul_of_mul_self_eq_self (P := (1 : QubitOp V)) (by simp)
        (-Complex.I * ((γ / 2 : ℝ) : ℂ))
      rw [h1, sub_smul, one_smul]
      abel
    rw [hsc, smul_mul_assoc, Matrix.one_mul]
  have hU_star : (costEdgeGate s(a, b) γ)ᴴ =
      Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) •
        exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) := by
    rw [hU, conjTranspose_smul, ← Matrix.exp_conjTranspose, conjTranspose_smul,
      (pauliZZ_isHermitian a b).eq, Complex.star_def,
      ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    simp only [neg_neg, neg_mul]
  have hphase : Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [hU_star, hU, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]

/-- Exact cost-gate conjugation of `X_a` (`main.tex:1248-1252`):
for distinct vertices `a ≠ b`,
`exp(i γ C_{ab}) X_a exp(-i γ C_{ab}) = cos(γ) X_a + sin(γ) Y_a Z_b`. -/
theorem conj_costEdgeGate_pauliX {a b : V} (hab : a ≠ b) (γ : ℝ) :
    (costEdgeGate s(a, b) γ)ᴴ * pauliXAt a * costEdgeGate s(a, b) γ =
      Complex.cos (γ : ℂ) • pauliXAt a + Complex.sin (γ : ℂ) • (pauliYAt a * pauliZAt b) := by
  rw [conj_costEdgeGate_eq_conj_exp_zz]
  have hE1 : exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) =
      Complex.cos ((γ / 2 : ℝ) : ℂ) • (1 : QubitOp V) -
        (Complex.I * Complex.sin ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b :=
    exp_neg_I_mul_of_mul_self_eq_one (pauliZZ_mul_self a b) ((γ / 2 : ℝ) : ℂ)
  have hE2 : exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) =
      Complex.cos ((γ / 2 : ℝ) : ℂ) • (1 : QubitOp V) +
        (Complex.I * Complex.sin ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b := by
    have h := exp_neg_I_mul_of_mul_self_eq_one (pauliZZ_mul_self a b) (-((γ / 2 : ℝ) : ℂ))
    have harg : -Complex.I * -((γ / 2 : ℝ) : ℂ) = Complex.I * ((γ / 2 : ℝ) : ℂ) := by ring
    rw [harg, Complex.cos_neg, Complex.sin_neg] at h
    simpa only [mul_neg, neg_smul, sub_neg_eq_add] using h
  have hcomm_ZbXa : Commute (pauliZAt b) (pauliXAt a) :=
    commute_of_supportedOn_singleton_ne hab.symm (supportedOn_pauliZAt b) (supportedOn_pauliXAt a)
  have hZZ_X : pauliZZ a b * pauliXAt a = Complex.I • (pauliYAt a * pauliZAt b) := by
    rw [pauliZZ_eq]
    calc
      pauliZAt a * pauliZAt b * pauliXAt a
        = pauliZAt a * (pauliZAt b * pauliXAt a) := by simp only [Matrix.mul_assoc]
      _ = pauliZAt a * (pauliXAt a * pauliZAt b) := by rw [hcomm_ZbXa.eq]
      _ = (pauliZAt a * pauliXAt a) * pauliZAt b := by simp only [Matrix.mul_assoc]
      _ = (Complex.I • pauliYAt a) * pauliZAt b := by rw [pauliZAt_mul_pauliXAt]
      _ = Complex.I • (pauliYAt a * pauliZAt b) := by rw [smul_mul_assoc]
  have hX_ZZ : pauliXAt a * pauliZZ a b = (-Complex.I) • (pauliYAt a * pauliZAt b) := by
    rw [pauliZZ_eq]
    calc
      pauliXAt a * (pauliZAt a * pauliZAt b)
        = (pauliXAt a * pauliZAt a) * pauliZAt b := by simp only [Matrix.mul_assoc]
      _ = ((-Complex.I) • pauliYAt a) * pauliZAt b := by rw [pauliXAt_mul_pauliZAt]
      _ = (-Complex.I) • (pauliYAt a * pauliZAt b) := by rw [smul_mul_assoc]
  have hZZ_X_ZZ : pauliZZ a b * pauliXAt a * pauliZZ a b = -pauliXAt a := by
    calc
      pauliZZ a b * pauliXAt a * pauliZZ a b
        = Complex.I • (pauliYAt a * pauliZAt b) * (pauliZAt a * pauliZAt b) := by
            rw [hZZ_X, pauliZZ_eq]
      _ = Complex.I • (pauliYAt a * (pauliZAt b * pauliZAt a) * pauliZAt b) := by
            rw [smul_mul_assoc]; simp only [Matrix.mul_assoc]
      _ = Complex.I • (pauliYAt a * (pauliZAt a * pauliZAt b) * pauliZAt b) := by
            rw [(commute_pauliZAt b a).eq]
      _ = Complex.I • ((pauliYAt a * pauliZAt a) * (pauliZAt b * pauliZAt b)) := by
            simp only [Matrix.mul_assoc]
      _ = Complex.I • ((Complex.I • pauliXAt a) * 1) := by
            rw [pauliYAt_mul_pauliZAt, pauliZAt_mul_self]
      _ = -pauliXAt a := by rw [Matrix.mul_one, smul_smul]; simp
  have hexpand :
      exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) * pauliXAt a *
          exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • pauliZZ a b) =
        (Complex.cos ((γ / 2 : ℝ) : ℂ) ^ 2 - Complex.sin ((γ / 2 : ℝ) : ℂ) ^ 2) • pauliXAt a +
          (2 * Complex.cos ((γ / 2 : ℝ) : ℂ) * Complex.sin ((γ / 2 : ℝ) : ℂ)) •
            (pauliYAt a * pauliZAt b) := by
    rw [hE1, hE2, sub_mul, mul_add, sub_mul, sub_mul]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [hZZ_X_ZZ, hZZ_X, hX_ZZ]
    simp only [smul_smul, smul_neg]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexpand]
  have hγ : (γ : ℂ) = 2 * ((γ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hγ, Complex.cos_two_mul, Complex.sin_two_mul]
  have hcs : Complex.cos ((γ / 2 : ℝ) : ℂ) ^ 2 + Complex.sin ((γ / 2 : ℝ) : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  ext σ τ
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(pauliXAt a σ τ) * hcs

/-- At `γ = π / 2`, `costEdgeGate s(a, b) (π/2)` maps `X_a ↦ Y_a Z_b`. -/
theorem conj_costEdgeGate_pauliX_pi_div_two {a b : V} (hab : a ≠ b) :
    (costEdgeGate s(a, b) (Real.pi / 2))ᴴ * pauliXAt a * costEdgeGate s(a, b) (Real.pi / 2) =
      pauliYAt a * pauliZAt b := by
  rw [conj_costEdgeGate_pauliX hab (Real.pi / 2), ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- At `γ = π / 2`, `costEdgeGate s(a, b) (π/2)` maps `Z_a Y_b ↦ - X_b`. -/
theorem conj_costEdgeGate_pauliZY_pi_div_two {a b : V} (hab : a ≠ b) :
    (costEdgeGate s(a, b) (Real.pi / 2))ᴴ * (pauliZAt a * pauliYAt b) *
        costEdgeGate s(a, b) (Real.pi / 2) = -pauliXAt b := by
  rw [conj_costEdgeGate_eq_conj_exp_zz]
  have hhalf : (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 := by ring
  rw [hhalf]
  have hE1 : exp ((-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZZ a b) =
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) • (1 : QubitOp V) -
        (Complex.I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) • pauliZZ a b :=
    exp_neg_I_mul_of_mul_self_eq_one (pauliZZ_mul_self a b) ((Real.pi / 4 : ℝ) : ℂ)
  have hE2 : exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • pauliZZ a b) =
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) • (1 : QubitOp V) +
        (Complex.I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) • pauliZZ a b := by
    have h := exp_neg_I_mul_of_mul_self_eq_one (pauliZZ_mul_self a b) (-((Real.pi / 4 : ℝ) : ℂ))
    have harg : -Complex.I * -((Real.pi / 4 : ℝ) : ℂ) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by ring
    rw [harg, Complex.cos_neg, Complex.sin_neg] at h
    simpa only [mul_neg, neg_smul, sub_neg_eq_add] using h
  have hcomm_ZbZa : Commute (pauliZAt b) (pauliZAt a) := commute_pauliZAt b a
  have hcomm_ZaYb : Commute (pauliZAt a) (pauliYAt b) :=
    commute_of_supportedOn_singleton_ne hab (supportedOn_pauliZAt a) (supportedOn_pauliYAt b)
  have hZZ_ZY : pauliZZ a b * (pauliZAt a * pauliYAt b) = (-Complex.I) • pauliXAt b := by
    rw [pauliZZ_eq]
    calc
      pauliZAt a * pauliZAt b * (pauliZAt a * pauliYAt b)
        = pauliZAt a * (pauliZAt b * pauliZAt a) * pauliYAt b := by simp only [Matrix.mul_assoc]
      _ = pauliZAt a * (pauliZAt a * pauliZAt b) * pauliYAt b := by rw [hcomm_ZbZa.eq]
      _ = (pauliZAt a * pauliZAt a) * (pauliZAt b * pauliYAt b) := by simp only [Matrix.mul_assoc]
      _ = 1 * ((-Complex.I) • pauliXAt b) := by rw [pauliZAt_mul_self, pauliZAt_mul_pauliYAt]
      _ = (-Complex.I) • pauliXAt b := Matrix.one_mul _
  have hZY_ZZ : (pauliZAt a * pauliYAt b) * pauliZZ a b = Complex.I • pauliXAt b := by
    rw [pauliZZ_eq]
    calc
      pauliZAt a * pauliYAt b * (pauliZAt a * pauliZAt b)
        = pauliZAt a * (pauliYAt b * pauliZAt a) * pauliZAt b := by simp only [Matrix.mul_assoc]
      _ = pauliZAt a * (pauliZAt a * pauliYAt b) * pauliZAt b := by rw [hcomm_ZaYb.symm.eq]
      _ = (pauliZAt a * pauliZAt a) * (pauliYAt b * pauliZAt b) := by simp only [Matrix.mul_assoc]
      _ = 1 * (Complex.I • pauliXAt b) := by rw [pauliZAt_mul_self, pauliYAt_mul_pauliZAt]
      _ = Complex.I • pauliXAt b := Matrix.one_mul _
  have hZZ_ZY_ZZ : pauliZZ a b * (pauliZAt a * pauliYAt b) * pauliZZ a b =
      -(pauliZAt a * pauliYAt b) := by
    calc
      pauliZZ a b * (pauliZAt a * pauliYAt b) * pauliZZ a b
        = ((-Complex.I) • pauliXAt b) * (pauliZAt a * pauliZAt b) := by rw [hZZ_ZY, pauliZZ_eq]
      _ = (-Complex.I) • (pauliXAt b * pauliZAt a * pauliZAt b) := by
            rw [smul_mul_assoc, Matrix.mul_assoc]
      _ = (-Complex.I) • (pauliZAt a * pauliXAt b * pauliZAt b) := by
            rw [(commute_of_supportedOn_singleton_ne hab.symm
              (supportedOn_pauliXAt b) (supportedOn_pauliZAt a)).eq]
      _ = (-Complex.I) • (pauliZAt a * (pauliXAt b * pauliZAt b)) := by simp only [Matrix.mul_assoc]
      _ = (-Complex.I) • (pauliZAt a * ((-Complex.I) • pauliYAt b)) := by rw [pauliXAt_mul_pauliZAt]
      _ = ((-Complex.I) * (-Complex.I)) • (pauliZAt a * pauliYAt b) := by
            rw [mul_smul_comm, smul_smul]
      _ = -(pauliZAt a * pauliYAt b) := by
            rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hE1, hE2, hcos, hsin, sub_mul, mul_add, sub_mul, sub_mul]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [hZZ_ZY_ZZ, hZZ_ZY, hZY_ZZ]
  simp only [smul_smul, smul_neg]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (pauliZAt a * pauliYAt b) σ τ = x
  generalize pauliXAt b σ τ = z
  push_cast
  ring_nf
  simp only [Complex.I_sq, hsq]
  ring

end ElementaryConjugations

section AlternatingChain

/-- The cost matching `E = {(2r, 2r+1) : 0 ≤ r ≤ p}` on `Fin (2 * p + 2)` (`main.tex:1236`). -/
def sharpnessCostGraph (p : ℕ) : SimpleGraph (Fin (2 * p + 2)) where
  Adj i j := (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The transport matching `E_new = {(2r+1, 2r+2) : 0 ≤ r ≤ p - 1}` on `Fin (2 * p + 2)`
(`main.tex:1237`). -/
def sharpnessMixerGraph (p : ℕ) : SimpleGraph (Fin (2 * p + 2)) where
  Adj i j := (i.1 % 2 = 1 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 1 ∧ i.1 = j.1 + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The interaction graph `G_int = sharpnessCostGraph p ⊔ sharpnessMixerGraph p` is the path graph
`P_{2p+2}`. -/
theorem sharpness_interaction_adj (p : ℕ) (i j : Fin (2 * p + 2)) :
    (sharpnessCostGraph p ⊔ sharpnessMixerGraph p).Adj i j ↔
      j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by
  simp only [SimpleGraph.sup_adj, sharpnessCostGraph, sharpnessMixerGraph]
  omega

/-- Exact distance in the alternating-chain interaction graph `P_{2p+2}`:
`edist i j = |i - j|`. -/
theorem sharpness_interaction_edist (p : ℕ) (i j : Fin (2 * p + 2)) :
    (sharpnessCostGraph p ⊔ sharpnessMixerGraph p).edist i j =
      ((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℕ∞) := by
  let G_int := sharpnessCostGraph p ⊔ sharpnessMixerGraph p
  have hle : ∀ (a b : Fin (2 * p + 2)) (w : G_int.Walk a b),
      Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hstep : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 := (sharpness_interaction_adj p x y).1 hxy
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hge_le : ∀ (d : ℕ) (a b : Fin (2 * p + 2)), a.1 + d = b.1 →
      G_int.edist a b ≤ (d : ℕ∞) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hEq : a = b := Fin.ext (by omega)
      subst hEq
      simp
    | succ k ih =>
      intro a b hab
      let a' : Fin (2 * p + 2) := ⟨a.1 + 1, by omega⟩
      have hadj : G_int.Adj a a' := (sharpness_interaction_adj p a a').2 (Or.inl rfl)
      have h1 : G_int.edist a a' = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hadj
      have h2 : G_int.edist a' b ≤ (k : ℕ∞) := ih a' b (by dsimp [a']; omega)
      calc
        G_int.edist a b ≤ G_int.edist a a' + G_int.edist a' b := SimpleGraph.edist_triangle
        _ ≤ 1 + (k : ℕ∞) := by rw [h1]; exact add_le_add_right h2 1
        _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; ring
  apply le_antisymm
  · by_cases hij : i.1 ≤ j.1
    · have h := hge_le (j.1 - i.1) i j (by omega)
      have habs : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 := by omega
      rwa [habs]
    · have h := hge_le (i.1 - j.1) j i (by omega)
      rw [SimpleGraph.edist_comm] at h
      have habs : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
      rwa [habs]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    change ((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact_mod_cast hle i j w

/-- Constant transport parameters for the sharpness construction: `β₀ = 0`, `β_e = π / 4`. -/
def sharpnessMixerParams (p : ℕ) : XXMixerParams (Fin (2 * p + 2)) where
  singleAngle := 0
  edgeAngle _ := Real.pi / 4

/-- On `sharpnessMixerGraph p`, the constant-parameter mixer unitary is simply the commuting product
of `xxEdgeGate e (π / 4)` over all edges `e ∈ E_new`. -/
private theorem sharpness_xxMixerUnitary_eq (p : ℕ) :
    xxMixerUnitary (sharpnessMixerGraph p) (sharpnessMixerParams p) =
      (graphEdgeFinset (sharpnessMixerGraph p)).noncommProd
        (fun e ↦ xxEdgeGate e (Real.pi / 4))
        (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _) := by
  rw [xxMixerUnitary_eq_prod]
  have hstd : standardMixerUnitary (V := Fin (2 * p + 2)) 0 = 1 := by
    rw [standardMixerUnitary_eq_noncommProd]
    exact Finset.noncommProd_induction Finset.univ (fun v ↦ singleXGate v 0) _
      (fun U ↦ U = 1) (fun _ _ hA hB ↦ by simp [hA, hB]) rfl
      (fun v _ ↦ by rw [singleXGate_eq]; simp)
  change standardMixerUnitary (0 : ℝ) *
      (graphEdgeFinset (sharpnessMixerGraph p)).noncommProd
        (fun e ↦ xxEdgeGate e (Real.pi / 4)) _ = _
  rw [hstd, Matrix.one_mul]

/-- With identical layer parameters across all `t` layers, `xxQAOAUnitary` equals the `t`-th power
of one single layer `L = U_B * U_C`. -/
private theorem xxQAOAUnitary_const_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G G_M : SimpleGraph V) (γ₀ : ℝ) (β₀ : XXMixerParams V) (t : ℕ) :
    xxQAOAUnitary G G_M t (fun _ ↦ γ₀) (fun _ ↦ β₀) =
      (xxMixerUnitary G_M β₀ * costUnitary G γ₀) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [xxQAOAUnitary_succ, ih, pow_succ']

/-- If a unitary `U` commutes with `A`, then `U†` also commutes with `A`. -/
private theorem commute_conjTranspose_of_unitary {V : Type*} [Fintype V] [DecidableEq V]
    {U A : QubitOp V} (hU : U ∈ unitaryGroup (V → Bool) ℂ) (h : Commute U A) :
    Commute Uᴴ A := by
  have hL : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have hR : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hU
  change Uᴴ * A = A * Uᴴ
  calc
    Uᴴ * A = Uᴴ * A * (U * Uᴴ) := by rw [hR, Matrix.mul_one]
    _ = Uᴴ * (A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * A) * Uᴴ := by rw [← h.eq]
    _ = (Uᴴ * U) * (A * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = A * Uᴴ := by rw [hL, Matrix.one_mul]

/-- Helper: conjugating a two-factor product `A * B` by a commuting product of two disjoint
unitaries `U₁ * U₂` distributes across the factors when `U₁` acts only on `A` and `U₂` acts only on
`B`. -/
private theorem conj_mul_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ A B : QubitOp V} (_hU₁ : U₁ ∈ unitaryGroup (V → Bool) ℂ)
    (hU₂ : U₂ ∈ unitaryGroup (V → Bool) ℂ) (hU₁₂ : Commute U₁ U₂)
    (hU₁B : Commute U₁ B) (hU₂A : Commute U₂ A) :
    (U₁ * U₂)ᴴ * (A * B) * (U₁ * U₂) = (U₁ᴴ * A * U₁) * (U₂ᴴ * B * U₂) := by
  have hU₂A' : U₂ᴴ * A = A * U₂ᴴ := (commute_conjTranspose_of_unitary hU₂ hU₂A).eq
  have hU₁U₂' : U₂ᴴ * U₁ = U₁ * U₂ᴴ := (commute_conjTranspose_of_unitary hU₂ hU₁₂.symm).eq
  calc
    (U₁ * U₂)ᴴ * (A * B) * (U₁ * U₂)
      = U₂ᴴ * (U₁ᴴ * A * B) * U₁ * U₂ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = U₂ᴴ * (U₁ᴴ * A * (B * U₁)) * U₂ := by simp only [Matrix.mul_assoc]
    _ = U₂ᴴ * (U₁ᴴ * A * (U₁ * B)) * U₂ := by rw [← hU₁B.eq]
    _ = (U₂ᴴ * (U₁ᴴ * A * U₁)) * (B * U₂) := by simp only [Matrix.mul_assoc]
    _ = ((U₁ᴴ * A * U₁) * U₂ᴴ) * (B * U₂) := by
          congr 1
          calc
            U₂ᴴ * (U₁ᴴ * A * U₁)
              = (U₂ᴴ * U₁ᴴ) * (A * U₁) := by simp only [Matrix.mul_assoc]
            _ = (U₁ᴴ * U₂ᴴ) * (A * U₁) := by
                  have hst : U₂ᴴ * U₁ᴴ = U₁ᴴ * U₂ᴴ := by
                    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hU₁₂.eq]
                  rw [hst]
            _ = U₁ᴴ * (U₂ᴴ * A) * U₁ := by simp only [Matrix.mul_assoc]
            _ = U₁ᴴ * (A * U₂ᴴ) * U₁ := by rw [hU₂A']
            _ = U₁ᴴ * A * (U₂ᴴ * U₁) := by simp only [Matrix.mul_assoc]
            _ = U₁ᴴ * A * (U₁ * U₂ᴴ) := by rw [hU₁U₂']
            _ = (U₁ᴴ * A * U₁) * U₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U₁ᴴ * A * U₁) * (U₂ᴴ * B * U₂) := by simp only [Matrix.mul_assoc]

/-- Evaluation of `Finset.noncommProd` on a two-element set `{x, y}` with `x ≠ y`. -/
private theorem noncommProd_pair {α β : Type*} [DecidableEq α] [Monoid β]
    {x y : α} (hxy : x ≠ y) (f : α → β)
    (hcomm : (({x, y} : Finset α) : Set α).Pairwise (Function.onFun Commute f)) :
    ({x, y} : Finset α).noncommProd f hcomm = f x * f y := by
  rw [Finset.noncommProd_insert_of_notMem {y} x f hcomm (Finset.notMem_singleton.2 hxy),
    Finset.noncommProd_singleton]

/-- Exact single-Pauli-string Heisenberg evolution on the alternating chain (`main.tex:1236-1255`):
for every `1 ≤ t ≤ p`,
`U_t† (Z_0 Z_1) U_t = - X_{2t-1} Y_{2t} Z_{2t+1}`. -/
theorem sharpness_heisenberg_pauliZZ (p : ℕ) (t : ℕ) (ht1 : 1 ≤ t) (htp : t ≤ p) :
    let U := xxQAOAUnitary (sharpnessCostGraph p) (sharpnessMixerGraph p) t
      (fun _ ↦ Real.pi / 2) (fun _ ↦ sharpnessMixerParams p)
    Uᴴ * pauliZZ ⟨0, by omega⟩ ⟨1, by omega⟩ * U =
      -(pauliXAt ⟨2 * t - 1, by omega⟩ * pauliYAt ⟨2 * t, by omega⟩ *
        pauliZAt ⟨2 * t + 1, by omega⟩) := by
  intro U
  let G := sharpnessCostGraph p
  let G_M := sharpnessMixerGraph p
  let β_c := sharpnessMixerParams p
  let U_B := xxMixerUnitary G_M β_c
  let U_C := costUnitary G (Real.pi / 2)
  have hU_pow : U = (U_B * U_C) ^ t := xxQAOAUnitary_const_eq_pow G G_M (Real.pi / 2) β_c t
  -- Step A: For `t = 0 → 1`, compute one layer on `Z_0 Z_1`.
  have hbase : (U_B * U_C)ᴴ * pauliZZ ⟨0, by omega⟩ ⟨1, by omega⟩ * (U_B * U_C) =
      -(pauliXAt ⟨1, by omega⟩ * pauliYAt ⟨2, by omega⟩ * pauliZAt ⟨3, by omega⟩) := by
    let v0 : Fin (2 * p + 2) := ⟨0, by omega⟩
    let v1 : Fin (2 * p + 2) := ⟨1, by omega⟩
    let v2 : Fin (2 * p + 2) := ⟨2, by omega⟩
    let v3 : Fin (2 * p + 2) := ⟨3, by omega⟩
    have h01 : v0 ≠ v1 := by
      intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega
    have h12 : v1 ≠ v2 := by
      intro h; have := congrArg Fin.val h; simp only [v1, v2] at this; omega
    have h23 : v2 ≠ v3 := by
      intro h; have := congrArg Fin.val h; simp only [v2, v3] at this; omega
    have h02 : v0 ≠ v2 := by
      intro h; have := congrArg Fin.val h; simp only [v0, v2] at this; omega
    have he12 : s(v1, v2) ∈ graphEdgeFinset G_M := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp [v1], by simp [v1, v2]⟩
    have he01 : s(v0, v1) ∈ graphEdgeFinset G := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp [v0], by simp [v0, v1]⟩
    have he23 : s(v2, v3) ∈ graphEdgeFinset G := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp [v2], by simp [v2, v3]⟩
    have hne_01_23 : s(v0, v1) ≠ s(v2, v3) := by
      intro h
      have h0mem : v0 ∈ s(v2, v3) := h ▸ (by simp)
      simp only [Sym2.mem_iff] at h0mem
      rcases h0mem with h0 | h0 <;> have := congrArg Fin.val h0 <;>
        simp only [v0, v2, v3] at this <;> omega
    -- Mixer step on `Z_0 Z_1`: only edge `(1, 2)` touches `{0, 1}`.
    have hmix : U_Bᴴ * pauliZZ v0 v1 * U_B = pauliZAt v0 * pauliYAt v1 * pauliXAt v2 := by
      have hsub : ({s(v1, v2)} : Finset (Sym2 (Fin (2 * p + 2)))) ⊆ graphEdgeFinset G_M :=
        Finset.singleton_subset_iff.2 he12
      have hcancel : U_Bᴴ * pauliZZ v0 v1 * U_B =
          (xxEdgeGate s(v1, v2) (Real.pi / 4))ᴴ * pauliZZ v0 v1 *
            xxEdgeGate s(v1, v2) (Real.pi / 4) := by
        dsimp [U_B]
        rw [sharpness_xxMixerUnitary_eq]
        have hc := conj_noncommProd_eq_subset (graphEdgeFinset G_M) {s(v1, v2)} hsub
          (fun e ↦ xxEdgeGate e (Real.pi / 4)) sym2Finset
          (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _)
          (fun e _ ↦ xxEdgeGate_mem_unitaryGroup e _)
          (fun e _ ↦ supportedOn_xxEdgeGate e _)
          (show SupportedOn {v0, v1} (pauliZZ v0 v1) by
            rw [pauliZZ_eq]
            exact ((supportedOn_pauliZAt v0).mono (by simp)).mul
              ((supportedOn_pauliZAt v1).mono (by simp))) ?_
        · simpa [Finset.noncommProd_singleton] using hc
        · intro e he
          have hmem := Finset.mem_sdiff.1 he
          have hedg : e ∈ G_M.edgeSet := mem_graphEdgeFinset.1 hmem.1
          have hne : e ≠ s(v1, v2) := by simpa using hmem.2
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at hedg
            dsimp [G_M, sharpnessMixerGraph] at hedg
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hedg with ⟨ha1, hba⟩ | ⟨hb1, hab⟩
            · rcases hw1 with rfl | rfl <;> rcases hw2 with hwa | hwb
              · have := congrArg Fin.val hwa; simp only [v0] at this; omega
              · have := congrArg Fin.val hwb; simp only [v0] at this; omega
              · apply hne
                have hwa' := congrArg Fin.val hwa
                have ha_eq : a = v1 :=
                  Fin.ext (by simp only [v1] at hwa' ⊢; omega)
                have hb_eq : b = v2 :=
                  Fin.ext (by simp only [v1, v2] at hwa' ⊢; omega)
                rw [ha_eq, hb_eq]
              · have := congrArg Fin.val hwb; simp only [v1] at this; omega
            · rcases hw1 with rfl | rfl <;> rcases hw2 with hwa | hwb
              · have := congrArg Fin.val hwa; simp only [v0] at this; omega
              · have := congrArg Fin.val hwb; simp only [v0] at this; omega
              · have := congrArg Fin.val hwa; simp only [v1] at this; omega
              · apply hne
                have hwb' := congrArg Fin.val hwb
                have hb_eq : b = v1 :=
                  Fin.ext (by simp only [v1] at hwb' ⊢; omega)
                have ha_eq : a = v2 :=
                  Fin.ext (by simp only [v1, v2] at hwb' ⊢; omega)
                rw [ha_eq, hb_eq, Sym2.eq_swap]
      rw [hcancel, pauliZZ_eq]
      have hcomm0 : Commute (xxEdgeGate s(v1, v2) (Real.pi / 4)) (pauliZAt v0) :=
        (supportedOn_xxEdgeGate s(v1, v2) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_singleton_right]
            simp [h01, h02])
          (supportedOn_pauliZAt v0)
      have hcomm0' : (xxEdgeGate s(v1, v2) (Real.pi / 4))ᴴ * pauliZAt v0 =
          pauliZAt v0 * (xxEdgeGate s(v1, v2) (Real.pi / 4))ᴴ :=
        (commute_conjTranspose_of_unitary (xxEdgeGate_mem_unitaryGroup _ _) hcomm0).eq
      calc
        (xxEdgeGate s(v1, v2) (Real.pi / 4))ᴴ * (pauliZAt v0 * pauliZAt v1) *
            xxEdgeGate s(v1, v2) (Real.pi / 4)
          = pauliZAt v0 * ((xxEdgeGate s(v1, v2) (Real.pi / 4))ᴴ * pauliZAt v1 *
              xxEdgeGate s(v1, v2) (Real.pi / 4)) := by
              rw [← Matrix.mul_assoc, hcomm0']; simp only [Matrix.mul_assoc]
        _ = pauliZAt v0 * (pauliYAt v1 * pauliXAt v2) := by
              rw [conj_xxEdgeGate_pauliZ_pi_div_four h12]
        _ = pauliZAt v0 * pauliYAt v1 * pauliXAt v2 := by simp only [Matrix.mul_assoc]
    -- Cost step on `Z_0 Y_1 X_2`: only edges `(0, 1)` and `(2, 3)` touch `{0, 1, 2}`.
    have hcost : U_Cᴴ * (pauliZAt v0 * pauliYAt v1 * pauliXAt v2) * U_C =
        -(pauliXAt v1 * pauliYAt v2 * pauliZAt v3) := by
      let S_c : Finset (Sym2 (Fin (2 * p + 2))) := {s(v0, v1), s(v2, v3)}
      have hsub : S_c ⊆ graphEdgeFinset G := by
        intro e he
        simp only [S_c, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact he01
        · exact he23
      have hsupp_M : SupportedOn {v0, v1, v2} (pauliZAt v0 * pauliYAt v1 * pauliXAt v2) :=
        (((supportedOn_pauliZAt v0).mono (by simp)).mul
          ((supportedOn_pauliYAt v1).mono (by simp))).mul
          ((supportedOn_pauliXAt v2).mono (by simp))
      have hcancel : U_Cᴴ * (pauliZAt v0 * pauliYAt v1 * pauliXAt v2) * U_C =
          (costEdgeGate s(v0, v1) (Real.pi / 2) * costEdgeGate s(v2, v3) (Real.pi / 2))ᴴ *
            (pauliZAt v0 * pauliYAt v1 * pauliXAt v2) *
            (costEdgeGate s(v0, v1) (Real.pi / 2) * costEdgeGate s(v2, v3) (Real.pi / 2)) := by
        dsimp [U_C]
        rw [costUnitary_eq_noncommProd]
        have hc := conj_noncommProd_eq_subset (graphEdgeFinset G) {s(v0, v1), s(v2, v3)} hsub
          (fun e ↦ costEdgeGate e (Real.pi / 2)) sym2Finset
          (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ _ _)
          (fun e _ ↦ costEdgeGate_mem_unitaryGroup e _)
          (fun e _ ↦ supportedOn_costEdgeGate e _) hsupp_M ?_
        · rw [noncommProd_pair hne_01_23] at hc
          exact hc
        · intro e he
          have hmem := Finset.mem_sdiff.1 he
          have hedg : e ∈ G.edgeSet := mem_graphEdgeFinset.1 hmem.1
          have hne01 : e ≠ s(v0, v1) := fun h ↦ hmem.2 (by simp [h])
          have hne23 : e ≠ s(v2, v3) := fun h ↦ hmem.2 (by simp [h])
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet] at hedg
            dsimp [G, sharpnessCostGraph] at hedg
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hedg with ⟨ha0, hba⟩ | ⟨hb0, hab⟩
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwa | hwb
              · apply hne01
                have hwa' := congrArg Fin.val hwa
                have ha_eq : a = v0 :=
                  Fin.ext (by simp only [v0] at hwa' ⊢; omega)
                have hb_eq : b = v1 :=
                  Fin.ext (by simp only [v0, v1] at hwa' ⊢; omega)
                rw [ha_eq, hb_eq]
              · have := congrArg Fin.val hwb; simp only [v0] at this; omega
              · have := congrArg Fin.val hwa; simp only [v1] at this; omega
              · apply hne01
                have hwb' := congrArg Fin.val hwb
                have ha_eq : a = v0 :=
                  Fin.ext (by simp only [v0, v1] at hwb' ⊢; omega)
                have hb_eq : b = v1 :=
                  Fin.ext (by simp only [v1] at hwb' ⊢; omega)
                rw [ha_eq, hb_eq]
              · apply hne23
                have hwa' := congrArg Fin.val hwa
                have ha_eq : a = v2 :=
                  Fin.ext (by simp only [v2] at hwa' ⊢; omega)
                have hb_eq : b = v3 :=
                  Fin.ext (by simp only [v2, v3] at hwa' ⊢; omega)
                rw [ha_eq, hb_eq]
              · have := congrArg Fin.val hwb; simp only [v2] at this; omega
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwa | hwb
              · have := congrArg Fin.val hwa; simp only [v0] at this; omega
              · apply hne01
                have hwb' := congrArg Fin.val hwb
                have hb_eq : b = v0 :=
                  Fin.ext (by simp only [v0] at hwb' ⊢; omega)
                have ha_eq : a = v1 :=
                  Fin.ext (by simp only [v0, v1] at hwb' ⊢; omega)
                rw [ha_eq, hb_eq, Sym2.eq_swap]
              · apply hne01
                have hwa' := congrArg Fin.val hwa
                have hb_eq : b = v0 :=
                  Fin.ext (by simp only [v0, v1] at hwa' ⊢; omega)
                have ha_eq : a = v1 :=
                  Fin.ext (by simp only [v1] at hwa' ⊢; omega)
                rw [ha_eq, hb_eq, Sym2.eq_swap]
              · have := congrArg Fin.val hwb; simp only [v1] at this; omega
              · have := congrArg Fin.val hwa; simp only [v2] at this; omega
              · apply hne23
                have hwb' := congrArg Fin.val hwb
                have hb_eq : b = v2 :=
                  Fin.ext (by simp only [v2] at hwb' ⊢; omega)
                have ha_eq : a = v3 :=
                  Fin.ext (by simp only [v2, v3] at hwb' ⊢; omega)
                rw [ha_eq, hb_eq, Sym2.eq_swap]
      rw [hcancel]
      have hdist := conj_mul_of_commute
        (costEdgeGate_mem_unitaryGroup s(v0, v1) (Real.pi / 2))
        (costEdgeGate_mem_unitaryGroup s(v2, v3) (Real.pi / 2))
        (commute_costEdgeGate _ _ _ _)
        ((supportedOn_costEdgeGate s(v0, v1) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_singleton_right]
            simp [h02.symm, h12.symm])
          (supportedOn_pauliXAt v2))
        ((supportedOn_costEdgeGate s(v2, v3) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with hw | hw <;>
              have := congrArg Fin.val hw <;>
              simp only [v0, v1, v2, v3] at this <;> omega)
          (((supportedOn_pauliZAt v0).mono (show {v0} ⊆ ({v0, v1} : Finset _) by simp)).mul
            ((supportedOn_pauliYAt v1).mono (show {v1} ⊆ ({v0, v1} : Finset _) by simp))))
      rw [hdist, conj_costEdgeGate_pauliZY_pi_div_two h01,
        conj_costEdgeGate_pauliX_pi_div_two h23, neg_mul, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_mul]
    calc
      U_Cᴴ * U_Bᴴ * pauliZZ v0 v1 * (U_B * U_C)
        = U_Cᴴ * (U_Bᴴ * pauliZZ v0 v1 * U_B) * U_C := by simp only [Matrix.mul_assoc]
      _ = U_Cᴴ * (pauliZAt v0 * pauliYAt v1 * pauliXAt v2) * U_C := by rw [hmix]
      _ = -(pauliXAt v1 * pauliYAt v2 * pauliZAt v3) := hcost
  -- Step B: For `1 ≤ k < p`, one layer shifts `- X_{2k-1} Y_{2k} Z_{2k+1}` to
  -- `- X_{2k+1} Y_{2k+2} Z_{2k+3}`.
  have hstep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p),
      (U_B * U_C)ᴴ *
          (-(pauliXAt ⟨2 * k - 1, by omega⟩ * pauliYAt ⟨2 * k, by omega⟩ *
            pauliZAt ⟨2 * k + 1, by omega⟩)) *
          (U_B * U_C) =
        -(pauliXAt ⟨2 * k + 1, by omega⟩ * pauliYAt ⟨2 * k + 2, by omega⟩ *
          pauliZAt ⟨2 * k + 3, by omega⟩) := by
    intro k hk1 hkp
    let a : Fin (2 * p + 2) := ⟨2 * k - 1, by omega⟩
    let b : Fin (2 * p + 2) := ⟨2 * k, by omega⟩
    let c : Fin (2 * p + 2) := ⟨2 * k + 1, by omega⟩
    let d : Fin (2 * p + 2) := ⟨2 * k + 2, by omega⟩
    let f : Fin (2 * p + 2) := ⟨2 * k + 3, by omega⟩
    have hab : a ≠ b := by
      intro h; have := congrArg Fin.val h; simp only [a, b] at this; omega
    have hbc : b ≠ c := by
      intro h; have := congrArg Fin.val h; simp only [b, c] at this; omega
    have hcd : c ≠ d := by
      intro h; have := congrArg Fin.val h; simp only [c, d] at this; omega
    have hdf : d ≠ f := by
      intro h; have := congrArg Fin.val h; simp only [d, f] at this; omega
    have heab : s(a, b) ∈ graphEdgeFinset G_M := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp only [a]; omega, by simp only [a, b]; omega⟩
    have hecd : s(c, d) ∈ graphEdgeFinset G_M := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp only [c]; omega, rfl⟩
    have hebc : s(b, c) ∈ graphEdgeFinset G := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp only [b]; omega, rfl⟩
    have hedf : s(d, f) ∈ graphEdgeFinset G := by
      rw [mem_graphEdgeFinset]
      exact Or.inl ⟨by simp only [d]; omega, rfl⟩
    have hne_ab_cd : s(a, b) ≠ s(c, d) := by
      intro h
      have hamem : a ∈ s(c, d) := h ▸ (by simp)
      simp only [Sym2.mem_iff] at hamem
      rcases hamem with h1 | h1 <;> have := congrArg Fin.val h1 <;>
        simp only [a, c, d] at this <;> omega
    have hne_bc_df : s(b, c) ≠ s(d, f) := by
      intro h
      have hbmem : b ∈ s(d, f) := h ▸ (by simp)
      simp only [Sym2.mem_iff] at hbmem
      rcases hbmem with h1 | h1 <;> have := congrArg Fin.val h1 <;>
        simp only [b, d, f] at this <;> omega
    -- Mixer step on `X_a Y_b Z_c`: only edges `(a, b)` and `(c, d)` touch `{a, b, c}`.
    have hmix : U_Bᴴ * (pauliXAt a * pauliYAt b * pauliZAt c) * U_B =
        -(pauliZAt b * pauliYAt c * pauliXAt d) := by
      let S_m : Finset (Sym2 (Fin (2 * p + 2))) := {s(a, b), s(c, d)}
      have hsub : S_m ⊆ graphEdgeFinset G_M := by
        intro e he
        simp only [S_m, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact heab
        · exact hecd
      have hsupp : SupportedOn {a, b, c} (pauliXAt a * pauliYAt b * pauliZAt c) :=
        (((supportedOn_pauliXAt a).mono (by simp)).mul
          ((supportedOn_pauliYAt b).mono (by simp))).mul
          ((supportedOn_pauliZAt c).mono (by simp))
      have hcancel : U_Bᴴ * (pauliXAt a * pauliYAt b * pauliZAt c) * U_B =
          (xxEdgeGate s(a, b) (Real.pi / 4) * xxEdgeGate s(c, d) (Real.pi / 4))ᴴ *
            (pauliXAt a * pauliYAt b * pauliZAt c) *
            (xxEdgeGate s(a, b) (Real.pi / 4) * xxEdgeGate s(c, d) (Real.pi / 4)) := by
        dsimp [U_B]
        rw [sharpness_xxMixerUnitary_eq]
        have hc := conj_noncommProd_eq_subset (graphEdgeFinset G_M) {s(a, b), s(c, d)} hsub
          (fun e ↦ xxEdgeGate e (Real.pi / 4)) sym2Finset
          (fun e₁ _ e₂ _ _ ↦ commute_xxEdgeGate e₁ e₂ _ _)
          (fun e _ ↦ xxEdgeGate_mem_unitaryGroup e _)
          (fun e _ ↦ supportedOn_xxEdgeGate e _) hsupp ?_
        · rw [noncommProd_pair hne_ab_cd] at hc
          exact hc
        · intro e he
          have hmem := Finset.mem_sdiff.1 he
          have hedg : e ∈ G_M.edgeSet := mem_graphEdgeFinset.1 hmem.1
          have hne1 : e ≠ s(a, b) := fun h ↦ hmem.2 (by simp [h])
          have hne2 : e ≠ s(c, d) := fun h ↦ hmem.2 (by simp [h])
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.mem_edgeSet] at hedg
            dsimp [G_M, sharpnessMixerGraph] at hedg
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hedg with ⟨hx1, hyx⟩ | ⟨hy1, hxy⟩
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwx | hwy
              · apply hne1
                have hwx' := congrArg Fin.val hwx
                have hx_eq : x = a :=
                  Fin.ext (by simp only [a] at hwx' ⊢; omega)
                have hy_eq : y = b :=
                  Fin.ext (by simp only [a, b] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq]
              · have := congrArg Fin.val hwy; simp only [a] at this; omega
              · have := congrArg Fin.val hwx; simp only [b] at this; omega
              · apply hne1
                have hwy' := congrArg Fin.val hwy
                have hx_eq : x = a :=
                  Fin.ext (by simp only [a, b] at hwy' ⊢; omega)
                have hy_eq : y = b :=
                  Fin.ext (by simp only [b] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq]
              · apply hne2
                have hwx' := congrArg Fin.val hwx
                have hx_eq : x = c :=
                  Fin.ext (by simp only [c] at hwx' ⊢; omega)
                have hy_eq : y = d :=
                  Fin.ext (by simp only [c, d] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq]
              · have := congrArg Fin.val hwy; simp only [c] at this; omega
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwx | hwy
              · have := congrArg Fin.val hwx; simp only [a] at this; omega
              · apply hne1
                have hwy' := congrArg Fin.val hwy
                have hy_eq : y = a :=
                  Fin.ext (by simp only [a] at hwy' ⊢; omega)
                have hx_eq : x = b :=
                  Fin.ext (by simp only [a, b] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
              · apply hne1
                have hwx' := congrArg Fin.val hwx
                have hy_eq : y = a :=
                  Fin.ext (by simp only [a, b] at hwx' ⊢; omega)
                have hx_eq : x = b :=
                  Fin.ext (by simp only [b] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
              · have := congrArg Fin.val hwy; simp only [b] at this; omega
              · have := congrArg Fin.val hwx; simp only [c] at this; omega
              · apply hne2
                have hwy' := congrArg Fin.val hwy
                have hy_eq : y = c :=
                  Fin.ext (by simp only [c] at hwy' ⊢; omega)
                have hx_eq : x = d :=
                  Fin.ext (by simp only [c, d] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
      rw [hcancel]
      have hdist := conj_mul_of_commute
        (xxEdgeGate_mem_unitaryGroup s(a, b) (Real.pi / 4))
        (xxEdgeGate_mem_unitaryGroup s(c, d) (Real.pi / 4))
        (commute_xxEdgeGate _ _ _ _)
        ((supportedOn_xxEdgeGate s(a, b) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;>
              have := congrArg Fin.val hw2 <;>
              simp only [a, b, c] at this <;> omega)
          (supportedOn_pauliZAt c))
        ((supportedOn_xxEdgeGate s(c, d) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with hw | hw <;>
              have := congrArg Fin.val hw <;>
              simp only [a, b, c, d] at this <;> omega)
          (((supportedOn_pauliXAt a).mono (show {a} ⊆ ({a, b} : Finset _) by simp)).mul
            ((supportedOn_pauliYAt b).mono (show {b} ⊆ ({a, b} : Finset _) by simp))))
      rw [hdist, conj_xxEdgeGate_pauliXY_pi_div_four hab,
        conj_xxEdgeGate_pauliZ_pi_div_four hcd, neg_mul, Matrix.mul_assoc]
    -- Cost step on `Z_b Y_c X_d`: only edges `(b, c)` and `(d, f)` touch `{b, c, d}`.
    have hcost : U_Cᴴ * (pauliZAt b * pauliYAt c * pauliXAt d) * U_C =
        -(pauliXAt c * pauliYAt d * pauliZAt f) := by
      let S_c : Finset (Sym2 (Fin (2 * p + 2))) := {s(b, c), s(d, f)}
      have hsub : S_c ⊆ graphEdgeFinset G := by
        intro e he
        simp only [S_c, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hebc
        · exact hedf
      have hsupp : SupportedOn {b, c, d} (pauliZAt b * pauliYAt c * pauliXAt d) :=
        (((supportedOn_pauliZAt b).mono (by simp)).mul
          ((supportedOn_pauliYAt c).mono (by simp))).mul
          ((supportedOn_pauliXAt d).mono (by simp))
      have hcancel : U_Cᴴ * (pauliZAt b * pauliYAt c * pauliXAt d) * U_C =
          (costEdgeGate s(b, c) (Real.pi / 2) * costEdgeGate s(d, f) (Real.pi / 2))ᴴ *
            (pauliZAt b * pauliYAt c * pauliXAt d) *
            (costEdgeGate s(b, c) (Real.pi / 2) * costEdgeGate s(d, f) (Real.pi / 2)) := by
        dsimp [U_C]
        rw [costUnitary_eq_noncommProd]
        have hc := conj_noncommProd_eq_subset (graphEdgeFinset G) {s(b, c), s(d, f)} hsub
          (fun e ↦ costEdgeGate e (Real.pi / 2)) sym2Finset
          (fun e₁ _ e₂ _ _ ↦ commute_costEdgeGate e₁ e₂ _ _)
          (fun e _ ↦ costEdgeGate_mem_unitaryGroup e _)
          (fun e _ ↦ supportedOn_costEdgeGate e _) hsupp ?_
        · rw [noncommProd_pair hne_bc_df] at hc
          exact hc
        · intro e he
          have hmem := Finset.mem_sdiff.1 he
          have hedg : e ∈ G.edgeSet := mem_graphEdgeFinset.1 hmem.1
          have hne1 : e ≠ s(b, c) := fun h ↦ hmem.2 (by simp [h])
          have hne2 : e ≠ s(d, f) := fun h ↦ hmem.2 (by simp [h])
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.mem_edgeSet] at hedg
            dsimp [G, sharpnessCostGraph] at hedg
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hedg with ⟨hx0, hyx⟩ | ⟨hy0, hxy⟩
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwx | hwy
              · apply hne1
                have hwx' := congrArg Fin.val hwx
                have hx_eq : x = b :=
                  Fin.ext (by simp only [b] at hwx' ⊢; omega)
                have hy_eq : y = c :=
                  Fin.ext (by simp only [b, c] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq]
              · have := congrArg Fin.val hwy; simp only [b] at this; omega
              · have := congrArg Fin.val hwx; simp only [c] at this; omega
              · apply hne1
                have hwy' := congrArg Fin.val hwy
                have hx_eq : x = b :=
                  Fin.ext (by simp only [b, c] at hwy' ⊢; omega)
                have hy_eq : y = c :=
                  Fin.ext (by simp only [c] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq]
              · apply hne2
                have hwx' := congrArg Fin.val hwx
                have hx_eq : x = d :=
                  Fin.ext (by simp only [d] at hwx' ⊢; omega)
                have hy_eq : y = f :=
                  Fin.ext (by simp only [d, f] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq]
              · have := congrArg Fin.val hwy; simp only [d] at this; omega
            · rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with hwx | hwy
              · have := congrArg Fin.val hwx; simp only [b] at this; omega
              · apply hne1
                have hwy' := congrArg Fin.val hwy
                have hy_eq : y = b :=
                  Fin.ext (by simp only [b] at hwy' ⊢; omega)
                have hx_eq : x = c :=
                  Fin.ext (by simp only [b, c] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
              · apply hne1
                have hwx' := congrArg Fin.val hwx
                have hy_eq : y = b :=
                  Fin.ext (by simp only [b, c] at hwx' ⊢; omega)
                have hx_eq : x = c :=
                  Fin.ext (by simp only [c] at hwx' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
              · have := congrArg Fin.val hwy; simp only [c] at this; omega
              · have := congrArg Fin.val hwx; simp only [d] at this; omega
              · apply hne2
                have hwy' := congrArg Fin.val hwy
                have hy_eq : y = d :=
                  Fin.ext (by simp only [d] at hwy' ⊢; omega)
                have hx_eq : x = f :=
                  Fin.ext (by simp only [d, f] at hwy' ⊢; omega)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
      rw [hcancel]
      have hdist := conj_mul_of_commute
        (costEdgeGate_mem_unitaryGroup s(b, c) (Real.pi / 2))
        (costEdgeGate_mem_unitaryGroup s(d, f) (Real.pi / 2))
        (commute_costEdgeGate _ _ _ _)
        ((supportedOn_costEdgeGate s(b, c) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;>
              have := congrArg Fin.val hw2 <;>
              simp only [b, c, d] at this <;> omega)
          (supportedOn_pauliXAt d))
        ((supportedOn_costEdgeGate s(d, f) _).commute_of_disjoint
          (by
            rw [sym2Finset_mk, Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with hw | hw <;>
              have := congrArg Fin.val hw <;>
              simp only [b, c, d, f] at this <;> omega)
          (((supportedOn_pauliZAt b).mono (show {b} ⊆ ({b, c} : Finset _) by simp)).mul
            ((supportedOn_pauliYAt c).mono (show {c} ⊆ ({b, c} : Finset _) by simp))))
      rw [hdist, conj_costEdgeGate_pauliZY_pi_div_two hbc,
        conj_costEdgeGate_pauliX_pi_div_two hdf, neg_mul, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_mul]
    calc
      U_Cᴴ * U_Bᴴ * -(pauliXAt a * pauliYAt b * pauliZAt c) * (U_B * U_C)
        = U_Cᴴ * -(U_Bᴴ * (pauliXAt a * pauliYAt b * pauliZAt c) * U_B) * U_C := by
            simp only [mul_neg, neg_mul, Matrix.mul_assoc]
      _ = U_Cᴴ * (pauliZAt b * pauliYAt c * pauliXAt d) * U_C := by
            rw [hmix, neg_neg]
      _ = -(pauliXAt c * pauliYAt d * pauliZAt f) := hcost
  -- Step C: Induct on `t` from `1` to `p`.
  have hpow_ind : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmp : m ≤ p),
      ((U_B * U_C) ^ m)ᴴ * pauliZZ ⟨0, by omega⟩ ⟨1, by omega⟩ * (U_B * U_C) ^ m =
        -(pauliXAt ⟨2 * m - 1, by omega⟩ * pauliYAt ⟨2 * m, by omega⟩ *
          pauliZAt ⟨2 * m + 1, by omega⟩) := by
    intro m hm1 hmp
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa using hbase
      · have hih := ih hk_pos (by omega)
        have hs := hstep k hk_pos (by omega)
        have h1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * p + 2)) =
            ⟨2 * (k + 1) - 1, by omega⟩ := Fin.ext (by simp; omega)
        have h2 : (⟨2 * k + 2, by omega⟩ : Fin (2 * p + 2)) =
            ⟨2 * (k + 1), by omega⟩ := Fin.ext (by simp; omega)
        have h3 : (⟨2 * k + 3, by omega⟩ : Fin (2 * p + 2)) =
            ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2, h3] at hs
        rw [pow_succ, Matrix.conjTranspose_mul]
        have hassoc :
            (U_B * U_C)ᴴ * ((U_B * U_C) ^ k)ᴴ * pauliZZ ⟨0, by omega⟩ ⟨1, by omega⟩ *
                ((U_B * U_C) ^ k * (U_B * U_C)) =
              (U_B * U_C)ᴴ * (((U_B * U_C) ^ k)ᴴ * pauliZZ ⟨0, by omega⟩ ⟨1, by omega⟩ *
                (U_B * U_C) ^ k) * (U_B * U_C) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hih]
        exact hs
  rw [hU_pow]
  exact hpow_ind t ht1 htp

/-- **Proposition (Sharpness of the radius-`2p` bound)** (`main.tex:1230-1258`):
for every depth `p : ℕ`, on the `(2p + 2)`-vertex alternating chain with cost graph
`sharpnessCostGraph p` and transport graph `sharpnessMixerGraph p`, the Heisenberg-evolved local
edge observable `U_p† C_{0,1} U_p` has minimal support containing `v_{2p+1}`, whose
interaction-graph distance from `{v_0, v_1}` is exactly `2p`. -/
theorem sharpness_radius_two_p_bound (p : ℕ) :
    let V := Fin (2 * p + 2)
    let G := sharpnessCostGraph p
    let G_M := sharpnessMixerGraph p
    let v0 : V := ⟨0, by omega⟩
    let v1 : V := ⟨1, by omega⟩
    let vEnd : V := ⟨2 * p + 1, by omega⟩
    let U := xxQAOAUnitary G G_M p (fun _ ↦ Real.pi / 2) (fun _ ↦ sharpnessMixerParams p)
    (vEnd ∈ opSupport (Uᴴ * edgeCost v0 v1 * U)) ∧
      (∀ u ∈ ({v0, v1} : Finset V), ((2 * p : ℕ) : ℕ∞) ≤ (G ⊔ G_M).edist u vEnd) ∧
      ((G ⊔ G_M).edist v1 vEnd = ((2 * p : ℕ) : ℕ∞)) := by
  intro V G G_M v0 v1 vEnd U
  have hdist_all : ∀ u ∈ ({v0, v1} : Finset V), ((2 * p : ℕ) : ℕ∞) ≤ (G ⊔ G_M).edist u vEnd := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [sharpness_interaction_edist]
      have hval : Int.natAbs ((v0.1 : ℤ) - (vEnd.1 : ℤ)) = 2 * p + 1 := by
        simp only [v0, vEnd]; omega
      rw [hval]
      exact_mod_cast (by omega : 2 * p ≤ 2 * p + 1)
    · rw [sharpness_interaction_edist]
      have hval : Int.natAbs ((v1.1 : ℤ) - (vEnd.1 : ℤ)) = 2 * p := by
        simp only [v1, vEnd]; omega
      rw [hval]
  have hdist_eq : (G ⊔ G_M).edist v1 vEnd = ((2 * p : ℕ) : ℕ∞) := by
    rw [sharpness_interaction_edist]
    have hval : Int.natAbs ((v1.1 : ℤ) - (vEnd.1 : ℤ)) = 2 * p := by
      simp only [v1, vEnd]; omega
    rw [hval]
  refine ⟨?_, hdist_all, hdist_eq⟩
  -- Prove `vEnd ∈ opSupport (Uᴴ * C_{0,1} U)` by exhibiting non-commutation with `X_{vEnd}`.
  refine mem_opSupport_of_not_commute (supportedOn_pauliXAt vEnd) ?_
  intro hcomm
  have hU_unit : U ∈ unitaryGroup (V → Bool) ℂ :=
    xxQAOAUnitary_mem_unitaryGroup G G_M p _ _
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU_unit
  have hC_evol : Uᴴ * edgeCost v0 v1 * U =
      (2 : ℂ)⁻¹ • (1 - Uᴴ * pauliZZ v0 v1 * U) := by
    rw [edgeCost_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, Matrix.mul_one, hU_mul]
  rw [hC_evol] at hcomm
  have hcomm_ZZ : Commute (Uᴴ * pauliZZ v0 v1 * U) (pauliXAt vEnd) := by
    have h1 := hcomm.eq
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one] at h1
    have h2 : (1 - Uᴴ * pauliZZ v0 v1 * U) * pauliXAt vEnd =
        pauliXAt vEnd * (1 - Uᴴ * pauliZZ v0 v1 * U) := by
      have hinv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
      have hsc := congrArg (fun M ↦ (2 : ℂ) • M) h1
      simp only [smul_smul, hinv, one_smul] at hsc
      simpa only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one] using hsc
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one] at h2
    have h3 : -(Uᴴ * pauliZZ v0 v1 * U * pauliXAt vEnd) =
        -(pauliXAt vEnd * (Uᴴ * pauliZZ v0 v1 * U)) := by
      have := congrArg (fun M ↦ M - pauliXAt vEnd) h2
      simpa using this
    exact neg_inj.1 h3
  have hone_ne_zero : (1 : QubitOp V) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false)
    simp at this
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- Case `p = 0`: `U = 1`, `vEnd = v1`, and `[Z_0 Z_1, X_1] = 2i Z_0 Y_1 ≠ 0`.
    have hU1 : U = 1 := by simp [U]
    rw [hU1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hcomm_ZZ
    have h01 : v0 ≠ v1 := by
      intro h; have := congrArg Fin.val h; simp only [v0, v1] at this; omega
    have hvEnd : vEnd = v1 := Fin.ext rfl
    rw [hvEnd] at hcomm_ZZ
    have hcomm0 : Commute (pauliZAt v0) (pauliXAt v1) :=
      commute_of_supportedOn_singleton_ne h01 (supportedOn_pauliZAt v0) (supportedOn_pauliXAt v1)
    have hdiff : pauliZZ v0 v1 * pauliXAt v1 - pauliXAt v1 * pauliZZ v0 v1 =
        (2 * Complex.I) • (pauliZAt v0 * pauliYAt v1) := by
      rw [pauliZZ_eq]
      have hL : pauliZAt v0 * pauliZAt v1 * pauliXAt v1 =
          Complex.I • (pauliZAt v0 * pauliYAt v1) := by
        rw [Matrix.mul_assoc, pauliZAt_mul_pauliXAt, mul_smul_comm]
      have hR : pauliXAt v1 * (pauliZAt v0 * pauliZAt v1) =
          (-Complex.I) • (pauliZAt v0 * pauliYAt v1) := by
        calc
          pauliXAt v1 * (pauliZAt v0 * pauliZAt v1)
            = (pauliXAt v1 * pauliZAt v0) * pauliZAt v1 := by simp only [Matrix.mul_assoc]
          _ = (pauliZAt v0 * pauliXAt v1) * pauliZAt v1 := by rw [hcomm0.symm.eq]
          _ = pauliZAt v0 * (pauliXAt v1 * pauliZAt v1) := by simp only [Matrix.mul_assoc]
          _ = pauliZAt v0 * ((-Complex.I) • pauliYAt v1) := by rw [pauliXAt_mul_pauliZAt]
          _ = (-Complex.I) • (pauliZAt v0 * pauliYAt v1) := by rw [mul_smul_comm]
      rw [hL, hR, neg_smul, sub_neg_eq_add, ← add_smul]
      congr 1
      ring
    have hzero : (2 * Complex.I) • (pauliZAt v0 * pauliYAt v1) = 0 := by
      rw [← hdiff, hcomm_ZZ.eq, sub_self]
    have hQ0 : pauliZAt v0 * pauliYAt v1 = 0 := by
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
      have hsc := congrArg (fun M ↦ (2 * Complex.I)⁻¹ • M) hzero
      simpa [smul_smul, h2I] using hsc
    have hQsq : (pauliZAt v0 * pauliYAt v1) * (pauliZAt v0 * pauliYAt v1) = 1 := by
      calc
        pauliZAt v0 * pauliYAt v1 * (pauliZAt v0 * pauliYAt v1)
          = pauliZAt v0 * (pauliYAt v1 * pauliZAt v0) * pauliYAt v1 := by
              simp only [Matrix.mul_assoc]
        _ = pauliZAt v0 * (pauliZAt v0 * pauliYAt v1) * pauliYAt v1 := by
              rw [(commute_of_supportedOn_singleton_ne h01.symm
                (supportedOn_pauliYAt v1) (supportedOn_pauliZAt v0)).eq]
        _ = (pauliZAt v0 * pauliZAt v0) * (pauliYAt v1 * pauliYAt v1) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by simp
    rw [hQ0, Matrix.zero_mul] at hQsq
    exact hone_ne_zero hQsq.symm
  · -- Case `p ≥ 1`: `U† (Z_0 Z_1) U = - X_{2p-1} Y_{2p} Z_{2p+1}`, whose commutator with
    -- `X_{2p+1}` is `-2i X_{2p-1} Y_{2p} Y_{2p+1} ≠ 0`.
    have hevol := sharpness_heisenberg_pauliZZ p p hp (le_refl p)
    change Uᴴ * pauliZZ v0 v1 * U =
      -(pauliXAt ⟨2 * p - 1, by omega⟩ * pauliYAt ⟨2 * p, by omega⟩ * pauliZAt vEnd) at hevol
    rw [hevol] at hcomm_ZZ
    let u1 : V := ⟨2 * p - 1, by omega⟩
    let u2 : V := ⟨2 * p, by omega⟩
    have hu1_end : u1 ≠ vEnd := by
      intro h; have := congrArg Fin.val h; simp only [u1, vEnd] at this; omega
    have hu2_end : u2 ≠ vEnd := by
      intro h; have := congrArg Fin.val h; simp only [u2, vEnd] at this; omega
    have hu12 : u1 ≠ u2 := by
      intro h; have := congrArg Fin.val h; simp only [u1, u2] at this; omega
    have hcomm_u1 : Commute (pauliXAt u1) (pauliXAt vEnd) := commute_pauliXAt u1 vEnd
    have hcomm_u2 : Commute (pauliYAt u2) (pauliXAt vEnd) :=
      commute_of_supportedOn_singleton_ne hu2_end
        (supportedOn_pauliYAt u2) (supportedOn_pauliXAt vEnd)
    have hcomm_pos : Commute (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd) (pauliXAt vEnd) := by
      have h := hcomm_ZZ.eq
      simp only [neg_mul, mul_neg] at h
      exact neg_inj.1 h
    let Q : QubitOp V := pauliXAt u1 * pauliYAt u2 * pauliYAt vEnd
    have hdiff : (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd) * pauliXAt vEnd -
        pauliXAt vEnd * (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd) =
        (2 * Complex.I) • Q := by
      have hL : (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd) * pauliXAt vEnd = Complex.I • Q := by
        calc
          pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd * pauliXAt vEnd
            = pauliXAt u1 * pauliYAt u2 * (pauliZAt vEnd * pauliXAt vEnd) := by
                simp only [Matrix.mul_assoc]
          _ = pauliXAt u1 * pauliYAt u2 * (Complex.I • pauliYAt vEnd) := by
                rw [pauliZAt_mul_pauliXAt]
          _ = Complex.I • Q := by rw [mul_smul_comm]
      have hR : pauliXAt vEnd * (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd) =
          (-Complex.I) • Q := by
        calc
          pauliXAt vEnd * (pauliXAt u1 * pauliYAt u2 * pauliZAt vEnd)
            = (pauliXAt vEnd * pauliXAt u1) * pauliYAt u2 * pauliZAt vEnd := by
                simp only [Matrix.mul_assoc]
          _ = (pauliXAt u1 * pauliXAt vEnd) * pauliYAt u2 * pauliZAt vEnd := by
                rw [hcomm_u1.symm.eq]
          _ = pauliXAt u1 * (pauliXAt vEnd * pauliYAt u2) * pauliZAt vEnd := by
                simp only [Matrix.mul_assoc]
          _ = pauliXAt u1 * (pauliYAt u2 * pauliXAt vEnd) * pauliZAt vEnd := by
                rw [hcomm_u2.symm.eq]
          _ = pauliXAt u1 * pauliYAt u2 * (pauliXAt vEnd * pauliZAt vEnd) := by
                simp only [Matrix.mul_assoc]
          _ = pauliXAt u1 * pauliYAt u2 * ((-Complex.I) • pauliYAt vEnd) := by
                rw [pauliXAt_mul_pauliZAt]
          _ = (-Complex.I) • Q := by rw [mul_smul_comm]
      rw [hL, hR, neg_smul, sub_neg_eq_add, ← add_smul]
      congr 1
      ring
    have hzero : (2 * Complex.I) • Q = 0 := by
      rw [← hdiff, hcomm_pos.eq, sub_self]
    have hQ0 : Q = 0 := by
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
      have hsc := congrArg (fun M ↦ (2 * Complex.I)⁻¹ • M) hzero
      simpa [smul_smul, h2I] using hsc
    have hQsq : Q * Q = 1 := by
      have hc1 : Commute (pauliYAt u2) (pauliXAt u1) :=
        commute_of_supportedOn_singleton_ne hu12.symm
          (supportedOn_pauliYAt u2) (supportedOn_pauliXAt u1)
      have hc2 : Commute (pauliYAt vEnd) (pauliXAt u1) :=
        commute_of_supportedOn_singleton_ne hu1_end.symm
          (supportedOn_pauliYAt vEnd) (supportedOn_pauliXAt u1)
      have hc3 : Commute (pauliYAt vEnd) (pauliYAt u2) := commute_pauliYAt vEnd u2
      dsimp [Q]
      calc
        pauliXAt u1 * pauliYAt u2 * pauliYAt vEnd * (pauliXAt u1 * pauliYAt u2 * pauliYAt vEnd)
          = pauliXAt u1 * pauliYAt u2 * (pauliYAt vEnd * pauliXAt u1) *
              (pauliYAt u2 * pauliYAt vEnd) := by simp only [Matrix.mul_assoc]
        _ = pauliXAt u1 * pauliYAt u2 * (pauliXAt u1 * pauliYAt vEnd) *
              (pauliYAt u2 * pauliYAt vEnd) := by rw [hc2.eq]
        _ = pauliXAt u1 * (pauliYAt u2 * pauliXAt u1) *
              (pauliYAt vEnd * pauliYAt u2) * pauliYAt vEnd := by simp only [Matrix.mul_assoc]
        _ = pauliXAt u1 * (pauliXAt u1 * pauliYAt u2) *
              (pauliYAt u2 * pauliYAt vEnd) * pauliYAt vEnd := by rw [hc1.eq, hc3.eq]
        _ = (pauliXAt u1 * pauliXAt u1) * (pauliYAt u2 * pauliYAt u2) *
              (pauliYAt vEnd * pauliYAt vEnd) := by simp only [Matrix.mul_assoc]
        _ = 1 := by simp
    rw [hQ0, Matrix.zero_mul] at hQsq
    exact hone_ne_zero hQsq.symm

end AlternatingChain

end Papers.arxiv_2606_14447
