module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17105.ComponentSystems

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repaired Theorems for Source Discrepancies (`arXiv:2601.17105v1`)

This module provides compiling counterexamples on genuine carriers satisfying all standing and
local hypotheses of Jean-Pierre Magnot, *"A Lorentzian SU(3)-covariant noncommutative KP
hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`), together with the sharp
repaired theorems documented in `README.md#formalization-notes`:

1. **Section 3.3.1 (lines 443–460) — Left and right quaternionic time actions**:
   - Counterexample (`erratum1_left_right_action_not_comm_timeDeriv`): for `q = i ∈ S³ ⊂ ℍ[ℂ]ˣ`,
     neither `t_n ↦ q t_n` (`quatTimeLeftAction q`) nor `t_n ↦ t_n q` (`quatTimeRightAction q`)
     commutes with `∂_{t_n}` (`timeDeriv n`).
   - Sharp repair (`erratum1_repaired_adjoint_comm_timeDeriv`): the adjoint action
     `t_n ↦ q t_n q⁻¹` (`quatTimeAdjointAction q`) commutes with `timeDeriv n` on all of
     `QuatTimeAlg`.
2. **Section 6.2, Proposition 6.1 (lines 940–954) — B-type constraint preservation**:
   - Counterexample (`erratum2_and_3_even_flow_counterexample`): on `A = Matrix (Fin 2) (Fin 2) ℂ`
     with `D = 0`, the genuine KP Lax operator `L = D + U₁ D⁻¹ + U₂ D⁻²` with
     `U₁ = diag(1, -1)` (Hermitian) and `U₂ = [[0, 1], [-1, 0]]` (skew-Hermitian) satisfies
     `IsKPLaxOperator L` and `IsBTypeLax L` (`L† = -D L D⁻¹`), yet the `n = 2` flow commutator
     `B₂ L - L B₂` fails `(B₂ L - L B₂)† = -D (B₂ L - L B₂) D⁻¹`.
   - Sharp repair (`erratum2_repaired_bType_odd_strictPos`): B-type skew-adjointness is preserved
     by odd flows `n = 2m + 1` with `B_{2m+1} = (L^{2m+1})_{≥1}`.
3. **Section 6.3, Proposition 6.3 (lines 972–986) — C-type constraint preservation**:
   - Counterexample (`erratum2_and_3_even_flow_counterexample`): the same genuine KP Lax operator
     `L = D + U₁ D⁻¹ + U₂ D⁻²` on `Matrix (Fin 2) (Fin 2) ℂ` satisfies `IsCTypeLax L`
     (`L† = -L`), yet the `n = 2` flow commutator `B₂ L - L B₂` fails
     `(B₂ L - L B₂)† = -(B₂ L - L B₂)`.
   - Sharp repair (`erratum3_repaired_cType_odd_flow`): C-type skew-adjointness `L† = -L` is
     preserved by all odd KP flows `n = 2m + 1`.
4. **Section 7.1, eq. `\eqref{eq:su3-kdv}` (lines 1045–1063) — `𝔰𝔲(3)` preservation under
   symmetrized matrix KdV**:
   - Counterexample (`erratum4_su3_kdv_not_antiHermitian_nor_traceless`): for the genuine
     `𝔰𝔲(3)` elements `U = diag(i, -i, 0)` and `∂_x U = diag(i, 0, -i)`, the nonlinear term
     `3 • (U * ∂_x U + ∂_x U * U) = diag(-6, 0, 0)` is neither anti-Hermitian nor traceless.
   - Sharp repair (`erratum4_repaired_su3_commutator_flow`): commutator-based matrix KdV flows
     `d U = D³(U) + α • [U, D²(U)]` preserve `IsSu3LieAlg`.
-/

@[expose] public section

open scoped Matrix Quaternion TensorProduct

namespace Papers.arxiv_2601_17105

open PseudoDiffOp

/-! ### 1. Erratum 1: Quaternionic Time Left/Right vs Adjoint Actions (`Section 3.3.1`) -/

section Erratum1

/-- The unit imaginary quaternion `i ∈ S³ ⊂ ℍ[ℂ]ˣ`. -/
def biquatUnitI : ℍ[ℂ]ˣ where
  val := ⟨0, 1, 0, 0⟩
  inv := ⟨0, -1, 0, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- **Counterexample to Section 3.3.1 (lines 443–460)**: for `q = i ∈ S³ ⊂ ℍ[ℂ]ˣ`, neither left
multiplication `t_n ↦ q t_n` nor right multiplication `t_n ↦ t_n q` commutes with `∂_{t_n}` on
`timeGen n`. -/
theorem erratum1_left_right_action_not_comm_timeDeriv (n : ℕ) :
    (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeLeftAction biquatUnitI (timeGen n)) ≠
        quatTimeLeftAction biquatUnitI ((timeDeriv n : Module.End ℂ QuatTimeAlg) (timeGen n)) ∧
      (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeRightAction biquatUnitI (timeGen n)) ≠
        quatTimeRightAction biquatUnitI
          ((timeDeriv n : Module.End ℂ QuatTimeAlg) (timeGen n)) := by
  rw [timeDeriv_quatTimeLeftAction_timeGen, timeDeriv_quatTimeRightAction_timeGen,
    timeDeriv_timeGen]
  simp only [↓reduceIte, map_one]
  have hne : quatEmbed (biquatUnitI : ℍ[ℂ]) ≠ (1 : QuatTimeAlg) := by
    intro h
    have hq := quatEmbed_injective (h.trans (map_one quatEmbed).symm)
    have him := congrArg QuaternionAlgebra.imI hq
    simp [biquatUnitI] at him
  exact ⟨hne, hne⟩

/-- **Repaired Theorem for Section 3.3.1**: the adjoint action `t_n ↦ q t_n q⁻¹` (`q ∈ ℍ[ℂ]ˣ`,
and in particular `q ∈ S³`) commutes with `∂_{t_n}` on every element of `QuatTimeAlg`. -/
theorem erratum1_repaired_adjoint_comm_timeDeriv (q : ℍ[ℂ]ˣ) (n : ℕ) (u : QuatTimeAlg) :
    (timeDeriv n : Module.End ℂ QuatTimeAlg) (quatTimeAdjointAction q u) =
      quatTimeAdjointAction q ((timeDeriv n : Module.End ℂ QuatTimeAlg) u) :=
  quatTimeAdjointAction_comm_timeDeriv q n u

end Erratum1

/-! ### 2 & 3. Errata 2 and 3: Even-Flow Failure of B-Type and C-Type Reductions -/

section Errata2And3

/-- Zero derivation on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def zeroMat2Deriv : RingDerivation (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun _ := 0
  map_zero' := rfl
  map_add' _ _ := (add_zero 0).symm
  leibniz' _ _ := by simp

instance instFactZeroMat2DerivStar :
    Fact (∀ a : Matrix (Fin 2) (Fin 2) ℂ, zeroMat2Deriv (star a) = star (zeroMat2Deriv a)) :=
  ⟨fun _ ↦ show (0 : Matrix (Fin 2) (Fin 2) ℂ) = star 0 by simp⟩

/-- Hermitian coefficient `U₁ = diag(1, -1) ∈ M₂(ℂ)`. -/
def cTypeU1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Skew-Hermitian coefficient `U₂ = [[0, 1], [-1, 0]] ∈ M₂(ℂ)`. -/
def cTypeU2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private theorem star_cTypeU1 : star cTypeU1 = cTypeU1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cTypeU1, Matrix.star_apply]

private theorem star_cTypeU2 : star cTypeU2 = -cTypeU2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cTypeU2, Matrix.star_apply]

private theorem dPow_mul_ofCoeff_zero (r : ℤ) (b : Matrix (Fin 2) (Fin 2) ℂ) :
    dPow (D := zeroMat2Deriv) r * ofCoeff b = ofCoeff b * dPow r := by
  ext k
  rw [coeff_dPow_mul_ofCoeff, coeff_mul_dPow, coeff_ofCoeff]
  by_cases hkr : k = r
  · subst hkr; simp
  · have h1 : (if k ≤ r then gbinom r (r - k).toNat •
        (zeroMat2Deriv^[(r - k).toNat]) b else 0) = 0 := by
      split_ifs with hle
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (r - k).toNat = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [hj, Function.iterate_succ_apply']
        have hz : zeroMat2Deriv ((zeroMat2Deriv^[j]) b) = 0 := rfl
        rw [hz, smul_zero]
      · rfl
    rw [h1, ite_eq_right (fun h ↦ absurd h (by omega))]

private theorem ofCoeff_neg_eq (b : Matrix (Fin 2) (Fin 2) ℂ) :
    ofCoeff (D := zeroMat2Deriv) (-b) = -ofCoeff b := by
  ext k; simp [coeff_ofCoeff]

private theorem ofCoeff_mul_eq (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    ofCoeff (D := zeroMat2Deriv) (a * b) = ofCoeff a * ofCoeff b := by
  ext k
  rw [coeff_ofCoeff_mul, coeff_ofCoeff, coeff_ofCoeff]
  split_ifs <;> simp

private theorem ofCoeff_add_eq (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    ofCoeff (D := zeroMat2Deriv) (a + b) = ofCoeff a + ofCoeff b := by
  ext k; simp [coeff_ofCoeff]

private theorem term_mul_term_zero (a b : Matrix (Fin 2) (Fin 2) ℂ) (r s : ℤ) :
    (ofCoeff (D := zeroMat2Deriv) a * dPow r) * (ofCoeff b * dPow s) =
      ofCoeff (a * b) * dPow (r + s) := by
  calc
    (ofCoeff (D := zeroMat2Deriv) a * dPow r) * (ofCoeff b * dPow s)
        = ofCoeff a * (dPow r * ofCoeff b) * dPow s := by noncomm_ring
    _ = ofCoeff a * (ofCoeff b * dPow r) * dPow s := by rw [dPow_mul_ofCoeff_zero]
    _ = (ofCoeff a * ofCoeff b) * (dPow r * dPow s) := by noncomm_ring
    _ = ofCoeff (a * b) * dPow (r + s) := by rw [← ofCoeff_mul_eq, ← dPow_add]

/-- Genuine KP Lax operator `L = D + U₁ D⁻¹ + U₂ D⁻²` over `M₂(ℂ)` (with `D = 0`) satisfying both
B-type (`L† = -D L D⁻¹`) and C-type (`L† = -L`) skew-adjointness constraints. -/
noncomputable def bcCounterexampleLax : PseudoDiffOp zeroMat2Deriv :=
  dPow 1 + ofCoeff cTypeU1 * dPow (-1) + ofCoeff cTypeU2 * dPow (-2)

private theorem isKPLaxOperator_bcCounterexampleLax : IsKPLaxOperator bcCounterexampleLax := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp [bcCounterexampleLax, coeff_mul_dPow, coeff_ofCoeff]
  · simp [bcCounterexampleLax, coeff_mul_dPow, coeff_ofCoeff,
      show k ≠ 1 by omega, show k + 1 ≠ 0 by omega, show k + 2 ≠ 0 by omega]

private theorem isCTypeLax_bcCounterexampleLax : IsCTypeLax bcCounterexampleLax := by
  rw [isCTypeLax_def, bcCounterexampleLax, star_add, star_add, star_dPow, star_mul, star_dPow,
    star_mul, star_dPow, star_ofCoeff, star_ofCoeff, star_cTypeU1, star_cTypeU2,
    ofCoeff_neg_eq]
  have h1 : ((-1 : ℤˣ) ^ (1 : ℤ)).val • dPow (D := zeroMat2Deriv) 1 = -dPow 1 := by simp
  have hm1 : ((-1 : ℤˣ) ^ (-1 : ℤ)).val • dPow (D := zeroMat2Deriv) (-1) = -dPow (-1) := by simp
  have hm2 : ((-1 : ℤˣ) ^ (-2 : ℤ)).val • dPow (D := zeroMat2Deriv) (-2) = dPow (-2) := by simp
  rw [h1, hm1, hm2]
  simp only [neg_mul, mul_neg]
  rw [dPow_mul_ofCoeff_zero (-1), dPow_mul_ofCoeff_zero (-2)]
  abel

private theorem isBTypeLax_bcCounterexampleLax : IsBTypeLax bcCounterexampleLax := by
  rw [isBTypeLax_def, isCTypeLax_bcCounterexampleLax]
  congr 1
  simp only [bcCounterexampleLax, PseudoDiffOp.mul_add, PseudoDiffOp.add_mul,
    ← PseudoDiffOp.mul_assoc]
  rw [dPow_mul_ofCoeff_zero 1 cTypeU1, dPow_mul_ofCoeff_zero 1 cTypeU2]
  simp only [PseudoDiffOp.mul_assoc, ← dPow_add]
  norm_num

private theorem b2_comm_bcCounterexampleLax :
    kpGenerator bcCounterexampleLax 1 * bcCounterexampleLax -
        bcCounterexampleLax * kpGenerator bcCounterexampleLax 1 =
      ofCoeff (2 • (cTypeU1 * cTypeU2 - cTypeU2 * cTypeU1)) * dPow (-2) := by
  have hsq : bcCounterexampleLax ^ 2 =
      dPow 2 + ofCoeff (2 • cTypeU1) + ofCoeff (2 • cTypeU2) * dPow (-1) +
        ofCoeff (cTypeU1 * cTypeU1) * dPow (-2) +
        ofCoeff (cTypeU1 * cTypeU2 + cTypeU2 * cTypeU1) * dPow (-3) +
        ofCoeff (cTypeU2 * cTypeU2) * dPow (-4) := by
    rw [sq]
    simp only [bcCounterexampleLax, PseudoDiffOp.add_mul, PseudoDiffOp.mul_add]
    rw [← PseudoDiffOp.mul_assoc (dPow 1), dPow_mul_ofCoeff_zero 1 cTypeU1, PseudoDiffOp.mul_assoc,
      ← PseudoDiffOp.mul_assoc (dPow 1), dPow_mul_ofCoeff_zero 1 cTypeU2, PseudoDiffOp.mul_assoc,
      term_mul_term_zero, term_mul_term_zero, term_mul_term_zero, term_mul_term_zero]
    simp only [PseudoDiffOp.mul_assoc, ← dPow_add, two_nsmul, ofCoeff_add_eq,
      PseudoDiffOp.add_mul]
    rw [show (1 : ℤ) + 1 = 2 by rfl, show (-1 : ℤ) + 1 = 0 by rfl,
      show (1 : ℤ) + (-1) = 0 by rfl, show (1 : ℤ) + (-2) = -1 by rfl,
      show (-2 : ℤ) + 1 = -1 by rfl, show (-1 : ℤ) + (-1) = -2 by rfl,
      show (-1 : ℤ) + (-2) = -3 by rfl, show (-2 : ℤ) + (-1) = -3 by rfl,
      show (-2 : ℤ) + (-2) = -4 by rfl, dPow_zero, PseudoDiffOp.mul_one]
    abel
  have hB2 : kpGenerator bcCounterexampleLax 1 = dPow 2 + ofCoeff (2 • cTypeU1) := by
    ext k
    rw [kpGenerator_def, show (1 + 1 : ℕ) = 2 by rfl, coeff_posPart, hsq]
    by_cases hk0 : 0 ≤ k
    · simp [hk0, coeff_mul_dPow, coeff_ofCoeff, show k + 1 ≠ 0 by omega,
        show k + 2 ≠ 0 by omega, show k + 3 ≠ 0 by omega, show k + 4 ≠ 0 by omega]
    · simp [hk0, coeff_ofCoeff, show k ≠ 2 by omega, show k ≠ 0 by omega]
  rw [hB2]
  simp only [PseudoDiffOp.add_mul, PseudoDiffOp.mul_add, ← PseudoDiffOp.mul_assoc,
    bcCounterexampleLax]
  rw [dPow_mul_ofCoeff_zero 2 cTypeU1, dPow_mul_ofCoeff_zero 2 cTypeU2,
    dPow_mul_ofCoeff_zero 1 (2 • cTypeU1)]
  simp only [PseudoDiffOp.mul_assoc]
  rw [dPow_mul_ofCoeff_zero (-1) (2 • cTypeU1), dPow_mul_ofCoeff_zero (-2) (2 • cTypeU1)]
  simp only [← dPow_add]
  rw [show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) + (-1) = 1 by rfl,
    show (2 : ℤ) + (-2) = 0 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
    show (-1 : ℤ) + 2 = 1 by rfl, show (-2 : ℤ) + 2 = 0 by rfl]
  ext k i j
  simp only [two_nsmul, ofCoeff_add_eq, PseudoDiffOp.add_mul, PseudoDiffOp.mul_add,
    coeff_add, coeff_sub, coeff_mul_dPow, coeff_ofCoeff, Matrix.add_apply, Matrix.sub_apply]
  by_cases hk2 : k = -2
  · subst hk2; simp; ring
  · simp [show k + 2 ≠ 0 by omega]; ring

/-- **Counterexample to Section 6.2, Proposition 6.1 and Section 6.3, Proposition 6.3**:
the genuine KP Lax operator `L = D + U₁ D⁻¹ + U₂ D⁻²` over `M₂(ℂ)` satisfies both `IsBTypeLax L`
and `IsCTypeLax L`, yet for the even flow `n = 2` (`B₂ = (L^2)_+`), the Lax right-hand side
`[B₂, L]` violates both the B-type tangent condition `([B₂, L])† = -D [B₂, L] D⁻¹` and the
C-type tangent condition `([B₂, L])† = -[B₂, L]`. -/
theorem erratum2_and_3_even_flow_counterexample :
    ∃ (L : PseudoDiffOp zeroMat2Deriv),
      IsKPLaxOperator L ∧ IsBTypeLax L ∧ IsCTypeLax L ∧
        star (kpGenerator L 1 * L - L * kpGenerator L 1) ≠
          -(dPow 1 * (kpGenerator L 1 * L - L * kpGenerator L 1) * dPow (-1)) ∧
        star (kpGenerator L 1 * L - L * kpGenerator L 1) ≠
          -(kpGenerator L 1 * L - L * kpGenerator L 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := 2 • (cTypeU1 * cTypeU2 - cTypeU2 * cTypeU1)
  have hstar_comm :
      star (kpGenerator bcCounterexampleLax 1 * bcCounterexampleLax -
        bcCounterexampleLax * kpGenerator bcCounterexampleLax 1) =
        ofCoeff (star M) * dPow (-2) := by
    rw [b2_comm_bcCounterexampleLax, star_mul, star_dPow, star_ofCoeff,
      show ((-1 : ℤˣ) ^ (-2 : ℤ)).val • dPow (D := zeroMat2Deriv) (-2) = dPow (-2) by simp,
      dPow_mul_ofCoeff_zero]
  have hconj_comm :
      dPow (D := zeroMat2Deriv) 1 *
          (kpGenerator bcCounterexampleLax 1 * bcCounterexampleLax -
            bcCounterexampleLax * kpGenerator bcCounterexampleLax 1) * dPow (-1) =
        ofCoeff M * dPow (-2) := by
    rw [b2_comm_bcCounterexampleLax]
    simp only [← PseudoDiffOp.mul_assoc]
    rw [dPow_mul_ofCoeff_zero 1 M]
    simp only [PseudoDiffOp.mul_assoc, ← dPow_add]
    norm_num
  have hM_ne : star M ≠ -M := by
    intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (X 0 1).re) h
    simp only [M, two_nsmul, Matrix.star_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.sub_apply] at h01
    simp [cTypeU1, cTypeU2, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨bcCounterexampleLax, isKPLaxOperator_bcCounterexampleLax,
    isBTypeLax_bcCounterexampleLax, isCTypeLax_bcCounterexampleLax, ?_, ?_⟩
  · intro hB
    rw [hstar_comm, hconj_comm] at hB
    have hcoeff := congrArg (fun P : PseudoDiffOp zeroMat2Deriv ↦ P.coeff (-2)) hB
    simp only [coeff_neg, coeff_mul_dPow, coeff_ofCoeff, sub_self, ↓reduceIte] at hcoeff
    exact hM_ne hcoeff
  · intro hC
    rw [hstar_comm, b2_comm_bcCounterexampleLax] at hC
    have hcoeff := congrArg (fun P : PseudoDiffOp zeroMat2Deriv ↦ P.coeff (-2)) hC
    simp only [coeff_neg, coeff_mul_dPow, coeff_ofCoeff, sub_self, ↓reduceIte] at hcoeff
    exact hM_ne hcoeff

/-- **Repaired Theorem for Section 6.2, Proposition 6.1**: for every odd flow `n = 2m + 1`, the
strictly positive BKP generator `B_{2m+1} = (L^{2m+1})_{≥1}` preserves `IsBTypeLax L`. -/
theorem erratum2_repaired_bType_odd_strictPos {A : Type*} [Ring A] [StarRing A]
    {D : RingDerivation A} [Fact (∀ a : A, D (star a) = star (D a))]
    (dt : RingDerivation A) (hcomm : ∀ a : A, dt (D a) = D (dt a))
    (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hL : IsBTypeLax L) (m : ℕ)
    (hflow : liftDeriv dt hcomm L =
      strictPosPart (L ^ (2 * m + 1)) * L - L * strictPosPart (L ^ (2 * m + 1))) :
    liftDeriv dt hcomm (star L + dPow 1 * L * dPow (-1)) = 0 :=
  bType_preserved_of_odd_strictPos_flow dt hcomm hdt_star hL m hflow

/-- **Repaired Theorem for Section 6.3, Proposition 6.3**: for every odd flow `n = 2m + 1`, the
standard KP generator `B_{2m+1} = (L^{2m+1})_+` preserves `IsCTypeLax L`. -/
theorem erratum3_repaired_cType_odd_flow {A : Type*} [Ring A] [StarRing A]
    {D : RingDerivation A} [Fact (∀ a : A, D (star a) = star (D a))]
    (dt : RingDerivation A) (hcomm : ∀ a : A, dt (D a) = D (dt a))
    (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hL : IsCTypeLax L) (m : ℕ)
    (hflow : liftDeriv dt hcomm L = kpGenerator L (2 * m) * L - L * kpGenerator L (2 * m)) :
    liftDeriv dt hcomm (star L + L) = 0 :=
  cType_preserved_of_odd_flow dt hcomm hdt_star hL m hflow

end Errata2And3

/-! ### 4. Erratum 4: `𝔰𝔲(3)` Failure of Symmetrized Matrix KdV (`Section 7.1`) -/

section Erratum4

/-- Genuine `𝔰𝔲(3)` matrix `U = diag(i, -i, 0)`. -/
def su3ExU : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0]

/-- Genuine `𝔰𝔲(3)` matrix `dU = diag(i, 0, -i)` representing `∂_x U`. -/
def su3ExDU : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, 0, 0; 0, 0, -Complex.I]

theorem isSu3LieAlg_su3ExU : IsSu3LieAlg su3ExU := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su3ExU, Matrix.star_apply]
  · simp [su3ExU, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

theorem isSu3LieAlg_su3ExDU : IsSu3LieAlg su3ExDU := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su3ExDU, Matrix.star_apply]
  · simp [su3ExDU, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- **Counterexample to Section 7.1, eq. `\eqref{eq:su3-kdv}` (lines 1045–1063)**: for the genuine
`𝔰𝔲(3)` elements `U = su3ExU` and `∂_x U = su3ExDU`, the symmetrized quadratic term
`3 • (U * ∂_x U + ∂_x U * U)` is neither anti-Hermitian nor traceless (`∉ 𝔰𝔲(3)`). -/
theorem erratum4_su3_kdv_not_antiHermitian_nor_traceless :
    IsSu3LieAlg su3ExU ∧ IsSu3LieAlg su3ExDU ∧
      ¬ IsSu3LieAlg (3 • (su3ExU * su3ExDU + su3ExDU * su3ExU)) := by
  refine ⟨isSu3LieAlg_su3ExU, isSu3LieAlg_su3ExDU, ?_⟩
  rintro ⟨_, htr⟩
  simp [su3ExU, su3ExDU, Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr

/-- **Repaired Theorem for Section 7.1**: replacing the symmetrized anticommutator by a
commutator term `d U = D³(U) + α • [U, D²(U)]` preserves `IsSu3LieAlg` whenever `D` and `d`
commute with `star` and `Matrix.trace`. -/
theorem erratum4_repaired_su3_commutator_flow
    {D : RingDerivation (Matrix (Fin 3) (Fin 3) ℂ)}
    (hD_star : ∀ M, D (star M) = star (D M))
    (hD_tr : ∀ M, Matrix.trace (D M) = 0)
    {α : ℂ} (hα : star α = α) {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : IsSu3LieAlg U) :
    IsSu3LieAlg ((D^[3]) U + α • (U * (D^[2]) U - (D^[2]) U * U)) := by
  have hD_su3 : ∀ M, IsSu3LieAlg M → IsSu3LieAlg (D M) := fun M hM ↦
    ⟨by rw [← hD_star M, hM.1, map_neg], hD_tr M⟩
  have hD2 : IsSu3LieAlg ((D^[2]) U) := hD_su3 _ (hD_su3 _ hU)
  have hD3 : IsSu3LieAlg ((D^[3]) U) := hD_su3 _ hD2
  have hcomm := isSu3LieAlg_lie hU hD2
  refine ⟨?_, ?_⟩
  · simp only [star_add, hD3.1, star_smul, hα, hcomm.1, smul_neg, neg_add]
  · simp only [Matrix.trace_add, hD3.2, Matrix.trace_smul, hcomm.2, smul_zero, add_zero]

end Erratum4

end Papers.arxiv_2601_17105
