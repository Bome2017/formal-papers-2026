module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/

public import Papers.arxiv_2603_08280.ContactSuperalgebra

/-!
# The Embedded Lie Superalgebra $\mathfrak{osp}(1|2) \subset \mathfrak{k}(1|1)$

Formalization of Section 2.2 of V. Bovdi and D. Leites,
*Gordan-Rankin-Cohen operators on the spaces of weighted densities in superdimension
$1\vert 1$* (`arXiv:2603.08280`), proved under standard Lean axioms.

## Main declarations

- `coordT`, `coordTheta`, `coordTTheta`, `coordTDiv2`: polynomial-Grassmann generators of
  $\Lambda_R(1, 1)$.
- `nablaMinus`, `nablaPlus`, `ospEvenNeg`, `ospEvenCartan`, `ospEvenPos`: the five
  generators $K_\theta, K_{t\theta}, K_1, K_t, K_{t^2}$ of $\mathfrak{osp}(1|2)$.
- `osp12Submodule`, `osp12Submodule_le_contactSuperalgebra`,
  `osp12Submodule_eq_of_closed_invertible_two`, `isSl2Triple_osp12_even`: structural
  properties of $\mathfrak{osp}(1|2) \subset \mathfrak{k}(1|1)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_08280

/-! ### Section 2.2: Embedded Lie Superalgebra $\mathfrak{osp}(1|2) \subset \mathfrak{k}(1|1)$ -/

section Osp12Embedding

open Superalgebra LieSuperalgebra

/-- Even coordinate `t` in `DividedPowerGrassmann R 1 1`. -/
noncomputable def coordT (R : Type*) [CommRing R] : DividedPowerGrassmann R 1 1 :=
  genVar R (Sum.inl 0)

/-- Odd coordinate `θ` in `DividedPowerGrassmann R 1 1`. -/
noncomputable def coordTheta (R : Type*) [CommRing R] : DividedPowerGrassmann R 1 1 :=
  genVar R (Sum.inr 0)

/-- Monomial `t * θ` in `DividedPowerGrassmann R 1 1`. -/
noncomputable def coordTTheta (R : Type*) [CommRing R] : DividedPowerGrassmann R 1 1 :=
  dpGrassmannMonomial R (fun _ ↦ 1) {0}

/-- Second divided power `t^(2)` (`t^2 = 2 * t^(2)`) in `DividedPowerGrassmann R 1 1`. -/
noncomputable def coordTDiv2 (R : Type*) [CommRing R] : DividedPowerGrassmann R 1 1 :=
  dpGrassmannMonomial R (fun _ ↦ 2) ∅

/-- Odd generator `∇_- = K_θ = θ ∂_t + ∂_θ` of `osp(1|2) ⊂ k(1|1)`. -/
noncomputable def nablaMinus (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 :=
  contactVectorField R 1 (coordTheta R)

/-- Odd generator `∇_+ = K_{tθ} = tθ ∂_t + t ∂_θ` of `osp(1|2) ⊂ k(1|1)`. -/
noncomputable def nablaPlus (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 :=
  contactVectorField R 1 (coordTTheta R)

/-- Even generator `K_1 = 2 ∂_t` of `osp(1|2) ⊂ k(1|1)`. -/
noncomputable def ospEvenNeg (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 :=
  contactVectorField R 1 1

/-- Even Cartan generator `K_t = 2t ∂_t + θ ∂_θ` of `osp(1|2) ⊂ k(1|1)`. -/
noncomputable def ospEvenCartan (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 :=
  contactVectorField R 1 (coordT R)

/-- Even generator `K_{t^(2)} = 2 t^(2) ∂_t + tθ ∂_θ` of `osp(1|2) ⊂ k(1|1)`. -/
noncomputable def ospEvenPos (R : Type*) [CommRing R] : WittSuperalgebra R 1 1 :=
  contactVectorField R 1 (coordTDiv2 R)

section Osp12API
variable {R : Type*} [CommRing R]

theorem coordT_def : coordT R = genVar R (Sum.inl 0) := rfl
theorem coordTheta_def : coordTheta R = genVar R (Sum.inr 0) := rfl
theorem coordTTheta_def : coordTTheta R = dpGrassmannMonomial R (fun _ ↦ 1) {0} := rfl
theorem coordTDiv2_def : coordTDiv2 R = dpGrassmannMonomial R (fun _ ↦ 2) ∅ := rfl
theorem nablaMinus_def : nablaMinus R = contactVectorField R 1 (coordTheta R) := rfl
theorem nablaPlus_def : nablaPlus R = contactVectorField R 1 (coordTTheta R) := rfl
theorem ospEvenNeg_def : ospEvenNeg R = contactVectorField R 1 1 := rfl
theorem ospEvenCartan_def : ospEvenCartan R = contactVectorField R 1 (coordT R) := rfl
theorem ospEvenPos_def : ospEvenPos R = contactVectorField R 1 (coordTDiv2 R) := rfl

theorem coordT_mul_coordTheta : coordT R * coordTheta R = coordTTheta R := by
  rw [coordT, coordTheta, genVar_inr, coordTTheta, genVar_inl_mul_dpGrassmannMonomial]
  simp only [Pi.zero_apply, zero_add, one_smul]
  congr 1; ext i; fin_cases i; simp

theorem coordT_mul_coordT : coordT R * coordT R = (2 : R) • coordTDiv2 R := by
  rw [coordT, coordTDiv2]
  nth_rw 2 [genVar_inl]
  rw [genVar_inl_mul_dpGrassmannMonomial]
  simp only [Pi.single_eq_same, Nat.reduceAdd, ← Nat.cast_smul_eq_nsmul R 2]
  congr 2; ext i; fin_cases i; simp

theorem one_mem_dpGrassmannGrading_zero :
    (1 : DividedPowerGrassmann R 1 1) ∈ dpGrassmannGrading R 1 1 0 :=
  SetLike.GradedOne.one_mem

theorem coordT_mem_dpGrassmannGrading_zero :
    coordT R ∈ dpGrassmannGrading R 1 1 0 := by
  simpa [coordT, varParity_inl] using genVar_mem_grading (R := R) (m := 1) (n := 1) (Sum.inl 0)

theorem coordTDiv2_mem_dpGrassmannGrading_zero :
    coordTDiv2 R ∈ dpGrassmannGrading R 1 1 0 := by
  simpa [coordTDiv2] using
    dpGrassmannMonomial_mem_grading (R := R) (fun _ : Fin 1 ↦ 2) (∅ : Finset (Fin 1))

theorem coordTheta_mem_dpGrassmannGrading_one :
    coordTheta R ∈ dpGrassmannGrading R 1 1 1 := by
  simpa [coordTheta, varParity_inr] using genVar_mem_grading (R := R) (m := 1) (n := 1) (Sum.inr 0)

theorem coordTTheta_mem_dpGrassmannGrading_one :
    coordTTheta R ∈ dpGrassmannGrading R 1 1 1 := by
  simpa [coordTTheta] using
    dpGrassmannMonomial_mem_grading (R := R) (fun _ : Fin 1 ↦ 1) ({0} : Finset (Fin 1))

/-- Explicit vector-field formula `∇_- = K_θ = θ ∂_t + ∂_θ` (Section 2.2). -/
theorem nablaMinus_eq :
    nablaMinus R = Pi.single (Sum.inl 0) (coordTheta R) + Pi.single (Sum.inr 0) 1 := by
  funext z; cases z with
  | inl i =>
      fin_cases i
      change contactVectorField R 1 (coordTheta R) (Sum.inl 0) =
        (Pi.single (Sum.inl 0) (coordTheta R) +
          Pi.single (Sum.inr 0) (1 : DividedPowerGrassmann R 1 1) : WittSuperalgebra R 1 1)
          (Sum.inl 0)
      rw [contactVectorField_apply_inl, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide), add_zero]
      have hE : oddEulerOp R 1 (coordTheta R) = coordTheta R := by
        rw [coordTheta, genVar_inr, oddEulerOp_dpGrassmannMonomial]; simp
      rw [hE, two_smul, add_sub_cancel_right]
  | inr i =>
      fin_cases i
      change contactVectorField R 1 (coordTheta R) (Sum.inr 0) =
        (Pi.single (Sum.inl 0) (coordTheta R) +
          Pi.single (Sum.inr 0) (1 : DividedPowerGrassmann R 1 1) : WittSuperalgebra R 1 1)
          (Sum.inr 0)
      rw [contactVectorField_apply_inr_of_mem coordTheta_mem_dpGrassmannGrading_one 0,
        Pi.add_apply, Pi.single_eq_of_ne (by decide), Pi.single_eq_same, zero_add,
        coordTheta, specialDeriv_genVar, specialDeriv_genVar]
      simp only [reduceCtorEq, ↓reduceIte, mul_zero, sub_zero, koszulSign_one_one,
        Units.neg_smul, one_smul, neg_neg]

-- Core contact brackets among `{1, θ, t, tθ, t^(2)}` (Section 2.2):

@[simp]
theorem contactBracket_coordTheta_coordTheta :
    contactBracket R 1 (coordTheta R) (coordTheta R) = 1 := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem coordTheta_mem_dpGrassmannGrading_one,
    Finset.univ_unique, Finset.sum_singleton, hdef0, coordTheta, specialDeriv_genVar,
    specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, sub_self, zero_sub, mul_one,
    koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]

@[simp]
theorem contactBracket_coordTTheta_coordTheta :
    contactBracket R 1 (coordTTheta R) (coordTheta R) = coordT R := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem coordTTheta_mem_dpGrassmannGrading_one,
    Finset.univ_unique, Finset.sum_singleton, hdef0]
  have hE : oddEulerOp R 1 (coordTheta R) = coordTheta R := by
    rw [coordTheta, genVar_inr, oddEulerOp_dpGrassmannMonomial]; simp
  have hdt : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  have hdθ : specialDeriv R (Sum.inr 0) (coordTTheta R) = coordT R := by
    rw [coordTTheta, specialDeriv_inr_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    have hks : Finset.koszulSign (R := ℤ) ({0} : Finset (Fin 1)) 0 = 1 := by
      rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]
    rw [hks, one_smul]; congr 1; ext i; fin_cases i; simp
  rw [hE, hdt, hdθ, show (2 : R) • coordTheta R - coordTheta R = coordTheta R by module,
    coordTheta, specialDeriv_genVar, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_sub, mul_one, genVar_inr_mul_self,
    neg_zero, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]

@[simp]
theorem contactBracket_coordTTheta_coordTTheta :
    contactBracket R 1 (coordTTheta R) (coordTTheta R) = (2 : R) • coordTDiv2 R := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem coordTTheta_mem_dpGrassmannGrading_one,
    Finset.univ_unique, Finset.sum_singleton, hdef0]
  have hE : oddEulerOp R 1 (coordTTheta R) = coordTTheta R := by
    rw [coordTTheta, oddEulerOp_dpGrassmannMonomial]; simp
  have hdt : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  have hdθ : specialDeriv R (Sum.inr 0) (coordTTheta R) = coordT R := by
    rw [coordTTheta, specialDeriv_inr_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    have hks : Finset.koszulSign (R := ℤ) ({0} : Finset (Fin 1)) 0 = 1 := by
      rw [← Finset.insert_empty, Finset.koszulSign_insert_self, Finset.koszulSign_empty]
    rw [hks, one_smul]; congr 1; ext i; fin_cases i; simp
  have hθ0 : coordTTheta R * coordTheta R = 0 := by
    rw [← coordT_mul_coordTheta, mul_assoc, coordTheta, genVar_inr_mul_self, mul_zero]
  have h0θ : coordTheta R * coordTTheta R = 0 := by
    rw [← coordT_mul_coordTheta, ← mul_assoc,
      IsSuperCommutative.mul_comm_koszul
        coordTheta_mem_dpGrassmannGrading_one coordT_mem_dpGrassmannGrading_zero,
      smul_mul_assoc, mul_assoc, coordTheta, genVar_inr_mul_self, mul_zero, smul_zero]
  rw [hE, hdt, hdθ, two_smul, add_sub_cancel_right, hθ0, h0θ, sub_self, zero_sub,
    koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, coordT_mul_coordT]

private lemma contactBracket_coordT_apply (g : DividedPowerGrassmann R 1 1) :
    contactBracket R 1 (coordT R) g =
      (2 : R) • (coordT R * specialDeriv R (Sum.inl 0) g) -
        ((2 : R) • g - oddEulerOp R 1 g) := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  have hEt : oddEulerOp R 1 (coordT R) = 0 := by
    rw [coordT, genVar_inl, oddEulerOp_dpGrassmannMonomial]; simp
  have hdθt : specialDeriv R (Sum.inr 0) (coordT R) = 0 := by
    rw [coordT, specialDeriv_genVar]; simp only [reduceCtorEq, ↓reduceIte]
  rw [contactBracket_apply_of_mem coordT_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0, hEt, hdθt, sub_zero, zero_mul, smul_zero,
    sub_zero, coordT, specialDeriv_genVar]
  simp only [↓reduceIte, one_mul]
  rw [← coordT_def, smul_mul_assoc]

@[simp]
theorem contactBracket_coordT_one :
    contactBracket R 1 (coordT R) 1 = -((2 : R) • (1 : DividedPowerGrassmann R 1 1)) := by
  rw [contactBracket_coordT_apply, specialDeriv_one, mul_zero, smul_zero, zero_sub,
    oddEulerOp_apply, Finset.univ_unique, Finset.sum_singleton, specialDeriv_one, mul_zero,
    sub_zero]

@[simp]
theorem contactBracket_coordT_coordTDiv2 :
    contactBracket R 1 (coordT R) (coordTDiv2 R) = (2 : R) • coordTDiv2 R := by
  have hEt2 : oddEulerOp R 1 (coordTDiv2 R) = 0 := by
    rw [coordTDiv2, oddEulerOp_dpGrassmannMonomial]; simp
  have hdt2 : specialDeriv R (Sum.inl 0) (coordTDiv2 R) = coordT R := by
    rw [coordTDiv2, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    congr 1; ext i; fin_cases i; simp
  rw [contactBracket_coordT_apply, hEt2, hdt2, sub_zero, coordT_mul_coordT, smul_smul]
  norm_num; module

@[simp]
theorem contactBracket_one_coordTDiv2 :
    contactBracket R 1 1 (coordTDiv2 R) = (2 : R) • coordT R := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem one_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0, oddEulerOp_apply, Finset.univ_unique,
    Finset.sum_singleton, specialDeriv_one, mul_zero, sub_zero, specialDeriv_one,
    zero_mul, sub_zero, specialDeriv_one, zero_mul, smul_zero, sub_zero]
  have hdt2 : specialDeriv R (Sum.inl 0) (coordTDiv2 R) = coordT R := by
    rw [coordTDiv2, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    congr 1; ext i; fin_cases i; simp
  rw [hdt2, smul_mul_assoc, one_mul]

@[simp]
theorem contactBracket_coordT_coordTheta :
    contactBracket R 1 (coordT R) (coordTheta R) = -(coordTheta R) := by
  have hEθ : oddEulerOp R 1 (coordTheta R) = coordTheta R := by
    rw [coordTheta, genVar_inr, oddEulerOp_dpGrassmannMonomial]; simp
  rw [contactBracket_coordT_apply, hEθ, coordTheta, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, smul_zero, zero_sub, two_smul,
    add_sub_cancel_right]

@[simp]
theorem contactBracket_coordT_coordTTheta :
    contactBracket R 1 (coordT R) (coordTTheta R) = coordTTheta R := by
  have hEtθ : oddEulerOp R 1 (coordTTheta R) = coordTTheta R := by
    rw [coordTTheta, oddEulerOp_dpGrassmannMonomial]; simp
  have hdtθ : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  rw [contactBracket_coordT_apply, hEtθ, hdtθ, two_smul, two_smul, add_sub_cancel_right,
    coordT_mul_coordTheta, add_sub_cancel_right]

@[simp]
theorem contactBracket_one_coordTheta :
    contactBracket R 1 1 (coordTheta R) = 0 := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem one_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0, specialDeriv_one, specialDeriv_one,
    coordTheta, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, smul_zero, sub_self]

@[simp]
theorem contactBracket_one_coordTTheta :
    contactBracket R 1 1 (coordTTheta R) = (2 : R) • coordTheta R := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem one_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0, oddEulerOp_apply, Finset.univ_unique,
    Finset.sum_singleton, specialDeriv_one, mul_zero, sub_zero, specialDeriv_one,
    specialDeriv_one, zero_mul, zero_mul, smul_zero, sub_zero, sub_zero]
  have hdtθ : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  rw [hdtθ, smul_mul_assoc, one_mul]

@[simp]
theorem contactBracket_coordTDiv2_coordTheta :
    contactBracket R 1 (coordTDiv2 R) (coordTheta R) = -(coordTTheta R) := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem coordTDiv2_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0]
  have hEt2 : oddEulerOp R 1 (coordTDiv2 R) = 0 := by
    rw [coordTDiv2, oddEulerOp_dpGrassmannMonomial]; simp
  have hEθ : oddEulerOp R 1 (coordTheta R) = coordTheta R := by
    rw [coordTheta, genVar_inr, oddEulerOp_dpGrassmannMonomial]; simp
  have hdt2 : specialDeriv R (Sum.inl 0) (coordTDiv2 R) = coordT R := by
    rw [coordTDiv2, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    congr 1; ext i; fin_cases i; simp
  have hdθt2 : specialDeriv R (Sum.inr 0) (coordTDiv2 R) = 0 := by
    rw [coordTDiv2, specialDeriv_inr_monomial, ite_eq_right_iff.mpr (by simp)]
  rw [hEt2, hEθ, hdt2, hdθt2, sub_zero, two_smul, two_smul, add_sub_cancel_right, zero_mul,
    smul_zero, sub_zero, coordTheta, specialDeriv_genVar]
  simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_sub]
  rw [← coordTheta, coordT_mul_coordTheta]

@[simp]
theorem contactBracket_coordTDiv2_coordTTheta :
    contactBracket R 1 (coordTDiv2 R) (coordTTheta R) = 0 := by
  have hdef0 : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [contactBracket_apply_of_mem coordTDiv2_mem_dpGrassmannGrading_zero,
    Finset.univ_unique, Finset.sum_singleton, hdef0]
  have hEt2 : oddEulerOp R 1 (coordTDiv2 R) = 0 := by
    rw [coordTDiv2, oddEulerOp_dpGrassmannMonomial]; simp
  have hEtθ : oddEulerOp R 1 (coordTTheta R) = coordTTheta R := by
    rw [coordTTheta, oddEulerOp_dpGrassmannMonomial]; simp
  have hdt2 : specialDeriv R (Sum.inl 0) (coordTDiv2 R) = coordT R := by
    rw [coordTDiv2, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp), coordT, genVar_inl]
    congr 1; ext i; fin_cases i; simp
  have hdtθ : specialDeriv R (Sum.inl 0) (coordTTheta R) = coordTheta R := by
    rw [coordTTheta, specialDeriv_inl_monomial, ite_eq_left_iff.mpr (by simp),
      coordTheta, genVar_inr]
    congr 1; ext i; fin_cases i; simp
  have hdθt2 : specialDeriv R (Sum.inr 0) (coordTDiv2 R) = 0 := by
    rw [coordTDiv2, specialDeriv_inr_monomial, ite_eq_right_iff.mpr (by simp)]
  rw [hEt2, hEtθ, hdt2, hdtθ, hdθt2, sub_zero, two_smul, two_smul, add_sub_cancel_right,
    zero_mul, smul_zero, sub_zero, add_mul,
    IsSuperCommutative.mul_comm_koszul
      coordTDiv2_mem_dpGrassmannGrading_zero coordTheta_mem_dpGrassmannGrading_one,
    coordTheta, coordTDiv2, genVar_inr_mul_dpGrassmannMonomial,
    coordT, coordTTheta, genVar_inl_mul_dpGrassmannMonomial]
  simp only [Finset.notMem_empty, ↓reduceIte, Finset.koszulSign_empty, one_smul,
    Finset.insert_empty, Nat.reduceAdd, ← Nat.cast_smul_eq_nsmul R 2]
  have hsum : (fun _ : Fin 1 ↦ 1) + Pi.single 0 1 = fun _ ↦ 2 :=
    funext fun i ↦ by fin_cases i; simp
  simp [hsum, two_smul]

-- Supercommutation relations of `osp(1|2)` generators inside `k(1|1) ≤ W_R(1, 1)`:

theorem wittBracket_nablaMinus_nablaMinus :
    wittBracket R (nablaMinus R) (nablaMinus R) = ospEvenNeg R := by
  rw [nablaMinus, ospEvenNeg, wittBracket_contactVectorField, contactBracket_coordTheta_coordTheta]

theorem wittBracket_nablaPlus_nablaMinus :
    wittBracket R (nablaPlus R) (nablaMinus R) = ospEvenCartan R := by
  rw [nablaPlus, nablaMinus, ospEvenCartan, wittBracket_contactVectorField,
    contactBracket_coordTTheta_coordTheta]

theorem wittBracket_nablaMinus_nablaPlus :
    wittBracket R (nablaMinus R) (nablaPlus R) = ospEvenCartan R := by
  rw [nablaMinus, nablaPlus,
    wittBracket_skew (contactVectorField_mem_wittGrading coordTheta_mem_dpGrassmannGrading_one)
      (contactVectorField_mem_wittGrading coordTTheta_mem_dpGrassmannGrading_one),
    koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, ← nablaPlus, ← nablaMinus,
    wittBracket_nablaPlus_nablaMinus]

theorem wittBracket_nablaPlus_nablaPlus :
    wittBracket R (nablaPlus R) (nablaPlus R) = (2 : R) • ospEvenPos R := by
  rw [nablaPlus, ospEvenPos, wittBracket_contactVectorField, contactBracket_coordTTheta_coordTTheta,
    map_smul]

theorem wittBracket_ospEvenCartan_ospEvenNeg :
    wittBracket R (ospEvenCartan R) (ospEvenNeg R) = -((2 : R) • ospEvenNeg R) := by
  rw [ospEvenCartan, ospEvenNeg, wittBracket_contactVectorField, contactBracket_coordT_one,
    map_neg, map_smul]

theorem wittBracket_ospEvenCartan_ospEvenPos :
    wittBracket R (ospEvenCartan R) (ospEvenPos R) = (2 : R) • ospEvenPos R := by
  rw [ospEvenCartan, ospEvenPos, wittBracket_contactVectorField,
    contactBracket_coordT_coordTDiv2, map_smul]

theorem wittBracket_ospEvenNeg_ospEvenPos :
    wittBracket R (ospEvenNeg R) (ospEvenPos R) = (2 : R) • ospEvenCartan R := by
  rw [ospEvenNeg, ospEvenPos, ospEvenCartan, wittBracket_contactVectorField,
    contactBracket_one_coordTDiv2, map_smul]

theorem wittBracket_ospEvenCartan_nablaMinus :
    wittBracket R (ospEvenCartan R) (nablaMinus R) = -(nablaMinus R) := by
  rw [ospEvenCartan, nablaMinus, wittBracket_contactVectorField,
    contactBracket_coordT_coordTheta, map_neg]

theorem wittBracket_ospEvenCartan_nablaPlus :
    wittBracket R (ospEvenCartan R) (nablaPlus R) = nablaPlus R := by
  rw [ospEvenCartan, nablaPlus, wittBracket_contactVectorField,
    contactBracket_coordT_coordTTheta]

theorem wittBracket_ospEvenNeg_nablaMinus :
    wittBracket R (ospEvenNeg R) (nablaMinus R) = 0 := by
  rw [ospEvenNeg, nablaMinus, wittBracket_contactVectorField, contactBracket_one_coordTheta,
    map_zero]

theorem wittBracket_ospEvenNeg_nablaPlus :
    wittBracket R (ospEvenNeg R) (nablaPlus R) = (2 : R) • nablaMinus R := by
  rw [ospEvenNeg, nablaPlus, nablaMinus, wittBracket_contactVectorField,
    contactBracket_one_coordTTheta, map_smul]

theorem wittBracket_ospEvenPos_nablaMinus :
    wittBracket R (ospEvenPos R) (nablaMinus R) = -(nablaPlus R) := by
  rw [ospEvenPos, nablaMinus, nablaPlus, wittBracket_contactVectorField,
    contactBracket_coordTDiv2_coordTheta, map_neg]

theorem wittBracket_ospEvenPos_nablaPlus :
    wittBracket R (ospEvenPos R) (nablaPlus R) = 0 := by
  rw [ospEvenPos, nablaPlus, wittBracket_contactVectorField,
    contactBracket_coordTDiv2_coordTTheta, map_zero]

end Osp12API

/-- The embedded orthosymplectic Lie superalgebra `osp(1|2) ⊂ k(1|1) ⊂ W_R(1, 1)` spanned by
`{K_1, K_t, K_{t^(2)}, ∇_-, ∇_+}`. -/
noncomputable def osp12Submodule (R : Type*) [CommRing R] : Submodule R (WittSuperalgebra R 1 1) :=
  Submodule.span R {ospEvenNeg R, ospEvenCartan R, ospEvenPos R, nablaMinus R, nablaPlus R}

section Osp12Subalgebra
variable {R : Type*} [CommRing R]

/-- `osp(1|2)` embeds into `k(1|1) = contactSuperalgebra R 1`. -/
theorem osp12Submodule_le_contactSuperalgebra :
    osp12Submodule R ≤ contactSuperalgebra R 1 := by
  rw [osp12Submodule, Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨1, rfl⟩, ⟨coordT R, rfl⟩, ⟨coordTDiv2 R, rfl⟩, ⟨coordTheta R, rfl⟩, ⟨coordTTheta R, rfl⟩]

/-- `osp12Submodule R` is a `ZMod 2`-graded submodule of `WittSuperalgebra R 1 1`. -/
theorem isGradedSubmodule_osp12Submodule :
    IsGradedSubmodule (wittGrading R 1 1) (osp12Submodule R) := by
  intro d
  change osp12Submodule R ≤ (osp12Submodule R).comap (proj (wittGrading R 1 1) d)
  rw [osp12Submodule, Submodule.span_le]
  have hev : ∀ X ∈ ({ospEvenNeg R, ospEvenCartan R, ospEvenPos R} : Set (WittSuperalgebra R 1 1)),
      proj (wittGrading R 1 1) d X ∈ osp12Submodule R := by
    rintro X (rfl | rfl | rfl)
    · have h0 : ospEvenNeg R ∈ wittGrading R 1 1 0 :=
        contactVectorField_mem_wittGrading one_mem_dpGrassmannGrading_zero (R := R)
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [proj_of_mem_same _ h0]; exact Submodule.subset_span (by simp)
      · rw [proj_of_mem_ne _ h0 (by decide)]; exact Submodule.zero_mem _
    · have h0 : ospEvenCartan R ∈ wittGrading R 1 1 0 :=
        contactVectorField_mem_wittGrading coordT_mem_dpGrassmannGrading_zero (R := R)
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [proj_of_mem_same _ h0]; exact Submodule.subset_span (by simp)
      · rw [proj_of_mem_ne _ h0 (by decide)]; exact Submodule.zero_mem _
    · have h0 : ospEvenPos R ∈ wittGrading R 1 1 0 :=
        contactVectorField_mem_wittGrading coordTDiv2_mem_dpGrassmannGrading_zero (R := R)
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [proj_of_mem_same _ h0]; exact Submodule.subset_span (by simp)
      · rw [proj_of_mem_ne _ h0 (by decide)]; exact Submodule.zero_mem _
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · exact hev _ (by simp)
  · exact hev _ (by simp)
  · exact hev _ (by simp)
  · have h1 : nablaMinus R ∈ wittGrading R 1 1 1 :=
      contactVectorField_mem_wittGrading coordTheta_mem_dpGrassmannGrading_one (R := R)
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem_ne (wittGrading R 1 1) (i := 1) h1
        (by decide)]
      exact Submodule.zero_mem _
    · rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem_same (wittGrading R 1 1) h1]
      exact Submodule.subset_span (by simp)
  · have h1 : nablaPlus R ∈ wittGrading R 1 1 1 :=
      contactVectorField_mem_wittGrading coordTTheta_mem_dpGrassmannGrading_one (R := R)
    rcases eq_zero_or_eq_one d with rfl | rfl
    · rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem_ne (wittGrading R 1 1) (i := 1) h1
        (by decide)]
      exact Submodule.zero_mem _
    · rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem_same (wittGrading R 1 1) h1]
      exact Submodule.subset_span (by simp)

/-- `osp12Submodule R` is closed under `wittBracket R` over any `CommRing R`. -/
theorem wittBracket_mem_osp12Submodule {E F : WittSuperalgebra R 1 1}
    (hE : E ∈ osp12Submodule R) (hF : F ∈ osp12Submodule R) :
    wittBracket R E F ∈ osp12Submodule R := by
  have hgen : ∀ X ∈ ({ospEvenNeg R, ospEvenCartan R, ospEvenPos R, nablaMinus R, nablaPlus R} :
      Set (WittSuperalgebra R 1 1)),
      ∀ Y ∈ ({ospEvenNeg R, ospEvenCartan R, ospEvenPos R, nablaMinus R, nablaPlus R} :
        Set (WittSuperalgebra R 1 1)),
        wittBracket R X Y ∈ osp12Submodule R := by
    have hmem_neg : ospEvenNeg R ∈ osp12Submodule R := Submodule.subset_span (by simp)
    have hmem_h : ospEvenCartan R ∈ osp12Submodule R := Submodule.subset_span (by simp)
    have hmem_pos : ospEvenPos R ∈ osp12Submodule R := Submodule.subset_span (by simp)
    have hmem_nm : nablaMinus R ∈ osp12Submodule R := Submodule.subset_span (by simp)
    have hmem_np : nablaPlus R ∈ osp12Submodule R := Submodule.subset_span (by simp)
    have h0_neg : ospEvenNeg R ∈ wittGrading R 1 1 0 :=
      contactVectorField_mem_wittGrading one_mem_dpGrassmannGrading_zero (R := R)
    have h0_h : ospEvenCartan R ∈ wittGrading R 1 1 0 :=
      contactVectorField_mem_wittGrading coordT_mem_dpGrassmannGrading_zero (R := R)
    have h0_pos : ospEvenPos R ∈ wittGrading R 1 1 0 :=
      contactVectorField_mem_wittGrading coordTDiv2_mem_dpGrassmannGrading_zero (R := R)
    rintro X (rfl | rfl | rfl | rfl | rfl) Y (rfl | rfl | rfl | rfl | rfl)
    · rw [wittBracket_self_of_mem_zero h0_neg]; exact Submodule.zero_mem _
    · rw [show wittBracket R (ospEvenNeg R) = bracket (wittGrading R 1 1) (ospEvenNeg R) from rfl,
        bracket_skew_of_mem_zero_left (wittGrading R 1 1) h0_neg]
      change -(wittBracket R (ospEvenCartan R) (ospEvenNeg R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenCartan_ospEvenNeg, neg_neg]
      exact Submodule.smul_mem _ _ hmem_neg
    · rw [wittBracket_ospEvenNeg_ospEvenPos]; exact Submodule.smul_mem _ _ hmem_h
    · rw [wittBracket_ospEvenNeg_nablaMinus]; exact Submodule.zero_mem _
    · rw [wittBracket_ospEvenNeg_nablaPlus]; exact Submodule.smul_mem _ _ hmem_nm
    · rw [wittBracket_ospEvenCartan_ospEvenNeg]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hmem_neg)
    · rw [wittBracket_self_of_mem_zero h0_h]; exact Submodule.zero_mem _
    · rw [wittBracket_ospEvenCartan_ospEvenPos]; exact Submodule.smul_mem _ _ hmem_pos
    · rw [wittBracket_ospEvenCartan_nablaMinus]; exact Submodule.neg_mem _ hmem_nm
    · rw [wittBracket_ospEvenCartan_nablaPlus]; exact hmem_np
    · rw [show wittBracket R (ospEvenPos R) = bracket (wittGrading R 1 1) (ospEvenPos R) from rfl,
        bracket_skew_of_mem_zero_left (wittGrading R 1 1) h0_pos]
      change -(wittBracket R (ospEvenNeg R) (ospEvenPos R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenNeg_ospEvenPos]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hmem_h)
    · rw [show wittBracket R (ospEvenPos R) = bracket (wittGrading R 1 1) (ospEvenPos R) from rfl,
        bracket_skew_of_mem_zero_left (wittGrading R 1 1) h0_pos]
      change -(wittBracket R (ospEvenCartan R) (ospEvenPos R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenCartan_ospEvenPos]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hmem_pos)
    · rw [wittBracket_self_of_mem_zero h0_pos]; exact Submodule.zero_mem _
    · rw [wittBracket_ospEvenPos_nablaMinus]; exact Submodule.neg_mem _ hmem_np
    · rw [wittBracket_ospEvenPos_nablaPlus]; exact Submodule.zero_mem _
    · rw [show wittBracket R (nablaMinus R) = bracket (wittGrading R 1 1) (nablaMinus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaMinus R) h0_neg]
      change -(wittBracket R (ospEvenNeg R) (nablaMinus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenNeg_nablaMinus, neg_zero]
      exact Submodule.zero_mem _
    · rw [show wittBracket R (nablaMinus R) = bracket (wittGrading R 1 1) (nablaMinus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaMinus R) h0_h]
      change -(wittBracket R (ospEvenCartan R) (nablaMinus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenCartan_nablaMinus, neg_neg]
      exact hmem_nm
    · rw [show wittBracket R (nablaMinus R) = bracket (wittGrading R 1 1) (nablaMinus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaMinus R) h0_pos]
      change -(wittBracket R (ospEvenPos R) (nablaMinus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenPos_nablaMinus, neg_neg]
      exact hmem_np
    · rw [wittBracket_nablaMinus_nablaMinus]; exact hmem_neg
    · rw [wittBracket_nablaMinus_nablaPlus]; exact hmem_h
    · rw [show wittBracket R (nablaPlus R) = bracket (wittGrading R 1 1) (nablaPlus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaPlus R) h0_neg]
      change -(wittBracket R (ospEvenNeg R) (nablaPlus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenNeg_nablaPlus]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hmem_nm)
    · rw [show wittBracket R (nablaPlus R) = bracket (wittGrading R 1 1) (nablaPlus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaPlus R) h0_h]
      change -(wittBracket R (ospEvenCartan R) (nablaPlus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenCartan_nablaPlus]
      exact Submodule.neg_mem _ hmem_np
    · rw [show wittBracket R (nablaPlus R) = bracket (wittGrading R 1 1) (nablaPlus R) from rfl,
        bracket_skew_of_mem_zero_right (wittGrading R 1 1) (nablaPlus R) h0_pos]
      change -(wittBracket R (ospEvenPos R) (nablaPlus R)) ∈ osp12Submodule R
      rw [wittBracket_ospEvenPos_nablaPlus, neg_zero]
      exact Submodule.zero_mem _
    · rw [wittBracket_nablaPlus_nablaMinus]; exact hmem_h
    · rw [wittBracket_nablaPlus_nablaPlus]; exact Submodule.smul_mem _ _ hmem_pos
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h1) hE
  refine Submodule.span_induction (fun y hy ↦ hgen x hx y hy) (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hF

end Osp12Subalgebra

/-- Induced Lie superalgebra structure on `osp(1|2) = osp12Submodule R`. -/
@[instance_reducible]
noncomputable def osp12LieSuperalgebra (R : Type*) [CommRing R] :
    let _ := decompositionSubGrading (wittGrading R 1 1)
      (isGradedSubmodule_osp12Submodule (R := R))
    LieSuperalgebra R (subGrading (wittGrading R 1 1) (osp12Submodule R)) :=
  LieSuperalgebra.subalgebra (wittGrading R 1 1) isGradedSubmodule_osp12Submodule
    fun _ hE _ hF ↦ wittBracket_mem_osp12Submodule hE hF

section Osp12Minimal
variable {R : Type*} [CommRing R]

/-- When `2` is invertible in `R`, `osp(1|2)` is the smallest `wittBracket`-closed submodule of
`W_R(1, 1)` containing `∇_- = K_θ` and `∇_+ = K_{tθ}`. -/
theorem osp12Submodule_eq_of_closed_invertible_two [Invertible (2 : R)]
    {S : Submodule R (WittSuperalgebra R 1 1)}
    (hnm : nablaMinus R ∈ S) (hnp : nablaPlus R ∈ S)
    (hbr : ∀ X ∈ S, ∀ Y ∈ S, wittBracket R X Y ∈ S) (hS : S ≤ osp12Submodule R) :
    S = osp12Submodule R := by
  refine le_antisymm hS ?_
  rw [osp12Submodule, Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · rw [← wittBracket_nablaMinus_nablaMinus]; exact hbr _ hnm _ hnm
  · rw [← wittBracket_nablaPlus_nablaMinus]; exact hbr _ hnp _ hnm
  · have h2 : (2 : R) • ospEvenPos R ∈ S := by
      rw [← wittBracket_nablaPlus_nablaPlus]; exact hbr _ hnp _ hnp
    simpa using Submodule.smul_mem S (⅟(2 : R)) h2
  · exact hnm
  · exact hnp

/-- Over any additively torsion-free commutative ring `R`, the five generators
`{K_1, K_t, K_{t^(2)}, ∇_-, ∇_+}` of `osp(1|2)` are linearly independent. -/
theorem linearIndependent_osp12_generators [IsAddTorsionFree R] :
    LinearIndependent R
      ![ospEvenNeg R, ospEvenCartan R, ospEvenPos R, nablaMinus R, nablaPlus R] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc
  have hsum : contactVectorField R 1
      (c 0 • 1 + c 1 • coordT R + c 2 • coordTDiv2 R + c 3 • coordTheta R + c 4 • coordTTheta R) =
      0 := by
    simpa only [map_add, map_smul, ospEvenNeg, ospEvenCartan, ospEvenPos, nablaMinus, nablaPlus]
      using hc
  have hzero : c 0 • 1 + c 1 • coordT R + c 2 • coordTDiv2 R +
      c 3 • coordTheta R + c 4 • coordTTheta R = 0 :=
    contactVectorField_injective (by simpa using hsum)
  let v : Fin 5 → DividedPowerGrassmann R 1 1
    | 0 => 1
    | 1 => coordT R
    | 2 => coordTDiv2 R
    | 3 => coordTheta R
    | 4 => coordTTheta R
  have hbasis : LinearIndependent R v := by
    let idx : Fin 5 → (Fin 1 → ℕ) × Finset (Fin 1)
      | 0 => (0, ∅)
      | 1 => (fun _ ↦ 1, ∅)
      | 2 => (fun _ ↦ 2, ∅)
      | 3 => (0, {0})
      | 4 => (fun _ ↦ 1, {0})
    have hinj : Function.Injective idx := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [idx, Prod.mk.injEq] at hij ⊢
      all_goals
        first
        | exact absurd hij.2 (by decide)
        | exact absurd (congrFun hij.1 0) (by decide)
    have hcomp : v = (dpGrassmannBasis R 1 1) ∘ idx := by
      ext i
      fin_cases i
      · simp [v, idx, dpGrassmannMonomial_zero_empty]
      · simp only [v, idx, Function.comp_apply, dpGrassmannBasis_apply, coordT, genVar_inl]
        congr 1; ext j; fin_cases j; simp
      · simp only [v, idx, Function.comp_apply, dpGrassmannBasis_apply, coordTDiv2]
      · simp only [v, idx, Function.comp_apply, dpGrassmannBasis_apply, coordTheta, genVar_inr]
      · simp only [v, idx, Function.comp_apply, dpGrassmannBasis_apply, coordTTheta]
    rw [hcomp]
    exact (dpGrassmannBasis R 1 1).linearIndependent.comp idx hinj
  rw [Fintype.linearIndependent_iff] at hbasis
  exact hbasis c (by simpa [Fin.sum_univ_five, v] using hzero)

/-- Connection with `sl_2`: when `2` is invertible in `R`, the even elements
`h = -K_t`, `e = -(⅟2 • K_1)`, `f = K_{t^(2)}` satisfy `[h, e] = 2 • e`, `[h, f] = -(2 • f)`,
and `[e, f] = h`. -/
theorem isSl2Triple_osp12_even [Invertible (2 : R)] :
    wittBracket R (-ospEvenCartan R) (-(⅟(2 : R) • ospEvenNeg R)) =
      (2 : R) • (-(⅟(2 : R) • ospEvenNeg R)) ∧
    wittBracket R (-ospEvenCartan R) (ospEvenPos R) = -((2 : R) • ospEvenPos R) ∧
    wittBracket R (-(⅟(2 : R) • ospEvenNeg R)) (ospEvenPos R) = -ospEvenCartan R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_neg, map_neg, LinearMap.neg_apply, map_smul, wittBracket_ospEvenCartan_ospEvenNeg,
      smul_neg, neg_neg, smul_neg, smul_comm]
  · rw [map_neg, LinearMap.neg_apply, wittBracket_ospEvenCartan_ospEvenPos]
  · rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      wittBracket_ospEvenNeg_ospEvenPos, invOf_smul_smul]

end Osp12Minimal

end Osp12Embedding

end Papers.arxiv_2603_08280
end
