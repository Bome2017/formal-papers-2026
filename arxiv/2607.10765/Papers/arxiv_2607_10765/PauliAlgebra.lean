module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10765.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Multi-Qubit Pauli Commutation, Diagonal Factorizations, and State-Sum Expansion

This module proves commutation identities for sitewise Pauli operators, $Z_S = \prod_{i \in S} Z_i$,
bond Hamiltonians $H_{ij}$, and the state-sum expansion `eq:Trotter_Z_expansion_2` of the
Trotterized partition function $Z_\epsilon(\bm{y})$.

## Main declarations

* `Papers.arxiv_2607_10765.commute_siteX`, `commute_siteY`, `commute_siteZ`,
  `commute_siteX_siteY`, `commute_siteX_siteZ`, `commute_siteY_siteZ`: commutation of distinct-site
  Pauli operators.
* `Papers.arxiv_2607_10765.pauliZProd_empty`, `pauliZProd_insert`, `pauliZProd_eq_noncommProd`,
  `commute_pauliZProd_siteX_of_notMem`, `commute_pauliZProd_siteY_of_notMem`: structural and
  commutation laws for `Z_S`.
* `Papers.arxiv_2607_10765.commute_bondHamiltonian_siteZ_of_ne`,
  `commute_bondHamiltonian_pauliZProd_of_iff`, `bondHamiltonian_comm_pauliZProd_of_iff`: cut
  commutation `[H_{ij}, Z_S] = 0` when `i ∈ S ↔ j ∈ S`.
* `Papers.arxiv_2607_10765.diagLayerOp_eq_noncommProd_siteDiagOp`,
  `Papers.arxiv_2607_10765.trotterPartFn_eq_sum_prod`: factorization of `D_m` and the
  state-sum expansion `eq:Trotter_Z_expansion_2`.

## Source correspondence

* `eq:Trotter_Z_expansion_2`: `trotterPartFn_eq_sum_prod`.
* `lem:one_step` (`main.tex:501,511`): `commute_bondHamiltonian_pauliZProd_of_iff`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_10765

section CommutationAndFactorization

variable {n : ℕ}

/-- `siteZ i` is diagonal in the computational basis with `bitSpin (x i)` entries. -/
theorem siteZ_eq_diagonal (i : Fin n) :
    siteZ i = Matrix.diagonal fun x : Fin n → Bool ↦ (QuantumInformation.bitSpin (x i) : ℂ) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_siteZ]
  ext ψ x
  change (QuantumInformation.pauliZOp i ψ).ofLp x =
    ((Matrix.diagonal fun y : Fin n → Bool ↦ (QuantumInformation.bitSpin (y i) : ℂ)) *ᵥ
      ψ.ofLp) x
  rw [Matrix.mulVec_diagonal, QuantumInformation.pauliZOp_apply]

/-- Evaluation of `siteZ i` on computational basis entries. -/
@[simp]
theorem siteZ_apply (i : Fin n) (a b : Fin n → Bool) :
    siteZ i a b = if a = b then (QuantumInformation.bitSpin (a i) : ℂ) else 0 := by
  rw [siteZ_eq_diagonal, Matrix.diagonal_apply]

/-- Empty product `Z_∅ = 1`. -/
@[simp]
theorem pauliZProd_empty : pauliZProd (∅ : Finset (Fin n)) = 1 := by
  rw [pauliZProd_def]
  simp [Matrix.diagonal_one]

/-- Inserting a site multiplies by `siteZ i`: `Z_{insert i S} = Z_i * Z_S` (`i ∉ S`). -/
theorem pauliZProd_insert {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    pauliZProd (insert i S) = siteZ i * pauliZProd S := by
  rw [pauliZProd_def, siteZ_eq_diagonal, pauliZProd_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; exact Finset.prod_insert hi

/-- Splitting `Z_S = Z_i * Z_{S \ {i}}` when `i ∈ S`. -/
theorem pauliZProd_eq_siteZ_mul_erase (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    pauliZProd S = siteZ i * pauliZProd (S.erase i) := by
  rw [pauliZProd_def, siteZ_eq_diagonal, pauliZProd_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; exact (Finset.mul_prod_erase S _ hi).symm

/-- `pauliZProd S` is Hermitian. -/
theorem pauliZProd_isHermitian (S : Finset (Fin n)) : (pauliZProd S).IsHermitian := by
  rw [pauliZProd_def, Matrix.isHermitian_diagonal_iff]
  intro x
  simp [IsSelfAdjoint]

/-- `pauliZProd S` is involutive: `Z_S * Z_S = 1`. -/
@[simp]
theorem pauliZProd_mul_self (S : Finset (Fin n)) : pauliZProd S * pauliZProd S = 1 := by
  rw [pauliZProd_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  cases x i <;> simp

/-- `pauliZProd S` is unitary. -/
theorem pauliZProd_mem_unitaryGroup (S : Finset (Fin n)) :
    pauliZProd S ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (pauliZProd_isHermitian S).eq, pauliZProd_mul_self]

/-- Exact operator norm `‖pauliZProd S‖ = 1`. -/
@[simp]
theorem norm_pauliZProd (S : Finset (Fin n)) : ‖pauliZProd S‖ = 1 :=
  CStarRing.norm_coe_unitary ⟨pauliZProd S, pauliZProd_mem_unitaryGroup S⟩

/-- Norm bound `‖pauliZProd S‖ ≤ 1`. -/
theorem norm_pauliZProd_le (S : Finset (Fin n)) : ‖pauliZProd S‖ ≤ 1 :=
  (norm_pauliZProd S).le

/-- `totalZ n` is Hermitian. -/
theorem totalZ_isHermitian (n : ℕ) : (totalZ n).IsHermitian := by
  rw [totalZ_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (siteZ_isHermitian i).eq

/-- `totalZ n` is diagonal in the computational basis. -/
theorem totalZ_eq_diagonal (n : ℕ) :
    totalZ n = Matrix.diagonal (fun x : Fin n → Bool ↦
      ∑ i : Fin n, (QuantumInformation.bitSpin (x i) : ℂ)) := by
  rw [totalZ_def]
  simp_rw [siteZ_eq_diagonal]
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Norm bound `‖totalZ n‖ ≤ n`. -/
theorem norm_totalZ_le (n : ℕ) : ‖totalZ n‖ ≤ (n : ℝ) := by
  rw [totalZ_def]
  calc
    ‖∑ i : Fin n, siteZ i‖ ≤ ∑ i : Fin n, ‖siteZ i‖ := norm_sum_le _ _
    _ = (n : ℝ) := by simp

/-- `diagLayerOp 0` is the rank-one ground projector $|0\rangle\langle 0|$. -/
theorem diagLayerOp_zero :
    diagLayerOp (0 : Fin n → ℂ) =
      Matrix.diagonal (fun x : Fin n → Bool ↦ if x = (fun _ ↦ false) then 1 else 0) := by
  rw [diagLayerOp_def]
  congr 1; funext x
  by_cases hx : x = (fun _ ↦ false)
  · subst hx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxi : x i = true := by cases h : x i <;> simp_all
    rw [show (if x = (fun _ ↦ false) then (1 : ℂ) else 0) = 0 from by split_ifs; rfl]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi])

/-- At layer `m₀` and `i ∈ S`, `reflectionMask` negates `y i m₀`. -/
theorem reflectionMask_apply_of_mem {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M)
    (y : Fin n → Fin M → ℂ) {i : Fin n} (hi : i ∈ S) :
    reflectionMask S m₀ y i m₀ = -y i m₀ := by
  simp [hi]

/-- At another layer `m ≠ m₀` or `i ∉ S`, `reflectionMask` preserves `y i m`. -/
theorem reflectionMask_apply_of_ne {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M)
    (y : Fin n → Fin M → ℂ) {i : Fin n} {m : Fin M} (h : m ≠ m₀ ∨ i ∉ S) :
    reflectionMask S m₀ y i m = y i m := by
  rw [reflectionMask_def]
  rcases h with hm | hi
  · simp [hm]
  · simp [hi]

/-- `reflectionMask` preserves coordinatewise norm `‖·‖`. -/
theorem norm_reflectionMask {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M)
    (y : Fin n → Fin M → ℂ) (i : Fin n) (m : Fin M) :
    ‖reflectionMask S m₀ y i m‖ = ‖y i m‖ := by
  rw [reflectionMask_def]
  dsimp only
  split_ifs <;> simp

/-- `reflectionMask` commutes for distinct layers. -/
theorem reflectionMask_comm {M : ℕ} (S : Finset (Fin n)) (m₁ m₂ : Fin M)
    (y : Fin n → Fin M → ℂ) :
    reflectionMask S m₁ (reflectionMask S m₂ y) =
      reflectionMask S m₂ (reflectionMask S m₁ y) := by
  ext i m
  simp only [reflectionMask_def]
  split_ifs <;> ring

private theorem toEuclideanLin_mul (A B : QubitMat n) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

private theorem commute_pauliNMat_of_disjoint (x₁ z₁ x₂ z₂ : Fin n → Bool)
    (hdisj : ∀ k : Fin n, (x₁ k = false ∧ z₁ k = false) ∨ (x₂ k = false ∧ z₂ k = false)) :
    Commute (QuantumInformation.pauliNMat 0 x₁ z₁) (QuantumInformation.pauliNMat 0 x₂ z₂) := by
  rw [Commute, SemiconjBy, QuantumInformation.pauliNMat_mul, QuantumInformation.pauliNMat_mul]
  have hp₁ : ∀ k, QuantumInformation.pauliMulPhase (x₁ k) (z₁ k) (x₂ k) (z₂ k) = 0 := fun k ↦ by
    rcases hdisj k with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · simp [hx, hz]
    · simp [hx, hz]
  have hp₂ : ∀ k, QuantumInformation.pauliMulPhase (x₂ k) (z₂ k) (x₁ k) (z₁ k) = 0 := fun k ↦ by
    rcases hdisj k with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · simp [hx, hz]
    · simp [hx, hz]
  simp_rw [hp₁, hp₂, Finset.sum_const_zero, zero_add]
  congr 1 <;> funext k <;> exact Bool.xor_comm _ _

private theorem commute_site_pair (i j : Fin n) (hij : i ≠ j) (x₁ z₁ x₂ z₂ : Bool) :
    Commute
      (QuantumInformation.pauliNMat 0
        (if x₁ then Function.update (fun _ ↦ false) i true else fun _ ↦ false)
        (if z₁ then Function.update (fun _ ↦ false) i true else fun _ ↦ false))
      (QuantumInformation.pauliNMat 0
        (if x₂ then Function.update (fun _ ↦ false) j true else fun _ ↦ false)
        (if z₂ then Function.update (fun _ ↦ false) j true else fun _ ↦ false)) := by
  refine commute_pauliNMat_of_disjoint _ _ _ _ fun k ↦ ?_
  by_cases hki : k = i
  · right; subst hki; split_ifs <;> simp [hij]
  · left; split_ifs <;> simp [hki]

/-- Distinct-site `siteX` operators commute. -/
theorem commute_siteX (i j : Fin n) : Commute (siteX i) (siteX j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · simpa [siteX_def, QuantumInformation.pauliSiteX_def] using
      commute_site_pair i j hij true false true false

/-- Distinct-site `siteY` operators commute. -/
theorem commute_siteY (i j : Fin n) : Commute (siteY i) (siteY j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · simpa [siteY_def, QuantumInformation.pauliSiteY_def] using
      commute_site_pair i j hij true true true true

/-- All `siteZ` operators commute with each other. -/
theorem commute_siteZ (i j : Fin n) : Commute (siteZ i) (siteZ j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · simpa [siteZ_def, QuantumInformation.pauliSiteZ_def] using
      commute_site_pair i j hij false true false true

/-- For `i ≠ j`, `siteX i` and `siteY j` commute. -/
theorem commute_siteX_siteY {i j : Fin n} (hij : i ≠ j) : Commute (siteX i) (siteY j) := by
  simpa [siteX_def, siteY_def, QuantumInformation.pauliSiteX_def,
    QuantumInformation.pauliSiteY_def] using commute_site_pair i j hij true false true true

/-- For `i ≠ j`, `siteY i` and `siteX j` commute. -/
theorem commute_siteY_siteX {i j : Fin n} (hij : i ≠ j) : Commute (siteY i) (siteX j) :=
  (commute_siteX_siteY hij.symm).symm

/-- For `i ≠ j`, `siteX i` and `siteZ j` commute. -/
theorem commute_siteX_siteZ {i j : Fin n} (hij : i ≠ j) : Commute (siteX i) (siteZ j) := by
  simpa [siteX_def, siteZ_def, QuantumInformation.pauliSiteX_def,
    QuantumInformation.pauliSiteZ_def] using commute_site_pair i j hij true false false true

/-- For `i ≠ j`, `siteZ i` and `siteX j` commute. -/
theorem commute_siteZ_siteX {i j : Fin n} (hij : i ≠ j) : Commute (siteZ i) (siteX j) :=
  (commute_siteX_siteZ hij.symm).symm

/-- For `i ≠ j`, `siteY i` and `siteZ j` commute. -/
theorem commute_siteY_siteZ {i j : Fin n} (hij : i ≠ j) : Commute (siteY i) (siteZ j) := by
  simpa [siteY_def, siteZ_def, QuantumInformation.pauliSiteY_def,
    QuantumInformation.pauliSiteZ_def] using commute_site_pair i j hij true true false true

/-- For `i ≠ j`, `siteZ i` and `siteY j` commute. -/
theorem commute_siteZ_siteY {i j : Fin n} (hij : i ≠ j) : Commute (siteZ i) (siteY j) :=
  (commute_siteY_siteZ hij.symm).symm

/-- `pauliZProd S` equals the noncommutative product `S.noncommProd siteZ _`. -/
theorem pauliZProd_eq_noncommProd (S : Finset (Fin n)) :
    pauliZProd S = S.noncommProd siteZ (fun i _ j _ _ ↦ commute_siteZ i j) := by
  classical
  suffices h : ∀ (s : Finset (Fin n))
      (comm : (↑s : Set (Fin n)).Pairwise (Function.onFun Commute siteZ)),
      pauliZProd s = s.noncommProd siteZ comm from h S _
  intro s comm
  induction s using Finset.induction_on with
  | empty => rw [pauliZProd_empty, Finset.noncommProd_empty]
  | @insert i s his ih =>
    rw [pauliZProd_insert his, Finset.noncommProd_insert_of_notMem (ha := his),
      ih fun a ha b hb hab ↦ comm (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab]

private theorem commute_pauliZProd_of_forall {S : Finset (Fin n)} {B : QubitMat n}
    (hB : ∀ i ∈ S, Commute (siteZ i) B) :
    Commute (pauliZProd S) B := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [pauliZProd_empty]; exact Commute.one_left B
  | @insert i s his ih =>
    rw [pauliZProd_insert his]
    exact (hB i (Finset.mem_insert_self i s)).mul_left
      (ih fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))

/-- `pauliZProd S` commutes with `siteZ k`. -/
theorem commute_pauliZProd_siteZ (S : Finset (Fin n)) (k : Fin n) :
    Commute (pauliZProd S) (siteZ k) :=
  commute_pauliZProd_of_forall fun i _ ↦ commute_siteZ i k

/-- `pauliZProd S` commutes with `siteX k` when `k ∉ S`. -/
theorem commute_pauliZProd_siteX_of_notMem {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) :
    Commute (pauliZProd S) (siteX k) :=
  commute_pauliZProd_of_forall fun _ hi ↦ commute_siteZ_siteX (fun heq ↦ hk (heq ▸ hi))

/-- `pauliZProd S` commutes with `siteY k` when `k ∉ S`. -/
theorem commute_pauliZProd_siteY_of_notMem {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) :
    Commute (pauliZProd S) (siteY k) :=
  commute_pauliZProd_of_forall fun _ hi ↦ commute_siteZ_siteY (fun heq ↦ hk (heq ▸ hi))

/-- `totalZ n` commutes with `pauliZProd S`. -/
theorem commute_totalZ_pauliZProd (S : Finset (Fin n)) :
    Commute (totalZ n) (pauliZProd S) := by
  rw [totalZ_def]
  exact Commute.sum_left _ _ _ fun i _ ↦ (commute_pauliZProd_siteZ S i).symm

/-- Whenever `k ∉ {b.site₁, b.site₂}`, `bondHamiltonian b` commutes with `siteZ k`. -/
theorem commute_bondHamiltonian_siteZ_of_ne (b : TwoQubitBond n) {k : Fin n}
    (hk₁ : k ≠ b.site₁) (hk₂ : k ≠ b.site₂) :
    Commute (bondHamiltonian b) (siteZ k) := by
  have hcZ : Commute (siteZ b.site₁ * siteZ b.site₂) (siteZ k) :=
    (commute_siteZ _ _).mul_left (commute_siteZ _ _)
  have hcX : Commute (siteX b.site₁ * siteX b.site₂) (siteZ k) :=
    (commute_siteX_siteZ hk₁.symm).mul_left (commute_siteX_siteZ hk₂.symm)
  have hcY : Commute (siteY b.site₁ * siteY b.site₂) (siteZ k) :=
    (commute_siteY_siteZ hk₁.symm).mul_left (commute_siteY_siteZ hk₂.symm)
  have hcXY : Commute (siteX b.site₁ * siteY b.site₂) (siteZ k) :=
    (commute_siteX_siteZ hk₁.symm).mul_left (commute_siteY_siteZ hk₂.symm)
  have hcYX : Commute (siteY b.site₁ * siteX b.site₂) (siteZ k) :=
    (commute_siteY_siteZ hk₁.symm).mul_left (commute_siteX_siteZ hk₂.symm)
  rw [bondHamiltonian_def]
  exact ((((hcZ.smul_left _).add_left (hcX.smul_left _)).add_left
    (hcY.smul_left _)).add_left (hcXY.smul_left _)).add_left (hcYX.smul_left _)

/-- Whenever `b` has either both endpoints in `S` or neither in `S`, `[H_b, Z_S] = 0`. -/
theorem commute_bondHamiltonian_pauliZProd_of_iff (b : TwoQubitBond n) (S : Finset (Fin n))
    (hiff : b.site₁ ∈ S ↔ b.site₂ ∈ S) :
    Commute (bondHamiltonian b) (pauliZProd S) := by
  by_cases h1 : b.site₁ ∈ S
  · have h2 : b.site₂ ∈ S := hiff.mp h1
    rw [bondHamiltonian_def]
    have hZ : Commute (siteZ b.site₁ * siteZ b.site₂) (pauliZProd S) :=
      ((commute_pauliZProd_siteZ S b.site₁).symm).mul_left
        ((commute_pauliZProd_siteZ S b.site₂).symm)
    have hS_split : pauliZProd S =
        (siteZ b.site₁ * siteZ b.site₂) * pauliZProd ((S.erase b.site₁).erase b.site₂) := by
      rw [pauliZProd_eq_siteZ_mul_erase S h1,
        pauliZProd_eq_siteZ_mul_erase (S.erase b.site₁) (Finset.mem_erase.mpr ⟨b.ne.symm, h2⟩),
        mul_assoc]
    set R := pauliZProd ((S.erase b.site₁).erase b.site₂)
    have hR₁ : b.site₁ ∉ (S.erase b.site₁).erase b.site₂ := fun hm ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
    have hR₂ : b.site₂ ∉ (S.erase b.site₁).erase b.site₂ := fun hm ↦
      (Finset.mem_erase.mp hm).1 rfl
    have hc_R_X₁ : Commute (siteX b.site₁) R := (commute_pauliZProd_siteX_of_notMem hR₁).symm
    have hc_R_X₂ : Commute (siteX b.site₂) R := (commute_pauliZProd_siteX_of_notMem hR₂).symm
    have hc_R_Y₁ : Commute (siteY b.site₁) R := (commute_pauliZProd_siteY_of_notMem hR₁).symm
    have hc_R_Y₂ : Commute (siteY b.site₂) R := (commute_pauliZProd_siteY_of_notMem hR₂).symm
    have anti_XZ : ∀ k : Fin n, siteX k * siteZ k = -(siteZ k * siteX k) := fun k ↦ by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_mul, map_neg, toEuclideanLin_mul, toEuclideanLin_siteX,
        toEuclideanLin_siteZ]
      exact LinearMap.ext fun ψ ↦ WithLp.ofLp_injective 2 (funext fun x ↦ by
        simp [QuantumInformation.pauliXOp_apply, QuantumInformation.pauliZOp_apply,
          QuantumInformation.bitFlip_same])
    have anti_YZ : ∀ k : Fin n, siteY k * siteZ k = -(siteZ k * siteY k) := fun k ↦ by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_mul, map_neg, toEuclideanLin_mul, toEuclideanLin_siteY,
        toEuclideanLin_siteZ]
      exact LinearMap.ext fun ψ ↦ WithLp.ofLp_injective 2 (funext fun x ↦ by
        simp [QuantumInformation.pauliYOp_apply, QuantumInformation.pauliZOp_apply,
          QuantumInformation.bitFlip_same]; ring)
    have h_pair_comm : ∀ (P₁ P₂ : QubitMat n),
        P₁ * siteZ b.site₁ = -(siteZ b.site₁ * P₁) →
        P₂ * siteZ b.site₂ = -(siteZ b.site₂ * P₂) →
        Commute P₁ (siteZ b.site₂) → Commute P₂ (siteZ b.site₁) →
        Commute P₁ R → Commute P₂ R →
        Commute (P₁ * P₂) (pauliZProd S) := by
      intro P₁ P₂ hP1Z1 hP2Z2 hP1Z2 hP2Z1 hP1R hP2R
      rw [hS_split, Commute, SemiconjBy]
      calc (P₁ * P₂) * ((siteZ b.site₁ * siteZ b.site₂) * R)
          = P₁ * (P₂ * siteZ b.site₁) * siteZ b.site₂ * R := by simp only [mul_assoc]
        _ = P₁ * (siteZ b.site₁ * P₂) * siteZ b.site₂ * R := by rw [hP2Z1.eq]
        _ = (P₁ * siteZ b.site₁) * (P₂ * siteZ b.site₂) * R := by simp only [mul_assoc]
        _ = (-(siteZ b.site₁ * P₁)) * (-(siteZ b.site₂ * P₂)) * R := by rw [hP1Z1, hP2Z2]
        _ = siteZ b.site₁ * (P₁ * siteZ b.site₂) * P₂ * R := by
            simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = siteZ b.site₁ * (siteZ b.site₂ * P₁) * P₂ * R := by rw [hP1Z2.eq]
        _ = siteZ b.site₁ * siteZ b.site₂ * P₁ * (P₂ * R) := by simp only [mul_assoc]
        _ = siteZ b.site₁ * siteZ b.site₂ * (P₁ * R) * P₂ := by
            rw [hP2R.eq]; simp only [mul_assoc]
        _ = siteZ b.site₁ * siteZ b.site₂ * (R * P₁) * P₂ := by rw [hP1R.eq]
        _ = ((siteZ b.site₁ * siteZ b.site₂) * R) * (P₁ * P₂) := by simp only [mul_assoc]
    have hX := h_pair_comm (siteX b.site₁) (siteX b.site₂) (anti_XZ _) (anti_XZ _)
      (commute_siteX_siteZ b.ne) (commute_siteX_siteZ b.ne.symm) hc_R_X₁ hc_R_X₂
    have hY := h_pair_comm (siteY b.site₁) (siteY b.site₂) (anti_YZ _) (anti_YZ _)
      (commute_siteY_siteZ b.ne) (commute_siteY_siteZ b.ne.symm) hc_R_Y₁ hc_R_Y₂
    have hXY := h_pair_comm (siteX b.site₁) (siteY b.site₂) (anti_XZ _) (anti_YZ _)
      (commute_siteX_siteZ b.ne) (commute_siteY_siteZ b.ne.symm) hc_R_X₁ hc_R_Y₂
    have hYX := h_pair_comm (siteY b.site₁) (siteX b.site₂) (anti_YZ _) (anti_XZ _)
      (commute_siteY_siteZ b.ne) (commute_siteX_siteZ b.ne.symm) hc_R_Y₁ hc_R_X₂
    exact ((((hZ.smul_left _).add_left (hX.smul_left _)).add_left
      (hY.smul_left _)).add_left (hXY.smul_left _)).add_left (hYX.smul_left _)
  · have h2 : b.site₂ ∉ S := fun hm ↦ h1 (hiff.mpr hm)
    exact (commute_pauliZProd_of_forall fun k hk ↦
      (commute_bondHamiltonian_siteZ_of_ne b
        (fun heq ↦ h1 (heq ▸ hk)) (fun heq ↦ h2 (heq ▸ hk))).symm).symm

/-- When `b.site₁ ∈ S ↔ b.site₂ ∈ S`, `[H_b, Z_S] = 0`. -/
theorem bondHamiltonian_comm_pauliZProd_of_iff (b : TwoQubitBond n) (S : Finset (Fin n))
    (hiff : b.site₁ ∈ S ↔ b.site₂ ∈ S) :
    bondHamiltonian b * pauliZProd S - pauliZProd S * bondHamiltonian b = 0 :=
  sub_eq_zero.mpr (commute_bondHamiltonian_pauliZProd_of_iff b S hiff).eq

/-- `diagLayerOp y` factors over sites as `Finset.univ.noncommProd (fun i ↦ siteDiagOp i (y i))`.
-/
theorem diagLayerOp_eq_noncommProd_siteDiagOp (y : Fin n → ℂ) :
    diagLayerOp y =
      Finset.univ.noncommProd (fun i ↦ siteDiagOp i (y i)) (fun i _ j _ _ ↦ by
        change Commute (siteDiagOp i (y i)) (siteDiagOp j (y j))
        rw [siteDiagOp_def, siteDiagOp_def, Commute, SemiconjBy, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1; funext x; exact mul_comm _ _) := by
  classical
  have hprod : ∀ (s : Finset (Fin n))
      (comm : (↑s : Set (Fin n)).Pairwise (Function.onFun Commute fun i ↦ siteDiagOp i (y i))),
      s.noncommProd (fun i ↦ siteDiagOp i (y i)) comm =
        Matrix.diagonal fun x : Fin n → Bool ↦ ∏ i ∈ s, if x i then y i else 1 := by
    intro s comm
    induction s using Finset.induction_on with
    | empty => simp [Matrix.diagonal_one]
    | @insert i s his ih =>
      rw [Finset.noncommProd_insert_of_notMem (ha := his),
        ih (fun a ha b hb hab ↦ comm (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
          hab),
        siteDiagOp_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext x
      exact (Finset.prod_insert (f := fun i ↦ if x i then y i else 1) his).symm
  exact (diagLayerOp_def y).trans (hprod Finset.univ _).symm

private theorem list_prod_trotterLayer (L : QubitMat n) (ds : List (QubitMat n)) :
    (ds.map fun D ↦ L * D * Lᴴ).prod * L = L * (ds.map fun D ↦ D * (Lᴴ * L)).prod := by
  induction ds with
  | nil => simp
  | cons D ds ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc] at ih ⊢
    rw [ih]

private theorem trace_prod_trotterLayer {L L_inv : QubitMat n} (hLL : L * L_inv = 1)
    (hLL' : L_inv * L = 1) (ds : List (QubitMat n)) :
    (ds.map fun D ↦ L * D * Lᴴ).prod.trace = (ds.map fun D ↦ D * (Lᴴ * L)).prod.trace := by
  have h1 : (ds.map fun D ↦ L * D * Lᴴ).prod =
      ((ds.map fun D ↦ L * D * Lᴴ).prod * L) * L_inv := by
    rw [mul_assoc, hLL, mul_one]
  rw [h1, list_prod_trotterLayer, Matrix.trace_mul_comm]
  simp only [← mul_assoc, hLL', one_mul]

private theorem list_finRange_prod_apply {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (B : Fin k → Matrix α α ℂ) (a b : α),
      ((List.finRange k).map B).prod a b =
        ∑ x : {f : Fin (k + 1) → α // f 0 = a ∧ f (Fin.last k) = b},
          ∏ m : Fin k, B m (x.1 m.castSucc) (x.1 m.succ)
  | 0, B, a, b => by
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      let : Unique {f : Fin 1 → α // f 0 = a ∧ f (Fin.last 0) = a} :=
        { default := ⟨fun _ ↦ a, rfl, rfl⟩
          uniq := fun ⟨f, hf0, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact hf0) }
      rw [Fintype.card_unique, Nat.cast_one]
    · rw [Matrix.one_apply_ne hab]
      symm
      exact Finset.sum_eq_zero fun x _ ↦ absurd (x.2.1.symm.trans x.2.2) hab
  | k + 1, B, a, b => by
    simp only [List.finRange_succ, List.map_cons, List.prod_cons, Matrix.mul_apply,
      List.map_map, Function.comp_def]
    have hstep := fun c : α ↦ list_finRange_prod_apply k (fun m ↦ B m.succ) c b
    simp_rw [hstep, Finset.mul_sum]
    let e : (Σ c : α, {g : Fin (k + 1) → α // g 0 = c ∧ g (Fin.last k) = b}) ≃
        {f : Fin (k + 2) → α // f 0 = a ∧ f (Fin.last (k + 1)) = b} :=
      { toFun := fun ⟨_, g, _, hgb⟩ ↦
          ⟨Fin.cons a g, rfl, hgb⟩
        invFun := fun ⟨f, _, hfb⟩ ↦
          ⟨f 1, Fin.tail f, rfl, by simpa [Fin.tail] using hfb⟩
        left_inv := fun ⟨c, g, hgc, _⟩ ↦ by
          have hc : (Fin.cons (α := fun _ ↦ α) a g) 1 = c := hgc
          have htail : Fin.tail (Fin.cons (α := fun _ ↦ α) a g) = g := by
            ext i; simp [Fin.tail]
          cases hc
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext htail))
        right_inv := fun ⟨f, hf0, _⟩ ↦ by
          apply Subtype.ext; ext i
          cases i using Fin.cases with
          | zero => simpa using hf0.symm
          | succ j => simp [Fin.tail] }
    let F : (Σ c : α, {g : Fin (k + 1) → α // g 0 = c ∧ g (Fin.last k) = b}) → ℂ :=
      fun p ↦ B 0 a p.1 * ∏ m : Fin k, B m.succ (p.2.1 m.castSucc) (p.2.1 m.succ)
    change (∑ c : α, ∑ g : {g : Fin (k + 1) → α // g 0 = c ∧ g (Fin.last k) = b},
      F ⟨c, g⟩) = _
    rw [← Fintype.sum_sigma]
    refine Fintype.sum_equiv e _ _ fun ⟨c, g, hgc, hgb⟩ ↦ ?_
    dsimp only [F, e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hgc]
    congr 1

private theorem trace_finRange_prod {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} (hM : 0 < M) (B : Fin M → Matrix α α ℂ) :
    ((List.finRange M).map B).prod.trace =
      ∑ x : Fin M → α, ∏ m : Fin M, B m (x m) (x ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, list_finRange_prod_apply M B]
  let e : (Σ a : α, {f : Fin (M + 1) → α // f 0 = a ∧ f (Fin.last M) = a}) ≃
      (Fin M → α) :=
    { toFun := fun ⟨_, f, _, _⟩ m ↦ f m.castSucc
      invFun := fun x ↦
        ⟨x ⟨0, hM⟩,
          fun i ↦ if hi : i.val < M then x ⟨i.val, hi⟩ else x ⟨0, hM⟩,
          by simp [hM], by simp [Fin.last]⟩
      left_inv := fun ⟨a, f, hf0, hfM⟩ ↦ by
        have ha : f 0 = a := hf0
        subst ha
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
        by_cases hi : i.val < M
        · simp [hi]
        · have hi_lt := i.isLt
          have hiM : i = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hiM
          simpa [Fin.last] using hfM.symm
      right_inv := fun x ↦ funext fun m ↦ by simp [m.isLt] }
  let F : (Σ a : α, {f : Fin (M + 1) → α // f 0 = a ∧ f (Fin.last M) = a}) → ℂ :=
    fun p ↦ ∏ m : Fin M, B m (p.2.1 m.castSucc) (p.2.1 m.succ)
  change (∑ a : α, ∑ f : {f : Fin (M + 1) → α // f 0 = a ∧ f (Fin.last M) = a},
    F ⟨a, f⟩) = _
  rw [← Fintype.sum_sigma]
  refine Fintype.sum_equiv e _ _ fun ⟨a, f, hf0, hfM⟩ ↦ ?_
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp only [F, e, Equiv.coe_fn_mk]
  by_cases hm : m.val + 1 < M
  · have hx_eq : (⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨m.val + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    have heq : (⟨m.val + 1, hm⟩ : Fin M).castSucc = m.succ := Fin.ext rfl
    rw [hx_eq, heq]
  · have hm1 : m.val + 1 = M := by omega
    have hx_eq : (⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨0, hM⟩ :=
      Fin.ext (by simp [hm1])
    have hm_succ : m.succ = Fin.last M := Fin.ext hm1
    have h0 : (⟨0, hM⟩ : Fin M).castSucc = 0 := Fin.ext rfl
    rw [hx_eq, hm_succ, h0, hfM, hf0]

/-- State-sum expansion `eq:Trotter_Z_expansion_2` for `M ≥ 1`:
`Z_ε(y) = ∑_{x_0, ..., x_{M-1}} ∏_{m : Fin M} ⟨x_m | L† L | x_{m+1}⟩ ∏_j y_{j,m}^{(x_m)_j}`
(with cyclic index `m + 1 : Fin M`). -/
theorem trotterPartFn_eq_sum_prod {sys : TwoQubitSystem n} {ε : ℝ} {M : ℕ} (hM : 0 < M)
    (y : Fin n → Fin M → ℂ) (hLL : trotterHalfStep sys ε * trotterHalfStepInv sys ε = 1)
    (hLL' : trotterHalfStepInv sys ε * trotterHalfStep sys ε = 1) :
    trotterPartFn sys ε M y =
      ∑ x : Fin M → (Fin n → Bool),
        ∏ m : Fin M,
          (((trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε)
            (x m) (x ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩)) *
            ∏ j : Fin n, if x m j then y j m else 1 := by
  let L := trotterHalfStep sys ε
  rw [trotterPartFn_def]
  have hmap : ((List.finRange M).map fun m ↦ L * diagLayerOp (fun i ↦ y i m) * Lᴴ) =
      ((List.finRange M).map fun m ↦ diagLayerOp (fun i ↦ y i m)).map
        fun D ↦ L * D * Lᴴ := by simp [List.map_map, Function.comp_def]
  rw [hmap, trace_prod_trotterLayer hLL hLL', List.map_map, Function.comp_def]
  change ((List.finRange M).map fun m ↦ diagLayerOp (fun i ↦ y i m) * (Lᴴ * L)).prod.trace = _
  rw [trace_finRange_prod hM]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp only [L]
  rw [Matrix.mul_apply, Finset.sum_eq_single (x m)]
  · rw [diagLayerOp_apply]; simp [mul_comm]
  · intro b _ hbm
    rw [diagLayerOp_apply]; simp [hbm.symm]
  · intro hm; exact absurd (Finset.mem_univ (x m)) hm

end CommutationAndFactorization

end Papers.arxiv_2607_10765
