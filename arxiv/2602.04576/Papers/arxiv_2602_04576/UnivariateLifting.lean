module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Ayon Roy, Anupam Singh,
   "Lifting solutions of polynomial equations on matrices over field to complete local principal
   ideal rings", arXiv:2602.04576v1, https://arxiv.org/abs/2602.04576v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04576.CyclicNullIdeal
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Univariate Matrix Polynomial Lifting over Complete Local PIRs

This module formalizes the univariate Hensel-type matrix lifting results from Section 2 of
`sec-res.tex` (`arXiv:2602.04576`):

- `aeval_add_of_commute_of_sq_eq_zero`: first-order matrix Taylor expansion
  $F(B + D) = F(B) + F'(B) D$ for commuting matrices $B, D$ with $D^2 = 0$.
- `proposition_hens_root_full`: Proposition `prop:hens-root-full` lifting solutions from the
  residue field $k$ to $\mathscr{O}_2$ (and general length-two local rings).
- `univariate_step_lift`: Claim 1 lifting solutions from $\mathscr{O}_i$ to $\mathscr{O}_{i+1}$.
- `theorem_lift_univariate`: Theorem `lift-length two` lifting solutions from $\mathrm{M}_n(k)$
  to $\mathrm{M}_n(\widehat{\mathscr{O}})$ for cyclic $A \in \mathrm{M}_n(\widehat{\mathscr{O}})$.

## Source correspondence

- `sec-res.tex` (Section 2, lines 21–27, 178–267):
  Proposition `prop:hens-root-full`, Claim 1, and Theorem `lift-length two`.
-/

@[expose] public section

namespace Papers.arxiv_2602_04576

open Polynomial IsLocalRing

section UnivariateTaylor

private theorem commute_aeval_pow_self {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : Polynomial R) (k : ℕ) :
    Commute (Polynomial.aeval A P) (A ^ k) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((Commute.refl A).pow_pow d k).smul_left a

private theorem commute_aeval_aeval {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P Q : Polynomial R) :
    Commute (Polynomial.aeval A P) (Polynomial.aeval A Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (commute_aeval_pow_self A P d).smul_right a

private theorem pow_add_of_commute_of_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {B D : Matrix (Fin n) (Fin n) R} (hcomm : Commute B D) (hD2 : D * D = 0) (k : ℕ) :
    (B + D) ^ k = B ^ k + (k : R) • (B ^ (k - 1) * D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ k' =>
      have hk1 : k' + 1 - 1 = k' := rfl
      rw [hk1, add_mul, mul_add, mul_add]
      have h1 : ((k' + 1 : ℕ) : R) • (B ^ k' * D) * B =
          ((k' + 1 : ℕ) : R) • (B ^ (k' + 1) * D) := by
        rw [smul_mul_assoc, mul_assoc, ← hcomm.eq, ← mul_assoc, ← pow_succ]
      have h2 : ((k' + 1 : ℕ) : R) • (B ^ k' * D) * D = 0 := by
        rw [smul_mul_assoc, mul_assoc, hD2, mul_zero, smul_zero]
      rw [h1, h2, add_zero, ← pow_succ]
      have hsmul : B ^ (k' + 1) * D + ((k' + 1 : ℕ) : R) • (B ^ (k' + 1) * D) =
          ((k' + 1 + 1 : ℕ) : R) • (B ^ (k' + 1) * D) := by
        conv_rhs => rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
      calc B ^ (k' + 2) + B ^ (k' + 1) * D + ((k' + 1 : ℕ) : R) • (B ^ (k' + 1) * D)
          = B ^ (k' + 2) + (B ^ (k' + 1) * D +
              ((k' + 1 : ℕ) : R) • (B ^ (k' + 1) * D)) := by rw [add_assoc]
        _ = B ^ (k' + 2) + ((k' + 1 + 1 : ℕ) : R) • (B ^ (k' + 1) * D) := by rw [hsmul]

/-- First-order matrix Taylor expansion $F(B + D) = F(B) + F'(B) D$ when $B$ and $D$ commute and
$D^2 = 0$. -/
theorem aeval_add_of_commute_of_sq_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {B D : Matrix (Fin n) (Fin n) R} (hcomm : Commute B D) (hD2 : D * D = 0)
    (F : Polynomial R) :
    Polynomial.aeval (B + D) F =
      Polynomial.aeval B F + Polynomial.aeval B (Polynomial.derivative F) * D := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq]
    abel
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [pow_add_of_commute_of_sq_eq_zero hcomm hD2 k, smul_add, mul_smul]

private theorem charpoly_coeff_zero_eq {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff 0 = (-1) ^ n * M.det := by
  have h0 : M.charpoly.coeff 0 = Polynomial.constantCoeff M.charpoly := rfl
  rw [h0, Matrix.charpoly, RingHom.map_det Polynomial.constantCoeff M.charmatrix]
  have hmap : Polynomial.constantCoeff.mapMatrix M.charmatrix = -M := by
    ext i j
    simp [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite (fun p : Polynomial R ↦ p.coeff 0)]
  rw [hmap, Matrix.det_neg, Fintype.card_fin]

private theorem sum_range_poly_coeff {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → Polynomial R)
    (d : ℕ) : (∑ k ∈ Finset.range n, f k).coeff d = ∑ k ∈ Finset.range n, (f k).coeff d := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Finset.sum_range_succ]

/-- By the Cayley–Hamilton theorem, the inverse of any invertible matrix $M \in \mathrm{GL}_n(R)$
is a polynomial in $M$. -/
theorem exists_aeval_inv_of_isUnit {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M) :
    ∃ W : Polynomial R, Polynomial.aeval M W * M = 1 ∧ M * Polynomial.aeval M W = 1 := by
  nontriviality R
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hc0 : IsUnit (M.charpoly.coeff 0) := by
    rw [charpoly_coeff_zero_eq]
    exact ((isUnit_one.neg).pow n).mul hdet
  obtain ⟨u₀, hu₀⟩ := hc0
  let Q : Polynomial R :=
    ∑ k ∈ Finset.range n, Polynomial.monomial k (M.charpoly.coeff (k + 1))
  have hsplit : Polynomial.C (M.charpoly.coeff 0) + Polynomial.X * Q = M.charpoly := by
    ext d
    cases d with
    | zero => simp [Q]
    | succ k =>
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, sum_range_poly_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      by_cases hk : k < n
      · simp [hk]
      · have hnot : k ∉ Finset.range n := by simpa using hk
        have hlt : M.charpoly.natDegree < k + 1 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          omega
        simp [hnot, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  let W : Polynomial R := -Polynomial.C (u₀⁻¹ : Rˣ).1 * Q
  have hMW : M * Polynomial.aeval M W = 1 := by
    have heval := congr_arg (Polynomial.aeval M) hsplit
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Matrix.aeval_self_charpoly, ← hu₀] at heval
    have hmul := congr_arg
      (fun X ↦ algebraMap R (Matrix (Fin n) (Fin n) R) (u₀⁻¹ : Rˣ).1 * X) heval
    simp only [mul_add, mul_zero, ← map_mul, Units.inv_mul, map_one] at hmul
    have hW_eq : Polynomial.aeval M W =
        -(algebraMap R (Matrix (Fin n) (Fin n) R) (u₀⁻¹ : Rˣ).1 * Polynomial.aeval M Q) := by
      simp [W]
    rw [hW_eq, mul_neg]
    have hassoc : M * (algebraMap R (Matrix (Fin n) (Fin n) R) (u₀⁻¹ : Rˣ).1 *
        Polynomial.aeval M Q) =
        algebraMap R (Matrix (Fin n) (Fin n) R) (u₀⁻¹ : Rˣ).1 * (M * Polynomial.aeval M Q) := by
      rw [← mul_assoc, (Algebra.commutes (u₀⁻¹ : Rˣ).1 M).symm, mul_assoc]
    rw [hassoc, neg_eq_iff_add_eq_zero]
    simpa [add_comm] using hmul
  refine ⟨W, ?_, hMW⟩
  have hcomm : Commute M (Polynomial.aeval M W) := by
    simpa [Commute, SemiconjBy] using (commute_aeval_pow_self M W 1).symm.eq
  rwa [← hcomm.eq]

end UnivariateTaylor

section OneStepLift

private theorem derivative_mapRingHom {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) (F : Polynomial S) :
    Polynomial.derivative (Polynomial.mapRingHom φ F) =
      Polynomial.mapRingHom φ (Polynomial.derivative F) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, hp, hq, Polynomial.derivative_add, map_add]
  | monomial k a =>
    simp [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.derivative_monomial]

private theorem map_aeval_matrix {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (P : Polynomial S) :
    φ.mapMatrix (Polynomial.aeval A P) =
      Polynomial.aeval (φ.mapMatrix A) (Polynomial.mapRingHom φ P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.aeval_monomial,
      map_mul, map_pow]
    congr 1
    ext u v
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite φ]

private theorem exists_lift_poly {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) (hφ : Function.Surjective φ) (Q₀ : Polynomial R) :
    ∃ Q₁ : Polynomial S, Polynomial.mapRingHom φ Q₁ = Q₀ := by
  induction Q₀ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p₁, hp₁⟩ := hp
    obtain ⟨q₁, hq₁⟩ := hq
    exact ⟨p₁ + q₁, by rw [map_add, hp₁, hq₁]⟩
  | monomial k a =>
    obtain ⟨b, hb⟩ := hφ a
    exact ⟨Polynomial.monomial k b, by simp [Polynomial.coe_mapRingHom, hb]⟩

private theorem aeval_entries_mem_ker_of_coeffs_mem_ker {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (P : Polynomial S)
    (hP : Polynomial.mapRingHom φ P = 0) :
    ∀ u v : Fin n, Polynomial.aeval A P u v ∈ RingHom.ker φ := by
  intro u v
  rw [RingHom.mem_ker]
  have h := congr_fun (congr_fun (map_aeval_matrix φ A P) u) v
  rw [hP, map_zero, Matrix.zero_apply] at h
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h

private theorem mul_eq_zero_of_entries_mem_ker_sq_zero {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) (hker2 : ∀ x ∈ RingHom.ker φ, ∀ y ∈ RingHom.ker φ, x * y = 0)
    {n : ℕ} {M N : Matrix (Fin n) (Fin n) S}
    (hM : ∀ u v, M u v ∈ RingHom.ker φ) (hN : ∀ u v, N u v ∈ RingHom.ker φ) :
    M * N = 0 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  exact hker2 _ (hM u x) _ (hN x v)

/-- **One-step univariate polynomial lifting along a square-zero local-ring surjection**: given a
surjective homomorphism $\varphi : S \to+* R$ of local rings with $(\ker \varphi)^2 = 0$, a cyclic
matrix $A \in \mathrm{M}_n(S)$, a polynomial $F \in S[t]$, and a solution
$B_0 \in \mathrm{M}_n(R)$ to $\varphi(F)(B_0) = \varphi(A)$ with
$\varphi(F)'(B_0) \in \mathrm{GL}_n(R)$, there exists a lift $B_1 \in \mathrm{M}_n(S)$
satisfying $\varphi(B_1) = B_0$, $F(B_1) = A$, and $F'(B_1) \in \mathrm{GL}_n(S)$. -/
theorem exists_univariate_lift_of_ker_sq_eq_bot {S R : Type*} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] (φ : S →+* R) (hφ : Function.Surjective φ)
    (hker2 : ∀ x ∈ RingHom.ker φ, ∀ y ∈ RingHom.ker φ, x * y = 0)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (hA_cyc : IsCyclicMatrix A)
    (F : Polynomial S) (B₀ : Matrix (Fin n) (Fin n) R)
    (hB₀_eq : Polynomial.aeval B₀ (Polynomial.mapRingHom φ F) = φ.mapMatrix A)
    (hB₀_unit : IsUnit (Polynomial.aeval B₀
      (Polynomial.derivative (Polynomial.mapRingHom φ F)))) :
    ∃ B₁ : Matrix (Fin n) (Fin n) S,
      φ.mapMatrix B₁ = B₀ ∧
      Polynomial.aeval B₁ F = A ∧
      IsUnit (Polynomial.aeval B₁ (Polynomial.derivative F)) := by
  have hA₀_cyc : IsCyclicMatrix (φ.mapMatrix A) := (isCyclicMatrix_map_iff φ hφ A).mpr hA_cyc
  have hcomm₀ : φ.mapMatrix A * B₀ = B₀ * φ.mapMatrix A := by
    rw [← hB₀_eq]
    simpa using (commute_aeval_pow_self B₀ (Polynomial.mapRingHom φ F) 1).eq
  obtain ⟨Q₀, hQ₀⟩ := exists_aeval_eq_of_mem_centralizer_of_isCyclic hA₀_cyc hcomm₀
  obtain ⟨Q₁, hQ₁⟩ := exists_lift_poly φ hφ Q₀
  let B_check : Matrix (Fin n) (Fin n) S := Polynomial.aeval A Q₁
  have hB_check_map : φ.mapMatrix B_check = B₀ := by
    dsimp only [B_check]
    rw [map_aeval_matrix, hQ₁, hQ₀]
  let H : Polynomial S := F.comp Q₁ - Polynomial.X
  have hH_bar_mem : Polynomial.mapRingHom φ H ∈ nullIdeal (φ.mapMatrix A) := by
    rw [mem_nullIdeal_iff]
    dsimp only [H]
    rw [map_sub, map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X, ← Polynomial.coe_mapRingHom,
      ← map_aeval_matrix, Polynomial.aeval_comp, Polynomial.aeval_X,
      map_aeval_matrix, hB_check_map, hB₀_eq, sub_self]
  rw [nullIdeal_eq_span_charpoly_of_isCyclic hA₀_cyc, Ideal.mem_span_singleton] at hH_bar_mem
  obtain ⟨U₀, hU₀⟩ := hH_bar_mem
  obtain ⟨U₁, hU₁⟩ := exists_lift_poly φ hφ U₀
  let R_poly : Polynomial S := H - U₁ * A.charpoly
  have hR_map : Polynomial.mapRingHom φ R_poly = 0 := by
    dsimp only [R_poly]
    rw [map_sub, map_mul, hU₁]
    have hchar : Polynomial.mapRingHom φ A.charpoly = (φ.mapMatrix A).charpoly :=
      (A.charpoly_map φ).symm
    rw [hchar, mul_comm U₀, hU₀, sub_self]
  have hR_eval : Polynomial.aeval A R_poly = Polynomial.aeval B_check F - A := by
    dsimp only [R_poly, H, B_check]
    rw [map_sub, map_mul, Matrix.aeval_self_charpoly, mul_zero, sub_zero,
      map_sub, Polynomial.aeval_comp, Polynomial.aeval_X]
  let J : Matrix (Fin n) (Fin n) S := Polynomial.aeval B_check (Polynomial.derivative F)
  have hJ_map : φ.mapMatrix J =
      Polynomial.aeval B₀ (Polynomial.derivative (Polynomial.mapRingHom φ F)) := by
    dsimp only [J]
    rw [map_aeval_matrix, hB_check_map, derivative_mapRingHom]
  have hJ_unit : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det] at hB₀_unit ⊢
    rw [← hJ_map, ← RingHom.map_det] at hB₀_unit
    exact isUnit_of_isUnit_surj_local φ hφ hB₀_unit
  obtain ⟨W, hWJ, hJW⟩ := exists_aeval_inv_of_isUnit hJ_unit
  let V : Matrix (Fin n) (Fin n) S := Polynomial.aeval J W
  let D : Matrix (Fin n) (Fin n) S := -Polynomial.aeval A R_poly * V
  have hJ_eq_aeval : J = Polynomial.aeval A ((Polynomial.derivative F).comp Q₁) := by
    dsimp only [J, B_check]
    rw [Polynomial.aeval_comp]
  have hV_eq_aeval : V = Polynomial.aeval A (W.comp ((Polynomial.derivative F).comp Q₁)) := by
    dsimp only [V]
    rw [hJ_eq_aeval, (Polynomial.aeval_comp A).symm]
  have hD_eq_aeval :
      D = Polynomial.aeval A (-R_poly * W.comp ((Polynomial.derivative F).comp Q₁)) := by
    dsimp only [D]
    rw [map_mul, map_neg, hV_eq_aeval]
  have hcomm_BD : Commute B_check D := by
    dsimp only [B_check]
    rw [hD_eq_aeval]
    exact commute_aeval_aeval A Q₁ _
  have hR_ker : ∀ u v, Polynomial.aeval A R_poly u v ∈ RingHom.ker φ :=
    aeval_entries_mem_ker_of_coeffs_mem_ker φ A R_poly hR_map
  have hD_ker : ∀ u v, D u v ∈ RingHom.ker φ := by
    intro u v
    dsimp only [D]
    simp only [Matrix.mul_apply, Matrix.neg_apply, neg_mul]
    refine Submodule.sum_mem (RingHom.ker φ) fun x _ ↦ ?_
    exact Submodule.neg_mem (RingHom.ker φ) (Ideal.mul_mem_right _ _ (hR_ker u x))
  have hD2 : D * D = 0 := mul_eq_zero_of_entries_mem_ker_sq_zero φ hker2 hD_ker hD_ker
  refine ⟨B_check + D, ?_, ?_, ?_⟩
  · rw [map_add, hB_check_map]
    have hD_map : φ.mapMatrix D = 0 := by
      ext u v
      exact RingHom.mem_ker.mp (hD_ker u v)
    rw [hD_map, add_zero]
  · rw [aeval_add_of_commute_of_sq_eq_zero hcomm_BD hD2 F]
    change Polynomial.aeval B_check F + J * D = A
    have hcomm_JR : Commute J (Polynomial.aeval A R_poly) := by
      rw [hJ_eq_aeval]
      exact commute_aeval_aeval A _ R_poly
    have hJD : J * D = -Polynomial.aeval A R_poly := by
      dsimp only [D, V]
      calc J * (-Polynomial.aeval A R_poly * Polynomial.aeval J W)
          = -((J * Polynomial.aeval A R_poly) * Polynomial.aeval J W) := by
              rw [neg_mul, mul_neg, mul_assoc]
        _ = -((Polynomial.aeval A R_poly * J) * Polynomial.aeval J W) := by rw [hcomm_JR.eq]
        _ = -(Polynomial.aeval A R_poly * (J * Polynomial.aeval J W)) := by rw [mul_assoc]
        _ = -Polynomial.aeval A R_poly := by rw [hJW, mul_one]
    rw [hJD, hR_eval]
    abel
  · have hJ'_map : φ.mapMatrix (Polynomial.aeval (B_check + D) (Polynomial.derivative F)) =
        Polynomial.aeval B₀ (Polynomial.derivative (Polynomial.mapRingHom φ F)) := by
      have hD_map : φ.mapMatrix D = 0 := by
        ext u v
        exact RingHom.mem_ker.mp (hD_ker u v)
      rw [map_aeval_matrix, map_add, hB_check_map, hD_map, add_zero, derivative_mapRingHom]
    rw [Matrix.isUnit_iff_isUnit_det] at hB₀_unit ⊢
    rw [← hJ'_map, ← RingHom.map_det] at hB₀_unit
    exact isUnit_of_isUnit_surj_local φ hφ hB₀_unit

end OneStepLift

section MainUnivariateLifting

/-- **Proposition `prop:hens-root-full` (`arXiv:2602.04576`, Section 2)**: Let $\mathscr{O}_2$ be
the length-two quotient $\widehat{\mathscr{O}} / \mathfrak{m}^2$ with residue field $k$. Let
$A \in \mathrm{M}_n(\mathscr{O}_2)$ be cyclic and $F(t) \in \mathscr{O}_2[t]$ be monic. If
$\widetilde{B} \in \mathrm{M}_n(k)$ satisfies $\overline{F}(\widetilde{B}) = \overline{A}$ and
$\overline{F}'(\widetilde{B}) \in \mathrm{GL}_n(k)$, then there exists
$B \in \mathrm{M}_n(\mathscr{O}_2)$ with $\overline{B} = \widetilde{B}$ and $F(B) = A$. -/
theorem proposition_hens_root_full (O : Type*) [CommRing O] [IsLocalRing O] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (levelRing O 2)) (hA_cyc : IsCyclicMatrix A)
    (F : Polynomial (levelRing O 2)) (_hF_monic : F.Monic)
    (B_tilde : Matrix (Fin n) (Fin n) (ResidueField O))
    (hB_eq : Polynomial.aeval B_tilde (residueLevelPoly O 1 F) = residueLevelMatrix O n 1 A)
    (hB_unit : IsUnit (Polynomial.aeval B_tilde
      (Polynomial.derivative (residueLevelPoly O 1 F)))) :
    ∃ B : Matrix (Fin n) (Fin n) (levelRing O 2),
      residueLevelMatrix O n 1 B = B_tilde ∧
      Polynomial.aeval B F = A ∧
      IsUnit (Polynomial.aeval B (Polynomial.derivative F)) := by
  have hker2 : ∀ x ∈ RingHom.ker (levelToResidue O 1),
      ∀ y ∈ RingHom.ker (levelToResidue O 1), x * y = 0 := by
    intro x hx y hy
    rw [ker_levelToResidue, Ideal.mem_map_iff_of_surjective _ (levelProj_surjective O 2)] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← map_mul, levelProj_apply, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul ha hb
  exact exists_univariate_lift_of_ker_sq_eq_bot (levelToResidue O 1)
    (levelToResidue_surjective O 1) hker2 A hA_cyc F B_tilde hB_eq hB_unit

/-- **Claim 1 (`arXiv:2602.04576`, Section 2)**: For each $i \ge 1$ (indexed by $j \in \mathbb{N}$
with $i = j + 1$), any solution $B_i \in \mathrm{M}_n(\mathscr{O}_i)$ of $F_i(X) = A_i$
satisfying $F_i'(B_i) \in \mathrm{GL}_n(\mathscr{O}_i)$ can be lifted to a solution
$B_{i+1} \in \mathrm{M}_n(\mathscr{O}_{i+1})$ of $F_{i+1}(X) = A_{i+1}$ with
$F_{i+1}'(B_{i+1}) \in \mathrm{GL}_n(\mathscr{O}_{i+1})$. -/
theorem univariate_step_lift (O : Type*) [CommRing O] [IsLocalRing O] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) O) (hA_cyc : IsCyclicMatrix A) (F : Polynomial O)
    (j : ℕ) (B_i : Matrix (Fin n) (Fin n) (levelRing O (j + 1)))
    (hB_eq : Polynomial.aeval B_i (levelPoly O (j + 1) F) = levelMatrix O n (j + 1) A)
    (hB_unit : IsUnit (Polynomial.aeval B_i
      (Polynomial.derivative (levelPoly O (j + 1) F)))) :
    ∃ B_next : Matrix (Fin n) (Fin n) (levelRing O (j + 1 + 1)),
      stepMatrix O n (j + 1) B_next = B_i ∧
      Polynomial.aeval B_next (levelPoly O (j + 1 + 1) F) = levelMatrix O n (j + 1 + 1) A ∧
      IsUnit (Polynomial.aeval B_next (Polynomial.derivative (levelPoly O (j + 1 + 1) F))) := by
  have hker2 : ∀ x ∈ RingHom.ker (levelMap O (j + 1)),
      ∀ y ∈ RingHom.ker (levelMap O (j + 1)), x * y = 0 := by
    intro x hx y hy
    rw [ker_levelMap,
      Ideal.mem_map_iff_of_surjective _ (levelProj_surjective O (j + 1 + 1))] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← map_mul, levelProj_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hle : (maximalIdeal O) ^ (j + 1) * (maximalIdeal O) ^ (j + 1) ≤
        (maximalIdeal O) ^ (j + 1 + 1) := by
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
    exact hle (Ideal.mul_mem_mul ha hb)
  have hA_next_cyc : IsCyclicMatrix (levelMatrix O n (j + 1 + 1) A) :=
    (isCyclicMatrix_levelMatrix_iff O n (j + 1) A).mpr hA_cyc
  have hB_eq' : Polynomial.aeval B_i
      (Polynomial.mapRingHom (levelMap O (j + 1)) (levelPoly O (j + 1 + 1) F)) =
      (levelMap O (j + 1)).mapMatrix (levelMatrix O n (j + 1 + 1) A) := by
    change Polynomial.aeval B_i (stepPoly O (j + 1) (levelPoly O (j + 1 + 1) F)) =
      stepMatrix O n (j + 1) (levelMatrix O n (j + 1 + 1) A)
    rw [stepPoly_levelPoly, stepMatrix_levelMatrix, hB_eq]
  have hB_unit' : IsUnit (Polynomial.aeval B_i (Polynomial.derivative
      (Polynomial.mapRingHom (levelMap O (j + 1)) (levelPoly O (j + 1 + 1) F)))) := by
    change IsUnit (Polynomial.aeval B_i
      (Polynomial.derivative (stepPoly O (j + 1) (levelPoly O (j + 1 + 1) F))))
    rw [stepPoly_levelPoly]
    exact hB_unit
  exact exists_univariate_lift_of_ker_sq_eq_bot (levelMap O (j + 1))
    (levelMap_surjective O (j + 1)) hker2 (levelMatrix O n (j + 1 + 1) A) hA_next_cyc
    (levelPoly O (j + 1 + 1) F) B_i hB_eq' hB_unit'

/-- **Theorem `lift-length two` (`arXiv:2602.04576`, Section 2)**: Let $\widehat{\mathscr{O}}$
be a local principal ideal ring, complete with respect to its unique maximal ideal $\mathfrak{m}$
and having residue field $k$ of characteristic not equal to $2$. Let
$A \in \mathrm{M}_n(\widehat{\mathscr{O}})$ be cyclic and $F \in \widehat{\mathscr{O}}[t]$ be a
monic polynomial. If $\widetilde{B} \in \mathrm{M}_n(k)$ satisfies
$\overline{F}(\widetilde{B}) = \overline{A}$ and
$\overline{F}'(\widetilde{B}) \in \mathrm{GL}_n(k)$, then there exists
$B \in \mathrm{M}_n(\widehat{\mathscr{O}})$ such that $\overline{B} = \widetilde{B}$ and
$F(B) = A$. -/
theorem theorem_lift_univariate (O : Type*) [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (maximalIdeal O) O]
    (_hchar : ringChar (ResidueField O) ≠ 2)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) O) (hA_cyc : IsCyclicMatrix A)
    (F : Polynomial O) (_hF_monic : F.Monic)
    (B_tilde : Matrix (Fin n) (Fin n) (ResidueField O))
    (hB_eq : Polynomial.aeval B_tilde (residuePoly O F) = residueMatrix O n A)
    (hB_unit : IsUnit (Polynomial.aeval B_tilde (Polynomial.derivative (residuePoly O F)))) :
    ∃ B : Matrix (Fin n) (Fin n) O,
      residueMatrix O n B = B_tilde ∧ Polynomial.aeval B F = A := by
  have _ := IsPrincipalIdealRing.principal (maximalIdeal O)
  let e := residueRingEquiv O
  let B₁ : Matrix (Fin n) (Fin n) (levelRing O 1) := e.symm.toRingHom.mapMatrix B_tilde
  have hB₁_map : e.toRingHom.mapMatrix B₁ = B_tilde := by
    ext u v
    exact e.apply_symm_apply (B_tilde u v)
  have hF₁ : Polynomial.mapRingHom e.toRingHom (levelPoly O 1 F) = residuePoly O F := by
    ext d
    rw [levelPoly_def, residuePoly_def, Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom,
      Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_map]
    exact residueRingEquiv_levelProj O (F.coeff d)
  have hA₁ : e.toRingHom.mapMatrix (levelMatrix O n 1 A) = residueMatrix O n A := by
    ext u v
    exact residueRingEquiv_levelProj O (A u v)
  have hB₁_eq : Polynomial.aeval B₁ (levelPoly O 1 F) = levelMatrix O n 1 A := by
    ext u v
    apply e.injective
    have hlhs := congr_fun (congr_fun (map_aeval_matrix e.toRingHom B₁ (levelPoly O 1 F)) u) v
    rw [hB₁_map, hF₁, hB_eq, ← hA₁] at hlhs
    exact hlhs
  have hB₁_unit : IsUnit (Polynomial.aeval B₁ (Polynomial.derivative (levelPoly O 1 F))) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hB_unit ⊢
    have hdet : e (Polynomial.aeval B₁ (Polynomial.derivative (levelPoly O 1 F))).det =
        (Polynomial.aeval B_tilde (Polynomial.derivative (residuePoly O F))).det := by
      have h1 : e.toRingHom (Polynomial.aeval B₁ (Polynomial.derivative (levelPoly O 1 F))).det =
          (e.toRingHom.mapMatrix
            (Polynomial.aeval B₁ (Polynomial.derivative (levelPoly O 1 F)))).det :=
        RingHom.map_det e.toRingHom _
      rw [map_aeval_matrix, hB₁_map, ← derivative_mapRingHom, hF₁] at h1
      exact h1
    rw [← hdet] at hB_unit
    obtain ⟨u, hu⟩ := hB_unit
    exact ⟨Units.map e.symm.toMonoidHom u, by rw [← e.injective.eq_iff]; simp [hu]⟩
  let LiftLevel (j : ℕ) :=
    { M : Matrix (Fin n) (Fin n) (levelRing O (j + 1)) //
      Polynomial.aeval M (levelPoly O (j + 1) F) = levelMatrix O n (j + 1) A ∧
      IsUnit (Polynomial.aeval M (Polynomial.derivative (levelPoly O (j + 1) F))) }
  have hstep : ∀ (j : ℕ) (x : LiftLevel j),
      { y : LiftLevel (j + 1) // stepMatrix O n (j + 1) y.1 = x.1 } := by
    intro j x
    have hex := univariate_step_lift O A hA_cyc F j x.1 x.2.1 x.2.2
    exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, (Classical.choose_spec hex).1⟩
  let seq : ∀ j : ℕ, LiftLevel j :=
    Nat.rec ⟨B₁, hB₁_eq, hB₁_unit⟩ fun j ih ↦ (hstep j ih).1
  have hseq_compat : ∀ j : ℕ, stepMatrix O n (j + 1) (seq (j + 1)).1 = (seq j).1 :=
    fun j ↦ (hstep j (seq j)).2
  let B_compat : CompatibleMatrixSeq O n := ⟨fun j ↦ (seq j).1, hseq_compat⟩
  let B : Matrix (Fin n) (Fin n) O := (matrixProjLimEquiv O n).symm B_compat
  have hB_proj : ∀ j : ℕ, levelMatrix O n (j + 1) B = (seq j).1 := by
    intro j
    have h := congr_arg (fun X : CompatibleMatrixSeq O n ↦ X.1 j)
      ((matrixProjLimEquiv O n).apply_symm_apply B_compat)
    rw [matrixProjLimEquiv_apply] at h
    exact h
  refine ⟨B, ?_, ?_⟩
  · ext u v
    have h0 := congr_fun (congr_fun (hB_proj 0) u) v
    have hres : residue O (B u v) = e (levelProj O 1 (B u v)) :=
      (residueRingEquiv_levelProj O (B u v)).symm
    rw [residueMatrix_apply, hres]
    have h0' : levelProj O 1 (B u v) = B₁ u v := h0
    rw [h0']
    exact e.apply_symm_apply (B_tilde u v)
  · apply (matrixProjLimEquiv O n).injective
    refine CompatibleMatrixSeq.ext O fun j ↦ ?_
    rw [matrixProjLimEquiv_aeval, matrixProjLimEquiv_apply, matrixProjLimEquiv_apply,
      hB_proj j]
    exact (seq j).2.1

end MainUnivariateLifting

end Papers.arxiv_2602_04576
