module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.ThetaInvExpansion

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Laurent Vandermonde Determinants and Elliptic Update Identities

Laurent polynomial Vandermonde determinants (`det_laurent_B`, `det_laurent_C`, `det_laurent_D`),
negative root-of-unity $q$-Pochhammer products, and `ellipticVandermondeD_update_eq` for
Taro Kimura, *Determinantal formulas for Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Real Polynomial

/-- Monic Chebyshev-type polynomial mapping `z + z⁻¹` to `z^d + z^{-d}` (`d ≥ 1`, `1` at `0`). -/
noncomputable def chebPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.X ^ 2 - 2
  | d + 3 => Polynomial.X * chebPoly (d + 2) - chebPoly (d + 1)

/-- `chebPoly d` is monic of degree `d`. -/
lemma chebPoly_monic_and_deg : ∀ d : ℕ, (chebPoly d).Monic ∧ (chebPoly d).natDegree = d
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | 2 => by
    simp only [chebPoly]
    have hx2m : (Polynomial.X ^ 2 : Polynomial ℂ).Monic := Polynomial.monic_X_pow 2
    have hlt : (2 : Polynomial ℂ).natDegree < (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by
      simp
    exact ⟨hx2m.sub_of_left (Polynomial.degree_lt_degree hlt),
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]⟩
  | d + 3 => by
    obtain ⟨hm1, hd1⟩ := chebPoly_monic_and_deg (d + 2)
    obtain ⟨hm0, hd0⟩ := chebPoly_monic_and_deg (d + 1)
    have hxm : (Polynomial.X * chebPoly (d + 2)).Monic := Polynomial.monic_X.mul hm1
    have hxd : (Polynomial.X * chebPoly (d + 2)).natDegree = d + 3 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
      ring
    have hlt : (chebPoly (d + 1)).natDegree < (Polynomial.X * chebPoly (d + 2)).natDegree := by
      omega
    simp only [chebPoly]
    exact ⟨hxm.sub_of_left (Polynomial.degree_lt_degree hlt),
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hxd]⟩

/-- Evaluation of `chebPoly d` at `z + z⁻¹` (`z ≠ 0`). -/
lemma chebPoly_eval {z : ℂ} (hz : z ≠ 0) :
    ∀ d : ℕ, (chebPoly d).eval (z + z⁻¹) = if d = 0 then 1 else z ^ d + z ^ (-(d : ℤ))
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | 2 => by
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, zpow_neg, zpow_natCast]
    field_simp [hz]; ring
  | d + 3 => by
    have h1 : (chebPoly (d + 2)).eval (z + z⁻¹) =
        z ^ (d + 2) + z ^ (-((d + 2 : ℕ) : ℤ)) := by
      simpa using chebPoly_eval hz (d + 2)
    have h0 : (chebPoly (d + 1)).eval (z + z⁻¹) =
        z ^ (d + 1) + z ^ (-((d + 1 : ℕ) : ℤ)) := by
      simpa using chebPoly_eval hz (d + 1)
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h1, h0,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, zpow_neg, zpow_natCast]
    field_simp [hz]; ring

/-- Monic polynomial basis for the type-$B_n$ Laurent Vandermonde determinant. -/
noncomputable def polyB : ℕ → Polynomial ℂ
  | 0 => 1
  | d + 1 => chebPoly (d + 1) + polyB d

/-- `polyB d` is monic of degree `d`. -/
lemma polyB_monic_and_deg : ∀ d : ℕ, (polyB d).Monic ∧ (polyB d).natDegree = d
  | 0 => by simp [polyB]
  | d + 1 => by
    obtain ⟨hmc, hdc⟩ := chebPoly_monic_and_deg (d + 1)
    obtain ⟨hmb, hdb⟩ := polyB_monic_and_deg d
    have hlt : (polyB d).natDegree < (chebPoly (d + 1)).natDegree := by omega
    simp only [polyB]
    exact ⟨hmc.add_of_left (Polynomial.degree_lt_degree hlt),
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdc]⟩

/-- Telescoping evaluation `(1 - z) * polyB d (z + z⁻¹) = z^{-d} - z^{d+1}` for `z ≠ 0`. -/
lemma polyB_eval_mul {z : ℂ} (hz : z ≠ 0) :
    ∀ d : ℕ, (1 - z) * (polyB d).eval (z + z⁻¹) = z ^ (-(d : ℤ)) - z ^ ((d + 1 : ℕ) : ℤ)
  | 0 => by simp [polyB]
  | d + 1 => by
    have ih := polyB_eval_mul hz d
    simp only [polyB, Polynomial.eval_add, mul_add, chebPoly_eval hz (d + 1),
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih, zpow_neg, zpow_natCast]
    field_simp [hz]; ring

/-- Monic polynomial basis for the type-$C_n$ Laurent Vandermonde determinant. -/
noncomputable def polyC : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X
  | d + 2 => chebPoly (d + 2) + polyC d

/-- `polyC d` is monic of degree `d`. -/
lemma polyC_monic_and_deg : ∀ d : ℕ, (polyC d).Monic ∧ (polyC d).natDegree = d
  | 0 => by simp [polyC]
  | 1 => by simp [polyC]
  | d + 2 => by
    obtain ⟨hmc, hdc⟩ := chebPoly_monic_and_deg (d + 2)
    obtain ⟨hmp, hdp⟩ := polyC_monic_and_deg d
    have hlt : (polyC d).natDegree < (chebPoly (d + 2)).natDegree := by omega
    simp only [polyC]
    exact ⟨hmc.add_of_left (Polynomial.degree_lt_degree hlt),
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdc]⟩

/-- Telescoping evaluation `(z⁻¹ - z) * polyC d (z + z⁻¹) = z^{-(d+1)} - z^{d+1}` for `z ≠ 0`. -/
lemma polyC_eval_mul {z : ℂ} (hz : z ≠ 0) :
    ∀ d : ℕ, (z⁻¹ - z) * (polyC d).eval (z + z⁻¹) =
      z ^ (-((d + 1 : ℕ) : ℤ)) - z ^ ((d + 1 : ℕ) : ℤ)
  | 0 => by simp [polyC]
  | 1 => by
    simp only [polyC, Polynomial.eval_X, zpow_neg, zpow_natCast]
    field_simp [hz]; ring
  | d + 2 => by
    have ih := polyC_eval_mul hz d
    simp only [polyC, Polynomial.eval_add, mul_add, chebPoly_eval hz (d + 2),
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, ih, zpow_neg, zpow_natCast]
    field_simp [hz]; ring

/-- Vandermonde determinant of a decreasing-degree family of monic polynomials. -/
lemma det_monic_poly_vandermonde {n : ℕ} (P : ℕ → Polynomial ℂ)
    (hP : ∀ d < n, (P d).Monic ∧ (P d).natDegree = d) (u : Fin n → ℂ) :
    (Matrix.of fun i j : Fin n ↦ (P (n - 1 - j.1)).eval (u i)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) := by
  let U : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j' j : Fin n ↦ (P (n - 1 - j.1)).coeff (n - 1 - j'.1)
  have hU_tri : U.IsLowerTriangular := by
    intro j' j hlt
    have hlt' : j'.1 < j.1 := OrderDual.toDual_lt_toDual.mp hlt
    dsimp only [U]
    rw [Matrix.of_apply]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hj : j.1 < n := j.2
    have hj' : j'.1 < n := j'.2
    rw [(hP _ (by omega)).2]
    omega
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    dsimp only [U]
    rw [Matrix.of_apply]
    have hd := (hP (n - 1 - j.1) (by omega)).2
    have hm := (hP (n - 1 - j.1) (by omega)).1
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd] at hm
    exact hm
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j : Fin n ↦ u i ^ (n - 1 - j.1)
  have hVU : V * U = Matrix.of fun i j : Fin n ↦ (P (n - 1 - j.1)).eval (u i) := by
    ext i j
    dsimp only [V, U]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hd : (P (n - 1 - j.1)).natDegree = n - 1 - j.1 := (hP _ (by omega)).2
    have hlt_n : (P (n - 1 - j.1)).natDegree < n := by omega
    rw [Polynomial.eval_eq_sum_range' hlt_n (u i), ← Fin.sum_univ_eq_sum_range]
    conv_lhs => rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrev_sub : n - 1 - (Fin.revPerm (n := n) r).1 = r.1 := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hr : r.1 < n := r.2
      omega
    rw [hrev_sub]
    ring
  rw [← hVU, Matrix.det_mul, hU_det, mul_one]
  let V₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde u
  have hV_perm : V = V₀.submatrix id (Fin.revPerm (n := n)) := by
    ext i j
    dsimp only [V, V₀]
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
      Matrix.of_apply, Matrix.vandermonde_apply]
    congr 1; omega
  have hdet_perm : (V₀.submatrix id (Fin.revPerm (n := n))).det =
      Equiv.Perm.sign (Fin.revPerm (n := n)) * V₀.det := by
    rw [← Matrix.det_transpose (V₀.submatrix id (Fin.revPerm (n := n))),
      Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  rw [hV_perm, hdet_perm, Matrix.det_vandermonde]
  have hsub_prod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u j - u i)) =
      (∏ i : Fin n, (-1 : ℂ) ^ (Finset.Ioi i).card) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsub : ∀ j ∈ Finset.Ioi i, u j - u i = -(u i - u j) := fun j _ ↦ by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_neg]
  rw [hsub_prod]
  have hcard : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
    have hsum2 : ∀ m : ℕ, 2 * (∑ i : Fin m, (m - 1 - i.1)) = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
          Nat.succ_sub_succ_eq_sub, mul_add]
        cases m with
        | zero => simp
        | succ m' =>
          have hsub : ∀ x : Fin (m' + 1), m' + 1 - (x.1 + 1) = m' + 1 - 1 - x.1 :=
            fun x ↦ by omega
          simp_rw [hsub]
          rw [ih]
          have h1 : m' + 1 - 1 = m' := by omega
          rw [h1]
          ring
    have hcard_i (i : Fin n) : (Finset.Ioi i).card = n - 1 - i.1 := by
      rw [Fin.card_Ioi]
    simp_rw [hcard_i]
    exact Nat.eq_div_of_mul_eq_left (by decide) (by rw [mul_comm, hsum2])
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) := by
    rw [Fin.sign_revPerm, Nat.choose_two_right]
    simp [Int.cast_pow]
  rw [hsign, Finset.prod_pow_eq_pow_sum, hcard, ← mul_assoc, ← pow_add,
    (Even.add_self (n * (n - 1) / 2)).neg_one_pow, one_mul]

/-- Factorization `(a + a⁻¹) - (b + b⁻¹) = a⁻¹ (1 - a / b) (1 - a b)` for `a, b ≠ 0`. -/
lemma sub_add_inv_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + a⁻¹) - (b + b⁻¹) = a⁻¹ * (1 - a / b) * (1 - a * b) := by
  field_simp [ha, hb]; ring

/-- Type-$B_n$ Laurent Vandermonde determinant `det(z_i^{-(n-1-j)} - z_i^{n-j})`. -/
lemma det_laurent_B {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      z i ^ (-((n - 1 - j.1 : ℕ) : ℤ)) - z i ^ ((n - j.1 : ℕ) : ℤ)).det =
      (∏ i : Fin n, (1 - z i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z i)⁻¹ * (1 - z i / z j) * (1 - z i * z j) := by
  have hmat : (Matrix.of fun i j : Fin n ↦
        z i ^ (-((n - 1 - j.1 : ℕ) : ℤ)) - z i ^ ((n - j.1 : ℕ) : ℤ)) =
      Matrix.of fun i j : Fin n ↦
        (1 - z i) * (polyB (n - 1 - j.1)).eval (z i + (z i)⁻¹) := by
    ext i j
    simp only [Matrix.of_apply, polyB_eval_mul (hz i) (n - 1 - j.1)]
    have hj : j.1 < n := j.2
    congr 2; omega
  have hdet := Matrix.det_mul_column (fun i ↦ 1 - z i)
    (Matrix.of fun i j : Fin n ↦ (polyB (n - 1 - j.1)).eval (z i + (z i)⁻¹))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet, det_monic_poly_vandermonde polyB (fun d _ ↦ polyB_monic_and_deg d)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact sub_add_inv_eq (hz i) (hz j)

/-- Type-$C_n$ Laurent Vandermonde determinant `det(z_i^{-(n-j)} - z_i^{n-j})`. -/
lemma det_laurent_C {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      z i ^ (-((n - j.1 : ℕ) : ℤ)) - z i ^ ((n - j.1 : ℕ) : ℤ)).det =
      (∏ i : Fin n, (z i)⁻¹ * (1 - z i ^ 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z i)⁻¹ * (1 - z i / z j) * (1 - z i * z j) := by
  have hmat : (Matrix.of fun i j : Fin n ↦
        z i ^ (-((n - j.1 : ℕ) : ℤ)) - z i ^ ((n - j.1 : ℕ) : ℤ)) =
      Matrix.of fun i j : Fin n ↦
        ((z i)⁻¹ * (1 - z i ^ 2)) * (polyC (n - 1 - j.1)).eval (z i + (z i)⁻¹) := by
    ext i j
    simp only [Matrix.of_apply]
    have h1 : (z i)⁻¹ * (1 - z i ^ 2) = (z i)⁻¹ - z i := by field_simp [hz i]
    rw [h1, polyC_eval_mul (hz i) (n - 1 - j.1)]
    have hj : j.1 < n := j.2
    congr 2 <;> omega
  have hdet := Matrix.det_mul_column (fun i ↦ (z i)⁻¹ * (1 - z i ^ 2))
    (Matrix.of fun i j : Fin n ↦ (polyC (n - 1 - j.1)).eval (z i + (z i)⁻¹))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet, det_monic_poly_vandermonde polyC (fun d _ ↦ polyC_monic_and_deg d)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact sub_add_inv_eq (hz i) (hz j)

/-- Type-$D_n$ Laurent Vandermonde determinant `det(z_i^{-(n-1-j)} + z_i^{n-1-j})`. -/
lemma det_laurent_D {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      z i ^ (-((n - 1 - j.1 : ℕ) : ℤ)) + z i ^ ((n - 1 - j.1 : ℕ) : ℤ)).det =
      2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z i)⁻¹ * (1 - z i / z j) * (1 - z i * z j) := by
  have hmat : (Matrix.of fun i j : Fin n ↦
        z i ^ (-((n - 1 - j.1 : ℕ) : ℤ)) + z i ^ ((n - 1 - j.1 : ℕ) : ℤ)) =
      Matrix.of fun i j : Fin n ↦
        (if j.1 = n - 1 then (2 : ℂ) else 1) *
          (chebPoly (n - 1 - j.1)).eval (z i + (z i)⁻¹) := by
    ext i j
    simp only [Matrix.of_apply, chebPoly_eval (hz i) (n - 1 - j.1)]
    have hj : j.1 < n := j.2
    by_cases hjn : j.1 = n - 1
    · have h0 : n - 1 - j.1 = 0 := by omega
      rw [h0]
      simp [hjn]; norm_num
    · have hne : n - 1 - j.1 ≠ 0 := by omega
      simp [hjn, hne]; ring
  have hdet := Matrix.det_mul_row (fun j : Fin n ↦ if j.1 = n - 1 then (2 : ℂ) else 1)
    (Matrix.of fun i j : Fin n ↦ (chebPoly (n - 1 - j.1)).eval (z i + (z i)⁻¹))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet, det_monic_poly_vandermonde chebPoly (fun d _ ↦ chebPoly_monic_and_deg d)]
  have hprod2 : (∏ j : Fin n, (if j.1 = n - 1 then (2 : ℂ) else 1)) = 2 := by
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if j.1 = n - 1 then (2 : ℂ) else 1) =
          if j = (⟨n - 1, by omega⟩ : Fin n) then (2 : ℂ) else 1 := fun j _ ↦ by
      simp [Fin.ext_iff]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_ite_eq']
    simp
  rw [hprod2]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  exact sub_add_inv_eq (hz i) (hz j)

/-- Odd-root-of-unity product `∏_{r < M} (1 - y e^{π i (2 r + 1) / M}) = 1 + y^M`. -/
lemma prod_fin_one_sub_neg_root_of_unity {M : ℕ} (hM : 1 ≤ M) (y : ℂ) :
    (∏ r : Fin M, (1 - y * cexp (π * I * ((2 * r.1 + 1 : ℕ) : ℂ) / M))) = 1 + y ^ M := by
  have hM₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := cexp (π * I / M)
  have hζ_pow (k : ℕ) : ζ ^ k = cexp (π * I * k / M) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζM : ζ ^ M = -1 := by
    rw [hζ_pow, show π * I * M / M = π * I by field_simp [hM₀], Complex.exp_pi_mul_I]
  have hζ2M : ζ ^ (2 * M) = 1 := by rw [pow_mul', hζM, neg_one_sq]
  have hinj : Function.Injective fun r : Fin M ↦ ζ ^ (2 * r.1 + 1) := by
    intro a b hab
    dsimp only at hab
    rw [hζ_pow, hζ_pow, Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨k, hk⟩ := hab
    have hpiI : π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hint : ((2 * a.1 + 1 : ℕ) : ℤ) - (2 * b.1 + 1 : ℕ) = 2 * k * M := by
      have h1 : (((2 * a.1 + 1 : ℕ) : ℂ) - (2 * b.1 + 1 : ℕ)) / M = 2 * k := by
        apply mul_left_cancel₀ hpiI; linear_combination hk
      have h2 := congrArg (· * (M : ℂ)) h1
      rw [div_mul_cancel₀ _ hM₀] at h2; exact_mod_cast h2
    have ha : (a.1 : ℤ) < M := Nat.cast_lt.mpr a.2
    have hb : (b.1 : ℤ) < M := Nat.cast_lt.mpr b.2
    have ha0 : (0 : ℤ) ≤ a.1 := Nat.cast_nonneg _
    have hb0 : (0 : ℤ) ≤ b.1 := Nat.cast_nonneg _
    have hM0 : (0 : ℤ) < M := Nat.cast_pos.mpr (by omega)
    ext
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have hkM : k * (M : ℤ) ≤ (-1) * (M : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      push_cast at hint
      linarith
    · push_cast at hint
      linarith
    · have hkM : 1 * (M : ℤ) ≤ k * (M : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      push_cast at hint
      linarith
  have hpoly : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ (2 * r.1 + 1)))) =
      Polynomial.X ^ M + 1 := by
    rw [← map_one Polynomial.C, ← sub_neg_eq_add, ← map_neg Polynomial.C]
    have hdvd : (∏ r : Fin M, (Polynomial.X - Polynomial.C (ζ ^ (2 * r.1 + 1)))) ∣
        Polynomial.X ^ M - Polynomial.C (-1 : ℂ) := by
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ (Polynomial.pairwise_coprime_X_sub_C (K := ℂ) hinj) hab) fun r _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, ← pow_mul, mul_comm (2 * r.1 + 1) M, pow_mul,
        hζM, Odd.neg_one_pow ⟨r.1, rfl⟩, sub_self]
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_X_pow_sub_C (R := ℂ) (-1) (by omega : M ≠ 0)) hdvd ?_).symm
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _,
      Polynomial.natDegree_X_pow_sub_C]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, le_refl]
  by_cases hy : y = 0
  · subst hy; simp [zero_pow (by omega : M ≠ 0)]
  · have hev := congrArg (fun p : ℂ[X] ↦ y ^ M * p.eval y⁻¹) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] at hev
    have hl : y ^ M * ∏ r : Fin M, (y⁻¹ - ζ ^ (2 * r.1 + 1)) =
        ∏ r : Fin M, (1 - y * ζ ^ (2 * r.1 + 1)) := by
      rw [show y ^ M = ∏ _r : Fin M, y by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by field_simp [hy]
    rw [hl] at hev
    simp_rw [← hζ_pow]
    rw [hev, inv_pow, mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero M hy), add_comm]

/-- Odd-root-of-unity `q`-Pochhammer product
`∏_{r < M} (q e^{π i (2 r + 1) / M}; q)_∞ = (-q^M; q^M)_∞`. -/
lemma prod_qPochhammerInf_neg_roots_of_unity {q : ℂ} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M) :
    (∏ r : Fin M, TauCeti.qPochhammerInf (q * cexp (π * I * ((2 * r.1 + 1 : ℕ) : ℂ) / M)) q) =
      TauCeti.qPochhammerInf (-q ^ M) (q ^ M) := by
  simp only [TauCeti.qPochhammerInf_def, Finset.prod_mul_distrib]
  have hm := fun r (_ : r ∈ (Finset.univ : Finset (Fin M))) ↦
    TauCeti.multipliable_one_sub_pow_mul hq
      (q * cexp (π * I * ((2 * r.1 + 1 : ℕ) : ℂ) / M))
  rw [tprod_finset_prod_eq _ _ hm]
  congr 1
  · simpa [sub_neg_eq_add] using prod_fin_one_sub_neg_root_of_unity hM q
  · refine tprod_congr fun k ↦ ?_
    have h1 := prod_fin_one_sub_neg_root_of_unity hM (q ^ (k + 2))
    have hpow : (q ^ (k + 2)) ^ M = (q ^ M) ^ (k + 1) * q ^ M := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow] at h1
    have hlhs : (∏ r : Fin M,
          (1 - q ^ (k + 1) * (q * cexp (π * I * ((2 * r.1 + 1 : ℕ) : ℂ) / M)))) =
        1 + (q ^ M) ^ (k + 1) * q ^ M := by
      rw [← h1]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hqpow : q ^ (k + 1) * q = q ^ (k + 2) := by ring
      rw [← mul_assoc, hqpow]
    rw [hlhs]; ring

/-- Quadratic `q`-Pochhammer identity `(u; q)_∞ (-u; q)_∞ = (u^2; q^2)_∞` for `‖q‖ < 1`. -/
lemma qPochhammerInf_mul_neg {q u : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (-u) q =
      TauCeti.qPochhammerInf (u ^ 2) (q ^ 2) := by
  simp only [TauCeti.qPochhammerInf_def]
  have hm1 := TauCeti.multipliable_one_sub_pow_mul hq u
  have hm2 := TauCeti.multipliable_one_sub_pow_mul hq (-u)
  rw [show ((1 - u) * ∏' n : ℕ, (1 - q ^ (n + 1) * u)) *
        ((1 - -u) * ∏' n : ℕ, (1 - q ^ (n + 1) * -u)) =
      ((1 - u) * (1 - -u)) *
        ((∏' n : ℕ, (1 - q ^ (n + 1) * u)) * ∏' n : ℕ, (1 - q ^ (n + 1) * -u)) by ring,
    ← hm1.tprod_mul hm2]
  congr 1
  · ring
  · refine tprod_congr fun n ↦ ?_
    rw [← pow_mul, mul_comm 2 (n + 1), pow_mul]
    ring

/-- Single-coordinate update factorization of `ellipticVandermondeD q (Function.update z k w)`. -/
lemma ellipticVandermondeD_update_eq {n : ℕ} (q : ℂ) (z : Fin n → ℂ) (k : Fin n)
    (w : ℂ) (hw : w ≠ 0) (hz : ∀ m ∈ Finset.univ.erase k, z m ≠ 0) :
    ellipticVandermondeD q (Function.update z k w) =
      (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
        (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
      ((-1 : ℂ) ^ k.1 * w ^ (-((n - 1 : ℕ) : ℤ)) *
        ∏ m ∈ Finset.univ.erase k, thetaQ q (w / z m) * thetaQ q (w * z m)) := by
  simp only [ellipticVandermondeD_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have hgt : (∏ j ∈ Finset.Ioi k,
        w⁻¹ * thetaQ q (w / Function.update z k w j) * thetaQ q (w * Function.update z k w j)) =
      ∏ j ∈ Finset.Ioi k, w⁻¹ * thetaQ q (w / z j) * thetaQ q (w * z j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_gt (Finset.mem_Ioi.mp hj))]
  have hlt : (∏ i ∈ Finset.univ.erase k,
        ∏ j ∈ Finset.Ioi i, (Function.update z k w i)⁻¹ *
          thetaQ q (Function.update z k w i / Function.update z k w j) *
          thetaQ q (Function.update z k w i * Function.update z k w j)) =
      (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
        (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
      ∏ i ∈ Finset.Iio k, (-w⁻¹) * thetaQ q (w / z i) * thetaQ q (w * z i) := by
    have hsplit (i : Fin n) (hi : i ∈ Finset.univ.erase k) :
        (∏ j ∈ Finset.Ioi i, (Function.update z k w i)⁻¹ *
          thetaQ q (Function.update z k w i / Function.update z k w j) *
          thetaQ q (Function.update z k w i * Function.update z k w j)) =
        (∏ j ∈ (Finset.Ioi i).erase k,
          (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
        (if i < k then (-w⁻¹) * thetaQ q (w / z i) * thetaQ q (w * z i) else 1) := by
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      by_cases hlt_ik : i < k
      · rw [← Finset.mul_prod_erase (Finset.Ioi i) _ (Finset.mem_Ioi.mpr hlt_ik),
          Function.update_self, Function.update_of_ne hik, mul_comm]
        simp only [hlt_ik, ↓reduceIte]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · have hinv := thetaQ_inv q (div_ne_zero hw (hz i hi))
          rw [inv_div] at hinv
          rw [hinv, mul_comm (z i) w]
          field_simp [hz i hi, hw]
      · have hk_not : k ∉ Finset.Ioi i := fun h ↦ hlt_ik (Finset.mem_Ioi.mp h)
        rw [Finset.erase_eq_of_notMem hk_not]
        simp only [hlt_ik, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hk_not (h ▸ hj)
        rw [Function.update_of_ne hjk, Function.update_of_ne hik]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    congr 1
    have hsub : Finset.Iio k ⊆ Finset.univ.erase k := fun i hi ↦
      Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ _⟩
    rw [← Finset.prod_subset hsub (fun i _ hni ↦ by simp [Finset.mem_Iio.not.mp hni])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_Iio.mp hi]
  rw [hgt, hlt]
  have hunion : Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.Iio k) (Finset.Ioi k) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have h1 : (∏ i ∈ Finset.Iio k, (-w⁻¹) * thetaQ q (w / z i) * thetaQ q (w * z i)) =
      (-1 : ℂ) ^ k.1 * w⁻¹ ^ k.1 *
        ∏ i ∈ Finset.Iio k, thetaQ q (w / z i) * thetaQ q (w * z i) := by
    have hrew : (∏ i ∈ Finset.Iio k, (-w⁻¹) * thetaQ q (w / z i) * thetaQ q (w * z i)) =
        ∏ i ∈ Finset.Iio k, ((-1 : ℂ) * w⁻¹) * (thetaQ q (w / z i) * thetaQ q (w * z i)) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio, mul_pow]
  have h2 : (∏ j ∈ Finset.Ioi k, w⁻¹ * thetaQ q (w / z j) * thetaQ q (w * z j)) =
      w⁻¹ ^ (n - 1 - k.1) *
        ∏ j ∈ Finset.Ioi k, thetaQ q (w / z j) * thetaQ q (w * z j) := by
    have hrew : (∏ j ∈ Finset.Ioi k, w⁻¹ * thetaQ q (w / z j) * thetaQ q (w * z j)) =
        ∏ j ∈ Finset.Ioi k, w⁻¹ * (thetaQ q (w / z j) * thetaQ q (w * z j)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi]
  rw [h1, h2, zpow_neg, zpow_natCast, inv_pow]
  have hprod_split :
      (∏ m ∈ Finset.univ.erase k, thetaQ q (w / z m) * thetaQ q (w * z m)) =
        (∏ i ∈ Finset.Iio k, thetaQ q (w / z i) * thetaQ q (w * z i)) *
          ∏ j ∈ Finset.Ioi k, thetaQ q (w / z j) * thetaQ q (w * z j) := by
    rw [hunion, Finset.prod_union hdisj]
  have hk_sum : k.1 + (n - 1 - k.1) = n - 1 := by omega
  have hpow_eq : w⁻¹ ^ k.1 * w⁻¹ ^ (n - 1 - k.1) = w⁻¹ ^ (n - 1) := by
    rw [← pow_add, hk_sum]
  rw [hprod_split]
  linear_combination
    ((∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
        (z i)⁻¹ * thetaQ q (z i / z j) * thetaQ q (z i * z j)) *
      (-1 : ℂ) ^ k.1 *
      ((∏ i ∈ Finset.Iio k, thetaQ q (w / z i) * thetaQ q (w * z i)) *
        ∏ j ∈ Finset.Ioi k, thetaQ q (w / z j) * thetaQ q (w * z j))) * hpow_eq



end Papers.arxiv_2603_12438
