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

public import Papers.arxiv_2602_04576.UnivariateLifting
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Multivariable Matrix Polynomial Lifting and Word-Map Corollary

This module formalizes the multivariable matrix polynomial lifting theorem and the positive
word-map corollary from Section 2 of `sec-res.tex`
(`arXiv:2602.04576`):

- `evalMvMatrix_add_of_mul_eq_zero`: first-order multivariable matrix Taylor expansion
  $F(\mathbf{B} + \mathbf{D}) = F(\mathbf{B}) +
  \sum_{i=1}^m \frac{\partial F}{\partial x_i}(\mathbf{B}) D_i$
  when $\mathbf{D}$ commutes with $\mathbf{B}$ and $D_i D_j = 0$.
- `theorem_lift_multivariate`: Theorem `thm:n-var` lifting pairwise commuting solutions
  $(\widetilde{B}_1, \dots, \widetilde{B}_m) \in \mathrm{M}_n(k)^m$ of
  $\overline{F}(\widetilde{\mathbf{B}}) = \overline{A}$ to pairwise commuting solutions
  $(B_1, \dots, B_m) \in \mathrm{M}_n(\widehat{\mathscr{O}})^m$ of $F(\mathbf{B}) = A$, handling
  both Case I ($p \nmid r$) and Case II ($p \mid r$, $p \neq 2$).
- `corollary_positive_word_lift`: Section 2 Remark on lifting pairwise commuting solutions of
  positive group word equations $\widetilde{w}(x_1, \dots, x_r) = \overline{A}$ in
  $\mathrm{GL}_n(k)$ to $\mathrm{GL}_n(\widehat{\mathscr{O}})$.

## Source correspondence

- `sec-res.tex` (Section 2, lines 277–319, 348–357):
  Theorem `thm:n-var` and Remark (word problems on groups).
-/

@[expose] public section

namespace Papers.arxiv_2602_04576

open Polynomial MvPolynomial IsLocalRing

section MultivariateTaylor

private theorem commute_aeval_pow_mv {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : Polynomial R) (k : ℕ) :
    Commute (Polynomial.aeval A P) (A ^ k) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((Commute.refl A).pow_pow d k).smul_left a

private theorem commute_aeval_mv {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P Q : Polynomial R) :
    Commute (Polynomial.aeval A P) (Polynomial.aeval A Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (commute_aeval_pow_mv A P d).smul_right a

private theorem pow_add_of_commute_sq_zero {R : Type*} [CommRing R] {n : ℕ}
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

private theorem list_prod_add_of_mul_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    {B D : Fin m → Matrix (Fin n) (Fin n) R}
    (hcomm_BD : ∀ i j : Fin m, Commute (B i) (D j))
    (hDD : ∀ i j : Fin m, D i * D j = 0)
    (d : Fin m →₀ ℕ) :
    ∀ (l : List (Fin m)), l.Nodup →
      (l.map fun i ↦ (B i + D i) ^ d i).prod =
        (l.map fun i ↦ B i ^ d i).prod +
          ∑ i ∈ l.toFinset, (d i : R) •
            ((l.map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D i)
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    have ih := list_prod_add_of_mul_eq_zero hcomm_BD hDD d l hl.2
    rw [List.map_cons, List.prod_cons, ih,
      pow_add_of_commute_sq_zero (hcomm_BD a a) (hDD a a) (d a),
      add_mul, mul_add, mul_add]
    have ha_not_mem : a ∉ l.toFinset := List.mem_toFinset.not.mpr hl.1
    rw [List.toFinset_cons, Finset.sum_insert ha_not_mem]
    have hterm_a : ((d a : R) • (B a ^ (d a - 1) * D a)) * (l.map fun i ↦ B i ^ d i).prod =
        (d a : R) •
          (((a :: l).map fun j ↦ B j ^ Function.update d a (d a - 1) j).prod * D a) := by
      have hcomm_prod : D a * (l.map fun i ↦ B i ^ d i).prod =
          (l.map fun i ↦ B i ^ d i).prod * D a := by
        refine (Commute.list_prod_right _ (D a) fun x hx ↦ ?_).eq
        rw [List.mem_map] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact ((hcomm_BD j a).pow_left (d j)).symm
      have hmap_l : (l.map fun j ↦ B j ^ Function.update d a (d a - 1) j).prod =
          (l.map fun j ↦ B j ^ d j).prod := by
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ hl.1 (h ▸ hj)
        simp [Function.update_of_ne hja]
      rw [List.map_cons, List.prod_cons, hmap_l, Function.update_self]
      calc ((d a : R) • (B a ^ (d a - 1) * D a)) * (l.map fun i ↦ B i ^ d i).prod
          = (d a : R) • (B a ^ (d a - 1) * (D a * (l.map fun i ↦ B i ^ d i).prod)) := by
              rw [smul_mul_assoc, mul_assoc]
        _ = (d a : R) • (B a ^ (d a - 1) * ((l.map fun i ↦ B i ^ d i).prod * D a)) := by
              rw [hcomm_prod]
        _ = (d a : R) • (B a ^ (d a - 1) * (l.map fun i ↦ B i ^ d i).prod * D a) := by
              rw [mul_assoc]
    have hterm_cross : ((d a : R) • (B a ^ (d a - 1) * D a)) *
        (∑ i ∈ l.toFinset, (d i : R) •
          ((l.map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D i)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hcomm_prod : D a * (l.map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod =
          (l.map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D a := by
        refine (Commute.list_prod_right _ (D a) fun x hx ↦ ?_).eq
        rw [List.mem_map] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact ((hcomm_BD j a).pow_left _).symm
      rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc (D a), hcomm_prod,
        mul_assoc _ (D a), hDD a i, mul_zero, mul_zero, smul_zero, smul_zero]
    have hterm_l : B a ^ d a * (∑ i ∈ l.toFinset, (d i : R) •
        ((l.map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D i)) =
        ∑ i ∈ l.toFinset, (d i : R) •
          (((a :: l).map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha_not_mem (h ▸ hi)
      rw [mul_smul_comm, List.map_cons, List.prod_cons, ← mul_assoc, Function.update_of_ne hai]
    rw [List.map_cons, List.prod_cons, hterm_a, hterm_cross, hterm_l, add_zero]
    abel

private theorem matrixMonomial_add_of_mul_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    {B D : Fin m → Matrix (Fin n) (Fin n) R}
    (hcomm_BD : ∀ i j : Fin m, Commute (B i) (D j))
    (hDD : ∀ i j : Fin m, D i * D j = 0)
    (d : Fin m →₀ ℕ) :
    matrixMonomial (fun i ↦ B i + D i) d =
      matrixMonomial B d +
        ∑ i : Fin m, (d i : R) •
          (((List.finRange m).map fun j ↦ B j ^ Function.update d i (d i - 1) j).prod * D i) := by
  have h := list_prod_add_of_mul_eq_zero hcomm_BD hDD d (List.finRange m) (List.nodup_finRange m)
  have hfin : (List.finRange m).toFinset = Finset.univ := by
    ext x
    simp
  rw [hfin] at h
  exact h

/-- First-order multivariable matrix Taylor expansion
$F(\mathbf{B} + \mathbf{D}) = F(\mathbf{B}) +
\sum_{i=1}^m \frac{\partial F}{\partial x_i}(\mathbf{B}) D_i$
when $\mathbf{D}$ commutes with $\mathbf{B}$ and $D_i D_j = 0$ for all $i, j$. -/
theorem evalMvMatrix_add_of_mul_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    {B D : Fin m → Matrix (Fin n) (Fin n) R}
    (hcomm_BD : ∀ i j : Fin m, Commute (B i) (D j))
    (hDD : ∀ i j : Fin m, D i * D j = 0)
    (F : MvPolynomial (Fin m) R) :
    evalMvMatrix (fun i ↦ B i + D i) F =
      evalMvMatrix B F +
        ∑ i : Fin m, evalMvMatrix B (MvPolynomial.pderiv i F) * D i := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalMvMatrix_add, map_add, add_mul, Finset.sum_add_distrib, hp, hq]
    abel
  | monomial d a =>
    rw [evalMvMatrix_def, MvPolynomial.support_monomial]
    split_ifs with ha
    · subst ha
      simp [MvPolynomial.pderiv]
    · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte]
      rw [matrixMonomial_add_of_mul_eq_zero hcomm_BD hDD d, smul_add, evalMvMatrix_def,
        MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        Finset.sum_singleton, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.pderiv_monomial, evalMvMatrix_def, MvPolynomial.support_monomial]
      split_ifs with hdi
      · rw [← smul_assoc, smul_eq_mul, hdi, zero_smul]
        simp
      · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
          smul_mul_assoc, smul_smul]
        congr 2
        rw [matrixMonomial_def]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp
        · simp [Finsupp.tsub_apply, hji]

end MultivariateTaylor

section MultivariableOneStep

private theorem pderiv_map {S R : Type*} [CommRing S] [CommRing R] (φ : S →+* R)
    {m : ℕ} (i : Fin m) (F : MvPolynomial (Fin m) S) :
    MvPolynomial.pderiv i (MvPolynomial.map φ F) =
      MvPolynomial.map φ (MvPolynomial.pderiv i F) := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial d a =>
    simp [MvPolynomial.map_monomial, MvPolynomial.pderiv_monomial]

private theorem commute_evalMvMatrix_of_commute {R : Type*} [CommRing R] {m n : ℕ}
    {B : Fin m → Matrix (Fin n) (Fin n) R}
    (hcomm : ∀ j k : Fin m, Commute (B j) (B k))
    (G : MvPolynomial (Fin m) R) (i : Fin m) :
    Commute (evalMvMatrix B G) (B i) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [evalMvMatrix_add]
    exact hp.add_left hq
  | monomial d a =>
    rw [evalMvMatrix_def, MvPolynomial.support_monomial]
    split_ifs with ha
    · subst ha; simp
    · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte]
      refine Commute.smul_left ?_ a
      rw [matrixMonomial_def]
      refine Commute.list_prod_left _ (B i) fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact (hcomm j i).pow_left (d j)

private noncomputable def mvSubstPoly {R : Type*} [CommRing R] {m : ℕ}
    (Q : Fin m → Polynomial R) : MvPolynomial (Fin m) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C Q

private theorem aeval_mvSubstPoly {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (Q : Fin m → Polynomial R)
    (F : MvPolynomial (Fin m) R) :
    Polynomial.aeval A (mvSubstPoly Q F) =
      evalMvMatrix (fun i ↦ Polynomial.aeval A (Q i)) F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, evalMvMatrix_add, hp, hq]
  | monomial d a =>
    rw [mvSubstPoly, MvPolynomial.eval₂Hom_monomial, map_mul, Polynomial.aeval_C,
      evalMvMatrix_def, MvPolynomial.support_monomial]
    split_ifs with ha
    · subst ha; simp
    · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      congr 1
      have hprod_eq : (d.prod fun i k ↦ Q i ^ k) =
          ((List.finRange m).map fun i ↦ Q i ^ d i).prod := by
        rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ fun _ _ ↦ pow_zero _]
        have hfin : (List.finRange m).toFinset = Finset.univ := by
          ext x; simp
        rw [← hfin]
        have hlist : ∀ (l : List (Fin m)), l.Nodup →
            ∏ i ∈ l.toFinset, Q i ^ d i = (l.map fun i ↦ Q i ^ d i).prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x l ih =>
            intro hl
            rw [List.nodup_cons] at hl
            rw [List.toFinset_cons, Finset.prod_insert (List.mem_toFinset.not.mpr hl.1),
              List.map_cons, List.prod_cons, ih hl.2]
        exact hlist (List.finRange m) (List.nodup_finRange m)
      rw [hprod_eq]
      have haux : ∀ l : List (Fin m),
          Polynomial.aeval A (l.map fun i ↦ Q i ^ d i).prod =
            (l.map fun i ↦ Polynomial.aeval A (Q i) ^ d i).prod := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih => simp [map_mul, map_pow, ih]
      exact haux (List.finRange m)

private theorem exists_lift_poly_mv {S R : Type*} [CommRing S] [CommRing R]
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

private theorem map_aeval_matrix_mv {S R : Type*} [CommRing S] [CommRing R]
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

private theorem exists_unit_denominators_of_char_ne_two {S k : Type*} [CommRing S]
    [IsLocalRing S] [Field k] (ψ : S →+* k) (hψ : Function.Surjective ψ)
    (hchar : ringChar k ≠ 2) {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ∃ u_denom : Fin m → Sˣ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r),
        ((u_denom i)⁻¹ : Sˣ).1 = 1 := by
  have h2_ne : (2 : k) ≠ 0 := by
    intro h20
    have hdvd : ringChar k ∣ 2 := (CharP.cast_eq_zero_iff k (ringChar k) 2).mp h20
    have hpos : 0 < ringChar k := by
      by_contra h0
      have h0' : ringChar k = 0 := by omega
      rw [h0'] at hdvd
      omega
    have hne1 : ringChar k ≠ 1 := CharP.char_ne_one k (ringChar k)
    have hle : ringChar k ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2_unit : IsUnit (2 : S) := by
    have h2ψ : ψ (2 : S) = (2 : k) := map_natCast ψ 2
    exact isUnit_of_isUnit_surj_local ψ hψ (by rw [h2ψ]; exact Ne.isUnit h2_ne)
  obtain ⟨u₂, hu₂⟩ := h2_unit
  by_cases hp_dvd : ringChar k ∣ r
  · have hr_zero_k : (r : k) = 0 := (CharP.cast_eq_zero_iff k (ringChar k) r).mpr hp_dvd
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1' : r = 1 := by omega
      subst hr1'
      exact CharP.char_ne_one k (ringChar k) (Nat.dvd_one.mp hp_dvd)
    have h2r1_ne_k : ((2 * (r - 1) : ℕ) : k) ≠ 0 := by
      have hcast : ((2 * (r - 1) : ℕ) : k) = (2 : k) * ((r : k) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast, hr_zero_k]
      intro h0
      rcases mul_eq_zero.mp h0 with h2 | hm1
      · exact h2_ne h2
      · have hm1' : (-1 : k) = 0 := by simp at hm1
        exact neg_ne_zero.mpr one_ne_zero hm1'
    have h2r1_unit : IsUnit ((2 * (r - 1) : ℕ) : S) := by
      have hψeq : ψ ((2 * (r - 1) : ℕ) : S) = ((2 * (r - 1) : ℕ) : k) := map_natCast ψ _
      exact isUnit_of_isUnit_surj_local ψ hψ (by rw [hψeq]; exact Ne.isUnit h2r1_ne_k)
    obtain ⟨u₂r₁, hu₂r₁⟩ := h2r1_unit
    refine ⟨fun i ↦ if i.1 < r - 1 then u₂r₁ else u₂, ?_⟩
    let s₁ := Finset.univ.filter (fun i : Fin m ↦ i.1 < r - 1)
    let s₂ := Finset.univ.filter (fun i : Fin m ↦ i.1 = r - 1)
    have hunion : Finset.univ.filter (fun i : Fin m ↦ i.1 < r) = s₁ ∪ s₂ := by
      ext i
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hs₁_sum : ∑ i ∈ s₁, (((if i.1 < r - 1 then u₂r₁ else u₂)⁻¹ : Sˣ).1) =
        ((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1 := by
      have hcongr : ∀ i ∈ s₁, (((if i.1 < r - 1 then u₂r₁ else u₂)⁻¹ : Sˣ).1) =
          (u₂r₁⁻¹ : Sˣ).1 := by
        intro i hi
        have hlt : i.1 < r - 1 := (Finset.mem_filter.mp hi).2
        simp [hlt]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : s₁.card = r - 1 := by
        have hbij : s₁ = (Finset.range (r - 1)).attachFin (fun x hx ↦ by
            simp only [Finset.mem_range] at hx; omega) := by
          ext ⟨x, hx⟩
          simp [s₁]
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      rw [hcard]
    have hs₂_sum : ∑ i ∈ s₂, (((if i.1 < r - 1 then u₂r₁ else u₂)⁻¹ : Sˣ).1) =
        (u₂⁻¹ : Sˣ).1 := by
      have hcongr : ∀ i ∈ s₂, (((if i.1 < r - 1 then u₂r₁ else u₂)⁻¹ : Sˣ).1) =
          (u₂⁻¹ : Sˣ).1 := by
        intro i hi
        have heq : i.1 = r - 1 := (Finset.mem_filter.mp hi).2
        simp [heq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : s₂.card = 1 := by
        have heq : s₂ = {⟨r - 1, by omega⟩} := by
          ext ⟨x, hx⟩
          simp [s₂, Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      rw [hcard, Nat.cast_one, one_mul]
    rw [hs₁_sum, hs₂_sum]
    have hhalf : ((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1 = (u₂⁻¹ : Sˣ).1 := by
      have h2eq : (u₂ : S) * (((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1) = 1 := by
        calc (u₂ : S) * (((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1)
            = ((2 : S) * ((r - 1 : ℕ) : S)) * (u₂r₁⁻¹ : Sˣ).1 := by rw [hu₂, mul_assoc]
          _ = ((2 * (r - 1) : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1 := by rw [Nat.cast_mul, Nat.cast_ofNat]
          _ = (u₂r₁ : S) * (u₂r₁⁻¹ : Sˣ).1 := by rw [hu₂r₁]
          _ = 1 := Units.mul_inv u₂r₁
      calc ((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1
          = ((u₂⁻¹ : Sˣ).1 * (u₂ : S)) * (((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1) := by
              rw [Units.inv_mul, one_mul]
        _ = (u₂⁻¹ : Sˣ).1 * ((u₂ : S) * (((r - 1 : ℕ) : S) * (u₂r₁⁻¹ : Sˣ).1)) := by
              rw [mul_assoc]
        _ = (u₂⁻¹ : Sˣ).1 := by rw [h2eq, mul_one]
    rw [hhalf, ← two_mul, ← hu₂, Units.mul_inv]
  · have hr_ne_k : (r : k) ≠ 0 := by
      intro hr0
      exact hp_dvd ((CharP.cast_eq_zero_iff k (ringChar k) r).mp hr0)
    have hr_unit : IsUnit (r : S) := by
      have hrψ : ψ (r : S) = (r : k) := map_natCast ψ r
      exact isUnit_of_isUnit_surj_local ψ hψ (by rw [hrψ]; exact Ne.isUnit hr_ne_k)
    obtain ⟨u_r, hu_r⟩ := hr_unit
    refine ⟨fun _ ↦ u_r, ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)).card = r := by
      have hbij : Finset.univ.filter (fun i : Fin m ↦ i.1 < r) =
          (Finset.range r).attachFin (fun x hx ↦ by
            simp only [Finset.mem_range] at hx; omega) := by
        ext ⟨x, hx⟩
        simp
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    rw [hcard, ← hu_r, Units.mul_inv]

/-- **One-step multivariable polynomial lifting along a square-zero local-ring surjection**: given a
surjective homomorphism $\varphi : S \to+* R$ of local rings with $(\ker \varphi)^2 = 0$, a cyclic
matrix $A \in \mathrm{M}_n(S)$, a polynomial $F \in S[x_1, \dots, x_m]$, and a pairwise commuting
tuple $\mathbf{B}_0 = (B_{0,1}, \dots, B_{0,m}) \in \mathrm{M}_n(R)^m$ solving
$\varphi(F)(\mathbf{B}_0) = \varphi(A)$ whose first $r$ partial derivatives at $\mathbf{B}_0$
lie in $\mathrm{GL}_n(R)$ (with $1 \le r \le m$ and $\mathrm{char}(k) \neq 2$), there exists
a pairwise commuting lift $\mathbf{B}_1 \in \mathrm{M}_n(S)^m$ satisfying
$\varphi(B_{1,i}) = B_{0,i}$ and $F(\mathbf{B}_1) = A$. -/
theorem exists_multivariate_lift_of_ker_sq_eq_bot {S R k : Type*} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] [Field k] (φ : S →+* R) (hφ : Function.Surjective φ)
    (hker2 : ∀ x ∈ RingHom.ker φ, ∀ y ∈ RingHom.ker φ, x * y = 0)
    (ψ : S →+* k) (hψ : Function.Surjective ψ) (hchar : ringChar k ≠ 2)
    {m n r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (A : Matrix (Fin n) (Fin n) S) (hA_cyc : IsCyclicMatrix A)
    (F : MvPolynomial (Fin m) S)
    (B₀ : Fin m → Matrix (Fin n) (Fin n) R)
    (hcomm₀ : ∀ i j : Fin m, Commute (B₀ i) (B₀ j))
    (hB₀_eq : evalMvMatrix B₀ (MvPolynomial.map φ F) = φ.mapMatrix A)
    (hB₀_unit : ∀ i : Fin m, i.1 < r →
      IsUnit (evalMvMatrix B₀ (MvPolynomial.pderiv i (MvPolynomial.map φ F)))) :
    ∃ B₁ : Fin m → Matrix (Fin n) (Fin n) S,
      (∀ i : Fin m, φ.mapMatrix (B₁ i) = B₀ i) ∧
      (∀ i j : Fin m, Commute (B₁ i) (B₁ j)) ∧
      evalMvMatrix B₁ F = A := by
  have hA₀_cyc : IsCyclicMatrix (φ.mapMatrix A) :=
    (isCyclicMatrix_map_iff φ hφ A).mpr hA_cyc
  have hcomm_A₀ : ∀ i : Fin m, φ.mapMatrix A * B₀ i = B₀ i * φ.mapMatrix A := by
    intro i
    rw [← hB₀_eq]
    exact (commute_evalMvMatrix_of_commute hcomm₀ (MvPolynomial.map φ F) i).eq
  choose Q₀ hQ₀ using fun i : Fin m ↦
    exists_aeval_eq_of_mem_centralizer_of_isCyclic hA₀_cyc (hcomm_A₀ i)
  choose Q₁ hQ₁ using fun i : Fin m ↦ exists_lift_poly_mv φ hφ (Q₀ i)
  let B_check : Fin m → Matrix (Fin n) (Fin n) S := fun i ↦ Polynomial.aeval A (Q₁ i)
  have hB_check_map : ∀ i : Fin m, φ.mapMatrix (B_check i) = B₀ i := by
    intro i
    dsimp only [B_check]
    rw [map_aeval_matrix_mv, hQ₁ i, hQ₀ i]
  let H : Polynomial S := mvSubstPoly Q₁ F - Polynomial.X
  have hH_eval : Polynomial.aeval A H = evalMvMatrix B_check F - A := by
    dsimp only [H, B_check]
    rw [map_sub, aeval_mvSubstPoly, Polynomial.aeval_X]
  have hH_bar_mem : Polynomial.mapRingHom φ H ∈ nullIdeal (φ.mapMatrix A) := by
    rw [mem_nullIdeal_iff, ← map_aeval_matrix_mv, hH_eval, map_sub]
    have hmap_eval : φ.mapMatrix (evalMvMatrix B_check F) =
        evalMvMatrix B₀ (MvPolynomial.map φ F) := by
      clear H hH_eval hB₀_eq hB₀_unit
      classical
      induction F using MvPolynomial.induction_on' with
      | add p q hp hq => rw [evalMvMatrix_add, map_add, hp, hq, map_add, evalMvMatrix_add]
      | monomial d a =>
        rw [evalMvMatrix_def, MvPolynomial.support_monomial]
        split_ifs with ha
        · subst ha; simp
        · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
            MvPolynomial.map_monomial]
          have hmon : evalMvMatrix B₀ (MvPolynomial.monomial d (φ a)) =
              φ a • matrixMonomial B₀ d := by
            rw [evalMvMatrix_def, MvPolynomial.support_monomial]
            split_ifs with hφa
            · simp [hφa]
            · simp
          rw [hmon]
          ext u v
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            smul_eq_mul, map_mul]
          congr 1
          have hprod : φ.mapMatrix (matrixMonomial B_check d) = matrixMonomial B₀ d := by
            have haux : ∀ l : List (Fin m),
                φ.mapMatrix ((l.map fun i ↦ B_check i ^ d i).prod) =
                  (l.map fun i ↦ B₀ i ^ d i).prod := by
              intro l
              induction l with
              | nil => simp
              | cons x l ih =>
                simp only [List.map_cons, List.prod_cons, map_mul, map_pow, hB_check_map x, ih]
            exact haux (List.finRange m)
          exact congr_fun (congr_fun hprod u) v
    rw [hmap_eval, hB₀_eq, sub_self]
  rw [nullIdeal_eq_span_charpoly_of_isCyclic hA₀_cyc, Ideal.mem_span_singleton] at hH_bar_mem
  obtain ⟨U₀, hU₀⟩ := hH_bar_mem
  obtain ⟨U₁, hU₁⟩ := exists_lift_poly_mv φ hφ U₀
  let R_poly : Polynomial S := H - U₁ * A.charpoly
  have hR_map : Polynomial.mapRingHom φ R_poly = 0 := by
    dsimp only [R_poly]
    rw [map_sub, map_mul, hU₁]
    have hchar : Polynomial.mapRingHom φ A.charpoly = (φ.mapMatrix A).charpoly :=
      (A.charpoly_map φ).symm
    rw [hchar, mul_comm U₀, hU₀, sub_self]
  have hR_eval : Polynomial.aeval A R_poly = evalMvMatrix B_check F - A := by
    dsimp only [R_poly]
    rw [map_sub, map_mul, Matrix.aeval_self_charpoly, mul_zero, sub_zero, hH_eval]
  obtain ⟨u_denom, hu_denom⟩ := exists_unit_denominators_of_char_ne_two ψ hψ hchar hr1 hrm
  let J : Fin m → Matrix (Fin n) (Fin n) S :=
    fun i ↦ evalMvMatrix B_check (MvPolynomial.pderiv i F)
  have hJ_eq_aeval : ∀ i : Fin m,
      J i = Polynomial.aeval A (mvSubstPoly Q₁ (MvPolynomial.pderiv i F)) := by
    intro i
    dsimp only [J, B_check]
    rw [aeval_mvSubstPoly]
  have hJ_unit : ∀ i : Fin m, i.1 < r → IsUnit (J i) := by
    intro i hi
    have hJi_map : φ.mapMatrix (J i) =
        evalMvMatrix B₀ (MvPolynomial.pderiv i (MvPolynomial.map φ F)) := by
      dsimp only [J]
      classical
      rw [pderiv_map]
      induction (MvPolynomial.pderiv i F) using MvPolynomial.induction_on' with
      | add p q hp hq => rw [evalMvMatrix_add, map_add, hp, hq, map_add, evalMvMatrix_add]
      | monomial d a =>
        rw [evalMvMatrix_def, MvPolynomial.support_monomial]
        split_ifs with ha
        · subst ha; simp
        · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
            MvPolynomial.map_monomial]
          have hmon : evalMvMatrix B₀ (MvPolynomial.monomial d (φ a)) =
              φ a • matrixMonomial B₀ d := by
            rw [evalMvMatrix_def, MvPolynomial.support_monomial]
            split_ifs with hφa
            · simp [hφa]
            · simp
          rw [hmon]
          ext u v
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            smul_eq_mul, map_mul]
          congr 1
          have hprod : φ.mapMatrix (matrixMonomial B_check d) = matrixMonomial B₀ d := by
            have haux : ∀ l : List (Fin m),
                φ.mapMatrix ((l.map fun j ↦ B_check j ^ d j).prod) =
                  (l.map fun j ↦ B₀ j ^ d j).prod := by
              intro l
              induction l with
              | nil => simp
              | cons x l ih =>
                simp only [List.map_cons, List.prod_cons, map_mul, map_pow, hB_check_map x, ih]
            exact haux (List.finRange m)
          exact congr_fun (congr_fun hprod u) v
    have hunit_bar := hB₀_unit i hi
    rw [Matrix.isUnit_iff_isUnit_det] at hunit_bar ⊢
    rw [← hJi_map, ← RingHom.map_det] at hunit_bar
    exact isUnit_of_isUnit_surj_local φ hφ hunit_bar
  choose W hWJ hJW using fun (i : {i : Fin m // i.1 < r}) ↦
    exists_aeval_inv_of_isUnit (hJ_unit i.1 i.2)
  let D_poly : Fin m → Polynomial S := fun i ↦
    if hi : i.1 < r then
      Polynomial.C ((u_denom i)⁻¹ : Sˣ).1 *
        (-R_poly * (W ⟨i, hi⟩).comp (mvSubstPoly Q₁ (MvPolynomial.pderiv i F)))
    else 0
  let D : Fin m → Matrix (Fin n) (Fin n) S := fun i ↦ Polynomial.aeval A (D_poly i)
  have hR_ker : ∀ u v, Polynomial.aeval A R_poly u v ∈ RingHom.ker φ := by
    intro u v
    rw [RingHom.mem_ker]
    have h := congr_fun (congr_fun (map_aeval_matrix_mv φ A R_poly) u) v
    rw [hR_map, map_zero, Matrix.zero_apply] at h
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h
  have hD_ker : ∀ (i : Fin m) (u v : Fin n), D i u v ∈ RingHom.ker φ := by
    intro i u v
    dsimp only [D, D_poly]
    split_ifs with hi
    · rw [map_mul, map_mul, map_neg, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.neg_apply,
        smul_eq_mul, neg_mul]
      refine Ideal.mul_mem_left _ _
        (Submodule.neg_mem (RingHom.ker φ) (Submodule.sum_mem (RingHom.ker φ) fun x _ ↦ ?_))
      exact Ideal.mul_mem_right _ _ (hR_ker u x)
    · simp
  have hDD : ∀ i j : Fin m, D i * D j = 0 := by
    intro i j
    ext u v
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ ↦ hker2 _ (hD_ker i u x) _ (hD_ker j x v)
  have hcomm_BD : ∀ i j : Fin m, Commute (B_check i) (D j) :=
    fun i j ↦ commute_aeval_mv A (Q₁ i) (D_poly j)
  refine ⟨fun i ↦ B_check i + D i, ?_, ?_, ?_⟩
  · intro i
    rw [map_add, hB_check_map]
    have hDi_map : φ.mapMatrix (D i) = 0 := by
      ext u v
      exact RingHom.mem_ker.mp (hD_ker i u v)
    rw [hDi_map, add_zero]
  · intro i j
    dsimp only [B_check, D]
    rw [← map_add, ← map_add]
    exact commute_aeval_mv A (Q₁ i + D_poly i) (Q₁ j + D_poly j)
  · rw [evalMvMatrix_add_of_mul_eq_zero hcomm_BD hDD F]
    have hsum_JD : ∑ i : Fin m, J i * D i = -Polynomial.aeval A R_poly := by
      have hterm : ∀ i : Fin m, J i * D i =
          if i.1 < r then ((u_denom i)⁻¹ : Sˣ).1 • (-Polynomial.aeval A R_poly) else 0 := by
        intro i
        dsimp only [D, D_poly]
        split_ifs with hi
        · simp only [map_mul, map_neg, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul]
          rw [mul_smul_comm]
          congr 1
          have hWi : Polynomial.aeval A
              ((W ⟨i, hi⟩).comp (mvSubstPoly Q₁ (MvPolynomial.pderiv i F))) =
              Polynomial.aeval (J i) (W ⟨i, hi⟩) := by
            rw [hJ_eq_aeval i, Polynomial.aeval_comp A]
          rw [hWi]
          have hcomm_JR : Commute (J i) (Polynomial.aeval A R_poly) := by
            rw [hJ_eq_aeval i]
            exact commute_aeval_mv A _ R_poly
          calc J i * (-Polynomial.aeval A R_poly * Polynomial.aeval (J i) (W ⟨i, hi⟩))
              = -((J i * Polynomial.aeval A R_poly) * Polynomial.aeval (J i) (W ⟨i, hi⟩)) := by
                  rw [neg_mul, mul_neg, mul_assoc]
            _ = -((Polynomial.aeval A R_poly * J i) * Polynomial.aeval (J i) (W ⟨i, hi⟩)) := by
                  rw [hcomm_JR.eq]
            _ = -(Polynomial.aeval A R_poly * (J i * Polynomial.aeval (J i) (W ⟨i, hi⟩))) := by
                  rw [mul_assoc]
            _ = -Polynomial.aeval A R_poly := by rw [hJW ⟨i, hi⟩, mul_one]
        · simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.sum_smul, hu_denom, one_smul]
    change evalMvMatrix B_check F + ∑ i : Fin m, J i * D i = A
    rw [hsum_JD, hR_eval]
    abel

end MultivariableOneStep

section MainMultivariateLifting

/-- **Theorem `thm:n-var` (`arXiv:2602.04576`, Section 2)**: Let $\widehat{\mathscr{O}}$ be a
local principal ideal ring, complete with respect to its unique maximal ideal $\mathfrak{m}$
having residue field $k$ of characteristic other than $2$. Let
$A \in \mathrm{M}_n(\widehat{\mathscr{O}})$ be cyclic and
$F \in \widehat{\mathscr{O}}[x_1, \dots, x_m]$. Suppose
$\widetilde{\mathbf{B}} = (\widetilde{B}_1, \dots, \widetilde{B}_m) \in \mathrm{M}_n(k)^m$ is a
tuple of pairwise commuting matrices satisfying
$\overline{F}(\widetilde{\mathbf{B}}) = \overline{A}$ such that
$\frac{\partial \overline{F}}{\partial x_i}|_{\widetilde{\mathbf{B}}} \in \mathrm{GL}_n(k)$
for $1 \le i \le r$ (with $1 \le r \le m$) and
$\frac{\partial \overline{F}}{\partial x_i}|_{\widetilde{\mathbf{B}}} = \mathbf{0}$ for
$r + 1 \le i \le m$. Then there exists a pairwise commuting tuple
$\mathbf{B} = (B_1, \dots, B_m) \in \mathrm{M}_n(\widehat{\mathscr{O}})^m$ such that
$\overline{\mathbf{B}} = \widetilde{\mathbf{B}}$ and $F(\mathbf{B}) = A$. -/
theorem theorem_lift_multivariate (O : Type*) [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (maximalIdeal O) O]
    (hchar : ringChar (ResidueField O) ≠ 2)
    {m n r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (A : Matrix (Fin n) (Fin n) O) (hA_cyc : IsCyclicMatrix A)
    (F : MvPolynomial (Fin m) O)
    (B_tilde : Fin m → Matrix (Fin n) (Fin n) (ResidueField O))
    (hcomm : ∀ i j : Fin m, Commute (B_tilde i) (B_tilde j))
    (hB_eq : evalMvMatrix B_tilde (residueMvPoly O m F) = residueMatrix O n A)
    (hB_unit : ∀ i : Fin m, i.1 < r →
      IsUnit (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly O m F))))
    (_hB_zero : ∀ i : Fin m, r ≤ i.1 →
      evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly O m F)) = 0) :
    ∃ B : Fin m → Matrix (Fin n) (Fin n) O,
      (∀ i : Fin m, residueMatrix O n (B i) = B_tilde i) ∧
      (∀ i j : Fin m, Commute (B i) (B j)) ∧
      evalMvMatrix B F = A := by
  have _ := IsPrincipalIdealRing.principal (maximalIdeal O)
  let e := residueRingEquiv O
  let B₁ : Fin m → Matrix (Fin n) (Fin n) (levelRing O 1) :=
    fun i ↦ e.symm.toRingHom.mapMatrix (B_tilde i)
  have hB₁_map : ∀ i : Fin m, e.toRingHom.mapMatrix (B₁ i) = B_tilde i := by
    intro i
    ext u v
    exact e.apply_symm_apply (B_tilde i u v)
  have hcomm₁ : ∀ i j : Fin m, Commute (B₁ i) (B₁ j) := by
    intro i j
    have hc := hcomm i j
    change B₁ i * B₁ j = B₁ j * B₁ i
    ext u v
    apply e.injective
    have h1 := congr_fun (congr_fun (map_mul e.toRingHom.mapMatrix (B₁ i) (B₁ j)) u) v
    have h2 := congr_fun (congr_fun (map_mul e.toRingHom.mapMatrix (B₁ j) (B₁ i)) u) v
    rw [hB₁_map i, hB₁_map j] at h1 h2
    have h1' : e ((B₁ i * B₁ j) u v) = (B_tilde i * B_tilde j) u v := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h1
    have h2' : e ((B₁ j * B₁ i) u v) = (B_tilde j * B_tilde i) u v := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h2
    rw [h1', h2', hc.eq]
  have hF₁ : MvPolynomial.map e.toRingHom (levelMvPoly O m 1 F) = residueMvPoly O m F := by
    refine MvPolynomial.ext _ _ fun s ↦ ?_
    rw [levelMvPoly_def, residueMvPoly_def, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map]
    exact residueRingEquiv_levelProj O (F.coeff s)
  have hA₁ : e.toRingHom.mapMatrix (levelMatrix O n 1 A) = residueMatrix O n A := by
    ext u v
    exact residueRingEquiv_levelProj O (A u v)
  have hB₁_eq : evalMvMatrix B₁ (levelMvPoly O m 1 F) = levelMatrix O n 1 A := by
    ext u v
    apply e.injective
    have hlhs : e.toRingHom.mapMatrix (evalMvMatrix B₁ (levelMvPoly O m 1 F)) =
        evalMvMatrix B_tilde (residueMvPoly O m F) := by
      classical
      rw [← hF₁]
      induction (levelMvPoly O m 1 F) using MvPolynomial.induction_on' with
      | add p q hp hq => rw [evalMvMatrix_add, map_add, hp, hq, map_add, evalMvMatrix_add]
      | monomial d a =>
        rw [evalMvMatrix_def, MvPolynomial.support_monomial]
        split_ifs with ha
        · subst ha; simp
        · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
            MvPolynomial.map_monomial]
          have hmon : evalMvMatrix B_tilde (MvPolynomial.monomial d (e a)) =
              e a • matrixMonomial B_tilde d := by
            rw [evalMvMatrix_def, MvPolynomial.support_monomial]
            split_ifs with hea
            · simp [hea]
            · simp
          change e.toRingHom.mapMatrix (a • matrixMonomial B₁ d) =
            evalMvMatrix B_tilde (MvPolynomial.monomial d (e a))
          rw [hmon]
          ext u' v'
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            smul_eq_mul, map_mul]
          congr 1
          have hprod : e.toRingHom.mapMatrix (matrixMonomial B₁ d) = matrixMonomial B_tilde d := by
            have haux : ∀ l : List (Fin m),
                e.toRingHom.mapMatrix ((l.map fun i ↦ B₁ i ^ d i).prod) =
                  (l.map fun i ↦ B_tilde i ^ d i).prod := by
              intro l
              induction l with
              | nil => simp
              | cons x l ih =>
                simp only [List.map_cons, List.prod_cons, map_mul, map_pow, hB₁_map x, ih]
            exact haux (List.finRange m)
          exact congr_fun (congr_fun hprod u') v'
    have h1 := congr_fun (congr_fun hlhs u) v
    rw [hB_eq, ← hA₁] at h1
    exact h1
  have hB₁_unit : ∀ i : Fin m, i.1 < r →
      IsUnit (evalMvMatrix B₁ (MvPolynomial.pderiv i (levelMvPoly O m 1 F))) := by
    intro i hi
    have hu := hB_unit i hi
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    have hmap : e.toRingHom.mapMatrix
        (evalMvMatrix B₁ (MvPolynomial.pderiv i (levelMvPoly O m 1 F))) =
        evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly O m F)) := by
      classical
      rw [← hF₁, pderiv_map]
      induction (MvPolynomial.pderiv i (levelMvPoly O m 1 F)) using MvPolynomial.induction_on' with
      | add p q hp hq => rw [evalMvMatrix_add, map_add, hp, hq, map_add, evalMvMatrix_add]
      | monomial d a =>
        rw [evalMvMatrix_def, MvPolynomial.support_monomial]
        split_ifs with ha
        · subst ha; simp
        · simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
            MvPolynomial.map_monomial]
          have hmon : evalMvMatrix B_tilde (MvPolynomial.monomial d (e a)) =
              e a • matrixMonomial B_tilde d := by
            rw [evalMvMatrix_def, MvPolynomial.support_monomial]
            split_ifs with hea
            · simp [hea]
            · simp
          change e.toRingHom.mapMatrix (a • matrixMonomial B₁ d) =
            evalMvMatrix B_tilde (MvPolynomial.monomial d (e a))
          rw [hmon]
          ext u' v'
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            smul_eq_mul, map_mul]
          congr 1
          have hprod : e.toRingHom.mapMatrix (matrixMonomial B₁ d) = matrixMonomial B_tilde d := by
            have haux : ∀ l : List (Fin m),
                e.toRingHom.mapMatrix ((l.map fun j ↦ B₁ j ^ d j).prod) =
                  (l.map fun j ↦ B_tilde j ^ d j).prod := by
              intro l
              induction l with
              | nil => simp
              | cons x l ih =>
                simp only [List.map_cons, List.prod_cons, map_mul, map_pow, hB₁_map x, ih]
            exact haux (List.finRange m)
          exact congr_fun (congr_fun hprod u') v'
    have hdet : e (evalMvMatrix B₁ (MvPolynomial.pderiv i (levelMvPoly O m 1 F))).det =
        (evalMvMatrix B_tilde (MvPolynomial.pderiv i (residueMvPoly O m F))).det := by
      change e.toRingHom (evalMvMatrix B₁ (MvPolynomial.pderiv i (levelMvPoly O m 1 F))).det = _
      rw [RingHom.map_det e.toRingHom, hmap]
    rw [← hdet] at hu
    obtain ⟨u, hu'⟩ := hu
    exact ⟨Units.map e.symm.toMonoidHom u, by rw [← e.injective.eq_iff]; simp [hu']⟩
  let LiftLevel (j : ℕ) :=
    { M : Fin m → Matrix (Fin n) (Fin n) (levelRing O (j + 1)) //
      (∀ i₁ i₂ : Fin m, Commute (M i₁) (M i₂)) ∧
      evalMvMatrix M (levelMvPoly O m (j + 1) F) = levelMatrix O n (j + 1) A ∧
      (∀ i : Fin m, i.1 < r →
        IsUnit (evalMvMatrix M (MvPolynomial.pderiv i (levelMvPoly O m (j + 1) F)))) }
  have hstep : ∀ (j : ℕ) (x : LiftLevel j),
      { y : LiftLevel (j + 1) // ∀ i : Fin m, stepMatrix O n (j + 1) (y.1 i) = x.1 i } := by
    intro j x
    have hker2 : ∀ a ∈ RingHom.ker (levelMap O (j + 1)),
        ∀ b ∈ RingHom.ker (levelMap O (j + 1)), a * b = 0 := by
      intro a ha b hb
      rw [ker_levelMap,
        Ideal.mem_map_iff_of_surjective _ (levelProj_surjective O (j + 1 + 1))] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      rw [← map_mul, levelProj_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hle : (maximalIdeal O) ^ (j + 1) * (maximalIdeal O) ^ (j + 1) ≤
          (maximalIdeal O) ^ (j + 1 + 1) := by
        rw [← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
      exact hle (Ideal.mul_mem_mul ha' hb')
    have hA_next_cyc : IsCyclicMatrix (levelMatrix O n (j + 1 + 1) A) :=
      (isCyclicMatrix_levelMatrix_iff O n (j + 1) A).mpr hA_cyc
    have hx_eq : evalMvMatrix x.1
        (MvPolynomial.map (levelMap O (j + 1)) (levelMvPoly O m (j + 1 + 1) F)) =
        (levelMap O (j + 1)).mapMatrix (levelMatrix O n (j + 1 + 1) A) := by
      change evalMvMatrix x.1 (stepMvPoly O m (j + 1) (levelMvPoly O m (j + 1 + 1) F)) =
        stepMatrix O n (j + 1) (levelMatrix O n (j + 1 + 1) A)
      rw [stepMvPoly_levelMvPoly, stepMatrix_levelMatrix, x.2.2.1]
    have hx_unit : ∀ i : Fin m, i.1 < r →
        IsUnit (evalMvMatrix x.1 (MvPolynomial.pderiv i
          (MvPolynomial.map (levelMap O (j + 1)) (levelMvPoly O m (j + 1 + 1) F)))) := by
      intro i hi
      change IsUnit (evalMvMatrix x.1
        (MvPolynomial.pderiv i (stepMvPoly O m (j + 1) (levelMvPoly O m (j + 1 + 1) F))))
      rw [stepMvPoly_levelMvPoly]
      exact x.2.2.2 i hi
    have hex := exists_multivariate_lift_of_ker_sq_eq_bot (levelMap O (j + 1))
      (levelMap_surjective O (j + 1)) hker2 (levelToResidue O (j + 1))
      (levelToResidue_surjective O (j + 1)) hchar hr1 hrm
      (levelMatrix O n (j + 1 + 1) A) hA_next_cyc (levelMvPoly O m (j + 1 + 1) F)
      x.1 x.2.1 hx_eq hx_unit
    let y₁ := Classical.choose hex
    have hy₁_spec := Classical.choose_spec hex
    have hy₁_unit : ∀ i : Fin m, i.1 < r →
        IsUnit (evalMvMatrix y₁ (MvPolynomial.pderiv i (levelMvPoly O m (j + 1 + 1) F))) := by
      intro i hi
      have hmap_i : (levelMap O (j + 1)).mapMatrix
          (evalMvMatrix y₁ (MvPolynomial.pderiv i (levelMvPoly O m (j + 1 + 1) F))) =
          evalMvMatrix x.1 (MvPolynomial.pderiv i (levelMvPoly O m (j + 1) F)) := by
        change stepMatrix O n (j + 1)
          (evalMvMatrix y₁ (MvPolynomial.pderiv i (levelMvPoly O m (j + 1 + 1) F))) = _
        rw [stepMvPoly_eval]
        have hstep_y : (fun k ↦ stepMatrix O n (j + 1) (y₁ k)) = x.1 := funext hy₁_spec.1
        rw [hstep_y]
        change evalMvMatrix x.1
          (MvPolynomial.map (levelMap O (j + 1))
            (MvPolynomial.pderiv i (levelMvPoly O m (j + 1 + 1) F))) = _
        rw [← pderiv_map]
        change evalMvMatrix x.1
          (MvPolynomial.pderiv i (stepMvPoly O m (j + 1) (levelMvPoly O m (j + 1 + 1) F))) = _
        rw [stepMvPoly_levelMvPoly]
      have hu := x.2.2.2 i hi
      rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
      rw [← hmap_i, ← RingHom.map_det] at hu
      exact isUnit_of_isUnit_surj_local (levelMap O (j + 1)) (levelMap_surjective O (j + 1)) hu
    exact ⟨⟨y₁, hy₁_spec.2.1, hy₁_spec.2.2, hy₁_unit⟩, hy₁_spec.1⟩
  let seq : ∀ j : ℕ, LiftLevel j :=
    Nat.rec ⟨B₁, hcomm₁, hB₁_eq, hB₁_unit⟩ fun j ih ↦ (hstep j ih).1
  have hseq_compat : ∀ (i : Fin m) (j : ℕ),
      stepMatrix O n (j + 1) ((seq (j + 1)).1 i) = (seq j).1 i :=
    fun i j ↦ (hstep j (seq j)).2 i
  let B : Fin m → Matrix (Fin n) (Fin n) O := fun i ↦
    (matrixProjLimEquiv O n).symm ⟨fun j ↦ (seq j).1 i, hseq_compat i⟩
  have hB_proj : ∀ (i : Fin m) (j : ℕ), levelMatrix O n (j + 1) (B i) = (seq j).1 i := by
    intro i j
    have h := congr_arg (fun X : CompatibleMatrixSeq O n ↦ X.1 j)
      ((matrixProjLimEquiv O n).apply_symm_apply ⟨fun j ↦ (seq j).1 i, hseq_compat i⟩)
    rw [matrixProjLimEquiv_apply] at h
    exact h
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    ext u v
    have h0 := congr_fun (congr_fun (hB_proj i 0) u) v
    have hres : residue O (B i u v) = e (levelProj O 1 (B i u v)) :=
      (residueRingEquiv_levelProj O (B i u v)).symm
    rw [residueMatrix_apply, hres]
    have h0' : levelProj O 1 (B i u v) = B₁ i u v := h0
    rw [h0']
    exact e.apply_symm_apply (B_tilde i u v)
  · intro i₁ i₂
    apply (matrixProjLimEquiv O n).injective
    refine CompatibleMatrixSeq.ext O fun j ↦ ?_
    rw [map_mul, map_mul]
    change (matrixProjLimEquiv O n (B i₁)).1 j * (matrixProjLimEquiv O n (B i₂)).1 j =
      (matrixProjLimEquiv O n (B i₂)).1 j * (matrixProjLimEquiv O n (B i₁)).1 j
    rw [matrixProjLimEquiv_apply, matrixProjLimEquiv_apply,
      hB_proj i₁ j, hB_proj i₂ j]
    exact ((seq j).2.1 i₁ i₂).eq
  · apply (matrixProjLimEquiv O n).injective
    refine CompatibleMatrixSeq.ext O fun j ↦ ?_
    rw [matrixProjLimEquiv_mvAeval, matrixProjLimEquiv_apply]
    have hseq_eq : (fun i ↦ (matrixProjLimEquiv O n (B i)).1 j) = (seq j).1 := by
      funext i
      rw [matrixProjLimEquiv_apply, hB_proj i j]
    rw [hseq_eq]
    exact (seq j).2.2.1

end MainMultivariateLifting

section PositiveWordRemark

/-- Evaluation of a positive word $w \in \mathbf{F}_m^+$ (represented as a list of variable
indices with no inverses) on a tuple of matrices $\mathbf{B} \in \mathrm{M}_n(\mathscr{R})^m$. -/
def evalPositiveWord {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) R) (w : List (Fin m)) :
    Matrix (Fin n) (Fin n) R :=
  (w.map B).prod

/-- The multivariable monomial polynomial $F_w(x_1, \dots, x_m) = \prod_{i \in w} x_i$ associated
to a positive word $w \in \mathbf{F}_m^+$. -/
noncomputable def positiveWordPoly (R : Type*) [CommRing R] {m : ℕ}
    (w : List (Fin m)) : MvPolynomial (Fin m) R :=
  (w.map MvPolynomial.X).prod

theorem evalPositiveWord_eq_evalMvMatrix {R : Type*} [CommRing R] {m n : ℕ}
    {B : Fin m → Matrix (Fin n) (Fin n) R}
    (hcomm : ∀ i j : Fin m, Commute (B i) (B j)) (w : List (Fin m)) :
    evalPositiveWord B w = evalMvMatrix B (positiveWordPoly R w) := by
  induction w with
  | nil => simp [evalPositiveWord, positiveWordPoly]
  | cons i w ih =>
    simp only [evalPositiveWord, positiveWordPoly, List.map_cons, List.prod_cons]
    rw [evalMvMatrix_mul_of_commute hcomm, evalMvMatrix_X]
    exact congr_arg (B i * ·) ih

/-- **Section 2 Remark (`arXiv:2602.04576`, word problems on groups)**: For a positive word $w$
(having no inverses), any pairwise commuting solution
$(\widetilde{B}_1, \dots, \widetilde{B}_m) \in \mathrm{GL}_n(k)^m$ to
$\widetilde{w}(\widetilde{B}_1, \dots, \widetilde{B}_m) = \overline{A}$ satisfying the Jacobian
hypotheses of Theorem `thm:n-var` for $F_w$ lifts to a pairwise commuting solution
$(B_1, \dots, B_m) \in \mathrm{GL}_n(\widehat{\mathscr{O}})^m$ of
$\widetilde{w}(B_1, \dots, B_m) = A$. -/
theorem corollary_positive_word_lift (O : Type*) [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (maximalIdeal O) O]
    (hchar : ringChar (ResidueField O) ≠ 2)
    {m n r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (w : List (Fin m))
    (A : Matrix (Fin n) (Fin n) O) (hA_cyc : IsCyclicMatrix A)
    (B_tilde : Fin m → Matrix (Fin n) (Fin n) (ResidueField O))
    (hB_gl : ∀ i : Fin m, IsUnit (B_tilde i))
    (hcomm : ∀ i j : Fin m, Commute (B_tilde i) (B_tilde j))
    (hB_eq : evalPositiveWord B_tilde w = residueMatrix O n A)
    (hB_unit : ∀ i : Fin m, i.1 < r →
      IsUnit (evalMvMatrix B_tilde
        (MvPolynomial.pderiv i (residueMvPoly O m (positiveWordPoly O w)))))
    (hB_zero : ∀ i : Fin m, r ≤ i.1 →
      evalMvMatrix B_tilde
        (MvPolynomial.pderiv i (residueMvPoly O m (positiveWordPoly O w))) = 0) :
    ∃ B : Fin m → Matrix (Fin n) (Fin n) O,
      (∀ i : Fin m, IsUnit (B i)) ∧
      (∀ i : Fin m, residueMatrix O n (B i) = B_tilde i) ∧
      (∀ i j : Fin m, Commute (B i) (B j)) ∧
      evalPositiveWord B w = A := by
  have hF_map : residueMvPoly O m (positiveWordPoly O w) =
      positiveWordPoly (ResidueField O) w := by
    clear hB_eq hB_unit hB_zero
    induction w with
    | nil => simp [positiveWordPoly]
    | cons i w ih =>
      change residueMvPoly O m (MvPolynomial.X i * positiveWordPoly O w) =
        MvPolynomial.X i * positiveWordPoly (ResidueField O) w
      rw [map_mul, ih, residueMvPoly_def, MvPolynomial.map_X]
  have hB_eq' : evalMvMatrix B_tilde (residueMvPoly O m (positiveWordPoly O w)) =
      residueMatrix O n A := by
    rw [hF_map, ← evalPositiveWord_eq_evalMvMatrix hcomm, hB_eq]
  obtain ⟨B, hB_res, hB_comm, hB_eval⟩ := theorem_lift_multivariate O hchar hr1 hrm
    A hA_cyc (positiveWordPoly O w) B_tilde hcomm hB_eq' hB_unit hB_zero
  refine ⟨B, fun i ↦ ?_, hB_res, hB_comm, ?_⟩
  · rw [isUnit_matrix_iff_isUnit_residueMatrix]
    change IsUnit (residueMatrix O n (B i))
    rw [hB_res i]
    exact hB_gl i
  · rw [evalPositiveWord_eq_evalMvMatrix hB_comm, hB_eval]

end PositiveWordRemark

end Papers.arxiv_2602_04576
