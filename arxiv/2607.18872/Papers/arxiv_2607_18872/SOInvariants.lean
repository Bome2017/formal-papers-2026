module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18872.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Derivation.Lie
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Infinitesimal `so(m)` Polynomial Invariants and Orthogonal Reduction (`arXiv:2607.18872v2`)

Elementary proof of the polynomial `so(m)` invariant theorem over any commutative `ℂ`-algebra,
permutation-matrix span, generators `J_Σ`, and center-of-mass reduction (Section 5).
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators Matrix

public section

/-! ### Part 1: Infinitesimal `so(m)` polynomial invariant theorem -/

/-- Elementary rotation derivation `X_i ∂_{X_j} - X_j ∂_{X_i}` on `MvPolynomial (Fin m) A`. -/
noncomputable def rotDeriv (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (P : MvPolynomial (Fin m) A) : MvPolynomial (Fin m) A :=
  MvPolynomial.X i * MvPolynomial.pderiv j P - MvPolynomial.X j * MvPolynomial.pderiv i P

theorem rotDeriv_def (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (P : MvPolynomial (Fin m) A) :
    rotDeriv A i j P =
      MvPolynomial.X i * MvPolynomial.pderiv j P -
        MvPolynomial.X j * MvPolynomial.pderiv i P := by rfl

@[simp]
theorem rotDeriv_C (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (a : A) : rotDeriv A i j (MvPolynomial.C a) = 0 := by simp [rotDeriv]

@[simp]
theorem rotDeriv_add (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (P Q : MvPolynomial (Fin m) A) :
    rotDeriv A i j (P + Q) = rotDeriv A i j P + rotDeriv A i j Q := by
  simp only [rotDeriv, map_add, mul_add]; ring

@[simp]
theorem rotDeriv_sub (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (P Q : MvPolynomial (Fin m) A) :
    rotDeriv A i j (P - Q) = rotDeriv A i j P - rotDeriv A i j Q := by
  simp only [rotDeriv, map_sub, mul_sub]; ring

@[simp]
theorem rotDeriv_smul (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (a : A) (P : MvPolynomial (Fin m) A) :
    rotDeriv A i j (a • P) = a • rotDeriv A i j P := by
  simp only [rotDeriv, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]; ring

theorem rotDeriv_self (A : Type*) [CommRing A] {m : ℕ}
    (i : Fin m) (P : MvPolynomial (Fin m) A) : rotDeriv A i i P = 0 := by simp [rotDeriv]

theorem rotDeriv_swap (A : Type*) [CommRing A] {m : ℕ}
    (i j : Fin m) (P : MvPolynomial (Fin m) A) :
    rotDeriv A j i P = -rotDeriv A i j P := by simp [rotDeriv]

private theorem algHom_aeval_polynomial {A B C F : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [FunLike F B C] [AlgHomClass F A B C]
    (φ : F) (x : B) (g : Polynomial A) :
    φ (Polynomial.aeval x g) = Polynomial.aeval (φ x) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_mul, map_pow,
      map_smul, map_one]

private noncomputable def toComplex2Equiv (A : Type*) [CommRing A] [Algebra ℂ A] :
    MvPolynomial (Fin 2) A ≃ₐ[A] MvPolynomial (Fin 2) A :=
  let c : ℂ → MvPolynomial (Fin 2) A := fun z => MvPolynomial.C (algebraMap ℂ A z)
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 2 => match i with
      | 0 => c (1 / 2) * (MvPolynomial.X 0 + MvPolynomial.X 1)
      | 1 => c (-Complex.I / 2) * (MvPolynomial.X 0 - MvPolynomial.X 1))
    (MvPolynomial.aeval fun i : Fin 2 => match i with
      | 0 => MvPolynomial.X 0 + c Complex.I * MvPolynomial.X 1
      | 1 => MvPolynomial.X 0 - c Complex.I * MvPolynomial.X 1)
    (by
      have hI : c Complex.I * c (-Complex.I / 2) = c (1 / 2) := by
        simp only [c, ← map_mul]; congr 2; linear_combination (-1 / 2 : ℂ) * Complex.I_sq
      have hhalf : c (1 / 2) + c (1 / 2) = 1 := by simp only [c, ← map_add]; norm_num
      dsimp only [c] at hI hhalf
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_sub,
          map_mul, c, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · change _ = MvPolynomial.X 0
        linear_combination (MvPolynomial.X 0 - MvPolynomial.X 1) * hI + (MvPolynomial.X 0) * hhalf
      · change _ = MvPolynomial.X 1
        linear_combination -(MvPolynomial.X 0 - MvPolynomial.X 1) * hI +
          (MvPolynomial.X 1) * hhalf)
    (by
      have hI : c (-Complex.I / 2) * c Complex.I = c (1 / 2) := by
        simp only [c, ← map_mul]; congr 2; linear_combination (-1 / 2 : ℂ) * Complex.I_sq
      have hhalf : c (1 / 2) + c (1 / 2) = 1 := by simp only [c, ← map_add]; norm_num
      dsimp only [c] at hI hhalf
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_sub,
          map_mul, c, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · change _ = MvPolynomial.X 0
        linear_combination (MvPolynomial.X 0) * hhalf
      · change _ = MvPolynomial.X 1
        linear_combination (2 * MvPolynomial.X 1) * hI + (MvPolynomial.X 1) * hhalf)

private theorem toComplex2Equiv_rotDeriv (A : Type*) [CommRing A] [Algebra ℂ A]
    (P : MvPolynomial (Fin 2) A) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 (toComplex2Equiv A P) -
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 (toComplex2Equiv A P) =
      (algebraMap ℂ A (-Complex.I)) • toComplex2Equiv A (rotDeriv A 0 1 P) := by
  let c : ℂ → MvPolynomial (Fin 2) A := fun z => MvPolynomial.C (algebraMap ℂ A z)
  let f : Fin 2 → MvPolynomial (Fin 2) A := fun i => match i with
    | 0 => c (1 / 2) * (MvPolynomial.X 0 + MvPolynomial.X 1)
    | 1 => c (-Complex.I / 2) * (MvPolynomial.X 0 - MvPolynomial.X 1)
  have hmap : ∀ Q, toComplex2Equiv A Q = MvPolynomial.aeval f Q := fun _ => rfl
  have hf00 : MvPolynomial.pderiv 0 (f 0) = c (1 / 2) := by simp [f, c]
  have hf01 : MvPolynomial.pderiv 1 (f 0) = c (1 / 2) := by simp [f, c]
  have hf10 : MvPolynomial.pderiv 0 (f 1) = c (-Complex.I / 2) := by simp [f, c]
  have hf11 : MvPolynomial.pderiv 1 (f 1) = -c (-Complex.I / 2) := by simp [f, c]
  have hX0 : toComplex2Equiv A (MvPolynomial.X 0) =
      c (1 / 2) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by rw [hmap, MvPolynomial.aeval_X]
  have hX1 : toComplex2Equiv A (MvPolynomial.X 1) =
      c (-Complex.I / 2) * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
        rw [hmap, MvPolynomial.aeval_X]
  have hC1 : c (-Complex.I) * c (-Complex.I / 2) = -c (1 / 2) := by
    simp only [c, ← map_mul, ← map_neg]; congr 2; linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have hC2 : c (-Complex.I) * c (1 / 2) = c (-Complex.I / 2) := by
    simp only [c, ← map_mul]; congr 2; ring
  rw [hmap, MvPolynomial.pderiv_aeval, MvPolynomial.pderiv_aeval, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  simp only [Fin.sum_univ_two, hf00, hf01, hf10, hf11, rotDeriv, map_sub, map_mul, ← hmap,
    hX0, hX1]
  change _ = c (-Complex.I) * _
  linear_combination (MvPolynomial.X 0 - MvPolynomial.X 1) *
      toComplex2Equiv A (MvPolynomial.pderiv 0 P) * hC1 -
    (MvPolynomial.X 0 + MvPolynomial.X 1) * toComplex2Equiv A (MvPolynomial.pderiv 1 P) * hC2

private theorem coeff_X_mul_pderiv {R σ : Type*} [CommRing R]
    (Q : MvPolynomial σ R) (i : σ) (m : σ →₀ ℕ) :
    (MvPolynomial.X i * MvPolynomial.pderiv i Q).coeff m = (m i : R) * Q.coeff m := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial s a =>
    rw [MvPolynomial.X_mul_pderiv_monomial, nsmul_eq_mul,
      ← map_natCast (MvPolynomial.C (σ := σ)), MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

private theorem mem_adjoin_sum_sq_fin2_range (A : Type*) [CommRing A] [Algebra ℂ A]
    {P : MvPolynomial (Fin 2) A} (hP : rotDeriv A 0 1 P = 0) :
    ∃ g : Polynomial A,
      P = Polynomial.aeval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ 2 +
        MvPolynomial.X 1 ^ 2) g := by
  let Q := toComplex2Equiv A P
  have hQ : MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q -
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q = 0 := by
    dsimp [Q]; rw [toComplex2Equiv_rotDeriv, hP, map_zero, smul_zero]
  have hsupp : ∀ m ∈ Q.support, m 0 = m 1 := fun m hm => by
    by_contra hne
    have hcoeff := congrArg (fun R : MvPolynomial (Fin 2) A => MvPolynomial.lcoeff A m R) hQ
    simp only [map_sub, map_zero, MvPolynomial.lcoeff_apply, coeff_X_mul_pderiv] at hcoeff
    have hzero : ((m 0 : ℂ) - (m 1 : ℂ)) • Q.coeff m = 0 := by
      rw [Algebra.smul_def, map_sub, map_natCast, map_natCast]; linear_combination hcoeff
    have hneC : ((m 0 : ℂ) - (m 1 : ℂ)) ≠ 0 := fun h =>
      hne (Nat.cast_injective (sub_eq_zero.mp h))
    have hcm : Q.coeff m = 0 := by
      rw [← one_smul ℂ (Q.coeff m), ← inv_mul_cancel₀ hneC, mul_smul, hzero, smul_zero]
    exact (MvPolynomial.mem_support_iff.mp hm) hcm
  let g : Polynomial A := ∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * Polynomial.X ^ (m 0)
  refine ⟨g, ?_⟩
  have hQeq : Q = Polynomial.aeval
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) A) * MvPolynomial.X 1) g := by
    conv_lhs => rw [Q.as_sum]
    simp only [g, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_eq : m = m 0 • Finsupp.single 0 1 + m 0 • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp [hsupp m hm]
    rw [MvPolynomial.monomial_eq, mul_pow]; congr 1
    rw [hm_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  have hprod : (toComplex2Equiv A).symm (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
    simp only [toComplex2Equiv, AlgEquiv.ofAlgHom_symm_apply, map_mul, MvPolynomial.aeval_X]
    have hI : MvPolynomial.C (σ := Fin 2) (algebraMap ℂ A Complex.I) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    linear_combination -(MvPolynomial.X 1 ^ 2) * hI
  have hPeq := congrArg (toComplex2Equiv A).symm hQeq
  rw [AlgEquiv.symm_apply_apply, algHom_aeval_polynomial, hprod] at hPeq
  exact hPeq

private noncomputable def finLastAlgEquiv (A : Type*) [CommRing A] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) A ≃ₐ[A] MvPolynomial (Fin m) (Polynomial A) :=
  (MvPolynomial.renameEquiv A (_root_.finSuccEquivLast (n := m))).trans
    (MvPolynomial.optionEquivRight A (Fin m))

private theorem finLastAlgEquiv_X_castSucc {A : Type*} [CommRing A] {m : ℕ} (i : Fin m) :
    finLastAlgEquiv A m (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp [finLastAlgEquiv, finSuccEquivLast_castSucc]

private theorem finLastAlgEquiv_X_last {A : Type*} [CommRing A] (m : ℕ) :
    finLastAlgEquiv A m (MvPolynomial.X (Fin.last m)) = MvPolynomial.C Polynomial.X := by
  simp [finLastAlgEquiv, finSuccEquivLast_last]

private theorem finLastAlgEquiv_pderiv_castSucc {A : Type*} [CommRing A] {m : ℕ} (i : Fin m)
    (P : MvPolynomial (Fin (m + 1)) A) :
    finLastAlgEquiv A m (MvPolynomial.pderiv i.castSucc P) =
      MvPolynomial.pderiv i (finLastAlgEquiv A m P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : finLastAlgEquiv A m (MvPolynomial.C a) = MvPolynomial.C (Polynomial.C a) := by
      simp [finLastAlgEquiv, MvPolynomial.algebraMap_eq]
    simp [hC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp]
    induction k using Fin.lastCases with
    | last =>
      simp [finLastAlgEquiv_X_last, MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm]
    | cast j =>
      simp only [finLastAlgEquiv_X_castSucc, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]

private theorem fin2_monomial_eq {A : Type*} [CommRing A] (e : Fin 2 →₀ ℕ) (a : A) :
    MvPolynomial.monomial e a =
      MvPolynomial.C a * MvPolynomial.X 0 ^ (e 0) * MvPolynomial.X 1 ^ (e 1) := by
  rw [MvPolynomial.monomial_eq, mul_assoc]; congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fin.prod_univ_two]
  intro x _; simp

private theorem aeval_sq_id_injective (A : Type*) [CommRing A] :
    Function.Injective (MvPolynomial.aeval (R := A) fun i : Fin 2 => match i with
      | 0 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ 2
      | 1 => MvPolynomial.X 1) := by
  let f : Fin 2 → MvPolynomial (Fin 2) A := fun i => match i with
    | 0 => MvPolynomial.X 0 ^ 2 | 1 => MvPolynomial.X 1
  let φ : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun d =>
    (2 * d 0) • Finsupp.single 0 1 + (d 1) • Finsupp.single 1 1
  have hφ_inj : Function.Injective φ := fun d₁ d₂ h => by
    have h0 : 2 * d₁ 0 = 2 * d₂ 0 := by simpa [φ] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 : d₁ 1 = d₂ 1 := by simpa [φ] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    ext k; fin_cases k
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h0
    · exact h1
  have hcoeff : ∀ (R : MvPolynomial (Fin 2) A) (d : Fin 2 →₀ ℕ),
      (MvPolynomial.aeval f R).coeff (φ d) = R.coeff d := fun R d => by
    induction R using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    | monomial e a =>
      have hterm : MvPolynomial.aeval f (MvPolynomial.monomial e a) =
        MvPolynomial.monomial (φ e) a := by
        rw [fin2_monomial_eq e a, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← pow_mul, fin2_monomial_eq (φ e) a]
        simp [f, φ]
      rw [hterm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h : e = d <;> simp [h, hφ_inj.eq_iff]
  intro R₁ R₂ h; ext d; rw [← hcoeff R₁ d, h, hcoeff R₂ d]

private theorem finLastAlgEquiv_aeval_coeff {A : Type*} [CommRing A] {m : ℕ}
    (R : MvPolynomial (Fin (m + 1)) A) (q : Polynomial A) :
    finLastAlgEquiv A m
        (MvPolynomial.aeval ![R, MvPolynomial.X (Fin.last m)]
          (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) A) q)) =
      MvPolynomial.C q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes]
    rfl
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, hn, Polynomial.aeval_X,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, finLastAlgEquiv_X_last,
      ← MvPolynomial.C_mul]

private theorem pderiv_aeval_select {A R ι σ : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (f : ι → MvPolynomial σ R) (k : σ) (u : ι)
    (hk : MvPolynomial.pderiv k (f u) = 1)
    (hother : ∀ v : ι, v ≠ u → MvPolynomial.pderiv k (f v) = 0)
    (P : MvPolynomial ι A) :
    MvPolynomial.pderiv k (MvPolynomial.aeval f P) =
      MvPolynomial.aeval f (MvPolynomial.pderiv u P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, MvPolynomial.aeval_X]
    rw [MvPolynomial.pderiv_X]; by_cases hv : v = u
    · subst hv; simp [hk]
    · simp [hv, hother v hv]

private theorem mem_adjoin_sum_sq_range :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (A : Type*) [CommRing A] [Algebra ℂ A] (P : MvPolynomial (Fin m) A),
        (∀ i j : Fin m, rotDeriv A i j P = 0) →
        ∃ g : Polynomial A,
          P = Polynomial.aeval (∑ i : Fin m,
            (MvPolynomial.X i : MvPolynomial (Fin m) A) ^ 2) g := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro A _ _ P hP
    simpa [Fin.sum_univ_two] using mem_adjoin_sum_sq_fin2_range A (hP 0 1)
  | succ m hm ih =>
    intro A _ _ P hP
    have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩
    let P' : MvPolynomial (Fin m) (Polynomial A) := finLastAlgEquiv A m P
    have hP' : ∀ i j : Fin m, rotDeriv (Polynomial A) i j P' = 0 := fun i j => by
      have hij : rotDeriv (Polynomial A) i j P' =
          finLastAlgEquiv A m (rotDeriv A i.castSucc j.castSucc P) := by
        simp only [rotDeriv, P', map_sub, map_mul, finLastAlgEquiv_X_castSucc,
          finLastAlgEquiv_pderiv_castSucc]
      rw [hij, hP i.castSucc j.castSucc, map_zero]
    obtain ⟨G, hG⟩ := ih (Polynomial A) P' hP'
    let Q : MvPolynomial (Fin 2) A :=
      ∑ k ∈ G.support, Polynomial.aeval (MvPolynomial.X 1) (G.coeff k) * MvPolynomial.X 0 ^ k
    let R : MvPolynomial (Fin (m + 1)) A := ∑ i : Fin m, MvPolynomial.X i.castSucc ^ 2
    have hPQ : P = MvPolynomial.aeval ![R, MvPolynomial.X (Fin.last m)] Q := by
      apply (finLastAlgEquiv A m).injective; change P' = _; rw [hG]
      have hR : finLastAlgEquiv A m R = ∑ i : Fin m, MvPolynomial.X i ^ 2 := by
        simp [R, finLastAlgEquiv_X_castSucc]
      conv_lhs => rw [G.as_sum_support_C_mul_X_pow]
      simp only [Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Polynomial.aeval_C, Polynomial.aeval_X, finLastAlgEquiv_aeval_coeff, hR,
        MvPolynomial.algebraMap_eq]
    let fSlice : Fin (m + 1) → MvPolynomial (Fin 2) A := fun k =>
      if k = 0 then MvPolynomial.X 0 else if k = Fin.last m then MvPolynomial.X 1 else 0
    let evalSlice : MvPolynomial (Fin (m + 1)) A →ₐ[A] MvPolynomial (Fin 2) A :=
      MvPolynomial.aeval fSlice
    have hlast_ne_zero : Fin.last m ≠ (0 : Fin (m + 1)) := fun h => by
      have hv : (Fin.last m).val = (0 : Fin (m + 1)).val := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_zero] at hv; exact hm0 hv
    have heval_zero : evalSlice (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evalSlice, fSlice]
    have heval_last : evalSlice (MvPolynomial.X (Fin.last m)) = MvPolynomial.X 1 := by
      simp [evalSlice, fSlice, hlast_ne_zero]
    have heval_R : evalSlice R = MvPolynomial.X 0 ^ 2 := by
      rw [show R = ∑ i : Fin m, MvPolynomial.X i.castSucc ^ 2 from rfl, map_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
      have hterm0 : evalSlice (MvPolynomial.X (0 : Fin m).castSucc ^ 2) = MvPolynomial.X 0 ^ 2 := by
        rw [map_pow]; exact congrArg (· ^ 2) heval_zero
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin m),
          evalSlice (MvPolynomial.X i.castSucc ^ 2) = 0 := Finset.sum_eq_zero fun i hi => by
        have hic0 : i.castSucc ≠ (0 : Fin (m + 1)) := fun h =>
          Finset.ne_of_mem_erase hi (Fin.ext (by simpa using congrArg Fin.val h))
        simp [evalSlice, fSlice, hic0, Fin.castSucc_ne_last i]
      rw [hterm0, hrest, add_zero]
    have heval_P : evalSlice P = MvPolynomial.aeval (R := A)
        (fun i : Fin 2 => match i with
          | 0 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ 2
          | 1 => MvPolynomial.X 1) Q := by
      conv_lhs => rw [hPQ]
      rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [heval_R, heval_last]
    have hrot_slice : rotDeriv A 0 1 (evalSlice P) = 0 := by
      have hp0 : MvPolynomial.pderiv 0 (evalSlice P) = evalSlice (MvPolynomial.pderiv 0 P) :=
        pderiv_aeval_select fSlice 0 0 (by simp [fSlice])
          (fun i hi => by by_cases hil : i = Fin.last m <;> simp [fSlice, hi, hil, hm0]) P
      have hp1 : MvPolynomial.pderiv 1 (evalSlice P) =
          evalSlice (MvPolynomial.pderiv (Fin.last m) P) :=
        pderiv_aeval_select fSlice 1 (Fin.last m) (by simp [fSlice, hlast_ne_zero])
          (fun i hi => by by_cases hi0 : i = 0 <;> simp [fSlice, hi0, hi]) P
      rw [rotDeriv, hp0, hp1, ← heval_zero, ← heval_last, ← map_mul, ← map_mul, ← map_sub]
      change evalSlice (rotDeriv A 0 (Fin.last m) P) = 0; rw [hP 0 (Fin.last m), map_zero]
    obtain ⟨g, hg⟩ := mem_adjoin_sum_sq_fin2_range A hrot_slice
    have hQeq : Q = Polynomial.aeval
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) A) + MvPolynomial.X 1 ^ 2) g := by
      apply aeval_sq_id_injective A
      rw [← heval_P, hg, algHom_aeval_polynomial]; simp
    refine ⟨g, ?_⟩
    rw [hPQ, hQeq, algHom_aeval_polynomial, Fin.sum_univ_castSucc (fun i : Fin (m + 1) =>
      (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) A) ^ 2)]
    simp [R, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Infinitesimal `so(m)` polynomial invariant theorem over any commutative `ℂ`-algebra `A`:
for `m ≥ 2`, any polynomial in `MvPolynomial (Fin m) A` annihilated by all elementary rotation
derivations `X_i ∂_{X_j} - X_j ∂_{X_i}` belongs to the `A`-subalgebra generated by `∑ i, X_i^2`. -/
theorem mem_adjoin_sum_sq_of_rotDeriv_eq_zero
    (A : Type*) [CommRing A] [Algebra ℂ A] {m : ℕ} (hm : 2 ≤ m)
    {P : MvPolynomial (Fin m) A} (hP : ∀ i j : Fin m, rotDeriv A i j P = 0) :
    P ∈ Algebra.adjoin A
      ({∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) A) ^ 2} :
        Set (MvPolynomial (Fin m) A)) := by
  obtain ⟨g, rfl⟩ := mem_adjoin_sum_sq_range m hm A P hP
  exact Polynomial.aeval_mem_adjoin_singleton _ _

/-! ### Part 2: Permutation-matrix span and conjugated generators `J_Σ` -/

/-- The `2N × 2N` infinitesimal `U(1)` rotation generator matrix `J_I` (`main2_copy_.tex:945`). -/
noncomputable def u1GenMatrix (N : ℕ) : Matrix (PhaseVar N) (PhaseVar N) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem u1GenMatrix_def (N : ℕ) : u1GenMatrix N = Matrix.fromBlocks 0 (-1) 1 0 := by rfl

/-- The `2N × 2N` block permutation matrix `\Pi_{\sigma, \tau}` representing the action of
`S_N^{(x)} \times S_N^{(p)}` (`main2_copy_.tex:956`). -/
noncomputable def permBlockMatrix {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    Matrix (PhaseVar N) (PhaseVar N) ℝ :=
  Matrix.fromBlocks (Matrix.permMatrixHom (R := ℝ) σ) 0 0 (Matrix.permMatrixHom (R := ℝ) τ)

theorem permBlockMatrix_def {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permBlockMatrix σ τ =
      Matrix.fromBlocks (Matrix.permMatrixHom (R := ℝ) σ) 0 0
        (Matrix.permMatrixHom (R := ℝ) τ) := by rfl

/-- The conjugated generator matrix `J_\Sigma` (`main2_copy_.tex:963`). -/
noncomputable def conjGenMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix (PhaseVar N) (PhaseVar N) ℝ :=
  Matrix.fromBlocks 0 (-Matrix.permMatrixHom (R := ℝ) σ) (Matrix.permMatrixHom (R := ℝ) σ)ᵀ 0

theorem conjGenMatrix_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    conjGenMatrix σ =
      Matrix.fromBlocks 0 (-Matrix.permMatrixHom (R := ℝ) σ)
        (Matrix.permMatrixHom (R := ℝ) σ)ᵀ 0 := by rfl

/-- `\Pi_{\sigma,\tau} J_I \Pi_{\sigma,\tau}^T = J_{\sigma\tau^{-1}}` (`main2_copy_.tex:963`). -/
theorem permBlockMatrix_mul_u1GenMatrix_mul_transpose {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permBlockMatrix σ τ * u1GenMatrix N * (permBlockMatrix σ τ)ᵀ = conjGenMatrix (σ * τ⁻¹) := by
  rw [permBlockMatrix_def, u1GenMatrix_def, conjGenMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hT : ∀ π : Equiv.Perm (Fin N),
      (Matrix.permMatrixHom (R := ℝ) π)ᵀ = Matrix.permMatrixHom (R := ℝ) π⁻¹ := fun π => by
    rw [Matrix.permMatrixHom_apply, Matrix.transpose_permMatrix, inv_inv]; rfl
  rw [hT σ, hT τ, hT (σ * τ⁻¹), _root_.mul_inv_rev, inv_inv]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, add_zero, zero_add, neg_zero, ← map_mul]

/-- Rank-1 difference lemma for permutation matrices (`main2_copy_.tex:989`): for any `a ≠ b` and
`c ≠ d`, `(e_a - e_b)(e_c - e_d)^T` is a difference of two permutation matrices. -/
theorem permMatrix_sub_permMatrix_eq_rankOne {N : ℕ} {a b c d : Fin N}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π π' : Equiv.Perm (Fin N),
      Equiv.Perm.permMatrix ℝ π - Equiv.Perm.permMatrix ℝ π' =
        Matrix.of (fun i j =>
          ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
            ((if j = c then 1 else 0) - (if j = d then 1 else 0))) := by
  let f₀ : Equiv.Perm (Fin N) := Equiv.swap a c
  let y : Fin N := f₀ b
  have hyc : y ≠ c := fun h =>
    hab (f₀.injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  let π : Equiv.Perm (Fin N) := Equiv.swap y d * f₀
  let π' : Equiv.Perm (Fin N) := π * Equiv.swap a b
  refine ⟨π, π', ?_⟩
  have hπa : π a = c := by
    change (Equiv.swap y d * f₀) a = c
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyc.symm hcd]
  have hπb : π b = d := by
    change (Equiv.swap y d * f₀) b = d; rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left y d
  have hπ'a : π' a = d := by
    change (π * Equiv.swap a b) a = d; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hπb]
  have hπ'b : π' b = c := by
    change (π * Equiv.swap a b) b = c; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπa]
  ext i j
  simp only [Matrix.sub_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Matrix.of_apply]
  by_cases hia : i = a
  · subst hia; rw [hπa, hπ'a]
    rcases eq_or_ne j c with rfl | hjc <;> rcases eq_or_ne j d with rfl | hjd
    · exact False.elim (hcd rfl)
    · simp [hab, hjd, hjd.symm]
    · simp [hab, hjc, hjc.symm]
    · simp [hab, hjc, hjc.symm, hjd, hjd.symm]
  · by_cases hib : i = b
    · subst hib; rw [hπb, hπ'b]
      rcases eq_or_ne j c with rfl | hjc <;> rcases eq_or_ne j d with rfl | hjd
      · exact False.elim (hcd rfl)
      · simp [hia, hjd, hjd.symm]
      · simp [hia, hjc, hjc.symm]
      · simp [hia, hjc, hjc.symm, hjd, hjd.symm]
    · have hπi : π' i = π i := by
        change (π * Equiv.swap a b) i = π i
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
      rw [hπi, sub_self]; simp [hia, hib]

/-- The `ℝ`-submodule of `N × N` real matrices whose row sums and column sums all equal a common
scalar `\lambda` (`main2_copy_.tex:989`). -/
def doublyConstantSubmodule (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {A | ∃ lam : ℝ, (∀ i, ∑ j, A i j = lam) ∧ (∀ j, ∑ i, A i j = lam)}
  add_mem' := by
    rintro A B ⟨l₁, hr₁, hc₁⟩ ⟨l₂, hr₂, hc₂⟩
    exact ⟨l₁ + l₂, fun i => by simp [Finset.sum_add_distrib, hr₁ i, hr₂ i],
      fun j => by simp [Finset.sum_add_distrib, hc₁ j, hc₂ j]⟩
  zero_mem' := ⟨0, fun _ => by simp, fun _ => by simp⟩
  smul_mem' := by
    rintro c A ⟨l, hr, hc⟩
    exact ⟨c * l, fun i => by simp [← Finset.mul_sum, hr i],
      fun j => by simp [← Finset.mul_sum, hc j]⟩

theorem mem_doublyConstantSubmodule_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    A ∈ doublyConstantSubmodule N ↔
      ∃ lam : ℝ, (∀ i, ∑ j, A i j = lam) ∧ (∀ j, ∑ i, A i j = lam) := by rfl

/-- Characterization of the `ℝ`-linear span of permutation matrices as the space of doubly
constant-sum matrices (`main2_copy_.tex:989`). -/
theorem span_permMatrix_eq_doublyConstant (N : ℕ) :
    Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) => Equiv.Perm.permMatrix ℝ π)) =
      doublyConstantSubmodule N := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨π, rfl⟩
    refine ⟨1, fun i => ?_, fun j => ?_⟩
    · have h := congrFun (Matrix.permMatrix_mulVec (σ := π) (v := fun _ : Fin N => (1 : ℝ))) i
      simp only [Matrix.mulVec, dotProduct, mul_one, Function.comp_apply] at h; exact h
    · have h := congrFun (Matrix.vecMul_permMatrix (σ := π) (v := fun _ : Fin N => (1 : ℝ))) j
      simp only [Matrix.vecMul, dotProduct, one_mul, Function.comp_apply] at h; exact h
  · intro A hA
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Subsingleton.elim A 0]; exact Submodule.zero_mem _
    · rcases (mem_doublyConstantSubmodule_iff A).mp hA with ⟨lam, hrow, hcol⟩
      let i₀ : Fin N := ⟨0, hN⟩
      let B : Matrix (Fin N) (Fin N) ℝ := A - lam • (1 : Matrix (Fin N) (Fin N) ℝ)
      have hOne : (1 : Matrix (Fin N) (Fin N) ℝ) ∈
          Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) =>
            Equiv.Perm.permMatrix ℝ π)) := by
        rw [← Matrix.permMatrix_refl]; exact Submodule.subset_span ⟨Equiv.refl (Fin N), rfl⟩
      have hB_row : ∀ i, ∑ j, B i j = 0 := fun i => by
        simp [B, Finset.sum_sub_distrib, hrow i, Matrix.one_apply]
      have hB_col : ∀ j, ∑ i, B i j = 0 := fun j => by
        simp [B, Finset.sum_sub_distrib, hcol j, Matrix.one_apply]
      have hB_tot : ∑ a : Fin N, ∑ c : Fin N, B a c = 0 := by simp [hB_row]
      let E : Fin N → Fin N → Matrix (Fin N) (Fin N) ℝ := fun a c =>
        Matrix.of (fun i j =>
          ((if i = a then (1 : ℝ) else 0) - (if i = i₀ then 1 else 0)) *
            ((if j = c then 1 else 0) - (if j = i₀ then 1 else 0)))
      have hB_eq : B = ∑ a : Fin N, ∑ c : Fin N, B a c • E a c := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
        have hexp : ∀ a c : Fin N,
            B a c * (((if i = a then (1 : ℝ) else 0) - (if i = i₀ then 1 else 0)) *
              ((if j = c then 1 else 0) - (if j = i₀ then 1 else 0))) =
            (if i = a then (if j = c then B a c else 0) else 0) -
            (if i = a then (if j = i₀ then B a c else 0) else 0) -
            (if i = i₀ then (if j = c then B a c else 0) else 0) +
            (if i = i₀ then (if j = i₀ then B a c else 0) else 0) := fun a c => by
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∀ a, (∑ c : Fin N, if i = a then (if j = c then B a c else 0) else 0) =
            if i = a then B a j else 0 := fun a => by split_ifs <;> simp [Finset.sum_ite_eq]
        have hs1 : ∑ a : Fin N, ∑ c : Fin N,
            (if i = a then (if j = c then B a c else 0) else 0) = B i j := by
          simp_rw [h1]; simp [Finset.sum_ite_eq]
        have hs2 : ∑ a : Fin N, ∑ c : Fin N,
            (if i = a then (if j = i₀ then B a c else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by split_ifs <;> simp [hB_row]
        have hs3 : ∑ a : Fin N, ∑ c : Fin N,
            (if i = i₀ then (if j = c then B a c else 0) else 0) = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun c _ => by split_ifs <;> simp [hB_col]
        have hs4 : ∑ a : Fin N, ∑ c : Fin N,
            (if i = i₀ then (if j = i₀ then B a c else 0) else 0) = 0 := by
          split_ifs <;> simp [hB_tot]
        rw [hs1, hs2, hs3, hs4]; ring
      have hB_mem : B ∈ Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) =>
          Equiv.Perm.permMatrix ℝ π)) := by
        rw [hB_eq]
        refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
          Submodule.smul_mem _ _ ?_
        by_cases ha : a = i₀
        · have h0 : E a c = 0 := by ext i j; simp [E, ha]
          rw [h0]; exact Submodule.zero_mem _
        · by_cases hc : c = i₀
          · have h0 : E a c = 0 := by ext i j; simp [E, hc]
            rw [h0]; exact Submodule.zero_mem _
          · obtain ⟨π, π', hπ⟩ := permMatrix_sub_permMatrix_eq_rankOne ha hc
            dsimp only [E]; rw [← hπ]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨π, rfl⟩)
              (Submodule.subset_span ⟨π', rfl⟩)
      rw [show A = B + lam • (1 : Matrix (Fin N) (Fin N) ℝ) by simp [B]]
      exact Submodule.add_mem _ hB_mem (Submodule.smul_mem _ _ hOne)

/-- Rank-1 matrix `u v^T` lies in the `ℝ`-linear span of permutation matrices whenever `u` and `v`
both have zero coordinate sum. -/
theorem rankOne_mem_span_permMatrix {N : ℕ} (u v : Fin N → ℝ)
    (hu : ∑ i : Fin N, u i = 0) (hv : ∑ j : Fin N, v j = 0) :
    Matrix.of (fun i j => u i * v j) ∈
      Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) => Equiv.Perm.permMatrix ℝ π)) := by
  rw [span_permMatrix_eq_doublyConstant, mem_doublyConstantSubmodule_iff]
  exact ⟨0, fun i => by simp [← Finset.mul_sum, hv], fun j => by simp [← Finset.sum_mul, hu]⟩

/-- The all-ones `N × N` matrix lies in the `ℝ`-linear span of permutation matrices. -/
theorem constOne_mem_span_permMatrix (N : ℕ) :
    Matrix.of (fun _ _ : Fin N => (1 : ℝ)) ∈
      Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) => Equiv.Perm.permMatrix ℝ π)) := by
  rw [span_permMatrix_eq_doublyConstant, mem_doublyConstantSubmodule_iff]
  exact ⟨(N : ℝ), fun _ => by simp, fun _ => by simp⟩

/-- Linear phase-space derivation `D_A = ∑_{i,j} A_{ij} (p_j ∂_{x_i} - x_i ∂_{p_j})`
associated to any real matrix `A : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def offDiagDeriv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Derivation ℂ (PhasePoly N) (PhasePoly N) :=
  MvPolynomial.mkDerivation ℂ fun v => match v with
    | Sum.inl i => ∑ j : Fin N, (A i j : ℂ) • pVar j
    | Sum.inr j => -∑ i : Fin N, (A i j : ℂ) • xVar i

@[simp] theorem offDiagDeriv_xVar {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    offDiagDeriv A (xVar i) = ∑ j : Fin N, (A i j : ℂ) • pVar j := by
  rw [xVar_def]; simp [offDiagDeriv]

@[simp] theorem offDiagDeriv_pVar {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    offDiagDeriv A (pVar j) = -∑ i : Fin N, (A i j : ℂ) • xVar i := by
  rw [pVar_def]; simp [offDiagDeriv]

theorem offDiagDeriv_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Q : PhasePoly N) :
    offDiagDeriv A Q = ∑ i : Fin N, ∑ j : Fin N, (A i j : ℂ) •
        (pVar j * MvPolynomial.pderiv (Sum.inl i) Q -
          xVar i * MvPolynomial.pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Algebra.smul_def]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  | mul_X p v hp =>
    have hX : offDiagDeriv A (MvPolynomial.X v) = ∑ i : Fin N, ∑ j : Fin N, (A i j : ℂ) •
        (pVar j * MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X v) -
          xVar i * MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X v)) := by
      cases v with
      | inl i₀ =>
        rw [← xVar_def i₀, offDiagDeriv_xVar]; simp [xVar_def, MvPolynomial.pderiv_X,
          Pi.single_apply]
      | inr j₀ =>
        rw [← pVar_def j₀, offDiagDeriv_pVar, Finset.sum_comm]
        simp [pVar_def, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Derivation.leibniz, hp, hX, smul_eq_mul, smul_eq_mul]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def]; ring

@[simp] theorem offDiagDeriv_zero (N : ℕ) : offDiagDeriv (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  apply MvPolynomial.derivation_ext; intro v; cases v <;> simp [offDiagDeriv]

@[simp] theorem offDiagDeriv_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    offDiagDeriv (A + B) = offDiagDeriv A + offDiagDeriv B := by
  apply MvPolynomial.derivation_ext; intro v; cases v with
  | inl i =>
    simp only [add_apply, offDiagDeriv, MvPolynomial.mkDerivation_X, Matrix.add_apply,
      Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  | inr j =>
    simp only [add_apply, offDiagDeriv, MvPolynomial.mkDerivation_X, Matrix.add_apply,
      Complex.ofReal_add, add_smul, Finset.sum_add_distrib]; ring

@[simp] theorem offDiagDeriv_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    offDiagDeriv (c • A) = (c : ℂ) • offDiagDeriv A := by
  apply MvPolynomial.derivation_ext; intro v; cases v with
  | inl i =>
    simp only [smul_apply, offDiagDeriv, MvPolynomial.mkDerivation_X, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum]
  | inr j =>
    simp only [smul_apply, offDiagDeriv, MvPolynomial.mkDerivation_X, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum, smul_neg]

theorem offDiagDeriv_one {N : ℕ} (Q : PhasePoly N) :
    offDiagDeriv (1 : Matrix (Fin N) (Fin N) ℝ) Q = freeTimeDeriv Q := by
  rw [offDiagDeriv_apply, freeTimeDeriv_def]
  refine Finset.sum_congr rfl fun i _ => ?_; simp [Matrix.one_apply]

private theorem rename_perm_pderiv {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (v : PhaseVar N)
    (Q : PhasePoly N) :
    MvPolynomial.rename (Sum.map σ τ)
        (MvPolynomial.pderiv v (MvPolynomial.rename (Sum.map ⇑σ⁻¹ ⇑τ⁻¹) Q)) =
      MvPolynomial.pderiv (Sum.map σ τ v) Q := by
  let f : PhaseVar N → PhaseVar N := Sum.map σ τ
  let g : PhaseVar N → PhaseVar N := Sum.map ⇑σ⁻¹ ⇑τ⁻¹
  have hg_inj : Function.Injective g := Sum.map_injective.mpr ⟨σ⁻¹.injective, τ⁻¹.injective⟩
  have hfg : f ∘ g = id := by ext w; cases w <;> simp [f, g]
  have hv : v = g (Sum.map σ τ v) := by cases v <;> simp [g]
  conv_lhs => rw [hv, MvPolynomial.pderiv_rename hg_inj, MvPolynomial.rename_rename, hfg,
    MvPolynomial.rename_id, AlgHom.id_apply]

/-- Conjugation of `freeTimeDeriv` by `posPermAction σ` and `momPermAction τ` yields
`offDiagDeriv ((τ * σ⁻¹).permMatrix ℝ)` (`main2_copy_.tex:963`). -/
theorem offDiagDeriv_conj_perm {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (Q : PhasePoly N) :
    posPermAction σ (momPermAction τ
        (freeTimeDeriv (momPermAction τ⁻¹ (posPermAction σ⁻¹ Q)))) =
      offDiagDeriv ((τ * σ⁻¹).permMatrix ℝ) Q := by
  have hcomp1 : ∀ P : PhasePoly N,
      posPermAction σ (momPermAction τ P) = MvPolynomial.rename (Sum.map σ τ) P := fun P => by
    rw [posPermAction_def, momPermAction_def, MvPolynomial.rename_rename]
    congr 1; ext v; cases v <;> simp
  have hcomp2 : momPermAction τ⁻¹ (posPermAction σ⁻¹ Q) =
      MvPolynomial.rename (Sum.map ⇑σ⁻¹ ⇑τ⁻¹) Q := by
    rw [posPermAction_def, momPermAction_def, MvPolynomial.rename_rename]
    congr 1; ext v; cases v <;> simp
  rw [freeTimeDeriv_def, hcomp2, hcomp1]; simp only [map_sum, map_sub, map_mul]
  have hx : ∀ k : Fin N, MvPolynomial.rename (Sum.map σ τ) (xVar k) = xVar (σ k) := fun k => by
    simp [xVar_def]
  have hp : ∀ k : Fin N, MvPolynomial.rename (Sum.map σ τ) (pVar k) = pVar (τ k) := fun k => by
    simp [pVar_def]
  simp_rw [hx, hp, rename_perm_pderiv]; rw [offDiagDeriv_apply]
  have hRHS : ∀ π : Equiv.Perm (Fin N),
      (∑ i : Fin N, ∑ j : Fin N, ((π.permMatrix ℝ) i j : ℂ) •
          (pVar j * MvPolynomial.pderiv (Sum.inl i) Q -
            xVar i * MvPolynomial.pderiv (Sum.inr j) Q)) =
      ∑ i : Fin N, (pVar (π i) * MvPolynomial.pderiv (Sum.inl i) Q -
          xVar i * MvPolynomial.pderiv (Sum.inr (π i)) Q) := fun π =>
    Finset.sum_congr rfl fun i _ => by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [hRHS (τ * σ⁻¹), ← Equiv.sum_comp σ (fun i =>
    pVar ((τ * σ⁻¹) i) * MvPolynomial.pderiv (Sum.inl i) Q -
      xVar i * MvPolynomial.pderiv (Sum.inr ((τ * σ⁻¹) i)) Q)]
  refine Finset.sum_congr rfl fun k _ => ?_; simp [Equiv.Perm.mul_apply]

/-- If `Q` is conserved under free motion, `S_N^{(x)}`, and `S_N^{(p)}`, then `offDiagDeriv`
annihilates `Q` on every permutation matrix. -/
theorem offDiagDeriv_permMatrix_eq_zero {N : ℕ} {Q : PhasePoly N}
    (hFree : IsFreeConserved Q) (hPos : IsPosPermInvariant Q) (hMom : IsMomPermInvariant Q)
    (π : Equiv.Perm (Fin N)) :
    offDiagDeriv (Equiv.Perm.permMatrix ℝ π) Q = 0 := by
  have h := offDiagDeriv_conj_perm (1 : Equiv.Perm (Fin N)) π Q
  simp only [inv_one, mul_one] at h
  rw [← h, (isPosPermInvariant_iff Q).mp hPos 1, (isMomPermInvariant_iff Q).mp hMom π⁻¹,
    (isFreeConserved_iff Q).mp hFree, map_zero, map_zero]

/-- If `offDiagDeriv (π.permMatrix ℝ) Q = 0` for all `π`, then `offDiagDeriv A Q = 0` for every
`A` in the `ℝ`-linear span of permutation matrices. -/
theorem offDiagDeriv_mem_span_eq_zero {N : ℕ} {Q : PhasePoly N}
    (hPerm : ∀ π : Equiv.Perm (Fin N), offDiagDeriv (Equiv.Perm.permMatrix ℝ π) Q = 0)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) =>
      Equiv.Perm.permMatrix ℝ π))) :
    offDiagDeriv A Q = 0 := by
  induction hA using Submodule.span_induction with
  | mem _ h => rcases h with ⟨π, rfl⟩; exact hPerm π
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-! ### Part 3: Orthogonal change of variables and main engine theorem -/

/-- Existence of an `N × N` real orthogonal matrix whose `0`-th row is the normalized uniform
vector `1 / √N` (`main2_copy_.tex:1023`). -/
theorem exists_orthoMatrix_row0_const {N : ℕ} (hN : 1 ≤ N) :
    ∃ O : Matrix (Fin N) (Fin N) ℝ,
      O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ ∀ j : Fin N, O ⟨0, hN⟩ j = 1 / Real.sqrt N := by
  let E := EuclideanSpace ℝ (Fin N)
  let v₀ : E := (EuclideanSpace.equiv (Fin N) ℝ).symm (fun _ => 1 / Real.sqrt N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin N, v₀ j = 1 / Real.sqrt N := fun _ => rfl
      simp_rw [hcoord, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
      field_simp
    have hnonneg : 0 ≤ ‖v₀‖ := norm_nonneg _
    nlinarith
  let s : Set (Fin N) := {⟨0, hN⟩}
  have hv_ortho : Orthonormal ℝ (s.domRestrict fun _ : Fin N => v₀) :=
    ⟨fun _ => hv₀_norm, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  have hcard : Module.finrank ℝ E = Fintype.card (Fin N) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv_ortho
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let O : Matrix (Fin N) (Fin N) ℝ := (e.toBasis.toMatrix b)ᵀ
  refine ⟨O, ?_, ?_, ?_⟩
  · simpa [O, Matrix.conjTranspose_eq_transpose_of_trivial] using
      OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self e b
  · simpa [O, Matrix.conjTranspose_eq_transpose_of_trivial] using
      OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose e b
  · intro j
    have hb0 : b ⟨0, hN⟩ = v₀ := hb ⟨0, hN⟩ (Set.mem_singleton _)
    change e.toBasis.toMatrix b j ⟨0, hN⟩ = 1 / Real.sqrt N
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, hb0]
    rfl

private theorem ortho_double_sum_cancel {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ)
    (hdot_eq : ∀ i k : Fin N, ∑ j : Fin N, O i j * O k j = if i = k then 1 else 0)
    (y : Fin N → PhasePoly N) (i : Fin N) :
    ∑ j : Fin N, (O i j : ℂ) • ∑ k : Fin N, (O k j : ℂ) • y k = y i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  have hdot : ∀ k : Fin N, ∑ j : Fin N, (O i j : ℂ) * (O k j : ℂ) = if i = k then 1 else 0 :=
    fun k => by
      simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite] using
        congrArg Complex.ofReal (hdot_eq i k)
  simp [hdot]

/-- Orthogonal `ℂ`-algebra equivalence on `PhasePoly N` transforming positions and momenta
simultaneously by an orthogonal matrix `O` (`O * Oᵀ = 1`). -/
noncomputable def orthoPhaseEquiv {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1) :
    PhasePoly N ≃ₐ[ℂ] PhasePoly N :=
  let hO' : Oᵀ * O = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp hO
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun v => match v with
      | Sum.inl j => ∑ i : Fin N, (O i j : ℂ) • xVar i
      | Sum.inr j => ∑ i : Fin N, (O i j : ℂ) • pVar i)
    (MvPolynomial.aeval fun v => match v with
      | Sum.inl i => ∑ j : Fin N, (O i j : ℂ) • xVar j
      | Sum.inr i => ∑ j : Fin N, (O i j : ℂ) • pVar j)
    (by
      apply MvPolynomial.algHom_ext; intro v
      have hdot : ∀ i k : Fin N, ∑ j : Fin N, O i j * O k j = if i = k then 1 else 0 :=
        fun i k => by
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
            congrFun (congrFun hO i) k
      cases v with
      | inl i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, xVar_def, MvPolynomial.aeval_X,
          map_sum, map_smul]
        exact ortho_double_sum_cancel O hdot (fun k => MvPolynomial.X (Sum.inl k)) i
      | inr i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, pVar_def, MvPolynomial.aeval_X,
          map_sum, map_smul]
        exact ortho_double_sum_cancel O hdot (fun k => MvPolynomial.X (Sum.inr k)) i)
    (by
      apply MvPolynomial.algHom_ext; intro v
      have hdot : ∀ j k : Fin N, ∑ i : Fin N, O i j * O i k = if j = k then 1 else 0 :=
        fun j k => by
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
            congrFun (congrFun hO' j) k
      cases v with
      | inl j =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, xVar_def, MvPolynomial.aeval_X,
          map_sum, map_smul]
        exact ortho_double_sum_cancel Oᵀ hdot (fun k => MvPolynomial.X (Sum.inl k)) j
      | inr j =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, pVar_def, MvPolynomial.aeval_X,
          map_sum, map_smul]
        exact ortho_double_sum_cancel Oᵀ hdot (fun k => MvPolynomial.X (Sum.inr k)) j)

@[simp] theorem orthoPhaseEquiv_xVar {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (j : Fin N) :
    orthoPhaseEquiv O hO (xVar j) = ∑ i : Fin N, (O i j : ℂ) • xVar i := by
  simp [orthoPhaseEquiv, xVar_def]

@[simp] theorem orthoPhaseEquiv_pVar {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (j : Fin N) :
    orthoPhaseEquiv O hO (pVar j) = ∑ i : Fin N, (O i j : ℂ) • pVar i := by
  simp [orthoPhaseEquiv, pVar_def]

@[simp] theorem orthoPhaseEquiv_symm_xVar {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (i : Fin N) :
    (orthoPhaseEquiv O hO).symm (xVar i) = ∑ j : Fin N, (O i j : ℂ) • xVar j := by
  simp [orthoPhaseEquiv, xVar_def]

@[simp] theorem orthoPhaseEquiv_symm_pVar {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (i : Fin N) :
    (orthoPhaseEquiv O hO).symm (pVar i) = ∑ j : Fin N, (O i j : ℂ) • pVar j := by
  simp [orthoPhaseEquiv, pVar_def]

private theorem ortho_sum_sq_eq {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (y : Fin N → PhasePoly N) :
    ∑ j : Fin N, (∑ i : Fin N, (O i j : ℂ) • y i) ^ 2 = ∑ i : Fin N, y i ^ 2 := by
  have hsq : ∀ j : Fin N, (∑ i : Fin N, (O i j : ℂ) • y i) ^ 2 =
      ∑ i₁ : Fin N, ∑ i₂ : Fin N, ((O i₁ j * O i₂ j : ℝ) : ℂ) • (y i₁ * y i₂) := fun j => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => ?_; simp [Algebra.smul_def]; ring
  simp_rw [hsq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ => ?_; rw [Finset.sum_comm]
  have hinner : ∀ i₂ : Fin N, ∑ j : Fin N, ((O i₁ j * O i₂ j : ℝ) : ℂ) • (y i₁ * y i₂) =
      if i₁ = i₂ then y i₁ ^ 2 else 0 := fun i₂ => by
    rw [← Finset.sum_smul]
    have hdot : ∑ j : Fin N, ((O i₁ j * O i₂ j : ℝ) : ℂ) = if i₁ = i₂ then 1 else 0 := by
      have h := congrFun (congrFun hO i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite] using congrArg Complex.ofReal h
    rw [hdot]; split_ifs with h
    · subst h; simp [sq]
    · simp
  simp_rw [hinner]; simp

/-- `orthoPhaseEquiv` preserves `totalEnergy N` (`main2_copy_.tex:1036`). -/
theorem orthoPhaseEquiv_totalEnergy {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1) :
    orthoPhaseEquiv O hO (totalEnergy N) = totalEnergy N := by
  rw [totalEnergy_def]
  simp only [map_sum, map_add, map_pow, orthoPhaseEquiv_xVar, orthoPhaseEquiv_pVar,
    Finset.sum_add_distrib]
  rw [ortho_sum_sq_eq O hO xVar, ortho_sum_sq_eq O hO pVar]

private theorem ortho_row_sum_eq_zero {N : ℕ} {O : Matrix (Fin N) (Fin N) ℝ} (hO : O * Oᵀ = 1)
    {hN : 1 ≤ N} (hrow0 : ∀ j : Fin N, O ⟨0, hN⟩ j = 1 / Real.sqrt N)
    {r : Fin N} (hr : r ≠ ⟨0, hN⟩) : ∑ j : Fin N, O r j = 0 := by
  have h0 : ∑ j : Fin N, O r j * (1 / Real.sqrt N) = 0 := by
    have h1 := congrFun (congrFun hO r) ⟨0, hN⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hr)] at h1; simpa [hrow0] using h1
  rw [← Finset.sum_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right
    (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)))

/-- `orthoPhaseEquiv` maps `comEnergy N` to `N • (x_0^2 + p_0^2)` when row `0` of `O` is
`1 / √N` (`main2_copy_.tex:1036`). -/
theorem orthoPhaseEquiv_comEnergy {N : ℕ} (hN : 1 ≤ N) (O : Matrix (Fin N) (Fin N) ℝ)
    (hO : O * Oᵀ = 1) (hrow0 : ∀ j : Fin N, O ⟨0, hN⟩ j = 1 / Real.sqrt N) :
    orthoPhaseEquiv O hO (comEnergy N) =
      (N : ℂ) • (xVar ⟨0, hN⟩ ^ 2 + pVar ⟨0, hN⟩ ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum0 : ∑ j : Fin N, O ⟨0, hN⟩ j = Real.sqrt N := by
    simp only [hrow0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hNpos), Real.mul_self_sqrt hNpos.le]
  have hsum_vec : ∀ y : Fin N → PhasePoly N,
      ∑ j : Fin N, ∑ i : Fin N, (O i j : ℂ) • y i = (Real.sqrt N : ℂ) • y ⟨0, hN⟩ := fun y => by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
    have h0 : ∑ j : Fin N, (O ⟨0, hN⟩ j : ℂ) • y ⟨0, hN⟩ = (Real.sqrt N : ℂ) • y ⟨0, hN⟩ := by
      rw [← Finset.sum_smul]; congr 1; exact_mod_cast hsum0
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
        ∑ j : Fin N, (O i j : ℂ) • y i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [← Finset.sum_smul]
      have hriC : ∑ j : Fin N, (O i j : ℂ) = 0 :=
        by exact_mod_cast ortho_row_sum_eq_zero hO hrow0 (Finset.ne_of_mem_erase hi)
      simp [hriC]
    rw [h0, hrest, add_zero]
  rw [comEnergy_def]; simp only [map_add, map_pow, map_sum, orthoPhaseEquiv_xVar,
    orthoPhaseEquiv_pVar]
  rw [hsum_vec xVar, hsum_vec pVar, smul_pow, smul_pow, ← smul_add]
  have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hNpos.le]; rfl
  rw [hsq]

/-- Transformation of `offDiagDeriv A` under the orthogonal change of variables
`orthoPhaseEquiv O`. -/
theorem orthoPhaseEquiv_offDiagDeriv {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (A : Matrix (Fin N) (Fin N) ℝ) (Q : PhasePoly N) :
    orthoPhaseEquiv O hO (offDiagDeriv A Q) =
      offDiagDeriv (O * A * Oᵀ) (orthoPhaseEquiv O hO Q) := by
  have hO' : Oᵀ * O = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp hO
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero,
      AlgEquiv.commutes, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [Derivation.leibniz, map_add, map_mul, hp, smul_eq_mul]; congr 1; congr 1
    cases v with
    | inl k =>
      have hLHS : orthoPhaseEquiv O hO (offDiagDeriv A (MvPolynomial.X (Sum.inl k))) =
          ∑ r : Fin N, (∑ j : Fin N, (A k j * O r j : ℝ) : ℂ) • pVar r := by
        rw [← xVar_def k, offDiagDeriv_xVar]
        simp only [map_sum, map_smul, orthoPhaseEquiv_pVar, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [← Finset.sum_smul, Complex.ofReal_mul]
      have hRHS : offDiagDeriv (O * A * Oᵀ) (orthoPhaseEquiv O hO (MvPolynomial.X (Sum.inl k))) =
          ∑ r : Fin N, (∑ j : Fin N, (A k j * O r j : ℝ) : ℂ) • pVar r := by
        rw [← xVar_def k, orthoPhaseEquiv_xVar, map_sum]
        simp only [Derivation.map_smul, offDiagDeriv_xVar, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        simp only [← Finset.sum_smul]
        have hmat : (Oᵀ * (O * A * Oᵀ)) k s = (A * Oᵀ) k s := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hO', Matrix.one_mul]
        have hmat' : ∑ i : Fin N, O i k * (O * A * Oᵀ) i s = ∑ j : Fin N, A k j * O s j := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using hmat
        congr 1; simpa [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal hmat'
      exact hLHS.trans hRHS.symm
    | inr k =>
      have hLHS : orthoPhaseEquiv O hO (offDiagDeriv A (MvPolynomial.X (Sum.inr k))) =
          -∑ r : Fin N, (∑ i : Fin N, (A i k * O r i : ℝ) : ℂ) • xVar r := by
        rw [← pVar_def k, offDiagDeriv_pVar]
        simp only [map_neg, map_sum, map_smul, orthoPhaseEquiv_xVar, Finset.smul_sum, smul_smul]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [← Finset.sum_smul, Complex.ofReal_mul]
      have hRHS : offDiagDeriv (O * A * Oᵀ) (orthoPhaseEquiv O hO (MvPolynomial.X (Sum.inr k))) =
          -∑ r : Fin N, (∑ i : Fin N, (A i k * O r i : ℝ) : ℂ) • xVar r := by
        rw [← pVar_def k, orthoPhaseEquiv_pVar, map_sum]
        simp only [Derivation.map_smul, offDiagDeriv_pVar, smul_neg, Finset.sum_neg_distrib,
          Finset.smul_sum, smul_smul]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [← Finset.sum_smul]
        have hmat : ((O * A * Oᵀ) * O) r k = (O * A) r k := by
          rw [Matrix.mul_assoc (O * A) Oᵀ O, hO', Matrix.mul_one]
        have hmat' : ∑ s : Fin N, O s k * (O * A * Oᵀ) r s = ∑ i : Fin N, A i k * O r i := by
          simpa [Matrix.mul_apply, mul_comm] using hmat
        congr 1; simpa [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal hmat'
      exact hLHS.trans hRHS.symm

private theorem single_eq_ortho_rankOne {N : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (hO : O * Oᵀ = 1)
    (r s : Fin N) :
    O * Matrix.of (fun i j => O r i * O s j) * Oᵀ = Matrix.single r s 1 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  have h1 : ∑ x : Fin N, (∑ x_1 : Fin N, O a x_1 * (O r x_1 * O s x)) * O b x =
      (∑ x_1 : Fin N, O a x_1 * O r x_1) * (∑ x : Fin N, O s x * O b x) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x_1 _ => by ring
  rw [h1]
  have hOa : ∑ x_1 : Fin N, O a x_1 * O r x_1 = if a = r then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply] using congrFun (congrFun hO a) r
  have hOb : ∑ x : Fin N, O s x * O b x = if s = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply] using congrFun (congrFun hO s) b
  rw [hOa, hOb]; by_cases har : a = r <;> by_cases hsb : s = b <;> simp [har, hsb, Ne.symm]

private theorem offDiagDeriv_single_xVar {N : ℕ} (r s i : Fin N) :
    offDiagDeriv (Matrix.single r s (1 : ℝ)) (xVar i) = if i = r then pVar s else 0 := by
  rw [offDiagDeriv_xVar]; by_cases hir : i = r
  · subst hir; simp [Matrix.single_apply]
  · simp [Ne.symm hir, hir]

private theorem offDiagDeriv_single_pVar {N : ℕ} (r s j : Fin N) :
    offDiagDeriv (Matrix.single r s (1 : ℝ)) (pVar j) = if j = s then -xVar r else 0 := by
  rw [offDiagDeriv_pVar]; by_cases hjs : j = s
  · subst hjs; simp [Matrix.single_apply]
  · simp [Ne.symm hjs, hjs]

private theorem offDiagDeriv_single_apply {N : ℕ} (r s : Fin N) (P : PhasePoly N) :
    offDiagDeriv (Matrix.single r s 1) P =
      pVar s * MvPolynomial.pderiv (Sum.inl r) P - xVar r * MvPolynomial.pderiv (Sum.inr s) P := by
  rw [offDiagDeriv_apply]
  have hsum : ∀ i : Fin N, (∑ j : Fin N, ((Matrix.single r s (1 : ℝ)) i j : ℂ) •
        (pVar j * MvPolynomial.pderiv (Sum.inl i) P -
          xVar i * MvPolynomial.pderiv (Sum.inr j) P)) =
      if i = r then
        pVar s * MvPolynomial.pderiv (Sum.inl r) P - xVar r * MvPolynomial.pderiv (Sum.inr s) P
      else 0 := fun i => by
    by_cases hir : i = r
    · subst hir; simp [Matrix.single_apply]
    · simp [Ne.symm hir, hir]
  simp_rw [hsum]; simp

private theorem eq_mul_pderiv_sub_mul_pderiv_of_X {N : ℕ}
    (D : Derivation ℂ (PhasePoly N) (PhasePoly N)) (u₁ u₂ : PhaseVar N) (a b : PhasePoly N)
    (hX : ∀ v : PhaseVar N, D (MvPolynomial.X v) =
      (if v = u₁ then a else 0) - (if v = u₂ then b else 0))
    (P : PhasePoly N) : D P = a * MvPolynomial.pderiv u₁ P - b * MvPolynomial.pderiv u₂ P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]; ring
  | mul_X p v hp =>
    rw [Derivation.leibniz, hp, hX v, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      Pi.single_apply, Pi.single_apply]
    by_cases h1 : v = u₁ <;> by_cases h2 : v = u₂
    · subst h1; simp [h2]; ring
    · subst h1; simp [h2]; ring
    · subst h2; simp [h1]; ring
    · simp [h1, h2]; ring

private theorem bracket_single_xx_apply {N : ℕ} (r₁ r₂ s : Fin N) (P : PhasePoly N) :
    ⁅offDiagDeriv (Matrix.single r₁ s 1), offDiagDeriv (Matrix.single r₂ s 1)⁆ P =
      xVar r₂ * MvPolynomial.pderiv (Sum.inl r₁) P -
        xVar r₁ * MvPolynomial.pderiv (Sum.inl r₂) P := by
  refine eq_mul_pderiv_sub_mul_pderiv_of_X _ (Sum.inl r₁) (Sum.inl r₂) (xVar r₂) (xVar r₁) ?_ P
  intro v; rw [Derivation.commutator_apply]; cases v with
  | inl i =>
    rw [← xVar_def i]
    simp only [offDiagDeriv_single_xVar, apply_ite (offDiagDeriv _), map_zero,
      offDiagDeriv_single_pVar, ↓reduceIte]
    by_cases hi1 : i = r₁ <;> by_cases hi2 : i = r₂ <;> by_cases h12 : r₁ = r₂ <;>
      simp [hi1, hi2, h12, Ne.symm]
  | inr j =>
    rw [← pVar_def j]
    simp only [offDiagDeriv_single_pVar, apply_ite (offDiagDeriv _), map_neg, map_zero,
      offDiagDeriv_single_xVar]
    by_cases hjs : j = s <;> by_cases h12 : r₁ = r₂ <;> simp [hjs, h12, Ne.symm]

private theorem bracket_single_pp_apply {N : ℕ} (r s₁ s₂ : Fin N) (P : PhasePoly N) :
    ⁅offDiagDeriv (Matrix.single r s₁ 1), offDiagDeriv (Matrix.single r s₂ 1)⁆ P =
      pVar s₂ * MvPolynomial.pderiv (Sum.inr s₁) P -
        pVar s₁ * MvPolynomial.pderiv (Sum.inr s₂) P := by
  refine eq_mul_pderiv_sub_mul_pderiv_of_X _ (Sum.inr s₁) (Sum.inr s₂) (pVar s₂) (pVar s₁) ?_ P
  intro v; rw [Derivation.commutator_apply]; cases v with
  | inl i =>
    rw [← xVar_def i]
    simp only [offDiagDeriv_single_xVar, apply_ite (offDiagDeriv _), map_zero,
      offDiagDeriv_single_pVar]
    by_cases hir : i = r <;> by_cases h12 : s₁ = s₂ <;> simp [hir, h12, Ne.symm]
  | inr j =>
    rw [← pVar_def j]
    simp only [offDiagDeriv_single_pVar, apply_ite (offDiagDeriv _), map_neg, map_zero,
      offDiagDeriv_single_xVar, ↓reduceIte]
    by_cases hj1 : j = s₁ <;> by_cases hj2 : j = s₂ <;> by_cases h12 : s₁ = s₂ <;>
      simp [hj1, hj2, h12, Ne.symm]

private def cmRelFinEquiv (N : ℕ) (hN : 1 ≤ N) : Fin N ≃ Option (Fin (N - 1)) :=
  (finCongr (by omega : N = (N - 1) + 1)).trans (finSuccEquiv (N - 1))

private def relPairEquiv (N : ℕ) : Fin (N - 1) ⊕ Fin (N - 1) ≃ Fin (2 * (N - 1)) :=
  finSumFinEquiv.trans (finCongr (by omega : (N - 1) + (N - 1) = 2 * (N - 1)))

private def cmRelSplitEquiv (N : ℕ) (hN : 1 ≤ N) : PhaseVar N ≃ Fin (2 * (N - 1)) ⊕ Fin 2 :=
  let eFin0 := cmRelFinEquiv N hN
  let eSum0 : PhaseVar N ≃ (Fin (N - 1) ⊕ Fin (N - 1)) ⊕ Fin 2 :=
    { toFun := fun v => match v with
        | Sum.inl i => match eFin0 i with | none => Sum.inr 0 | some r => Sum.inl (Sum.inl r)
        | Sum.inr j => match eFin0 j with | none => Sum.inr 1 | some s => Sum.inl (Sum.inr s)
      invFun := fun w => match w with
        | Sum.inl (Sum.inl r) => Sum.inl (eFin0.symm (some r))
        | Sum.inl (Sum.inr s) => Sum.inr (eFin0.symm (some s))
        | Sum.inr 0 => Sum.inl (eFin0.symm none)
        | Sum.inr 1 => Sum.inr (eFin0.symm none)
      left_inv := fun v => by
        cases v with
        | inl i => rcases h : eFin0 i with _ | r <;> · dsimp only; rw [h]; simp [← h]
        | inr j => rcases h : eFin0 j with _ | s <;> · dsimp only; rw [h]; simp [← h]
      right_inv := fun w => by rcases w with (r | s) | k <;> [simp; simp; fin_cases k <;> simp] }
  eSum0.trans (Equiv.sumCongr (relPairEquiv N) (Equiv.refl (Fin 2)))

private theorem cmRelSplitEquiv_cm0 {N : ℕ} (hN : 1 ≤ N) :
    cmRelSplitEquiv N hN (Sum.inl ⟨0, hN⟩) = Sum.inr 0 := by simp [cmRelSplitEquiv, cmRelFinEquiv]
private theorem cmRelSplitEquiv_cm1 {N : ℕ} (hN : 1 ≤ N) :
    cmRelSplitEquiv N hN (Sum.inr ⟨0, hN⟩) = Sum.inr 1 := by simp [cmRelSplitEquiv, cmRelFinEquiv]
private theorem cmRelFinEquiv_symm_some_ne_zero {N : ℕ} (hN : 1 ≤ N) (r : Fin (N - 1)) :
    (cmRelFinEquiv N hN).symm (some r) ≠ ⟨0, hN⟩ := fun h => by
  have := congrArg (cmRelFinEquiv N hN) h; simp [cmRelFinEquiv] at this
private theorem cmRelSplitEquiv_rel_x {N : ℕ} (hN : 1 ≤ N) (r : Fin (N - 1)) :
    cmRelSplitEquiv N hN (Sum.inl ((cmRelFinEquiv N hN).symm (some r))) =
      Sum.inl (relPairEquiv N (Sum.inl r)) := by simp [cmRelSplitEquiv]
private theorem cmRelSplitEquiv_rel_p {N : ℕ} (hN : 1 ≤ N) (s : Fin (N - 1)) :
    cmRelSplitEquiv N hN (Sum.inr ((cmRelFinEquiv N hN).symm (some s))) =
      Sum.inl (relPairEquiv N (Sum.inr s)) := by simp [cmRelSplitEquiv]

private theorem rotDeriv_rel_eq_zero_of_single {N : ℕ} (hN2 : 2 ≤ N) {P : PhasePoly N}
    (hD_rel : ∀ r s : Fin N, r ≠ ⟨0, by omega⟩ → s ≠ ⟨0, by omega⟩ →
      offDiagDeriv (Matrix.single r s 1) P = 0) :
    let Ψ : PhasePoly N ≃ₐ[ℂ] MvPolynomial (Fin (2 * (N - 1))) (MvPolynomial (Fin 2) ℂ) :=
      (MvPolynomial.renameEquiv ℂ (cmRelSplitEquiv N (by omega))).trans
        (MvPolynomial.sumAlgEquiv ℂ (Fin (2 * (N - 1))) (Fin 2))
    ∀ a b : Fin (2 * (N - 1)), rotDeriv (MvPolynomial (Fin 2) ℂ) a b (Ψ P) = 0 := by
  have hN1 : 1 ≤ N := by omega
  let e0 := cmRelSplitEquiv N hN1
  let Ψ : PhasePoly N ≃ₐ[ℂ] MvPolynomial (Fin (2 * (N - 1))) (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.renameEquiv ℂ e0).trans
      (MvPolynomial.sumAlgEquiv ℂ (Fin (2 * (N - 1))) (Fin 2))
  change ∀ a b, rotDeriv (MvPolynomial (Fin 2) ℂ) a b (Ψ P) = 0
  have hΨ_X : ∀ a : Fin (2 * (N - 1)),
      MvPolynomial.X a = Ψ (MvPolynomial.X (e0.symm (Sum.inl a))) := fun a => by
    simp [Ψ, MvPolynomial.sumAlgEquiv_X_inl]
  have hΨ_pderiv : ∀ (a : Fin (2 * (N - 1))) (F : PhasePoly N),
      MvPolynomial.pderiv a (Ψ F) = Ψ (MvPolynomial.pderiv (e0.symm (Sum.inl a)) F) := fun a F => by
    dsimp [Ψ]; rw [MvPolynomial.pderiv_sumAlgEquiv]; congr 1
    have hinl : (Sum.inl a : Fin (2 * (N - 1)) ⊕ Fin 2) = e0 (e0.symm (Sum.inl a)) :=
      (e0.apply_symm_apply _).symm
    conv_lhs => rw [hinl]
    simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.pderiv_rename e0.injective]
  let relIdx (r : Fin (N - 1)) : Fin N := (cmRelFinEquiv N hN1).symm (some r)
  have hrel_ne0 : ∀ r : Fin (N - 1), relIdx r ≠ ⟨0, hN1⟩ := cmRelFinEquiv_symm_some_ne_zero hN1
  let k₀ : Fin (N - 1) := ⟨0, by omega⟩
  have hcomm_xx : ∀ r₁ r₂ : Fin (N - 1),
      xVar (relIdx r₂) * MvPolynomial.pderiv (Sum.inl (relIdx r₁)) P -
        xVar (relIdx r₁) * MvPolynomial.pderiv (Sum.inl (relIdx r₂)) P = 0 := fun r₁ r₂ => by
    rw [← bracket_single_xx_apply (relIdx r₁) (relIdx r₂) (relIdx k₀) P,
      Derivation.commutator_apply, hD_rel (relIdx r₁) (relIdx k₀) (hrel_ne0 r₁) (hrel_ne0 k₀),
      hD_rel (relIdx r₂) (relIdx k₀) (hrel_ne0 r₂) (hrel_ne0 k₀), map_zero, map_zero, sub_zero]
  have hcomm_pp : ∀ s₁ s₂ : Fin (N - 1),
      pVar (relIdx s₂) * MvPolynomial.pderiv (Sum.inr (relIdx s₁)) P -
        pVar (relIdx s₁) * MvPolynomial.pderiv (Sum.inr (relIdx s₂)) P = 0 := fun s₁ s₂ => by
    rw [← bracket_single_pp_apply (relIdx k₀) (relIdx s₁) (relIdx s₂) P,
      Derivation.commutator_apply, hD_rel (relIdx k₀) (relIdx s₁) (hrel_ne0 k₀) (hrel_ne0 s₁),
      hD_rel (relIdx k₀) (relIdx s₂) (hrel_ne0 k₀) (hrel_ne0 s₂), map_zero, map_zero, sub_zero]
  intro a b
  rw [rotDeriv, hΨ_pderiv a P, hΨ_pderiv b P, hΨ_X a, hΨ_X b, ← map_mul, ← map_mul, ← map_sub]
  suffices h : MvPolynomial.X (e0.symm (Sum.inl a)) * MvPolynomial.pderiv (e0.symm (Sum.inl b)) P -
      MvPolynomial.X (e0.symm (Sum.inl b)) * MvPolynomial.pderiv (e0.symm (Sum.inl a)) P = 0 by
    rw [h, map_zero]
  let u := (relPairEquiv N).symm a; let v := (relPairEquiv N).symm b
  have ha_eq : e0.symm (Sum.inl a) = e0.symm (Sum.inl (relPairEquiv N u)) := by simp [u]
  have hb_eq : e0.symm (Sum.inl b) = e0.symm (Sum.inl (relPairEquiv N v)) := by simp [v]
  rw [ha_eq, hb_eq]; rcases u with r₁ | s₁ <;> rcases v with r₂ | s₂
  · rw [← cmRelSplitEquiv_rel_x hN1 r₁, ← cmRelSplitEquiv_rel_x hN1 r₂,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← xVar_def, ← xVar_def]
    exact hcomm_xx r₂ r₁
  · rw [← cmRelSplitEquiv_rel_x hN1 r₁, ← cmRelSplitEquiv_rel_p hN1 s₂,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← xVar_def, ← pVar_def]
    have hD := hD_rel (relIdx r₁) (relIdx s₂) (hrel_ne0 r₁) (hrel_ne0 s₂)
    rw [offDiagDeriv_single_apply] at hD; linear_combination -hD
  · rw [← cmRelSplitEquiv_rel_p hN1 s₁, ← cmRelSplitEquiv_rel_x hN1 r₂,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← pVar_def, ← xVar_def]
    have hD := hD_rel (relIdx r₂) (relIdx s₁) (hrel_ne0 r₂) (hrel_ne0 s₁)
    rw [offDiagDeriv_single_apply] at hD; exact hD
  · rw [← cmRelSplitEquiv_rel_p hN1 s₁, ← cmRelSplitEquiv_rel_p hN1 s₂,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← pVar_def, ← pVar_def]
    exact hcomm_pp s₂ s₁

private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem sliceCM_coeff_extract
    (G : Polynomial (MvPolynomial (Fin 2) ℂ)) (H : Polynomial (Polynomial ℂ))
    (hEq : (∑ k ∈ G.support, MvPolynomial.C (Polynomial.X ^ (2 * k)) *
        MvPolynomial.map Polynomial.C (G.coeff k)) =
      Polynomial.aeval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ 2 +
        MvPolynomial.X 1 ^ 2) H) :
    ∀ k ∈ G.support, G.coeff k ∈ Algebra.adjoin ℂ
      ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) ℂ)) := fun k hk => by
  let hkPoly : Polynomial ℂ :=
    ∑ i ∈ H.support, Polynomial.C ((H.coeff i).coeff (2 * k)) * Polynomial.X ^ i
  have hG_eq : G.coeff k =
      Polynomial.aeval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2)
        hkPoly := by
    ext m
    have hcm := congrArg (fun R : MvPolynomial (Fin 2) (Polynomial ℂ) =>
      (R.coeff m).coeff (2 * k)) hEq
    have hLHS : ((∑ j ∈ G.support, MvPolynomial.C (Polynomial.X ^ (2 * j)) *
        MvPolynomial.map Polynomial.C (G.coeff j)).coeff m).coeff (2 * k) =
        (G.coeff k).coeff m := by
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        poly_coeff_sum]
      have h1 : ∀ j : ℕ,
          (Polynomial.X ^ (2 * j) * Polynomial.C ((G.coeff j).coeff m)).coeff (2 * k) =
          if j = k then (G.coeff k).coeff m else 0 := fun j => by
        rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : 2 * k ≠ 2 * j := by omega
          simp [hjk, hne]
      simp_rw [h1]; simp [hk]
    have hRHS : ((Polynomial.aeval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ 2 +
        MvPolynomial.X 1 ^ 2) H).coeff m).coeff (2 * k) =
        (Polynomial.aeval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2)
          hkPoly).coeff m := by
      conv_lhs => rw [H.as_sum_support_C_mul_X_pow]
      simp only [hkPoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      have hpow : ∀ i : ℕ,
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ 2 +
            MvPolynomial.X 1 ^ 2) ^ i =
          MvPolynomial.map Polynomial.C
            (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2) ^ i) :=
        fun i => by simp only [map_pow, map_add, MvPolynomial.map_X]
      simp_rw [hpow, MvPolynomial.coeff_map, poly_coeff_sum, Polynomial.coeff_mul_C]
    rw [← hLHS, hcm, hRHS]
  rw [hG_eq]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _

private def phaseVar1Equiv : PhaseVar 1 ≃ Fin 2 where
  toFun v := match v with | Sum.inl _ => 0 | Sum.inr _ => 1
  invFun k := match k with | 0 => Sum.inl 0 | 1 => Sum.inr 0
  left_inv v := by cases v with | inl i => fin_cases i; rfl | inr i => fin_cases i; rfl
  right_inv k := by fin_cases k <;> rfl

private theorem mem_energySubalgebra_one (Q : PhasePoly 1) (hFree : IsFreeConserved Q) :
    Q ∈ energySubalgebra 1 := by
  let R : MvPolynomial (Fin 2) ℂ := MvPolynomial.renameEquiv ℂ phaseVar1Equiv Q
  have hrot01 : rotDeriv ℂ 0 1 R = 0 := by
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.renameEquiv ℂ phaseVar1Equiv (xVar (0 : Fin 1)) := by
      simp [xVar_def, phaseVar1Equiv]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.renameEquiv ℂ phaseVar1Equiv (pVar (0 : Fin 1)) := by
      simp [pVar_def, phaseVar1Equiv]
    rw [rotDeriv]
    rw [show MvPolynomial.pderiv 0 R =
        MvPolynomial.renameEquiv ℂ phaseVar1Equiv (MvPolynomial.pderiv (Sum.inl 0) Q) from
      MvPolynomial.pderiv_rename phaseVar1Equiv.injective (Sum.inl 0) Q]
    rw [show MvPolynomial.pderiv 1 R =
        MvPolynomial.renameEquiv ℂ phaseVar1Equiv (MvPolynomial.pderiv (Sum.inr 0) Q) from
      MvPolynomial.pderiv_rename phaseVar1Equiv.injective (Sum.inr 0) Q]
    rw [hX0, hX1, ← map_mul, ← map_mul, ← map_sub]
    have hFree1 : freeTimeDeriv Q = 0 := (isFreeConserved_iff Q).mp hFree
    rw [freeTimeDeriv_def, Fin.sum_univ_one] at hFree1
    have hneg : xVar (0 : Fin 1) * MvPolynomial.pderiv (Sum.inr 0) Q -
        pVar (0 : Fin 1) * MvPolynomial.pderiv (Sum.inl 0) Q = 0 := by
      linear_combination -hFree1
    rw [hneg, map_zero]
  have hrot : ∀ i j : Fin 2, rotDeriv ℂ i j R = 0 := fun i j => by
    fin_cases i <;> fin_cases j
    · exact rotDeriv_self ℂ 0 R
    · exact hrot01
    · change rotDeriv ℂ 1 0 R = 0; rw [rotDeriv_swap, hrot01, neg_zero]
    · exact rotDeriv_self ℂ 1 R
  obtain ⟨g, hg⟩ := mem_adjoin_sum_sq_range 2 (le_refl 2) ℂ R hrot
  have htot : MvPolynomial.renameEquiv ℂ phaseVar1Equiv (totalEnergy 1) =
      ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ 2 := by
    rw [totalEnergy_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [xVar_def, pVar_def, map_add, map_pow, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, phaseVar1Equiv, Equiv.coe_fn_mk]
  have hQeq : Q = Polynomial.aeval (totalEnergy 1) g := by
    apply (MvPolynomial.renameEquiv ℂ phaseVar1Equiv).injective
    change R = (MvPolynomial.renameEquiv ℂ phaseVar1Equiv) (Polynomial.aeval (totalEnergy 1) g)
    rw [algHom_aeval_polynomial, htot, ← hg]
  rw [hQeq, energySubalgebra_def]
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
    (Polynomial.aeval_mem_adjoin_singleton ℂ (totalEnergy 1))

private theorem mem_energySubalgebra_ge_two {N : ℕ} (hN2 : 2 ≤ N) (Q : PhasePoly N)
    (hPerm : ∀ π : Equiv.Perm (Fin N), offDiagDeriv (Equiv.Perm.permMatrix ℝ π) Q = 0) :
    Q ∈ energySubalgebra N := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨O, hO1, _, hrow0⟩ := exists_orthoMatrix_row0_const hN1
  let Φ : PhasePoly N ≃ₐ[ℂ] PhasePoly N := orthoPhaseEquiv O hO1
  let P : PhasePoly N := Φ Q
  have hD_rel : ∀ r s : Fin N, r ≠ ⟨0, hN1⟩ → s ≠ ⟨0, hN1⟩ →
      offDiagDeriv (Matrix.single r s 1) P = 0 := fun r s hr hs => by
    let Ars : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => O r i * O s j)
    have hArs_mem := rankOne_mem_span_permMatrix (fun i => O r i) (fun j => O s j)
      (ortho_row_sum_eq_zero hO1 hrow0 hr) (ortho_row_sum_eq_zero hO1 hrow0 hs)
    have hΦ := orthoPhaseEquiv_offDiagDeriv O hO1 Ars Q
    rw [offDiagDeriv_mem_span_eq_zero hPerm hArs_mem, map_zero,
      single_eq_ortho_rankOne O hO1 r s] at hΦ
    exact hΦ.symm
  have hD_00 : offDiagDeriv (Matrix.single ⟨0, hN1⟩ ⟨0, hN1⟩ 1) P = 0 := by
    let A00 : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j => O ⟨0, hN1⟩ i * O ⟨0, hN1⟩ j)
    have hA00_eq : A00 = (1 / (N : ℝ)) • Matrix.of (fun _ _ : Fin N => (1 : ℝ)) := by
      ext i j; simp only [A00, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hrow0]
      rw [mul_one, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_pos.mpr hN1).le]
    have hA00_mem : A00 ∈
        Submodule.span ℝ (Set.range (fun π : Equiv.Perm (Fin N) => Equiv.Perm.permMatrix ℝ π)) := by
      rw [hA00_eq]; exact Submodule.smul_mem _ _ (constOne_mem_span_permMatrix N)
    have hΦ := orthoPhaseEquiv_offDiagDeriv O hO1 A00 Q
    rw [offDiagDeriv_mem_span_eq_zero hPerm hA00_mem, map_zero,
      single_eq_ortho_rankOne O hO1 ⟨0, hN1⟩ ⟨0, hN1⟩] at hΦ
    exact hΦ.symm
  let e0 := cmRelSplitEquiv N hN1
  let Ψ : PhasePoly N ≃ₐ[ℂ] MvPolynomial (Fin (2 * (N - 1))) (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.renameEquiv ℂ e0).trans
      (MvPolynomial.sumAlgEquiv ℂ (Fin (2 * (N - 1))) (Fin 2))
  have hΨ_rot := rotDeriv_rel_eq_zero_of_single hN2 hD_rel
  obtain ⟨G, hG⟩ := mem_adjoin_sum_sq_range (2 * (N - 1)) (by omega) (MvPolynomial (Fin 2) ℂ)
    (Ψ P) hΨ_rot
  let I0 : PhasePoly N := xVar ⟨0, hN1⟩ ^ 2 + pVar ⟨0, hN1⟩ ^ 2
  let I1 : PhasePoly N := Ψ.symm (∑ a : Fin (2 * (N - 1)), MvPolynomial.X a ^ 2)
  have hΨ_X : ∀ a : Fin (2 * (N - 1)),
      MvPolynomial.X a = Ψ (MvPolynomial.X (e0.symm (Sum.inl a))) := fun a => by
    simp [Ψ, MvPolynomial.sumAlgEquiv_X_inl]
  have hI1_eq : I1 = ∑ a : Fin (2 * (N - 1)), MvPolynomial.X (e0.symm (Sum.inl a)) ^ 2 := by
    dsimp [I1]; simp only [map_sum, map_pow]
    exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (Ψ.injective (by simp [hΨ_X]))
  have hI0_I1 : totalEnergy N = I0 + I1 := by
    rw [hI1_eq, totalEnergy_def, Finset.sum_add_distrib]
    have hsplit : (∑ v : PhaseVar N, MvPolynomial.X v ^ 2) =
        I0 + ∑ a : Fin (2 * (N - 1)), MvPolynomial.X (e0.symm (Sum.inl a)) ^ 2 := by
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_sum_type, Fin.sum_univ_two, add_comm]
      have hcm : MvPolynomial.X (e0.symm (Sum.inr 0)) ^ 2 +
          MvPolynomial.X (e0.symm (Sum.inr 1)) ^ 2 = I0 := by
        rw [← cmRelSplitEquiv_cm0 hN1, ← cmRelSplitEquiv_cm1 hN1,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← xVar_def, ← pVar_def]
      rw [hcm]
    simpa [xVar_def, pVar_def, Fintype.sum_sum_type] using hsplit
  let cmEmbed : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] PhasePoly N :=
    MvPolynomial.aeval ![xVar ⟨0, hN1⟩, pVar ⟨0, hN1⟩]
  have hΨ_symm_C : ∀ f : MvPolynomial (Fin 2) ℂ, Ψ.symm (MvPolynomial.C f) = cmEmbed f :=
    fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      change Ψ.symm (algebraMap ℂ _ c) = cmEmbed (MvPolynomial.C c)
      rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq]; simp [cmEmbed]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, hp, cmEmbed, MvPolynomial.aeval_X]; congr 1; fin_cases k
      · apply Ψ.injective; rw [AlgEquiv.apply_symm_apply, xVar_def]
        dsimp [Ψ]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          show e0 (Sum.inl ⟨0, hN1⟩) = Sum.inr 0 from cmRelSplitEquiv_cm0 hN1,
          MvPolynomial.sumAlgEquiv_X_inr]
      · apply Ψ.injective; rw [AlgEquiv.apply_symm_apply, pVar_def]
        dsimp [Ψ]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          show e0 (Sum.inr ⟨0, hN1⟩) = Sum.inr 1 from cmRelSplitEquiv_cm1 hN1,
          MvPolynomial.sumAlgEquiv_X_inr]
  have hP_decomp : P = ∑ k ∈ G.support, cmEmbed (G.coeff k) * I1 ^ k := by
    apply Ψ.injective; conv_lhs => rw [hG, G.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hΨ_symm_C, AlgEquiv.apply_symm_apply]; simp [I1]
  let r0 : Fin (N - 1) := ⟨0, by omega⟩
  let v_slice : PhaseVar N → MvPolynomial (Fin 2) (Polynomial ℂ) := fun v => match e0 v with
    | Sum.inr 0 => MvPolynomial.X 0 | Sum.inr 1 => MvPolynomial.X 1
    | Sum.inl a => if a = relPairEquiv N (Sum.inl r0) then MvPolynomial.C Polynomial.X else 0
  let sliceCM : PhasePoly N →ₐ[ℂ] MvPolynomial (Fin 2) (Polynomial ℂ) := MvPolynomial.aeval v_slice
  have hcm0 : e0 (Sum.inl ⟨0, hN1⟩) = Sum.inr 0 := cmRelSplitEquiv_cm0 hN1
  have hcm1 : e0 (Sum.inr ⟨0, hN1⟩) = Sum.inr 1 := cmRelSplitEquiv_cm1 hN1
  have hslice_x0 : sliceCM (xVar ⟨0, hN1⟩) = MvPolynomial.X 0 := by
    rw [xVar_def]; simp only [sliceCM, MvPolynomial.aeval_X, v_slice, hcm0]
  have hslice_p0 : sliceCM (pVar ⟨0, hN1⟩) = MvPolynomial.X 1 := by
    rw [pVar_def]; simp only [sliceCM, MvPolynomial.aeval_X, v_slice, hcm1]
  have hslice_I1 : sliceCM I1 = MvPolynomial.C (Polynomial.X ^ 2) := by
    rw [hI1_eq, map_sum, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ (relPairEquiv N (Sum.inl r0)))]
    have ht : sliceCM (MvPolynomial.X (e0.symm (Sum.inl (relPairEquiv N (Sum.inl r0)))) ^ 2) =
        MvPolynomial.C (Polynomial.X ^ 2) := by simp [sliceCM, v_slice]
    have hrest : ∑ a ∈ Finset.univ.erase (relPairEquiv N (Sum.inl r0)),
        sliceCM (MvPolynomial.X (e0.symm (Sum.inl a)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [sliceCM, v_slice, Finset.ne_of_mem_erase ha]
    rw [ht, hrest, add_zero]
  have hslice_cmEmbed : ∀ f : MvPolynomial (Fin 2) ℂ,
      sliceCM (cmEmbed f) = MvPolynomial.map Polynomial.C f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [cmEmbed]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, hp, cmEmbed, MvPolynomial.aeval_X, MvPolynomial.map_X]
      fin_cases k <;> simp [hslice_x0, hslice_p0]
  have hslice_P_eq : sliceCM P =
      ∑ k ∈ G.support, MvPolynomial.C (Polynomial.X ^ (2 * k)) *
        MvPolynomial.map Polynomial.C (G.coeff k) := by
    conv_lhs => rw [hP_decomp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hslice_cmEmbed, hslice_I1, ← map_pow, ← pow_mul]; ring
  have hslice_rot : rotDeriv (Polynomial ℂ) 0 1 (sliceCM P) = 0 := by
    have hp0 := pderiv_aeval_select v_slice 0 (Sum.inl ⟨0, hN1⟩)
      (by simp only [v_slice, hcm0, MvPolynomial.pderiv_X_self])
      (fun v hv => by
        have hne : e0 v ≠ Sum.inr 0 := fun h => hv (e0.injective (h.trans hcm0.symm))
        cases h : e0 v with
        | inl a => simp only [v_slice, h]; split_ifs <;> simp
        | inr k => fin_cases k <;> simp_all [v_slice]) P
    have hp1 := pderiv_aeval_select v_slice 1 (Sum.inr ⟨0, hN1⟩)
      (by simp only [v_slice, hcm1, MvPolynomial.pderiv_X_self])
      (fun v hv => by
        have hne : e0 v ≠ Sum.inr 1 := fun h => hv (e0.injective (h.trans hcm1.symm))
        cases h : e0 v with
        | inl a => simp only [v_slice, h]; split_ifs <;> simp
        | inr k => fin_cases k <;> simp_all [v_slice]) P
    rw [rotDeriv, hp0, hp1, ← hslice_x0, ← hslice_p0, ← map_mul, ← map_mul, ← map_sub]
    have hD0 := hD_00; rw [offDiagDeriv_single_apply] at hD0
    have hneg : xVar ⟨0, hN1⟩ * MvPolynomial.pderiv (Sum.inr ⟨0, hN1⟩) P -
        pVar ⟨0, hN1⟩ * MvPolynomial.pderiv (Sum.inl ⟨0, hN1⟩) P = 0 := by
      linear_combination -hD0
    rw [hneg, map_zero]
  obtain ⟨H, hH⟩ := mem_adjoin_sum_sq_fin2_range (Polynomial ℂ) hslice_rot
  have hcoeff_mem := sliceCM_coeff_extract G H (hslice_P_eq.symm.trans hH)
  have hP_mem : P ∈ Algebra.adjoin ℂ ({I0, I1} : Set (PhasePoly N)) := by
    rw [hP_decomp]
    refine Subalgebra.sum_mem _ fun k hk => Subalgebra.mul_mem _ ?_
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) k)
    have hmap : cmEmbed (G.coeff k) ∈ Subalgebra.map cmEmbed (Algebra.adjoin ℂ
        ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2} :
          Set (MvPolynomial (Fin 2) ℂ))) :=
      Subalgebra.mem_map.mpr ⟨G.coeff k, hcoeff_mem k hk, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton,
      show cmEmbed ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.X 1 ^ 2) = I0 by
        simp [cmEmbed, I0]] at hmap
    exact Algebra.adjoin_mono (by simp) hmap
  have hI0_mem : Φ.symm I0 ∈ energySubalgebra N := by
    have hcom := orthoPhaseEquiv_comEnergy hN1 O hO1 hrow0
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsymm : Φ.symm I0 = (1 / (N : ℂ)) • comEnergy N := by
      apply Φ.injective
      rw [AlgEquiv.apply_symm_apply, map_smul, hcom, smul_smul, one_div_mul_cancel hNne, one_smul]
    rw [hsymm, energySubalgebra_def]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _
  have hI1_mem : Φ.symm I1 ∈ energySubalgebra N := by
    have hI1_eq : I1 = totalEnergy N - I0 := by linear_combination -hI0_I1
    have htot : Φ.symm (totalEnergy N) = totalEnergy N := by
      apply Φ.injective; rw [AlgEquiv.apply_symm_apply]
      exact (orthoPhaseEquiv_totalEnergy O hO1).symm
    rw [hI1_eq, map_sub, htot]
    refine Subalgebra.sub_mem _ ?_ hI0_mem
    rw [energySubalgebra_def]; exact Algebra.subset_adjoin (by simp)
  rw [(AlgEquiv.symm_apply_apply Φ Q).symm]
  have hsub_map : Subalgebra.map (Φ.symm : PhasePoly N →ₐ[ℂ] PhasePoly N)
      (Algebra.adjoin ℂ ({I0, I1} : Set (PhasePoly N))) ≤ energySubalgebra N := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro x ⟨y, hy, rfl⟩; rcases hy with rfl | rfl <;> assumption
  exact hsub_map (Subalgebra.mem_map.mpr ⟨P, hP_mem, rfl⟩)

/-- Main Section 5 invariant-theory engine (`main2_copy_.tex:933–1044`):
any polynomial `Q : PhasePoly N` conserved under free motion and invariant under both `S_N^{(x)}`
and `S_N^{(p)}` lies in `energySubalgebra N = ℂ[E, E_{\mathrm{cm}}]`. -/
theorem mem_energySubalgebra_of_free_pos_mom_inv {N : ℕ} (Q : PhasePoly N)
    (hFree : IsFreeConserved Q) (hPos : IsPosPermInvariant Q) (hMom : IsMomPermInvariant Q) :
    Q ∈ energySubalgebra N := by
  have hPerm : ∀ π : Equiv.Perm (Fin N), offDiagDeriv (Equiv.Perm.permMatrix ℝ π) Q = 0 :=
    offDiagDeriv_permMatrix_eq_zero hFree hPos hMom
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · have hN : N = 0 := by omega
    subst hN
    have : IsEmpty (PhaseVar 0) :=
      ⟨fun v => by cases v with | inl i => exact i.elim0 | inr i => exact i.elim0⟩
    rw [MvPolynomial.eq_C_of_isEmpty Q]; exact Subalgebra.algebraMap_mem _ _
  · exact mem_energySubalgebra_one Q hFree
  · exact mem_energySubalgebra_ge_two hN2 Q hPerm

end

end Papers.arxiv_2607_18872
