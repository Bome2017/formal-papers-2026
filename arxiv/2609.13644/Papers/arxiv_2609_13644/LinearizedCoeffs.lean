module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linearized Polynomial Representations over Finite Fields of Characteristic Two

This module develops the unique linearized polynomial representation
`L(x) = \sum_{i=0}^{n-1} \ell_i x^{2^i}` (`\ell_i \in \mathbb{F}`) for
`\mathbb{F}_2`-linear endomorphisms `L : F \toₗ[\mathbb{Z}/2\mathbb{Z}] F` of a finite field `F`
of characteristic `2` and degree `n = [F : \mathbb{F}_2]`, together with the resulting coefficient
equations for compositions with semilinear maps `T_{a,r} = M_a \sigma^r` and
`U_{a,r} = M_{a^{-1}} \sigma^r` (`arXiv:2609.13644v1`, Sections 2 and 3).

## Main declarations

* `Papers.arxiv_2609_13644.evalLinearized`: the `F`-linear evaluation map sending a coefficient
  tuple `\ell : \mathrm{Fin}\ n \to F` to `x \mapsto \sum_{i=0}^{n-1} \ell_i x^{2^i}`.
* `Papers.arxiv_2609_13644.evalLinearized_injective`: injectivity of `evalLinearized`, proved
  via the degree bound `2^{n-1} < 2^n = |F|` on nonzero linearized polynomials.
* `Papers.arxiv_2609_13644.linearizedCoeffsEquiv`: the `F`-linear isomorphism
  `(\mathrm{Fin}\ n \to F) \simeqₗ[F] (F \toₗ[\mathbb{Z}/2\mathbb{Z}] F)`.
* `Papers.arxiv_2609_13644.linearizedCoeffs`: the unique linearized polynomial coefficient
  vector of an `\mathbb{F}_2`-linear endomorphism `L`.
* `Papers.arxiv_2609_13644.linearizedCoeffs_comp_semilinearCand`,
  `Papers.arxiv_2609_13644.linearizedCoeffs_semilinearCand_comp`: explicit coefficient formulas
  for `L \circ T_{a,r}` and `T_{a,r} \circ L`.
* `Papers.arxiv_2609_13644.linearizedCoeffs_eq_of_comp_semilinear_eq`: coefficient identity
  derived from `L \circ U_{a,r} = T_{a,r} \circ L` (`\label{prop:coefficient-compatibility}`).
* `Papers.arxiv_2609_13644.comp_semilinearCand_eq_iff_linearizedCoeffs`: coefficient
  characterization of centralizer elements `L T_{a,r} = T_{a,r} L` (`\label{equ5}`).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`):
  * `\label{prop:coefficient-compatibility}`: `evalLinearized`, `evalLinearized_injective`,
    `linearizedCoeffsEquiv`, `linearizedCoeffs`, `linearizedCoeffs_eq_of_comp_semilinear_eq`
  * `\label{equ5}`: `comp_semilinearCand_apply`, `semilinearCand_comp_apply`,
    `linearizedCoeffs_comp_semilinearCand`, `linearizedCoeffs_semilinearCand_comp`,
    `comp_semilinearCand_eq_iff_linearizedCoeffs`
-/

public section

namespace Papers.arxiv_2609_13644

/-! ### 1. Characteristic-Two Frobenius Power Identities -/

section FrobeniusPowers

private lemma add_pow_two_pow {F : Type*} [Field F] [CharP F 2] (x y : F) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_two]
    simp [CharTwo.two_eq_zero]

private lemma sum_pow_two_pow {ι F : Type*} [Field F] [CharP F 2] (s : Finset ι)
    (f : ι → F) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow, ih]

private lemma zmod_two_pow_two_pow (c : ZMod 2) (k : ℕ) : c ^ (2 ^ k) = c := by
  fin_cases c
  · exact zero_pow (Nat.two_pow_pos k).ne'
  · exact one_pow _

private lemma pow_two_pow_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) :
    x ^ (2 ^ Module.finrank (ZMod 2) F) = x := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
      Nat.card_zmod]
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_two_pow_mul_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (q : ℕ) :
    x ^ (2 ^ (Module.finrank (ZMod 2) F * q)) = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_two_pow_finrank]

private lemma pow_two_pow_mod_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (k : ℕ) :
    x ^ (2 ^ k) = x ^ (2 ^ (k % Module.finrank (ZMod 2) F)) := by
  conv_lhs => rw [← Nat.div_add_mod k (Module.finrank (ZMod 2) F), pow_add, pow_mul,
    pow_two_pow_mul_finrank]

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_eval_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

end FrobeniusPowers

/-! ### 2. Linearized Polynomial Evaluation and Unique Coefficients -/

section LinearizedRepresentation

/-- The `F`-linear map sending a coefficient vector `\ell : \mathrm{Fin}\ n \to F` to the
`\mathbb{F}_2`-linear endomorphism `x \mapsto \sum_{i=0}^{n-1} \ell_i x^{2^i}`. -/
noncomputable def evalLinearized (F : Type*) [Field F] [CharP F 2] [Algebra (ZMod 2) F] :
    (Fin (Module.finrank (ZMod 2) F) → F) →ₗ[F] (F →ₗ[ZMod 2] F) where
  toFun ℓ :=
    { toFun := fun x ↦ ∑ i : Fin (Module.finrank (ZMod 2) F), ℓ i * x ^ (2 ^ i.val)
      map_add' := fun x y ↦ by
        simp only [add_pow_two_pow, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, zmod_two_pow_two_pow]
        ring }
  map_add' ℓ₁ ℓ₂ := by
    ext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a ℓ := by
    ext x
    simp [mul_assoc, ← Finset.mul_sum]

@[simp, grind =]
theorem evalLinearized_apply {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    (ℓ : Fin (Module.finrank (ZMod 2) F) → F) (x : F) :
    evalLinearized F ℓ x = ∑ i : Fin (Module.finrank (ZMod 2) F), ℓ i * x ^ (2 ^ i.val) := by
  unfold evalLinearized
  rfl

/-- Injectivity of `evalLinearized`: any linearized polynomial
`\sum_{i=0}^{n-1} \ell_i x^{2^i}` vanishing on all of `F` has `\ell = 0`, because a nonzero
linearized polynomial has degree at most `2^{n-1} < 2^n = |F|`. -/
theorem evalLinearized_injective (F : Type*) [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] :
    Function.Injective (evalLinearized F) := by
  rw [injective_iff_map_eq_zero]
  intro ℓ hℓ
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let n := Module.finrank (ZMod 2) F
  let P : Polynomial F := ∑ i : Fin n, Polynomial.monomial (2 ^ i.val) (ℓ i)
  have hPcoeff : P.coeff (2 ^ i₀.val) = ℓ i₀ := by
    rw [poly_sum_coeff, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne'
      have hpow : 2 ^ i.val ≠ 2 ^ i₀.val :=
        fun h ↦ hne' (Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) h))
      simp [hpow]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hPcoeff
    exact hi₀ hPcoeff.symm
  have hdeg_le : P.natDegree ≤ 2 ^ (n - 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [poly_sum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_le : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
    have hpow_le : 2 ^ i.val ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi_le
    have hpow : 2 ^ i.val ≠ m := (Nat.lt_of_le_of_lt hpow_le hm).ne
    simp [hpow]
  have hn_pos : 0 < n := Module.finrank_pos
  have hdeg_lt : P.natDegree < 2 ^ n :=
    lt_of_le_of_lt hdeg_le
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.sub_lt hn_pos Nat.one_pos))
  have heval : ∀ x : F, P.eval x = 0 := by
    intro x
    rw [poly_eval_sum]
    simp only [Polynomial.eval_monomial]
    exact congrFun (congrArg DFunLike.coe hℓ) x
  let _ := Fintype.ofFinite F
  classical
  have hsub : (Finset.univ : Finset F).val ≤ P.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup)]
    intro x _
    exact (Polynomial.mem_roots hP0).mpr (heval x)
  have hcard_le : Fintype.card F ≤ P.natDegree := by
    calc
      Fintype.card F = (Finset.univ : Finset F).val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hcardF : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
      Nat.card_zmod]
  rw [hcardF] at hcard_le
  exact not_lt_of_ge hcard_le hdeg_lt

/-- The canonical `F`-linear isomorphism identifying coefficient tuples `\mathrm{Fin}\ n \to F`
with `\mathbb{F}_2`-linear endomorphisms `F \toₗ[\mathbb{Z}/2\mathbb{Z}] F`. -/
noncomputable def linearizedCoeffsEquiv (F : Type*) [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] :
    (Fin (Module.finrank (ZMod 2) F) → F) ≃ₗ[F] (F →ₗ[ZMod 2] F) :=
  LinearEquiv.ofBijective (evalLinearized F)
    ⟨evalLinearized_injective F,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((Module.finrank_fin_fun F).trans
          (Module.finrank_linearMap_self (ZMod 2) F F).symm)).mp
        (evalLinearized_injective F)⟩

@[simp]
theorem linearizedCoeffsEquiv_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (ℓ : Fin (Module.finrank (ZMod 2) F) → F) :
    linearizedCoeffsEquiv F ℓ = evalLinearized F ℓ := by
  unfold linearizedCoeffsEquiv
  rfl

/-- Unique linearized polynomial coefficient vector `\ell : \mathrm{Fin}\ n \to F` of an
`\mathbb{F}_2`-linear endomorphism `L : F \toₗ[\mathbb{Z}/2\mathbb{Z}] F`. -/
noncomputable def linearizedCoeffs {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) :
    Fin (Module.finrank (ZMod 2) F) → F :=
  (linearizedCoeffsEquiv F).symm L

@[simp]
theorem linearizedCoeffsEquiv_symm_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) :
    (linearizedCoeffsEquiv F).symm L = linearizedCoeffs L := by
  unfold linearizedCoeffs
  rfl

theorem linearizedCoeffs_injective {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] :
    Function.Injective (linearizedCoeffs (F := F)) :=
  (linearizedCoeffsEquiv F).symm.injective

@[simp]
theorem linearizedCoeffs_evalLinearized {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (ℓ : Fin (Module.finrank (ZMod 2) F) → F) :
    linearizedCoeffs (evalLinearized F ℓ) = ℓ :=
  (linearizedCoeffsEquiv F).symm_apply_apply ℓ

@[simp]
theorem evalLinearized_linearizedCoeffs {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) :
    evalLinearized F (linearizedCoeffs L) = L :=
  (linearizedCoeffsEquiv F).apply_symm_apply L

/-- Expansion `L(x) = \sum_{i=0}^{n-1} \ell_i x^{2^i}` in terms of `linearizedCoeffs L`. -/
theorem sum_linearizedCoeffs_mul_pow {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (x : F) :
    ∑ i : Fin (Module.finrank (ZMod 2) F), linearizedCoeffs L i * x ^ (2 ^ i.val) = L x :=
  congrFun (congrArg DFunLike.coe (evalLinearized_linearizedCoeffs L)) x

theorem eq_linearizedCoeffs_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F)
    (ℓ : Fin (Module.finrank (ZMod 2) F) → F) :
    linearizedCoeffs L = ℓ ↔ L = evalLinearized F ℓ :=
  (linearizedCoeffsEquiv F).symm_apply_eq

@[simp]
theorem linearizedCoeffs_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] :
    linearizedCoeffs (0 : F →ₗ[ZMod 2] F) = 0 :=
  (linearizedCoeffsEquiv F).symm.map_zero

@[simp]
theorem linearizedCoeffs_add {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L₁ L₂ : F →ₗ[ZMod 2] F) :
    linearizedCoeffs (L₁ + L₂) = linearizedCoeffs L₁ + linearizedCoeffs L₂ :=
  (linearizedCoeffsEquiv F).symm.map_add L₁ L₂

@[simp]
theorem linearizedCoeffs_smul {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : F) (L : F →ₗ[ZMod 2] F) :
    linearizedCoeffs (a • L) = a • linearizedCoeffs L :=
  (linearizedCoeffsEquiv F).symm.map_smul a L

end LinearizedRepresentation

/-! ### 3. Compositions with Semilinear Candidates -/

section SemilinearCompositions

private def shiftFin {n : ℕ} (hn : 0 < n) (r : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.val + (n - r % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp only
    have hr_lt : r % n < n := Nat.mod_lt r hn
    have hdiv : r % n + n * (r / n) = r := Nat.mod_add_div r n
    have hsum : i.val + r + (n - r % n) = i.val + n * (1 + r / n) := by
      calc
        i.val + r + (n - r % n) = i.val + (r % n + n * (r / n)) + (n - r % n) := by rw [hdiv]
        _ = i.val + n * (1 + r / n) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.isLt]
  right_inv k := by
    ext
    dsimp only
    have hr_lt : r % n < n := Nat.mod_lt r hn
    have hdiv : r % n + n * (r / n) = r := Nat.mod_add_div r n
    have hsum : k.val + (n - r % n) + r = k.val + n * (1 + r / n) := by
      calc
        k.val + (n - r % n) + r = k.val + (n - r % n) + (r % n + n * (r / n)) := by rw [hdiv]
        _ = k.val + n * (1 + r / n) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt k.isLt]

/-- Expansion of `L \circ T_{a,r}` in linearized polynomial form with exponents reduced
modulo `n`. -/
theorem comp_semilinearCand_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) (x : F) :
    (L ∘ₗ (semilinearCand a r).toLinearMap) x =
      ∑ i : Fin (Module.finrank (ZMod 2) F),
        (linearizedCoeffs L i * (a : F) ^ (2 ^ i.val)) *
          x ^ (2 ^ ((i.val + r) % Module.finrank (ZMod 2) F)) := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, semilinearCand_apply,
    ← sum_linearizedCoeffs_mul_pow L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm r i.val, pow_two_pow_mod_finrank x (i.val + r),
    mul_assoc]

/-- Expansion of `T_{a,r} \circ L` in linearized polynomial form with exponents reduced
modulo `n`. -/
theorem semilinearCand_comp_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) (x : F) :
    ((semilinearCand a r).toLinearMap ∘ₗ L) x =
      ∑ i : Fin (Module.finrank (ZMod 2) F),
        ((a : F) * (linearizedCoeffs L i) ^ (2 ^ r)) *
          x ^ (2 ^ ((i.val + r) % Module.finrank (ZMod 2) F)) := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, semilinearCand_apply,
    ← sum_linearizedCoeffs_mul_pow L x, sum_pow_two_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, pow_two_pow_mod_finrank x (i.val + r), mul_assoc]

/-- The `((i + r) \bmod n)`-th linearized polynomial coefficient of `L \circ T_{a,r}` equals
`\ell_i a^{2^i}`. -/
theorem linearizedCoeffs_comp_semilinearCand {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    linearizedCoeffs (L ∘ₗ (semilinearCand a r).toLinearMap)
        ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ Module.finrank_pos⟩ =
      linearizedCoeffs L i * (a : F) ^ (2 ^ i.val) := by
  let hn : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
  let e := shiftFin hn r
  let ℓ : Fin (Module.finrank (ZMod 2) F) → F :=
    fun k ↦ linearizedCoeffs L (e.symm k) * (a : F) ^ (2 ^ (e.symm k).val)
  have heq : L ∘ₗ (semilinearCand a r).toLinearMap = evalLinearized F ℓ := by
    ext x
    rw [comp_semilinearCand_apply, evalLinearized_apply,
      ← Equiv.sum_comp e (fun k ↦ ℓ k * x ^ (2 ^ k.val))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ℓ, Equiv.symm_apply_apply]
    rfl
  have hcoeff := congrFun ((eq_linearizedCoeffs_iff _ ℓ).mpr heq) (e i)
  have hcoeff' : linearizedCoeffs (L ∘ₗ (semilinearCand a r).toLinearMap) (e i) =
      linearizedCoeffs L i * (a : F) ^ (2 ^ i.val) := by
    simpa only [ℓ, Equiv.symm_apply_apply] using hcoeff
  exact hcoeff'

/-- The `((i + r) \bmod n)`-th linearized polynomial coefficient of `T_{a,r} \circ L` equals
`a \ell_i^{2^r}`. -/
theorem linearizedCoeffs_semilinearCand_comp {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    linearizedCoeffs ((semilinearCand a r).toLinearMap ∘ₗ L)
        ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ Module.finrank_pos⟩ =
      (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) := by
  let hn : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
  let e := shiftFin hn r
  let ℓ : Fin (Module.finrank (ZMod 2) F) → F :=
    fun k ↦ (a : F) * (linearizedCoeffs L (e.symm k)) ^ (2 ^ r)
  have heq : (semilinearCand a r).toLinearMap ∘ₗ L = evalLinearized F ℓ := by
    ext x
    rw [semilinearCand_comp_apply, evalLinearized_apply,
      ← Equiv.sum_comp e (fun k ↦ ℓ k * x ^ (2 ^ k.val))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ℓ, Equiv.symm_apply_apply]
    rfl
  have hcoeff := congrFun ((eq_linearizedCoeffs_iff _ ℓ).mpr heq) (e i)
  have hcoeff' : linearizedCoeffs ((semilinearCand a r).toLinearMap ∘ₗ L) (e i) =
      (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) := by
    simpa only [ℓ, Equiv.symm_apply_apply] using hcoeff
  exact hcoeff'

/-- Coefficient comparison identity (`\label{prop:coefficient-compatibility}`): if
`L \circ U_{a,r} = T_{a,r} \circ L`, then `a \ell_i^{2^r} = \ell_i (a^{-1})^{2^i}` for all `i`. -/
theorem linearizedCoeffs_eq_of_comp_semilinear_eq {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ)
    (h : L ∘ₗ (semilinearConjCand a r).toLinearMap = (semilinearCand a r).toLinearMap ∘ₗ L)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) =
      linearizedCoeffs L i * ((a⁻¹ : Fˣ) : F) ^ (2 ^ i.val) := by
  have hconj : semilinearConjCand a r = semilinearCand (F := F) a⁻¹ r := by
    ext x
    simp
  rw [hconj] at h
  have h1 := linearizedCoeffs_comp_semilinearCand L a⁻¹ r i
  have h2 := linearizedCoeffs_semilinearCand_comp L a r i
  rw [h] at h1
  exact h2.symm.trans h1

/-- Centralizer coefficient criterion (`\label{equ5}`): `L` commutes with `T_{a,r}` if and only
if `\ell_i^{2^r} = a^{2^i - 1} \ell_i` for every `0 \le i < n`. -/
theorem comp_semilinearCand_eq_iff_linearizedCoeffs {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (L : F →ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) :
    L ∘ₗ (semilinearCand a r).toLinearMap = (semilinearCand a r).toLinearMap ∘ₗ L ↔
      ∀ i : Fin (Module.finrank (ZMod 2) F),
        (linearizedCoeffs L i) ^ (2 ^ r) = (a : F) ^ (2 ^ i.val - 1) * linearizedCoeffs L i := by
  let hn : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
  let e := shiftFin hn r
  constructor
  · intro h i
    have h1 := linearizedCoeffs_comp_semilinearCand L a r i
    have h2 := linearizedCoeffs_semilinearCand_comp L a r i
    rw [h] at h1
    have heq : (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) =
        linearizedCoeffs L i * (a : F) ^ (2 ^ i.val) := h2.symm.trans h1
    have hpow : (a : F) ^ (2 ^ i.val) = (a : F) * (a : F) ^ (2 ^ i.val - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := i.val)), pow_add, pow_one,
        mul_comm]
    rw [hpow] at heq
    have heq' : (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) =
        (a : F) * ((a : F) ^ (2 ^ i.val - 1) * linearizedCoeffs L i) := by
      rw [heq, mul_comm (linearizedCoeffs L i), mul_assoc]
    exact mul_left_cancel₀ a.ne_zero heq'
  · intro hcoeff
    apply linearizedCoeffs_injective
    ext k
    obtain ⟨i, rfl⟩ := e.surjective k
    have h1 : linearizedCoeffs (L ∘ₗ (semilinearCand a r).toLinearMap) (e i) =
        linearizedCoeffs L i * (a : F) ^ (2 ^ i.val) :=
      linearizedCoeffs_comp_semilinearCand L a r i
    have h2 : linearizedCoeffs ((semilinearCand a r).toLinearMap ∘ₗ L) (e i) =
        (a : F) * (linearizedCoeffs L i) ^ (2 ^ r) :=
      linearizedCoeffs_semilinearCand_comp L a r i
    rw [h1, h2, hcoeff i]
    have hpow : (a : F) ^ (2 ^ i.val) = (a : F) * (a : F) ^ (2 ^ i.val - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := i.val)), pow_add, pow_one,
        mul_comm]
    rw [hpow, mul_comm (linearizedCoeffs L i), mul_assoc]

end SemilinearCompositions

end Papers.arxiv_2609_13644
