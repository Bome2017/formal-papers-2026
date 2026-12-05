module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.SeriesFaithfulness
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Classification of Fixed-Lowering $\mathfrak{sl}_2$-Triples and Shear Automorphisms

This module formalizes Theorem `thm:classification` in Section 2 of Kyle Singh,
*Fixed-lowering $\mathfrak{sl}_2$-triples for Laurent-shift operators: exact stencil endpoints
and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».normalH` and `Papers.«arxiv-2608.09962».normalE`: the normal-form
  Cartan and raising operators $H = 2(X + g)D - \lambda$ and $E = (X + g)^2 D - \lambda(X + g)$.
* `Papers.«arxiv-2608.09962».shearAut`: the CCR-preserving shear automorphism $\sigma_g$ of
  $\mathcal{A}$ sending $D \mapsto D$ and $X \mapsto X + g(D)$.

## Main statements

* `Papers.«arxiv-2608.09962».isSl2Triple_fixedLowering_iff` and
  `Papers.«arxiv-2608.09962».isSl2Triple_fixedLowering_shearAut_iff` (`thm:classification`):
  complete classification of $\mathfrak{sl}_2$-triples $(H, E, 1 - S)$ in $\mathcal{A}$ via
  unique $(g, \lambda) \in R \times \mathbb{K}$ and shear automorphisms $\sigma_g$.

## Source correspondence

* `eq:sl2-relations`, `thm:classification`, `eq:normal-form`, `eq:shear-automorphism` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped LieRing

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRingHelpers

variable {K : Type*} [CommRing K]

/-- Normal-form Cartan operator $H = 2(X + g)D - \lambda$ (`eq:normal-form`). -/
@[expose] def normalH (g : K[T;T⁻¹]) (lam : K) : LaurentShiftAlg K :=
  2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam

lemma normalH_def (g : K[T;T⁻¹]) (lam : K) :
    normalH g lam = 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam :=
  rfl

/-- Normal-form raising operator $E = (X + g)^2 D - \lambda(X + g)$ (`eq:normal-form`). -/
@[expose] def normalE (g : K[T;T⁻¹]) (lam : K) : LaurentShiftAlg K :=
  (opX + laurentEmbed g) ^ 2 * opD - algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed g)

lemma normalE_def (g : K[T;T⁻¹]) (lam : K) :
    normalE g lam =
      (opX + laurentEmbed g) ^ 2 * opD -
        algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed g) :=
  rfl

private lemma opD_eq_laurentEmbed :
    (opD : LaurentShiftAlg K) = laurentEmbed laurentD := by
  rw [laurentD_def, map_sub, laurentEmbed_T, map_one]
  rfl

private lemma laurentDeriv_laurentD :
    laurentDeriv (laurentD : K[T;T⁻¹]) = 1 := by
  simp [laurentD_def, laurentDeriv_T]

private lemma laurentDeriv_sq (r : K[T;T⁻¹]) :
    laurentDeriv (r ^ 2) = 2 * r * laurentDeriv r := by
  rw [sq, Derivation.leibniz]
  ring

private lemma opX_mul_opD :
    (opX : LaurentShiftAlg K) * opD = opD * opX - 1 := by
  have h := comm_opD_opX (K := K)
  rw [Ring.lie_def] at h
  calc (opX : LaurentShiftAlg K) * opD
      = opD * opX - (opD * opX - opX * opD) := by noncomm_ring
    _ = opD * opX - 1 := by rw [h]

private lemma opD_mul_opX :
    (opD : LaurentShiftAlg K) * opX = opX * opD + 1 := by
  rw [opX_mul_opD]
  noncomm_ring

private lemma opX_pow_comm_opD (j : ℕ) :
    (opX : LaurentShiftAlg K) ^ j * opD - opD * (opX : LaurentShiftAlg K) ^ j =
      -((j : K) • (opX : LaurentShiftAlg K) ^ (j - 1)) := by
  have h1 : (opX : LaurentShiftAlg K) * opD - opD * opX = -1 := by
    rw [opX_mul_opD]; noncomm_ring
  induction j with
  | zero => simp
  | succ j ih =>
    rcases j with _ | j
    · simpa using h1
    · change (opX : LaurentShiftAlg K) ^ (j + 1 + 1) * opD -
          opD * (opX : LaurentShiftAlg K) ^ (j + 1 + 1) =
          -(((j + 1 + 1 : ℕ) : K) • (opX : LaurentShiftAlg K) ^ (j + 1))
      have hcomm_split : (opX : LaurentShiftAlg K) ^ (j + 1 + 1) * opD -
          opD * (opX : LaurentShiftAlg K) ^ (j + 1 + 1) =
          opX * ((opX : LaurentShiftAlg K) ^ (j + 1) * opD -
            opD * (opX : LaurentShiftAlg K) ^ (j + 1)) +
          ((opX : LaurentShiftAlg K) * opD - opD * opX) *
            (opX : LaurentShiftAlg K) ^ (j + 1) := by
        rw [pow_succ']
        noncomm_ring
      have hsub2 : j + 1 - 1 = j := rfl
      rw [hcomm_split, ih, hsub2, h1, mul_neg, mul_smul_comm, ← pow_succ',
        Nat.cast_add (j + 1) 1, Nat.cast_one, add_smul, one_smul, neg_one_mul]
      abel

private lemma laurentEmbed_mul_opX (r : K[T;T⁻¹]) :
    laurentEmbed r * (opX : LaurentShiftAlg K) =
      opX * laurentEmbed r + laurentEmbed (laurentDeriv r) := by
  rw [opX_mul_laurentEmbed (K := K) r]
  noncomm_ring

private lemma laurentEmbed_mul_opX_sq (r : K[T;T⁻¹]) :
    laurentEmbed r * (opX : LaurentShiftAlg K) ^ 2 =
      (opX : LaurentShiftAlg K) ^ 2 * laurentEmbed r +
        2 * opX * laurentEmbed (laurentDeriv r) +
        laurentEmbed (laurentDeriv (laurentDeriv r)) := by
  calc laurentEmbed r * (opX : LaurentShiftAlg K) ^ 2
      = (laurentEmbed r * opX) * opX := by rw [sq, mul_assoc]
    _ = (opX * laurentEmbed r + laurentEmbed (laurentDeriv r)) * opX := by
          rw [laurentEmbed_mul_opX]
    _ = opX * (laurentEmbed r * opX) + laurentEmbed (laurentDeriv r) * opX := by noncomm_ring
    _ = _ := by rw [laurentEmbed_mul_opX, laurentEmbed_mul_opX, sq]; noncomm_ring

private lemma opX_sq_mul_opD :
    (opX : LaurentShiftAlg K) ^ 2 * opD = opD * (opX : LaurentShiftAlg K) ^ 2 - 2 * opX := by
  calc (opX : LaurentShiftAlg K) ^ 2 * opD
      = opX * ((opX : LaurentShiftAlg K) * opD) := by rw [sq, mul_assoc]
    _ = opX * (opD * opX - 1) := by rw [opX_mul_opD]
    _ = ((opX : LaurentShiftAlg K) * opD) * opX - opX := by noncomm_ring
    _ = (opD * opX - 1) * opX - opX := by rw [opX_mul_opD]
    _ = opD * (opX : LaurentShiftAlg K) ^ 2 - 2 * opX := by rw [sq]; noncomm_ring

private lemma opD_mul_opX_sq :
    (opD : LaurentShiftAlg K) * opX ^ 2 = opX ^ 2 * opD + 2 * opX := by
  rw [opX_sq_mul_opD]
  noncomm_ring

private lemma right_normal_form_unique_ring {r₁ r₂ : ℕ →₀ K[T;T⁻¹]}
    (h : (r₁.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
         (r₂.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj)) :
    r₁ = r₂ := by
  obtain ⟨r₀, _, huniq⟩ := exists_unique_right_normal_form
    (r₁.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj)
  exact (huniq r₁ rfl).trans (huniq r₂ h).symm

private lemma oreToAlg_bijective : Function.Bijective (oreToAlg (K := K)) := by
  have hσ : Function.Bijective (AlgHom.id K K[T;T⁻¹]) := Function.bijective_id
  let e := TauCeti.OreExtension.rightCoeffLinearEquiv (δ := negLaurentDeriv (K := K)) hσ
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hy_repr := (TauCeti.OreExtension.ofRightCoeff_rightCoeffLinearEquiv
      (δ := negLaurentDeriv (K := K)) hσ y).symm
    rw [hy_repr, TauCeti.OreExtension.ofRightCoeff_apply, Finsupp.sum, map_sum] at hy
    have hsum : ((e y).sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
        (0 : ℕ →₀ K[T;T⁻¹]).sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj := by
      rw [Finsupp.sum_zero_index, Finsupp.sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hy
      rw [map_mul, map_pow, oreToAlg_X, oreToAlg_C]
    have he0 := right_normal_form_unique_ring hsum
    rw [hy_repr, he0, map_zero]
  · intro a
    obtain ⟨r, hr, _⟩ := exists_unique_right_normal_form a
    refine ⟨TauCeti.OreExtension.ofRightCoeff r, ?_⟩
    rw [TauCeti.OreExtension.ofRightCoeff_apply, Finsupp.sum, map_sum, hr, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, oreToAlg_X, oreToAlg_C]

private def oreIso : LaurentOre K ≃ₐ[K] LaurentShiftAlg K :=
  AlgEquiv.ofBijective oreToAlg oreToAlg_bijective

private def oreShearHom (g : K[T;T⁻¹]) : LaurentOre K →ₐ[K] LaurentShiftAlg K :=
  TauCeti.OreExtension.liftAlgHom laurentEmbed (opX + laurentEmbed g) fun r ↦ by
    rw [AlgHom.id_apply, negLaurentDeriv_apply, map_neg, add_mul, mul_add,
      opX_mul_laurentEmbed (K := K) r]
    have hcomm : laurentEmbed r * laurentEmbed g = laurentEmbed g * laurentEmbed r := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm]
    abel

private lemma oreShearHom_C (g r : K[T;T⁻¹]) :
    oreShearHom g (TauCeti.OreExtension.C r) = laurentEmbed r :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ r

private lemma oreShearHom_X (g : K[T;T⁻¹]) :
    oreShearHom g (TauCeti.OreExtension.X : LaurentOre K) = opX + laurentEmbed g :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

private def shearEndHom (g : K[T;T⁻¹]) : LaurentShiftAlg K →ₐ[K] LaurentShiftAlg K :=
  (oreShearHom g).comp oreIso.symm.toAlgHom

private lemma shearEndHom_laurentEmbed (g r : K[T;T⁻¹]) :
    shearEndHom g (laurentEmbed r) = laurentEmbed r := by
  have hore : oreIso.symm (laurentEmbed r) = TauCeti.OreExtension.C r :=
    oreIso.injective (by simp [oreIso, oreToAlg_C])
  change oreShearHom g (oreIso.symm (laurentEmbed r)) = laurentEmbed r
  rw [hore, oreShearHom_C]

private lemma shearEndHom_opD (g : K[T;T⁻¹]) :
    shearEndHom g (opD : LaurentShiftAlg K) = opD := by
  rw [opD_eq_laurentEmbed, shearEndHom_laurentEmbed]

private lemma shearEndHom_opX (g : K[T;T⁻¹]) :
    shearEndHom g (opX : LaurentShiftAlg K) = opX + laurentEmbed g := by
  have hore : oreIso.symm (opX : LaurentShiftAlg K) = TauCeti.OreExtension.X :=
    oreIso.injective (by simp [oreIso, oreToAlg_X])
  change oreShearHom g (oreIso.symm (opX : LaurentShiftAlg K)) = opX + laurentEmbed g
  rw [hore, oreShearHom_X]

private lemma shearEndHom_zero :
    shearEndHom (0 : K[T;T⁻¹]) = AlgHom.id K (LaurentShiftAlg K) := by
  have h1 : oreShearHom (0 : K[T;T⁻¹]) = oreToAlg := by
    apply TauCeti.OreExtension.algHom_ext
    · intro r
      rw [oreShearHom_C, oreToAlg_C]
    · rw [oreShearHom_X, map_zero, add_zero, oreToAlg_X]
  ext a : 1
  change oreShearHom (0 : K[T;T⁻¹]) (oreIso.symm a) = a
  rw [h1]
  exact oreIso.apply_symm_apply a

private lemma shearEndHom_comp (g₁ g₂ : K[T;T⁻¹]) :
    (shearEndHom g₁).comp (shearEndHom g₂) = shearEndHom (g₁ + g₂) := by
  have h1 : (shearEndHom g₁).comp (oreShearHom g₂) = oreShearHom (g₁ + g₂) := by
    apply TauCeti.OreExtension.algHom_ext
    · intro r
      simp only [AlgHom.comp_apply, oreShearHom_C, shearEndHom_laurentEmbed]
    · simp only [AlgHom.comp_apply, oreShearHom_X, map_add,
        shearEndHom_opX, shearEndHom_laurentEmbed, add_assoc]
  ext a : 1
  change ((shearEndHom g₁).comp (oreShearHom g₂)) (oreIso.symm a) =
    oreShearHom (g₁ + g₂) (oreIso.symm a)
  rw [h1]

/-- The CCR-preserving shear $\mathbb{K}$-algebra automorphism $\sigma_g$ of $\mathcal{A}$
sending $D \mapsto D$ and $X \mapsto X + g(D)$, with inverse $\sigma_{-g}$
(`eq:shear-automorphism`). -/
def shearAut (g : K[T;T⁻¹]) : LaurentShiftAlg K ≃ₐ[K] LaurentShiftAlg K :=
  AlgEquiv.ofAlgHom (shearEndHom g) (shearEndHom (-g))
    (by rw [shearEndHom_comp, add_neg_cancel, shearEndHom_zero])
    (by rw [shearEndHom_comp, neg_add_cancel, shearEndHom_zero])

@[simp]
lemma shearAut_laurentEmbed (g r : K[T;T⁻¹]) :
    shearAut g (laurentEmbed r) = laurentEmbed r :=
  shearEndHom_laurentEmbed g r

@[simp]
lemma shearAut_opD (g : K[T;T⁻¹]) :
    shearAut g (opD : LaurentShiftAlg K) = opD :=
  shearEndHom_opD g

@[simp]
lemma shearAut_opX (g : K[T;T⁻¹]) :
    shearAut g (opX : LaurentShiftAlg K) = opX + laurentEmbed g :=
  shearEndHom_opX g

@[simp]
lemma shearAut_symm (g : K[T;T⁻¹]) :
    (shearAut g).symm = shearAut (-g) :=
  AlgEquiv.ext fun _ ↦ rfl

lemma shearAut_comp (g₁ g₂ : K[T;T⁻¹]) :
    (shearAut g₁).trans (shearAut g₂) = shearAut (g₂ + g₁) :=
  AlgEquiv.ext fun a ↦ DFunLike.congr_fun (shearEndHom_comp g₂ g₁) a

@[simp]
lemma shearAut_normalH_zero (g : K[T;T⁻¹]) (lam : K) :
    shearAut g (normalH 0 lam) = normalH g lam := by
  simp only [normalH, map_sub, map_mul, map_ofNat, AlgEquiv.commutes,
    shearAut_opX, shearAut_opD, map_zero, add_zero]

@[simp]
lemma shearAut_normalE_zero (g : K[T;T⁻¹]) (lam : K) :
    shearAut g (normalE 0 lam) = normalE g lam := by
  simp only [normalE, map_sub, map_mul, map_pow, AlgEquiv.commutes,
    shearAut_opX, shearAut_opD, map_zero, add_zero]

end CommRingHelpers

section FieldClassification

variable {K : Type*} [Field K] [CharZero K]

private lemma laurentDeriv_eq_zero_iff (r : K[T;T⁻¹]) :
    laurentDeriv r = 0 ↔ ∃ c : K, r = LaurentPolynomial.C c := by
  refine ⟨fun hr ↦ ?_, ?_⟩
  · refine ⟨r.coeff 0, ?_⟩
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · have hderiv : ∀ u : K[T;T⁻¹], (laurentDeriv u).coeff (j - 1) = (j : K) * u.coeff j := by
        intro u
        induction u using LaurentPolynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq, mul_add]
        | C_mul_T i a =>
          have hca : LaurentPolynomial.C a * LaurentPolynomial.T i = a • LaurentPolynomial.T i := by
            rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
          rw [hca, Derivation.map_smul, laurentDeriv_T, smul_smul, ← hca,
            LaurentPolynomial.smul_eq_C_mul, ← LaurentPolynomial.single_eq_C_mul_T,
            ← LaurentPolynomial.single_eq_C_mul_T]
          change (Finsupp.single (i - 1) (a * (i : K))) (j - 1) =
            (j : K) * (Finsupp.single i a) j
          simp only [Finsupp.single_apply]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · omega
          · omega
          · ring
      have hc := congrArg (fun u : K[T;T⁻¹] ↦ u.coeff (j - 1)) hr
      change (laurentDeriv r).coeff (j - 1) = 0 at hc
      rw [hderiv r, mul_eq_zero] at hc
      have hne : (j : K) ≠ 0 := Int.cast_ne_zero.mpr hj
      have hc0 : (LaurentPolynomial.C (r.coeff 0)).coeff j = 0 := by
        rw [← mul_one (LaurentPolynomial.C (r.coeff 0)), ← LaurentPolynomial.T_zero,
          ← LaurentPolynomial.single_eq_C_mul_T]
        change (Finsupp.single (0 : ℤ) (r.coeff 0)) j = 0
        rw [Finsupp.single_apply, ite_eq_right (Ne.symm hj)]
      rw [hc0]
      exact hc.resolve_left hne
  · rintro ⟨c, rfl⟩
    exact laurentDeriv_C c

private lemma laurentD_ne_zero : (laurentD : K[T;T⁻¹]) ≠ 0 := by
  intro hd0
  have hc := congrArg (fun u : K[T;T⁻¹] ↦ u.coeff (1 : ℤ)) hd0
  change (laurentD : K[T;T⁻¹]).coeff 1 = 0 at hc
  rw [laurentD_def, AddMonoidAlgebra.coeff_sub] at hc
  have h1 : (LaurentPolynomial.T (1 : ℤ) : K[T;T⁻¹]).coeff 1 = 1 := by
    rw [← one_mul (LaurentPolynomial.T (1 : ℤ)), ← map_one LaurentPolynomial.C,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (1 : ℤ) (1 : K)) 1 = 1
    simp
  have h0 : (1 : K[T;T⁻¹]).coeff 1 = 0 := by
    rw [← map_one LaurentPolynomial.C, ← mul_one (LaurentPolynomial.C (1 : K)),
      ← LaurentPolynomial.T_zero, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (0 : ℤ) (1 : K)) 1 = 0
    simp
  change (LaurentPolynomial.T (1 : ℤ) : K[T;T⁻¹]).coeff 1 - (1 : K[T;T⁻¹]).coeff 1 = 0 at hc
  rw [h1, h0] at hc
  norm_num at hc

private lemma two_laurent_ne_zero : (2 : K[T;T⁻¹]) ≠ 0 := by
  intro h2z
  have hev := congrArg evZero h2z
  have h2 : evZero (2 : K[T;T⁻¹]) = (2 : K) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rw [h2, map_zero] at hev
  exact two_ne_zero hev

omit [CharZero K] in
private lemma right_normal_form_unique {r₁ r₂ : ℕ →₀ K[T;T⁻¹]}
    (h : (r₁.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
         (r₂.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj)) :
    r₁ = r₂ := by
  obtain ⟨r₀, _, huniq⟩ := exists_unique_right_normal_form
    (r₁.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj)
  exact (huniq r₁ rfl).trans (huniq r₂ h).symm

private lemma normalH_ne_zero (g : K[T;T⁻¹]) (lam : K) :
    normalH g lam ≠ 0 := by
  intro h0
  have h1 : (Finsupp.single 1 (2 * laurentD) +
      Finsupp.single 0 (2 * laurentD * g - LaurentPolynomial.C lam)).sum
      (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
      (0 : ℕ →₀ K[T;T⁻¹]).sum
        (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) := by
    rw [Finsupp.sum_add_index' (by intro j; simp) (by intro j a b; simp [map_add, mul_add]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_zero_index, pow_one, pow_zero, one_mul, map_mul, map_ofNat, map_sub,
      map_mul, map_mul, map_ofNat, laurentEmbed_C, ← opD_eq_laurentEmbed,
      ← algebraMap_laurentShiftAlg]
    have hnorm : (opX : LaurentShiftAlg K) * (2 * opD) +
        (2 * opD * laurentEmbed g - algebraMap K (LaurentShiftAlg K) lam) = normalH g lam := by
      have hd_g : (opD : LaurentShiftAlg K) * laurentEmbed g = laurentEmbed g * opD := by
        rw [opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm]
      rw [normalH]
      calc (opX : LaurentShiftAlg K) * (2 * opD) +
            (2 * opD * laurentEmbed g - algebraMap K (LaurentShiftAlg K) lam)
          = 2 * opX * opD + 2 * (opD * laurentEmbed g) -
              algebraMap K (LaurentShiftAlg K) lam := by noncomm_ring
        _ = 2 * opX * opD + 2 * (laurentEmbed g * opD) -
              algebraMap K (LaurentShiftAlg K) lam := by rw [hd_g]
        _ = 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam := by
              noncomm_ring
    rw [hnorm, h0]
  have heq := right_normal_form_unique h1
  have h1c := congrFun (congrArg DFunLike.coe heq) 1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply] at h1c
  have h01 : (Finsupp.single 0 (2 * laurentD * g - LaurentPolynomial.C lam)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)
  rw [h01, add_zero] at h1c
  exact mul_ne_zero two_laurent_ne_zero laurentD_ne_zero h1c

omit [CharZero K] in
private lemma comm_right_normal_form_opD (r : ℕ →₀ K[T;T⁻¹]) :
    (r.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) * opD -
      opD * (r.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
      (Finsupp.onFinset (r.support.image (fun j ↦ j - 1))
        (fun k ↦ -((k + 1 : ℕ) : K) • r (k + 1))
        (fun k hk ↦ by
          have hr_ne : r (k + 1) ≠ 0 := by
            intro h0
            simp [h0] at hk
          exact Finset.mem_image.mpr
            ⟨k + 1, Finsupp.mem_support_iff.mpr hr_ne, Nat.add_sub_cancel k 1⟩)).sum
        (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) := by
  classical
  set s₂ : Finset ℕ := (r.support.erase 0).image (fun j ↦ j - 1)
  set f_on : ℕ →₀ K[T;T⁻¹] := Finsupp.onFinset (r.support.image (fun j ↦ j - 1))
    (fun k ↦ -((k + 1 : ℕ) : K) • r (k + 1))
    (fun k hk ↦ by
      have hr_ne : r (k + 1) ≠ 0 := by
        intro h0
        simp [h0] at hk
      exact Finset.mem_image.mpr
        ⟨k + 1, Finsupp.mem_support_iff.mpr hr_ne, Nat.add_sub_cancel k 1⟩)
  have h_f_on : f_on.sum (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
      ∑ k ∈ s₂, (opX : LaurentShiftAlg K) ^ k * laurentEmbed (f_on k) := by
    rw [Finsupp.sum]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ by
      simp [Finsupp.notMem_support_iff.mp hk])
    rw [Finsupp.mem_support_iff] at hk
    have hr_ne : r (k + 1) ≠ 0 := by
      intro h0
      apply hk
      simp [f_on, h0]
    exact Finset.mem_image.mpr ⟨k + 1,
      Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, Finsupp.mem_support_iff.mpr hr_ne⟩,
      Nat.add_sub_cancel k 1⟩
  rw [h_f_on, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : (∑ j ∈ r.support,
      ((opX : LaurentShiftAlg K) ^ j * laurentEmbed (r j) * opD -
        opD * ((opX : LaurentShiftAlg K) ^ j * laurentEmbed (r j)))) =
      ∑ j ∈ r.support.erase 0,
        (opX : LaurentShiftAlg K) ^ (j - 1) * laurentEmbed (-((j : K) • r j)) := by
    rw [← Finset.sum_subset (Finset.erase_subset 0 r.support) (fun j _ hj ↦ by
      have hj0 : j = 0 := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, ‹_›⟩)
      subst hj0
      rw [pow_zero, one_mul, opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm, sub_self])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hc : laurentEmbed (r j) * (opD : LaurentShiftAlg K) = opD * laurentEmbed (r j) := by
      rw [opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm]
    have hsplit : (opX : LaurentShiftAlg K) ^ j * laurentEmbed (r j) * opD -
        opD * ((opX : LaurentShiftAlg K) ^ j * laurentEmbed (r j)) =
        ((opX : LaurentShiftAlg K) ^ j * opD - opD * (opX : LaurentShiftAlg K) ^ j) *
          laurentEmbed (r j) := by
      calc _ = (opX : LaurentShiftAlg K) ^ j * (laurentEmbed (r j) * opD) -
            opD * (opX : LaurentShiftAlg K) ^ j * laurentEmbed (r j) := by noncomm_ring
        _ = _ := by rw [hc]; noncomm_ring
    rw [hsplit, opX_pow_comm_opD]
    rcases j with _ | j
    · exact False.elim (hj0 rfl)
    · simp only [Nat.add_sub_cancel, map_neg, map_smul, mul_neg, neg_mul, smul_mul_assoc,
        mul_smul_comm]
  rw [hterm]
  refine Finset.sum_nbij'
    (fun j ↦ j - 1)
    (fun k ↦ k + 1)
    (fun j hj ↦ Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    (fun k hk ↦ ?_)
    (fun j hj ↦ Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1))
    (fun k _ ↦ Nat.add_sub_cancel k 1)
    (fun j hj ↦ ?_)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1)]
  · have h1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)
    simp only [f_on, Finsupp.onFinset_apply, h1, map_neg, map_smul, mul_neg, neg_smul,
      mul_smul_comm]

private lemma riccati_ode_solve (phi psi : K[T;T⁻¹])
    (hode : 2 * laurentD * laurentDeriv psi + 2 * psi =
      laurentD * laurentDeriv (laurentDeriv phi) + phi * laurentDeriv phi) :
    let lam : K := -evZero phi
    ∃ g : K[T;T⁻¹],
      phi = 2 * laurentD * g - LaurentPolynomial.C lam ∧
      psi = laurentD * laurentDeriv g + laurentD * g ^ 2 - lam • g := by
  intro lam
  have hd2 : laurentDeriv (2 : K[T;T⁻¹]) = 0 := by
    rw [← one_add_one_eq_two, map_add, Derivation.map_one_eq_zero, add_zero]
  have htot : laurentDeriv (2 * laurentD * psi -
      (laurentD * laurentDeriv phi - phi + (1 / 2 : K) • phi ^ 2)) = 0 := by
    rw [map_sub, map_add, map_sub, Derivation.leibniz, Derivation.leibniz,
      Derivation.leibniz, Derivation.map_smul, laurentDeriv_sq, hd2, laurentDeriv_laurentD]
    simp only [mul_one, add_zero, smul_eq_mul, mul_zero]
    have hhalf : (1 / 2 : K) • (2 * phi * laurentDeriv phi) = phi * laurentDeriv phi := by
      rw [two_mul, add_mul, smul_add, ← add_smul, add_halves, one_smul]
    rw [hhalf]
    linear_combination hode
  obtain ⟨C₀, hC₀⟩ := (laurentDeriv_eq_zero_iff _).mp htot
  have hint : 2 * laurentD * psi =
      laurentD * laurentDeriv phi - phi + (1 / 2 : K) • phi ^ 2 + LaurentPolynomial.C C₀ := by
    linear_combination hC₀
  have hC₀_val : C₀ = evZero phi - (1 / 2 : K) * (evZero phi) ^ 2 := by
    have hev := congrArg evZero hint
    simp only [map_add, map_sub, map_mul, map_pow, evZero_laurentD, evZero_C,
      mul_zero, zero_mul, zero_sub, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap] at hev
    linear_combination -hev
  have hphi0 : evZero (phi + LaurentPolynomial.C lam) = 0 := by simp [lam]
  obtain ⟨g₀, hg₀⟩ := (evZero_eq_zero_iff _).mp hphi0
  have h2g_fn : ∀ u : K[T;T⁻¹], 2 * laurentD * ((1 / 2 : K) • u) = laurentD * u := by
    intro u
    rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
    calc 2 * laurentD * (LaurentPolynomial.C (1 / 2) * u)
        = laurentD * ((LaurentPolynomial.C (1 / 2) + LaurentPolynomial.C (1 / 2)) * u) := by
            rw [two_mul]; ring
      _ = laurentD * u := by rw [← map_add, add_halves, map_one, one_mul]
  refine ⟨(1 / 2 : K) • g₀, ?_, ?_⟩
  · have h2g := h2g_fn g₀
    linear_combination hg₀ - h2g
  · set g : K[T;T⁻¹] := (1 / 2 : K) • g₀
    have hphi_eq : phi = 2 * laurentD * g - LaurentPolynomial.C lam := by
      have h2g := h2g_fn g₀
      dsimp only [g]
      linear_combination hg₀ - h2g
    have hd_phi_eq : laurentDeriv phi = 2 * laurentD * laurentDeriv g + 2 * g := by
      rw [hphi_eq, map_sub, laurentDeriv_C, sub_zero, Derivation.leibniz,
        Derivation.leibniz, hd2, laurentDeriv_laurentD]
      ring
    have h2d_psi : 2 * laurentD * psi =
        2 * laurentD * (laurentD * laurentDeriv g + laurentD * g ^ 2 - lam • g) := by
      rw [hint, hC₀_val, hd_phi_eq, hphi_eq]
      simp only [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, map_sub,
        map_mul, map_pow, map_neg, evZero_laurentD, evZero_C,
        mul_zero, zero_mul, zero_sub]
      have hhalf2 : LaurentPolynomial.C (1 / 2 : K) * 4 = 2 := by
        have h4 : (4 : K[T;T⁻¹]) = (1 + 1) + (1 + 1) := by norm_num
        rw [h4, mul_add, mul_add, mul_one, ← map_add, add_halves (1 : K), map_one,
          one_add_one_eq_two]
      calc laurentD * (2 * laurentD * laurentDeriv g + 2 * g) -
            (2 * laurentD * g - LaurentPolynomial.C lam) +
            LaurentPolynomial.C (1 / 2 : K) * (2 * laurentD * g - LaurentPolynomial.C lam) ^ 2 +
            (-LaurentPolynomial.C lam -
              LaurentPolynomial.C (1 / 2 : K) * (-LaurentPolynomial.C lam) ^ 2)
          = 2 * laurentD ^ 2 * laurentDeriv g +
              (LaurentPolynomial.C (1 / 2 : K) * 4) * laurentD ^ 2 * g ^ 2 -
              (LaurentPolynomial.C (1 / 2 : K) * 4) * laurentD * g * LaurentPolynomial.C lam := by
            ring
        _ = 2 * laurentD ^ 2 * laurentDeriv g + 2 * laurentD ^ 2 * g ^ 2 -
              2 * laurentD * g * LaurentPolynomial.C lam := by rw [hhalf2]
        _ = 2 * laurentD *
              (laurentD * laurentDeriv g + laurentD * g ^ 2 -
                LaurentPolynomial.C lam * g) := by ring
    exact mul_left_cancel₀ (mul_ne_zero two_laurent_ne_zero laurentD_ne_zero) h2d_psi

private lemma isSl2Triple_fixedLowering_forward (H E : LaurentShiftAlg K)
    (htriple : IsSl2Triple H E (opF : LaurentShiftAlg K)) :
    ∃! p : K[T;T⁻¹] × K, H = normalH p.1 p.2 ∧ E = normalE p.1 p.2 := by
  classical
  obtain ⟨rH, hrH, _⟩ := exists_unique_right_normal_form H
  obtain ⟨rE, hrE, _⟩ := exists_unique_right_normal_form E
  -- Step 1: `[H, F] = -2 F` gives `[H, D] = -2 D`
  have hHD : H * opD - opD * H = -(2 • opD) := by
    have hHF := htriple.lie_h_f_nsmul
    rw [Ring.lie_def, opF_eq_neg_opD] at hHF
    calc H * opD - opD * H = -(H * (-opD) - (-opD) * H) := by noncomm_ring
      _ = -(-(2 • (-opD))) := by rw [hHF]
      _ = -(2 • opD) := by simp [smul_neg]
  have hHD_nf : (Finsupp.onFinset (rH.support.image (fun j ↦ j - 1))
      (fun k ↦ -((k + 1 : ℕ) : K) • rH (k + 1))
      (fun k hk ↦ by
        have hr_ne : rH (k + 1) ≠ 0 := by
          intro h0
          simp [h0] at hk
        exact Finset.mem_image.mpr ⟨k + 1, Finsupp.mem_support_iff.mpr hr_ne, rfl⟩)).sum
      (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
      (Finsupp.single 0 (-2 * laurentD)).sum
        (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) := by
    rw [← comm_right_normal_form_opD, ← hrH, hHD, Finsupp.sum_single_index (by simp),
      pow_zero, one_mul, map_mul, map_neg, map_ofNat, ← opD_eq_laurentEmbed, two_smul]
    noncomm_ring
  have hH_coeff := right_normal_form_unique hHD_nf
  have hrH_1 : rH 1 = 2 * laurentD := by
    have h0 := congrFun (congrArg DFunLike.coe hH_coeff) 0
    simp only [Finsupp.onFinset_apply, Finsupp.single_eq_same, zero_add] at h0
    have h0' : -((1 : K) • rH 1) = -2 * laurentD := by
      simpa [Nat.cast_one] using h0
    rw [one_smul] at h0'
    linear_combination -h0'
  have hrH_ge2 : ∀ j : ℕ, 2 ≤ j → rH j = 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hk := congrFun (congrArg DFunLike.coe hH_coeff) k
    have hne : (0 : ℕ) ≠ k := by omega
    simp only [Finsupp.onFinset_apply] at hk
    rw [Finsupp.single_eq_of_ne hne.symm] at hk
    have hkne : (((k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [neg_smul, neg_eq_zero, smul_eq_zero] at hk
    exact hk.resolve_left hkne
  let phi : K[T;T⁻¹] := rH 0
  have hH_form : H = 2 * opX * opD + laurentEmbed phi := by
    rw [hrH, Finsupp.sum, Finset.sum_subset (s₂ := {0, 1})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact Finsupp.mem_support_iff.mp hj (hrH_ge2 j (by omega)))
      (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj])]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [pow_zero, one_mul, pow_one, hrH_1, phi, map_mul, map_ofNat, ← opD_eq_laurentEmbed]
    noncomm_ring
  -- Step 2: `[E, F] = H` gives `E * D - D * E = -H`
  have hED : E * opD - opD * E = -H := by
    have hEF := htriple.lie_e_f
    rw [Ring.lie_def, opF_eq_neg_opD] at hEF
    calc E * opD - opD * E = -(E * (-opD) - (-opD) * E) := by noncomm_ring
      _ = -H := by rw [hEF]
  have hED_nf : (Finsupp.onFinset (rE.support.image (fun j ↦ j - 1))
      (fun k ↦ -((k + 1 : ℕ) : K) • rE (k + 1))
      (fun k hk ↦ by
        have hr_ne : rE (k + 1) ≠ 0 := by
          intro h0
          simp [h0] at hk
        exact Finset.mem_image.mpr ⟨k + 1, Finsupp.mem_support_iff.mpr hr_ne, rfl⟩)).sum
      (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) =
      (Finsupp.single 1 (-2 * laurentD) + Finsupp.single 0 (-phi)).sum
        (fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj) := by
    rw [← comm_right_normal_form_opD, ← hrE, hED, hH_form,
      Finsupp.sum_add_index' (by intro k; simp) (by intro k a b; simp [map_add, mul_add]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      pow_one, pow_zero, one_mul, map_mul, map_neg, map_ofNat, map_neg,
      ← opD_eq_laurentEmbed]
    noncomm_ring
  have hE_coeff := right_normal_form_unique hED_nf
  have hrE_1 : rE 1 = phi := by
    have h0 := congrFun (congrArg DFunLike.coe hE_coeff) 0
    have hne : (1 : ℕ) ≠ 0 := by decide
    simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
    rw [Finsupp.single_eq_of_ne hne.symm, zero_add] at h0
    have h0' : -((1 : K) • rE 1) = -phi := by simpa [Nat.cast_one] using h0
    rw [one_smul] at h0'
    exact neg_inj.mp h0'
  have hrE_2 : rE 2 = laurentD := by
    have h1 := congrFun (congrArg DFunLike.coe hE_coeff) 1
    have hne : (0 : ℕ) ≠ 1 := by decide
    simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
    rw [Finsupp.single_eq_of_ne hne.symm, add_zero] at h1
    have h1' : -((2 : K) • rE 2) = -((2 : K) • laurentD) := by
      have h1a : -((2 : K) • rE 2) = -((2 : K[T;T⁻¹]) * laurentD) := by
        simpa [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] using h1
      have h2a : (2 : K) • laurentD = (2 : K[T;T⁻¹]) * laurentD := by
        rw [Algebra.smul_def, map_ofNat]
      rw [h2a]
      exact h1a
    have h2' : (2 : K) • rE 2 = (2 : K) • laurentD := neg_inj.mp h1'
    have h2'' := congrArg (fun u : K[T;T⁻¹] ↦ (2⁻¹ : K) • u) h2'
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul] at h2''
    exact h2''
  have hrE_ge3 : ∀ j : ℕ, 3 ≤ j → rE j = 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hk := congrFun (congrArg DFunLike.coe hE_coeff) k
    have hne1 : (1 : ℕ) ≠ k := by omega
    have hne0 : (0 : ℕ) ≠ k := by omega
    simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply] at hk
    rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne0.symm, add_zero] at hk
    have hkne : (((k + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [neg_smul, neg_eq_zero, smul_eq_zero] at hk
    exact hk.resolve_left hkne
  let psi : K[T;T⁻¹] := rE 0
  have hE_form : E = opX ^ 2 * opD + opX * laurentEmbed phi + laurentEmbed psi := by
    rw [hrE, Finsupp.sum, Finset.sum_subset (s₂ := {0, 1, 2})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact Finsupp.mem_support_iff.mp hj (hrE_ge3 j (by omega)))
      (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj])]
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [pow_zero, one_mul, pow_one, hrE_1, hrE_2, psi, ← opD_eq_laurentEmbed]
    abel
  -- Step 3: `[H, E] = 2 E` yields `2 D ψ' + 2 ψ = D φ'' + φ φ'`
  have hHE := htriple.lie_h_e_nsmul
  rw [Ring.lie_def, two_smul, hH_form, hE_form] at hHE
  have hd_comm : ∀ r : K[T;T⁻¹],
      laurentEmbed r * (opD : LaurentShiftAlg K) = opD * laurentEmbed r := by
    intro r
    rw [opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm]
  have c1 : (2 * (opX : LaurentShiftAlg K) * opD) * (opX ^ 2 * opD) -
      (opX ^ 2 * opD) * (2 * opX * opD) = 2 * opX ^ 2 * opD := by
    calc _ = 2 * opX * ((opD : LaurentShiftAlg K) * opX ^ 2) * opD -
          2 * opX ^ 2 * (opD * opX) * opD := by noncomm_ring
      _ = 2 * opX * (opX ^ 2 * opD + 2 * opX) * opD -
          2 * opX ^ 2 * (opX * opD + 1) * opD := by rw [opD_mul_opX_sq, opD_mul_opX]
      _ = 2 * ((opX : LaurentShiftAlg K) * opX ^ 2 - opX ^ 2 * opX) * opD ^ 2 +
          (4 * ((opX : LaurentShiftAlg K) * opX) - 2 * opX ^ 2) * opD := by
          rw [sq]; noncomm_ring
      _ = _ := by
          have hx3 : (opX : LaurentShiftAlg K) * opX ^ 2 = opX ^ 2 * opX := by
            rw [← pow_succ', ← pow_succ]
          have hx2 : (opX : LaurentShiftAlg K) * opX = opX ^ 2 := (sq _).symm
          rw [hx3, sub_self, mul_zero, zero_mul, zero_add, hx2]
          noncomm_ring
  have c2 : (2 * (opX : LaurentShiftAlg K) * opD) * (opX * laurentEmbed phi) -
      (opX * laurentEmbed phi) * (2 * opX * opD) =
      2 * opX * laurentEmbed phi - 2 * opX * opD * laurentEmbed (laurentDeriv phi) := by
    calc _ = 2 * opX * ((opD : LaurentShiftAlg K) * opX) * laurentEmbed phi -
          2 * opX * (laurentEmbed phi * opX) * opD := by noncomm_ring
      _ = 2 * opX * (opX * opD + 1) * laurentEmbed phi -
          2 * opX * (opX * laurentEmbed phi + laurentEmbed (laurentDeriv phi)) * opD := by
          rw [opD_mul_opX, laurentEmbed_mul_opX]
      _ = 2 * opX ^ 2 * ((opD : LaurentShiftAlg K) * laurentEmbed phi -
            laurentEmbed phi * opD) +
          2 * opX * laurentEmbed phi -
          2 * opX * (laurentEmbed (laurentDeriv phi) * opD) := by rw [sq]; noncomm_ring
      _ = _ := by
          rw [(hd_comm phi).symm, sub_self, mul_zero, zero_add, hd_comm (laurentDeriv phi),
            mul_assoc (2 * opX)]
  have c3 : (2 * (opX : LaurentShiftAlg K) * opD) * laurentEmbed psi -
      laurentEmbed psi * (2 * opX * opD) =
      laurentEmbed (-2 * laurentD * laurentDeriv psi) := by
    calc _ = 2 * opX * ((opD : LaurentShiftAlg K) * laurentEmbed psi) -
          2 * (laurentEmbed psi * opX) * opD := by noncomm_ring
      _ = 2 * opX * (laurentEmbed psi * opD) -
          2 * (opX * laurentEmbed psi + laurentEmbed (laurentDeriv psi)) * opD := by
          rw [(hd_comm psi).symm, laurentEmbed_mul_opX]
      _ = -(2 * (laurentEmbed (laurentDeriv psi) * opD)) := by noncomm_ring
      _ = -(2 * laurentEmbed (laurentD * laurentDeriv psi)) := by
          rw [hd_comm (laurentDeriv psi), opD_eq_laurentEmbed, ← map_mul]
      _ = -(laurentEmbed (laurentD * laurentDeriv psi) +
            laurentEmbed (laurentD * laurentDeriv psi)) := by rw [two_mul]
      _ = laurentEmbed (-2 * laurentD * laurentDeriv psi) := by
          rw [← map_add, ← map_neg]; congr 1; ring
  have c4 : laurentEmbed phi * ((opX : LaurentShiftAlg K) ^ 2 * opD) -
      ((opX : LaurentShiftAlg K) ^ 2 * opD) * laurentEmbed phi =
      2 * opX * opD * laurentEmbed (laurentDeriv phi) +
        laurentEmbed (laurentD * laurentDeriv (laurentDeriv phi)) := by
    calc _ = (laurentEmbed phi * (opX : LaurentShiftAlg K) ^ 2) * opD -
          opX ^ 2 * (opD * laurentEmbed phi) := by noncomm_ring
      _ = ((opX : LaurentShiftAlg K) ^ 2 * laurentEmbed phi +
            2 * opX * laurentEmbed (laurentDeriv phi) +
            laurentEmbed (laurentDeriv (laurentDeriv phi))) * opD -
          opX ^ 2 * (laurentEmbed phi * opD) := by
          rw [laurentEmbed_mul_opX_sq, (hd_comm phi).symm]
      _ = 2 * opX * (laurentEmbed (laurentDeriv phi) * opD) +
          laurentEmbed (laurentDeriv (laurentDeriv phi)) * opD := by noncomm_ring
      _ = _ := by
          rw [hd_comm (laurentDeriv phi), hd_comm (laurentDeriv (laurentDeriv phi)),
            opD_eq_laurentEmbed, ← map_mul laurentEmbed laurentD (laurentDeriv (laurentDeriv phi)),
            mul_assoc (2 * opX), ← map_mul laurentEmbed laurentD (laurentDeriv phi)]
  have c5 : laurentEmbed phi * ((opX : LaurentShiftAlg K) * laurentEmbed phi) -
      ((opX : LaurentShiftAlg K) * laurentEmbed phi) * laurentEmbed phi =
      laurentEmbed (phi * laurentDeriv phi) := by
    calc _ = (laurentEmbed phi * opX) * laurentEmbed phi -
          opX * (laurentEmbed phi * laurentEmbed phi) := by noncomm_ring
      _ = (opX * laurentEmbed phi + laurentEmbed (laurentDeriv phi)) * laurentEmbed phi -
          opX * (laurentEmbed phi * laurentEmbed phi) := by rw [laurentEmbed_mul_opX]
      _ = laurentEmbed (laurentDeriv phi) * laurentEmbed phi := by noncomm_ring
      _ = _ := by rw [← map_mul, mul_comm]
  have c6 : laurentEmbed phi * laurentEmbed psi -
      laurentEmbed psi * laurentEmbed phi = 0 := by
    rw [← map_mul, ← map_mul, mul_comm, sub_self]
  have hode : 2 * laurentD * laurentDeriv psi + 2 * psi =
      laurentD * laurentDeriv (laurentDeriv phi) + phi * laurentDeriv phi := by
    have hexp : (2 * (opX : LaurentShiftAlg K) * opD + laurentEmbed phi) *
          (opX ^ 2 * opD + opX * laurentEmbed phi + laurentEmbed psi) -
        (opX ^ 2 * opD + opX * laurentEmbed phi + laurentEmbed psi) *
          (2 * opX * opD + laurentEmbed phi) =
        ((2 * (opX : LaurentShiftAlg K) * opD) * (opX ^ 2 * opD) -
          (opX ^ 2 * opD) * (2 * opX * opD)) +
        ((2 * (opX : LaurentShiftAlg K) * opD) * (opX * laurentEmbed phi) -
          (opX * laurentEmbed phi) * (2 * opX * opD)) +
        ((2 * (opX : LaurentShiftAlg K) * opD) * laurentEmbed psi -
          laurentEmbed psi * (2 * opX * opD)) +
        (laurentEmbed phi * (opX ^ 2 * opD) - (opX ^ 2 * opD) * laurentEmbed phi) +
        (laurentEmbed phi * (opX * laurentEmbed phi) -
          (opX * laurentEmbed phi) * laurentEmbed phi) +
        (laurentEmbed phi * laurentEmbed psi - laurentEmbed psi * laurentEmbed phi) := by
      noncomm_ring
    rw [hexp, c1, c2, c3, c4, c5, c6] at hHE
    have h1 : laurentEmbed (-2 * laurentD * laurentDeriv psi) +
        laurentEmbed (laurentD * laurentDeriv (laurentDeriv phi)) +
        laurentEmbed (phi * laurentDeriv phi) =
        laurentEmbed psi + laurentEmbed psi := by
      have hadd := congrArg (fun z : LaurentShiftAlg K ↦
        z - (2 * opX ^ 2 * opD + 2 * opX * laurentEmbed phi)) hHE
      have hlhs : (2 * opX ^ 2 * opD +
          (2 * opX * laurentEmbed phi - 2 * opX * opD * laurentEmbed (laurentDeriv phi)) +
          laurentEmbed (-2 * laurentD * laurentDeriv psi) +
          (2 * opX * opD * laurentEmbed (laurentDeriv phi) +
            laurentEmbed (laurentD * laurentDeriv (laurentDeriv phi))) +
          laurentEmbed (phi * laurentDeriv phi) + 0) -
          (2 * opX ^ 2 * opD + 2 * opX * laurentEmbed phi) =
          laurentEmbed (-2 * laurentD * laurentDeriv psi) +
          laurentEmbed (laurentD * laurentDeriv (laurentDeriv phi)) +
          laurentEmbed (phi * laurentDeriv phi) := by abel
      have hrhs : ((opX ^ 2 * opD + opX * laurentEmbed phi + laurentEmbed psi) +
          (opX ^ 2 * opD + opX * laurentEmbed phi + laurentEmbed psi)) -
          (2 * opX ^ 2 * opD + 2 * opX * laurentEmbed phi) =
          laurentEmbed psi + laurentEmbed psi := by
        noncomm_ring
      rw [hlhs, hrhs] at hadd
      exact hadd
    rw [← map_add, ← map_add, ← map_add] at h1
    have h2 := laurentEmbed_injective h1
    linear_combination -h2
  -- Step 4: Integrate ODE and reconstruct `(g, lam)`
  let lam : K := -evZero phi
  obtain ⟨g, hphi_eq, hpsi_eq⟩ := riccati_ode_solve phi psi hode
  have hH_rec : H = normalH g lam := by
    rw [hH_form, hphi_eq, normalH, map_sub, map_mul, map_mul, map_ofNat, laurentEmbed_C,
      ← algebraMap_laurentShiftAlg, ← opD_eq_laurentEmbed, mul_assoc 2 opD, ← hd_comm g]
    dsimp only [lam]
    noncomm_ring
  have hE_rec : E = normalE g lam := by
    rw [hE_form, hphi_eq, hpsi_eq, normalE]
    dsimp only [lam]
    simp only [map_sub, map_add, map_mul, map_ofNat, Algebra.smul_def,
      ← LaurentPolynomial.C_eq_algebraMap, laurentEmbed_C, ← algebraMap_laurentShiftAlg,
      ← opD_eq_laurentEmbed, sq]
    have hd_g2 : (opD : LaurentShiftAlg K) * (laurentEmbed g * laurentEmbed g) =
        laurentEmbed g * laurentEmbed g * opD := by
      rw [← map_mul, ← hd_comm (g * g), map_mul]
    rw [mul_assoc 2 opD, ← hd_comm g, ← hd_comm (laurentDeriv g), hd_g2]
    have hmul : (opX + laurentEmbed g) * (opX + laurentEmbed g) * (opD : LaurentShiftAlg K) =
        (opX * opX) * opD + (opX * laurentEmbed g + laurentEmbed (laurentDeriv g)) * opD +
        opX * laurentEmbed g * opD + (laurentEmbed g * laurentEmbed g) * opD := by
      rw [← laurentEmbed_mul_opX]
      noncomm_ring
    rw [hmul, mul_sub, ← Algebra.commutes (-evZero phi) (opX : LaurentShiftAlg K)]
    noncomm_ring
  refine ⟨(g, lam), ⟨hH_rec, hE_rec⟩, ?_⟩
  rintro ⟨g', lam'⟩ ⟨hH', _⟩
  have hdiff : laurentEmbed (2 * laurentD * g - LaurentPolynomial.C lam) =
      laurentEmbed (2 * laurentD * g' - LaurentPolynomial.C lam') := by
    have heq := hH_rec.symm.trans hH'
    rw [normalH, normalH] at heq
    have hsub : 2 * opX * opD +
        laurentEmbed (2 * laurentD * g - LaurentPolynomial.C lam) =
        2 * opX * opD +
        laurentEmbed (2 * laurentD * g' - LaurentPolynomial.C lam') := by
      simp only [map_sub, map_mul, map_ofNat, laurentEmbed_C,
        ← algebraMap_laurentShiftAlg, ← opD_eq_laurentEmbed]
      calc 2 * opX * opD + (2 * opD * laurentEmbed g - algebraMap K (LaurentShiftAlg K) lam)
          = 2 * opX * opD +
              (2 * (opD * laurentEmbed g) - algebraMap K (LaurentShiftAlg K) lam) := by
              rw [mul_assoc 2 opD]
        _ = 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam := by
              rw [← hd_comm g]; noncomm_ring
        _ = 2 * (opX + laurentEmbed g') * opD - algebraMap K (LaurentShiftAlg K) lam' := heq
        _ = 2 * opX * opD +
              (2 * (opD * laurentEmbed g') - algebraMap K (LaurentShiftAlg K) lam') := by
              rw [← hd_comm g']; noncomm_ring
        _ = 2 * opX * opD +
              (2 * opD * laurentEmbed g' - algebraMap K (LaurentShiftAlg K) lam') := by
              rw [mul_assoc 2 opD]
    exact add_left_cancel hsub
  have hpoly := laurentEmbed_injective hdiff
  have hlam_eq : lam = lam' := by
    have hev := congrArg evZero hpoly
    simp only [map_sub, map_mul, evZero_laurentD, mul_zero, zero_mul, zero_sub,
      evZero_C, neg_inj] at hev
    exact hev
  subst hlam_eq
  have hg_eq : g = g' := by
    have h2d : 2 * laurentD * g = 2 * laurentD * g' := by linear_combination hpoly
    have h2ne : (2 : K[T;T⁻¹]) ≠ 0 := by
      intro h0
      have hev := congrArg evZero h0
      have h2 : evZero (2 : K[T;T⁻¹]) = (2 : K) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      rw [h2, map_zero] at hev
      exact two_ne_zero hev
    exact mul_left_cancel₀ (mul_ne_zero h2ne laurentD_ne_zero) h2d
  rw [hg_eq]

private lemma isSl2Triple_of_comm_one {A : Type*} [Ring A] (Y D cl : A)
    (hDY : D * Y = Y * D + 1) (hclY : cl * Y = Y * cl) (hclD : cl * D = D * cl)
    (hne : 2 * Y * D - cl ≠ 0) :
    IsSl2Triple (2 * Y * D - cl) (Y ^ 2 * D - cl * Y) (-D) := by
  have hYD_D : Y * D * D - D * (Y * D) = -D := by
    calc Y * D * D - D * (Y * D) = (Y * D - D * Y) * D := by noncomm_ring
      _ = (Y * D - (Y * D + 1)) * D := by rw [hDY]
      _ = -D := by noncomm_ring
  have hYD_Y : Y * D * Y - Y * (Y * D) = Y := by
    calc Y * D * Y - Y * (Y * D) = Y * (D * Y - Y * D) := by noncomm_ring
      _ = Y * ((Y * D + 1) - Y * D) := by rw [hDY]
      _ = Y := by noncomm_ring
  have hYD_Y2D : Y * D * (Y ^ 2 * D) - (Y ^ 2 * D) * (Y * D) = Y ^ 2 * D := by
    calc Y * D * (Y ^ 2 * D) - (Y ^ 2 * D) * (Y * D)
        = (Y * D * Y - Y * (Y * D)) * (Y * D) := by rw [sq]; noncomm_ring
      _ = Y * (Y * D) := by rw [hYD_Y]
      _ = Y ^ 2 * D := by rw [sq, mul_assoc]
  have hY2D_D : (Y ^ 2 * D) * D - D * (Y ^ 2 * D) = -(2 * Y * D) := by
    have hDY2 : D * Y ^ 2 = Y ^ 2 * D + 2 * Y := by
      calc D * Y ^ 2 = (D * Y) * Y := by rw [sq, mul_assoc]
        _ = (Y * D + 1) * Y := by rw [hDY]
        _ = Y * (D * Y) + Y := by noncomm_ring
        _ = Y * (Y * D + 1) + Y := by rw [hDY]
        _ = Y ^ 2 * D + 2 * Y := by rw [sq]; noncomm_ring
    calc Y ^ 2 * D * D - D * (Y ^ 2 * D) = (Y ^ 2 * D - D * Y ^ 2) * D := by noncomm_ring
      _ = (Y ^ 2 * D - (Y ^ 2 * D + 2 * Y)) * D := by rw [hDY2]
      _ = -(2 * Y * D) := by noncomm_ring
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [Ring.lie_def]
    have h1 : (cl * Y) * D = cl * (Y * D) := mul_assoc _ _ _
    have h2 : D * (cl * Y) = cl * (D * Y) := by
      calc D * (cl * Y) = (D * cl) * Y := (mul_assoc _ _ _).symm
        _ = (cl * D) * Y := by rw [hclD]
        _ = cl * (D * Y) := mul_assoc _ _ _
    have hsub : (Y ^ 2 * D - cl * Y) * (-D) - (-D) * (Y ^ 2 * D - cl * Y) =
        -(Y ^ 2 * D * D - D * (Y ^ 2 * D)) - cl * (D * Y - Y * D) := by
      calc (Y ^ 2 * D - cl * Y) * (-D) - (-D) * (Y ^ 2 * D - cl * Y)
          = -(Y ^ 2 * D * D - D * (Y ^ 2 * D)) + ((cl * Y) * D - D * (cl * Y)) := by noncomm_ring
        _ = -(Y ^ 2 * D * D - D * (Y ^ 2 * D)) + (cl * (Y * D) - cl * (D * Y)) := by rw [h1, h2]
        _ = -(Y ^ 2 * D * D - D * (Y ^ 2 * D)) - cl * (D * Y - Y * D) := by noncomm_ring
    rw [hsub, hY2D_D, hDY]
    noncomm_ring
  · rw [Ring.lie_def, two_smul]
    have hclYD : (Y * D) * cl = cl * (Y * D) := by
      calc (Y * D) * cl = Y * (D * cl) := mul_assoc _ _ _
        _ = Y * (cl * D) := by rw [hclD]
        _ = (Y * cl) * D := (mul_assoc _ _ _).symm
        _ = (cl * Y) * D := by rw [hclY]
        _ = cl * (Y * D) := mul_assoc _ _ _
    have hsub : (2 * Y * D) * (cl * Y) - (cl * Y) * (2 * Y * D) =
        2 * cl * (Y * D * Y - Y * (Y * D)) := by
      calc (2 * Y * D) * (cl * Y) - (cl * Y) * (2 * Y * D)
          = 2 * ((Y * D) * cl) * Y - 2 * (cl * Y) * (Y * D) := by noncomm_ring
        _ = 2 * (cl * (Y * D)) * Y - 2 * (cl * Y) * (Y * D) := by rw [hclYD]
        _ = 2 * cl * (Y * D * Y - Y * (Y * D)) := by noncomm_ring
    have hclY2 : cl * Y ^ 2 = Y ^ 2 * cl := by
      calc cl * Y ^ 2 = (cl * Y) * Y := by rw [sq, mul_assoc]
        _ = (Y * cl) * Y := by rw [hclY]
        _ = Y * (cl * Y) := mul_assoc _ _ _
        _ = Y * (Y * cl) := by rw [hclY]
        _ = Y ^ 2 * cl := by rw [sq, mul_assoc]
    have hclE : cl * (Y ^ 2 * D - cl * Y) = (Y ^ 2 * D - cl * Y) * cl := by
      calc cl * (Y ^ 2 * D - cl * Y)
          = (cl * Y ^ 2) * D - cl * (cl * Y) := by noncomm_ring
        _ = (Y ^ 2 * cl) * D - cl * (Y * cl) := by rw [hclY2, hclY]
        _ = Y ^ 2 * (cl * D) - (cl * Y) * cl := by noncomm_ring
        _ = Y ^ 2 * (D * cl) - (cl * Y) * cl := by rw [hclD]
        _ = (Y ^ 2 * D - cl * Y) * cl := by noncomm_ring
    have hcomm_cl : (2 * Y * D - cl) * (Y ^ 2 * D - cl * Y) -
        (Y ^ 2 * D - cl * Y) * (2 * Y * D - cl) =
        ((2 * Y * D) * (Y ^ 2 * D) - (Y ^ 2 * D) * (2 * Y * D)) -
        ((2 * Y * D) * (cl * Y) - (cl * Y) * (2 * Y * D)) -
        (cl * (Y ^ 2 * D - cl * Y) - (Y ^ 2 * D - cl * Y) * cl) := by
      noncomm_ring
    rw [hcomm_cl, hclE, sub_self, sub_zero]
    calc (2 * Y * D) * (Y ^ 2 * D) - (Y ^ 2 * D) * (2 * Y * D) -
          ((2 * Y * D) * (cl * Y) - (cl * Y) * (2 * Y * D))
        = 2 * (Y * D * (Y ^ 2 * D) - (Y ^ 2 * D) * (Y * D)) -
            ((2 * Y * D) * (cl * Y) - (cl * Y) * (2 * Y * D)) := by noncomm_ring
      _ = 2 * (Y ^ 2 * D) - 2 * cl * Y := by rw [hsub, hYD_Y2D, hYD_Y]
      _ = (Y ^ 2 * D - cl * Y) + (Y ^ 2 * D - cl * Y) := by noncomm_ring
  · rw [Ring.lie_def, two_smul]
    calc (2 * Y * D - cl) * (-D) - (-D) * (2 * Y * D - cl)
        = -2 * (Y * D * D - D * (Y * D)) + (cl * D - D * cl) := by noncomm_ring
      _ = -2 * (-D) + (D * cl - D * cl) := by rw [hYD_D, hclD]
      _ = -(-D + -D) := by rw [sub_self]; noncomm_ring

private lemma isSl2Triple_fixedLowering_backward (g : K[T;T⁻¹]) (lam : K) :
    IsSl2Triple (normalH g lam) (normalE g lam) (opF : LaurentShiftAlg K) := by
  have hDY : (opD : LaurentShiftAlg K) * (opX + laurentEmbed g) =
      (opX + laurentEmbed g) * opD + 1 := by
    have hd_g : (opD : LaurentShiftAlg K) * laurentEmbed g = laurentEmbed g * opD := by
      rw [opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm]
    calc (opD : LaurentShiftAlg K) * (opX + laurentEmbed g)
        = opD * opX + opD * laurentEmbed g := mul_add _ _ _
      _ = (opX * opD + 1) + laurentEmbed g * opD := by rw [opD_mul_opX, hd_g]
      _ = (opX + laurentEmbed g) * opD + 1 := by noncomm_ring
  rw [normalH, normalE, opF_eq_neg_opD]
  exact isSl2Triple_of_comm_one (opX + laurentEmbed g) opD (algebraMap K (LaurentShiftAlg K) lam)
    hDY (Algebra.commutes lam _) (Algebra.commutes lam _) (normalH_ne_zero g lam)

/-- Injectivity of the normal-form parameterization $(g, \lambda) \mapsto H(g, \lambda)$. -/
lemma normalH_injective {g₁ g₂ : K[T;T⁻¹]} {lam₁ lam₂ : K}
    (h : normalH g₁ lam₁ = normalH g₂ lam₂) : g₁ = g₂ ∧ lam₁ = lam₂ := by
  have hd_comm : ∀ r : K[T;T⁻¹],
      laurentEmbed r * (opD : LaurentShiftAlg K) = opD * laurentEmbed r := by
    intro r
    rw [opD_eq_laurentEmbed, ← map_mul, ← map_mul, mul_comm]
  have hdiff : laurentEmbed (2 * laurentD * g₁ - LaurentPolynomial.C lam₁) =
      laurentEmbed (2 * laurentD * g₂ - LaurentPolynomial.C lam₂) := by
    have heq := h
    rw [normalH, normalH] at heq
    have hsub : 2 * opX * opD +
        laurentEmbed (2 * laurentD * g₁ - LaurentPolynomial.C lam₁) =
        2 * opX * opD +
        laurentEmbed (2 * laurentD * g₂ - LaurentPolynomial.C lam₂) := by
      simp only [map_sub, map_mul, map_ofNat, laurentEmbed_C,
        ← algebraMap_laurentShiftAlg, ← opD_eq_laurentEmbed]
      calc 2 * opX * opD + (2 * opD * laurentEmbed g₁ - algebraMap K (LaurentShiftAlg K) lam₁)
          = 2 * opX * opD +
              (2 * (opD * laurentEmbed g₁) - algebraMap K (LaurentShiftAlg K) lam₁) := by
              rw [mul_assoc 2 opD]
        _ = 2 * (opX + laurentEmbed g₁) * opD - algebraMap K (LaurentShiftAlg K) lam₁ := by
              rw [← hd_comm g₁]; noncomm_ring
        _ = 2 * (opX + laurentEmbed g₂) * opD - algebraMap K (LaurentShiftAlg K) lam₂ := heq
        _ = 2 * opX * opD +
              (2 * (opD * laurentEmbed g₂) - algebraMap K (LaurentShiftAlg K) lam₂) := by
              rw [← hd_comm g₂]; noncomm_ring
        _ = 2 * opX * opD +
              (2 * opD * laurentEmbed g₂ - algebraMap K (LaurentShiftAlg K) lam₂) := by
              rw [mul_assoc 2 opD]
    exact add_left_cancel hsub
  have hpoly := laurentEmbed_injective hdiff
  have hlam_eq : lam₁ = lam₂ := by
    have hev := congrArg evZero hpoly
    simp only [map_sub, map_mul, evZero_laurentD, mul_zero, zero_mul, zero_sub,
      evZero_C, neg_inj] at hev
    exact hev
  subst hlam_eq
  have hg_eq : g₁ = g₂ := by
    have h2d : 2 * laurentD * g₁ = 2 * laurentD * g₂ := by linear_combination hpoly
    exact mul_left_cancel₀ (mul_ne_zero two_laurent_ne_zero laurentD_ne_zero) h2d
  exact ⟨hg_eq, rfl⟩

/-- Complete classification of fixed-lowering $\mathfrak{sl}_2$-triples $(H, E, 1 - S)$ in
$\mathcal{A}$ (`thm:classification`, `eq:normal-form`). Note Mathlib's `IsSl2Triple H E F`
orders the Cartan element `H` first, raising operator `E` second, and lowering operator `F` third.
-/
theorem isSl2Triple_fixedLowering_iff (H E : LaurentShiftAlg K) :
    IsSl2Triple H E (opF : LaurentShiftAlg K) ↔
      ∃! p : K[T;T⁻¹] × K, H = normalH p.1 p.2 ∧ E = normalE p.1 p.2 := by
  refine ⟨isSl2Triple_fixedLowering_forward H E, ?_⟩
  rintro ⟨⟨g, lam⟩, ⟨rfl, rfl⟩, _⟩
  exact isSl2Triple_fixedLowering_backward g lam

/-- Shear-automorphism form of the fixed-lowering $\mathfrak{sl}_2$-triple classification:
every fixed-lowering triple is uniquely $(E, H, F) = (\sigma_g(E^{(0)}_\lambda),
\sigma_g(H^{(0)}_\lambda), -D)$ (`thm:classification`). -/
theorem isSl2Triple_fixedLowering_shearAut_iff (H E : LaurentShiftAlg K) :
    IsSl2Triple H E (opF : LaurentShiftAlg K) ↔
      ∃! p : K[T;T⁻¹] × K,
        H = shearAut p.1 (normalH 0 p.2) ∧ E = shearAut p.1 (normalE 0 p.2) := by
  simpa only [shearAut_normalH_zero, shearAut_normalE_zero] using
    isSl2Triple_fixedLowering_iff H E

end FieldClassification

end Papers.arxiv_2608_09962
