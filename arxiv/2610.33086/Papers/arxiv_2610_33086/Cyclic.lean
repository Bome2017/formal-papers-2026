module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Dimmock, "Non-Induced Representations
   in Characteristic Zero", arXiv:2610.33086, https://arxiv.org/abs/2610.33086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Papers.arxiv_2610_33086.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Ring of Non-Induced Representations for Cyclic Groups

This module formalizes Section 2.1 (Theorem 3 and Corollary 4) of Sean Dimmock, *Non-Induced
Representations in Characteristic Zero* (`arXiv:2610.33086`), proving that for a finite cyclic
group `C_n` of order `n` over an algebraically closed field `k` whose characteristic does not
divide `n` (covering both characteristic `0` and positive characteristic `p ∤ n`), the ring of
non-induced representations `Q_k(C_n)` is isomorphic to `ℤ[X] / (Φ_n(X))` and is a free `ℤ`-module
of rank `φ(n)`.

## Main declarations

* `Papers.«arxiv-2610.33086».nonInducedRepRing_cyclic_equiv_cyclotomic`: unified ring isomorphism
  `Q_k(G) ≃+* ℤ[X] ⧸ (Φ_n(X))` whenever `G` is cyclic of order `n` and `(n : k) ≠ 0`.
* `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_cyclic`: `Q_k(G)` is a free `ℤ`-module of
  rank `φ(n)` whenever `G` is cyclic of order `n` and `(n : k) ≠ 0`.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_cyclic_charZero`: Theorem 3 (`main.tex:98-102`) —
  `Q_k(C_n) ≃+* ℤ[X] ⧸ (Φ_n(X))` in characteristic `0`.
* `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_cyclic_charZero`: Theorem 3 (`main.tex:101`)
  — `Q_k(C_n)` is free over `ℤ` of rank `φ(n)` in characteristic `0`.
* `Papers.«arxiv-2610.33086».nonInducedRepRing_cyclic_charP`: Corollary 4 (`main.tex:105-109`) —
  `Q_k(C_n) ≃+* ℤ[X] ⧸ (Φ_n(X))` in characteristic `p` with `p ∤ n`.
* `Papers.«arxiv-2610.33086».finrank_nonInducedRepRing_cyclic_charP`: Corollary 4 (`main.tex:108`)
  — `Q_k(C_n)` is free over `ℤ` of rank `φ(n)` in characteristic `p` with `p ∤ n`.

## Source correspondence

* Theorem 3 (`main.tex:98-102`, Srihari 2021 Theorem 1.1): `nonInducedRepRing_cyclic_charZero`,
  `finrank_nonInducedRepRing_cyclic_charZero`.
* Corollary 4 (`main.tex:105-109`, Jolliffe-Spencer 2021 Corollary 3):
  `nonInducedRepRing_cyclic_charP`, `finrank_nonInducedRepRing_cyclic_charP`.

-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Papers.arxiv_2610_33086

universe u

section CyclicModel

private abbrev CyclicCarrier (n : ℕ) : Type :=
  Multiplicative (ZMod n)

private noncomputable def modelSubgroupSum {n : ℕ} [NeZero n]
    (B : Subgroup (CyclicCarrier n)) : MonoidAlgebra ℤ (CyclicCarrier n) :=
  let : Fintype B := Fintype.ofFinite B
  ∑ x : B, MonoidAlgebra.single (x : CyclicCarrier n) 1

private theorem modelSubgroupSum_eq_sum {n : ℕ} [NeZero n]
    (B : Subgroup (CyclicCarrier n)) [Fintype B] :
    modelSubgroupSum B = ∑ x : B, MonoidAlgebra.single (x : CyclicCarrier n) 1 := by
  simp only [modelSubgroupSum]
  congr
  exact Subsingleton.elim _ _

private noncomputable def cyclicModelIdeal (n : ℕ) [NeZero n] :
    Ideal (MonoidAlgebra ℤ (CyclicCarrier n)) :=
  Ideal.span { z : MonoidAlgebra ℤ (CyclicCarrier n) |
    ∃ B : Subgroup (CyclicCarrier n), B ≠ ⊥ ∧ z = modelSubgroupSum B }

private abbrev CyclicModelQuotient (n : ℕ) [NeZero n] : Type :=
  MonoidAlgebra ℤ (CyclicCarrier n) ⧸ cyclicModelIdeal n

private noncomputable def cyclicModelGen (n : ℕ) [NeZero n] : CyclicModelQuotient n :=
  Ideal.Quotient.mk (cyclicModelIdeal n)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1)

private theorem cyclicCarrier_eq_pow_gen {n : ℕ} [NeZero n] (x : CyclicCarrier n) :
    x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private theorem cyclicModelGen_pow_eq_one (n : ℕ) [NeZero n] :
    cyclicModelGen n ^ n = 1 := by
  rw [cyclicModelGen, ← map_pow, MonoidAlgebra.single_pow, one_pow]
  have h1 : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  rw [h1]
  rfl

private noncomputable def polyToCyclicModel (n : ℕ) [NeZero n] :
    Polynomial ℤ →+* CyclicModelQuotient n :=
  (Polynomial.aeval (cyclicModelGen n)).toRingHom

private theorem polyToCyclicModel_X (n : ℕ) [NeZero n] :
    polyToCyclicModel n Polynomial.X = cyclicModelGen n := by
  simp [polyToCyclicModel]

private theorem polyToCyclicModel_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (polyToCyclicModel n) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hSubring : ∀ m : CyclicCarrier n,
      Ideal.Quotient.mk (cyclicModelIdeal n) (MonoidAlgebra.single m 1) ∈
        (polyToCyclicModel n).range := by
    intro m
    refine ⟨Polynomial.X ^ (Multiplicative.toAdd m).val, ?_⟩
    rw [map_pow, polyToCyclicModel_X, cyclicModelGen, ← map_pow]
    congr 1
    rw [MonoidAlgebra.single_pow, one_pow, ← cyclicCarrier_eq_pow_gen m]
  induction a using MonoidAlgebra.induction_on with
  | of m => exact hSubring m
  | add u v hu hv =>
    rw [map_add]
    exact (polyToCyclicModel n).range.add_mem hu hv
  | smul r u hu =>
    change Ideal.Quotient.mk (cyclicModelIdeal n) (r • u) ∈ (polyToCyclicModel n).range
    rw [map_zsmul]
    exact (polyToCyclicModel n).range.toAddSubgroup.zsmul_mem hu r

private noncomputable def zmodToComplexUnits (n : ℕ) [NeZero n] :
    CyclicCarrier n →* ℂˣ where
  toFun x := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n) ^ (Multiplicative.toAdd x).val)
    (pow_ne_zero _ (Complex.exp_ne_zero _))
  map_one' := by simp
  map_mul' x y := by
    ext
    simp only [Units.val_mul, Units.val_mk0]
    have hζ := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n := by
      rw [toAdd_mul]
      exact ZMod.val_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    rw [← pow_add, ← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hval]

private theorem zmodToComplexUnits_injective_aux (n : ℕ) [NeZero n]
    {a b : ℕ} (ha : a < n) (hb : b ≤ a)
    (hEq : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ a =
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ b) :
    a = b := by
  have hζ := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hPow1 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (a - b) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero b (Complex.exp_ne_zero _))
    rw [← pow_add, Nat.sub_add_cancel hb, one_mul, hEq]
  have hdvd : n ∣ a - b := hζ.dvd_of_pow_eq_one _ hPow1
  have hlt : a - b < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
  have hsub0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub0) hb

private theorem zmodToComplexUnits_injective (n : ℕ) [NeZero n] :
    Function.Injective (zmodToComplexUnits n) := by
  intro x y hxy
  have hEq : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (Multiplicative.toAdd x).val =
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (Multiplicative.toAdd y).val := by
    simpa [zmodToComplexUnits] using congrArg Units.val hxy
  have hvalEq : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
    rcases le_total (Multiplicative.toAdd y).val (Multiplicative.toAdd x).val with hle | hle
    · exact zmodToComplexUnits_injective_aux n (ZMod.val_lt _) hle hEq
    · exact (zmodToComplexUnits_injective_aux n (ZMod.val_lt _) hle hEq.symm).symm
  exact Multiplicative.toAdd.injective (ZMod.val_injective n hvalEq)

private theorem modelIdeal_le_ker_toComplex (n : ℕ) [NeZero n] :
    cyclicModelIdeal n ≤
      RingHom.ker ((MonoidAlgebra.lift (R := ℤ) (M := CyclicCarrier n) (A := ℂ)
        ((Units.coeHom ℂ).comp (zmodToComplexUnits n))).toRingHom) := by
  rw [cyclicModelIdeal, Ideal.span_le]
  rintro z ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  let : Fintype B := Fintype.ofFinite B
  have hExistsNe : ∃ b : B, (b : CyclicCarrier n) ≠ 1 := by
    by_contra! hAll
    apply hB
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => hAll ⟨x, hx⟩, fun hx => hx ▸ B.one_mem⟩
  rcases hExistsNe with ⟨b₀, hb₀⟩
  let φ := (MonoidAlgebra.lift (R := ℤ) (M := CyclicCarrier n) (A := ℂ)
    ((Units.coeHom ℂ).comp (zmodToComplexUnits n))).toRingHom
  change φ (modelSubgroupSum B) = 0
  have hMul : ((zmodToComplexUnits n b₀ : ℂˣ) : ℂ) * φ (modelSubgroupSum B) =
      φ (modelSubgroupSum B) := by
    rw [modelSubgroupSum_eq_sum]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => b₀ * b) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun b _ => ⟨b₀⁻¹ * b, Finset.mem_univ _, mul_inv_cancel_left b₀ b⟩) ?_
    intro b _
    have h1 : φ (MonoidAlgebra.single (b : CyclicCarrier n) 1) =
        ((zmodToComplexUnits n b : ℂˣ) : ℂ) := by simp [φ]
    have h2 : φ (MonoidAlgebra.single ((b₀ * b : B) : CyclicCarrier n) 1) =
        ((zmodToComplexUnits n (b₀ * b : B) : ℂˣ) : ℂ) := by simp [φ]
    rw [h1, h2, Subgroup.coe_mul, map_mul, Units.val_mul]
  have hSub : (((zmodToComplexUnits n b₀ : ℂˣ) : ℂ) - 1) * φ (modelSubgroupSum B) = 0 := by
    rw [sub_mul, one_mul, hMul, sub_self]
  have hNe1 : ((zmodToComplexUnits n b₀ : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro h0
    have hUnit1 : zmodToComplexUnits n b₀ = 1 := by
      ext
      exact sub_eq_zero.mp h0
    exact hb₀ (zmodToComplexUnits_injective n (hUnit1.trans (map_one _).symm))
  exact (mul_eq_zero.mp hSub).resolve_left hNe1

private noncomputable def adjoinRootCyclotomicToComplex (n : ℕ) [NeZero n] :
    AdjoinRoot (Polynomial.cyclotomic n ℤ) →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / n)) (by
    have hζ := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic n ℂ)
        (Complex.exp (2 * Real.pi * Complex.I / n)) :=
      hζ.isRoot_cyclotomic hpos
    rw [← Polynomial.map_cyclotomic_int n ℂ, Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
    exact hroot)

private theorem cyclotomic_int_dvd_of_aeval_exp_eq_zero (n : ℕ) [NeZero n]
    {P : Polynomial ℤ}
    (hEval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / n)) P = 0) :
    Polynomial.cyclotomic n ℤ ∣ P := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hEvalRat : Polynomial.aeval ζ (Polynomial.map (Int.castRingHom ℚ) P) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    rw [hcomp]
    exact hEval
  have hdvdRat : Polynomial.cyclotomic n ℚ ∣ Polynomial.map (Int.castRingHom ℚ) P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hpos]
    exact minpoly.dvd ℚ ζ hEvalRat
  let Φ : Polynomial ℤ := Polynomial.cyclotomic n ℤ
  have hMonic : Φ.Monic := Polynomial.cyclotomic.monic n ℤ
  let r : Polynomial ℤ := P %ₘ Φ
  have hDivMod : r + Φ * (P /ₘ Φ) = P := Polynomial.modByMonic_add_div P Φ
  have hrMapDvd : Polynomial.cyclotomic n ℚ ∣ Polynomial.map (Int.castRingHom ℚ) r := by
    have hMapEq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hDivMod
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_cyclotomic_int] at hMapEq
    have hdvdSum : Polynomial.cyclotomic n ℚ ∣
        Polynomial.map (Int.castRingHom ℚ) r +
          Polynomial.cyclotomic n ℚ * Polynomial.map (Int.castRingHom ℚ) (P /ₘ Φ) := by
      rwa [hMapEq]
    exact (dvd_add_left (dvd_mul_right _ _)).mp hdvdSum
  have hrZero : r = 0 := by
    by_contra hrNe
    have hrRatNe : Polynomial.map (Int.castRingHom ℚ) r ≠ 0 := by
      intro h0
      apply hrNe
      exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (h0.trans (Polynomial.map_zero _).symm)
    have hdegLt : (Polynomial.map (Int.castRingHom ℚ) r).degree <
        (Polynomial.cyclotomic n ℚ).degree := by
      have hdeg1 : r.degree < Φ.degree := Polynomial.degree_modByMonic_lt P hMonic
      have hdegMap : (Polynomial.map (Int.castRingHom ℚ) r).degree ≤ r.degree :=
        Polynomial.degree_map_le
      rw [Polynomial.degree_cyclotomic n ℚ]
      exact lt_of_le_of_lt hdegMap (by simpa [Φ, Polynomial.degree_cyclotomic n ℤ] using hdeg1)
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hrMapDvd hrRatNe) hdegLt
  rw [← hDivMod, hrZero, zero_add]
  exact dvd_mul_right _ _

private theorem adjoinRootCyclotomicToComplex_injective (n : ℕ) [NeZero n] :
    Function.Injective (adjoinRootCyclotomicToComplex n) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [RingHom.mem_ker, adjoinRootCyclotomicToComplex, AdjoinRoot.lift_mk] at hx
    have hAeval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / n)) P = 0 := hx
    have hdvd := cyclotomic_int_dvd_of_aeval_exp_eq_zero n hAeval
    rw [Submodule.mem_bot]
    exact (AdjoinRoot.mk_eq_zero).mpr hdvd

private theorem adjoinRoot_root_pow_eq_one (n : ℕ) [NeZero n] :
    AdjoinRoot.root (Polynomial.cyclotomic n ℤ) ^ n = 1 := by
  apply adjoinRootCyclotomicToComplex_injective n
  rw [map_pow, map_one, adjoinRootCyclotomicToComplex, AdjoinRoot.lift_root]
  exact (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one

private noncomputable def carrierToAdjoinRootHom (n : ℕ) [NeZero n] :
    MonoidAlgebra ℤ (CyclicCarrier n) →+* AdjoinRoot (Polynomial.cyclotomic n ℤ) :=
  (MonoidAlgebra.lift (R := ℤ) (M := CyclicCarrier n)
    (A := AdjoinRoot (Polynomial.cyclotomic n ℤ))
    { toFun := fun x =>
        AdjoinRoot.root (Polynomial.cyclotomic n ℤ) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        have hdiv :=
          Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
        have hval : (Multiplicative.toAdd (x * y)).val =
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n := by
          rw [toAdd_mul]
          exact ZMod.val_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        rw [← pow_add, ← hdiv, pow_add, pow_mul, adjoinRoot_root_pow_eq_one n,
          one_pow, one_mul, hval] }).toRingHom

private noncomputable def cyclicModelToAdjoinRoot (n : ℕ) [NeZero n] :
    CyclicModelQuotient n →+* AdjoinRoot (Polynomial.cyclotomic n ℤ) :=
  Ideal.Quotient.lift (cyclicModelIdeal n) (carrierToAdjoinRootHom n) (by
    intro z hz
    change carrierToAdjoinRootHom n z = 0
    apply adjoinRootCyclotomicToComplex_injective n
    rw [map_zero]
    have hComp : (adjoinRootCyclotomicToComplex n).comp (carrierToAdjoinRootHom n) =
        (MonoidAlgebra.lift (R := ℤ) (M := CyclicCarrier n) (A := ℂ)
          ((Units.coeHom ℂ).comp (zmodToComplexUnits n))).toRingHom := by
      apply MonoidAlgebra.ringHom_ext
      · intro r
        simp [adjoinRootCyclotomicToComplex, carrierToAdjoinRootHom]
      · intro x
        simp [adjoinRootCyclotomicToComplex, carrierToAdjoinRootHom, zmodToComplexUnits]
    change ((adjoinRootCyclotomicToComplex n).comp (carrierToAdjoinRootHom n)) z = 0
    rw [hComp]
    exact modelIdeal_le_ker_toComplex n hz)

private theorem cyclicModelToAdjoinRoot_gen (n : ℕ) [NeZero n] :
    cyclicModelToAdjoinRoot n (cyclicModelGen n) =
      AdjoinRoot.root (Polynomial.cyclotomic n ℤ) := by
  rw [cyclicModelGen, cyclicModelToAdjoinRoot, Ideal.Quotient.lift_mk]
  have h1 : carrierToAdjoinRootHom n
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1) =
      AdjoinRoot.root (Polynomial.cyclotomic n ℤ) ^ ((1 : ZMod n).val) := by
    simp [carrierToAdjoinRootHom]
  rw [h1]
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : (1 : ZMod 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt (1 : ZMod 1))
    rw [h0, pow_zero]
    exact (adjoinRoot_root_pow_eq_one 1).symm.trans (pow_one _)
  · rw [ZMod.val_one'' hn1, pow_one]

private theorem cyclicModelToAdjoinRoot_comp_poly (n : ℕ) [NeZero n] :
    (cyclicModelToAdjoinRoot n).comp (polyToCyclicModel n) =
      AdjoinRoot.mk (Polynomial.cyclotomic n ℤ) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [polyToCyclicModel]
  · rw [RingHom.comp_apply, polyToCyclicModel_X, cyclicModelToAdjoinRoot_gen, AdjoinRoot.mk_X]

private theorem ker_polyToCyclicModel_le_cyclotomic (n : ℕ) [NeZero n] :
    RingHom.ker (polyToCyclicModel n) ≤ Ideal.span {Polynomial.cyclotomic n ℤ} := by
  intro P hP
  rw [RingHom.mem_ker] at hP
  have hMk : AdjoinRoot.mk (Polynomial.cyclotomic n ℤ) P = 0 := by
    rw [← cyclicModelToAdjoinRoot_comp_poly n, RingHom.comp_apply, hP, map_zero]
  rw [Ideal.mem_span_singleton]
  exact (AdjoinRoot.mk_eq_zero).mp hMk

private theorem injective_of_surjective_of_basis_card_eq {M₁ M₂ ι κ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂]
    [Fintype ι] [Fintype κ] (b₁ : Module.Basis ι ℤ M₁) (b₂ : Module.Basis κ ℤ M₂)
    (hcard : Fintype.card ι = Fintype.card κ)
    (f : M₁ →ₗ[ℤ] M₂) (hf : Function.Surjective f) :
    Function.Injective f := by
  classical
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard.symm
  let b₂' : Module.Basis ι ℤ M₂ := b₂.reindex e
  let g : M₂ →ₗ[ℤ] M₁ :=
    (Finsupp.linearCombination ℤ fun i : ι => Function.surjInv hf (b₂' i)) ∘ₗ
      b₂'.repr.toLinearMap
  have hfg : f ∘ₗ g = LinearMap.id := by
    apply b₂'.ext
    intro i
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
      Finsupp.linearCombination_single, LinearMap.id_apply]
    rw [one_smul]
    exact Function.surjInv_eq hf (b₂' i)
  let u : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) :=
    b₂'.equivFun.toLinearMap ∘ₗ f ∘ₗ b₁.equivFun.symm.toLinearMap
  let v : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) :=
    b₁.equivFun.toLinearMap ∘ₗ g ∘ₗ b₂'.equivFun.symm.toLinearMap
  have huv : u ∘ₗ v = LinearMap.id := by
    ext i j
    simp only [u, v, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [b₁.equivFun.symm_apply_apply]
    have h1 := LinearMap.congr_fun hfg
      (b₂'.equivFun.symm ((LinearMap.single ℤ (fun _ : ι => ℤ) i) 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, b₂'.equivFun.apply_symm_apply, LinearMap.id_apply]
  have hMat : LinearMap.toMatrix' u * LinearMap.toMatrix' v = 1 := by
    rw [← LinearMap.toMatrix'_comp, huv, LinearMap.toMatrix'_id]
  have hMat' : LinearMap.toMatrix' v * LinearMap.toMatrix' u = 1 :=
    mul_eq_one_comm.mp hMat
  have hvu : v ∘ₗ u = LinearMap.id := by
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id]
    exact hMat'
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply b₁.equivFun.injective
  rw [map_zero]
  have hu0 : u (b₁.equivFun x) = 0 := by
    simp [u, hx]
  have hv0 := LinearMap.congr_fun hvu (b₁.equivFun x)
  change v (u (b₁.equivFun x)) = b₁.equivFun x at hv0
  rw [hu0, map_zero] at hv0
  exact hv0.symm

private noncomputable def factorEmbedHom {m n : ℕ} [NeZero m] (q : ℕ)
    (hmq : m * q = n) : CyclicCarrier m →* CyclicCarrier n where
  toFun x := (Multiplicative.ofAdd (q : ZMod n)) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have hpowm : (Multiplicative.ofAdd (q : ZMod n)) ^ m = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, hmq, ZMod.natCast_self, toAdd_one]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) m
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % m := by
      rw [toAdd_mul]
      exact ZMod.val_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    rw [← pow_add, ← hdiv, pow_add, pow_mul, hpowm, one_pow, one_mul, hval]

private theorem factorEmbedHom_injective {m n : ℕ} [NeZero m] (q : ℕ)
    (hq : 0 < q) (hmq : m * q = n) : Function.Injective (factorEmbedHom q hmq) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hEq : n ∣ (Multiplicative.toAdd x).val * q := by
    have hCast0 : (((Multiplicative.toAdd x).val * q : ℕ) : ZMod n) = 0 := by
      have hx' := congrArg Multiplicative.toAdd hx
      simpa [factorEmbedHom, toAdd_pow, nsmul_eq_mul, Nat.cast_mul] using hx'
    exact (ZMod.natCast_eq_zero_iff _ n).mp hCast0
  have hdvd : m * q ∣ (Multiplicative.toAdd x).val * q := hmq ▸ hEq
  have hdvd_m : m ∣ (Multiplicative.toAdd x).val :=
    (Nat.mul_dvd_mul_iff_right hq).mp hdvd
  have hval0 : (Multiplicative.toAdd x).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_m (ZMod.val_lt _)
  have hZ0 : Multiplicative.toAdd x = 0 :=
    ZMod.val_injective m (hval0.trans ZMod.val_zero.symm)
  exact Multiplicative.toAdd.injective hZ0

private noncomputable def factorQuotientHom {m n : ℕ} [NeZero m] [NeZero n] (q : ℕ)
    (hq : 0 < q) (hmq : m * q = n) : CyclicModelQuotient m →+* CyclicModelQuotient n :=
  Ideal.Quotient.lift (cyclicModelIdeal m)
    ((Ideal.Quotient.mk (cyclicModelIdeal n)).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (factorEmbedHom q hmq)))
    (by
      change cyclicModelIdeal m ≤ RingHom.ker
        ((Ideal.Quotient.mk (cyclicModelIdeal n)).comp
          (MonoidAlgebra.mapDomainRingHom ℤ (factorEmbedHom q hmq)))
      rw [cyclicModelIdeal, Ideal.span_le]
      rintro z ⟨B, hB, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      let : Fintype B := Fintype.ofFinite B
      have hInj := factorEmbedHom_injective q hq hmq
      let B' : Subgroup (CyclicCarrier n) := B.map (factorEmbedHom q hmq)
      let : Fintype B' := Fintype.ofFinite B'
      have hB'Ne : B' ≠ ⊥ := by
        intro hBot
        apply hB
        ext x
        simp only [Subgroup.mem_bot]
        refine ⟨fun hx => ?_, fun hx => hx ▸ B.one_mem⟩
        have hx' : factorEmbedHom q hmq x ∈ B' := Subgroup.mem_map_of_mem _ hx
        rw [hBot, Subgroup.mem_bot] at hx'
        exact hInj (hx'.trans (map_one _).symm)
      have hSumEq : MonoidAlgebra.mapDomainRingHom ℤ (factorEmbedHom q hmq) (modelSubgroupSum B) =
          modelSubgroupSum B' := by
        rw [modelSubgroupSum_eq_sum, modelSubgroupSum_eq_sum, map_sum]
        simp only [MonoidAlgebra.mapDomainRingHom_apply]
        let eB : B ≃* B' := Subgroup.equivMapOfInjective B (factorEmbedHom q hmq) hInj
        refine Finset.sum_bij (fun b _ => eB b) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eB.injective h)
          (fun b' _ => ⟨eB.symm b', Finset.mem_univ _, eB.apply_symm_apply b'⟩) ?_
        intro b _
        rw [MonoidAlgebra.mapDomain_single]
        rfl
      rw [hSumEq]
      exact Ideal.subset_span ⟨B', hB'Ne, rfl⟩)

private theorem factorQuotientHom_gen {m n : ℕ} [NeZero m] [NeZero n] (q : ℕ)
    (hq : 0 < q) (hmq : m * q = n) :
    factorQuotientHom q hq hmq (cyclicModelGen m) = cyclicModelGen n ^ q := by
  rw [cyclicModelGen, factorQuotientHom, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  by_cases hm1 : m = 1
  · subst hm1
    have hmn : q = n := by omega
    subst hmn
    have h0 : (1 : ZMod 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt (1 : ZMod 1))
    simp only [factorEmbedHom, toAdd_ofAdd, h0, pow_zero, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [cyclicModelGen_pow_eq_one]
    rfl
  · have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' hm1
    simp only [factorEmbedHom, toAdd_ofAdd, h1, pow_one, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [cyclicModelGen, ← map_pow, MonoidAlgebra.single_pow, one_pow]
    congr 2
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]

private theorem polyToCyclicModel_prime_pow_cyclotomic (p k : ℕ) (hp : p.Prime)
    [NeZero (p ^ (k + 1))] :
    polyToCyclicModel (p ^ (k + 1)) (Polynomial.cyclotomic (p ^ (k + 1)) ℤ) = 0 := by
  let N := p ^ (k + 1)
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, map_sum]
  let g₀ : CyclicCarrier N := Multiplicative.ofAdd ((p ^ k : ℕ) : ZMod N)
  let B : Subgroup (CyclicCarrier N) := Subgroup.zpowers g₀
  let : Fintype B := Fintype.ofFinite B
  have hg₀_pow_p : g₀ ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, mul_comm p, ← pow_succ]
    exact ZMod.natCast_self N
  have hg₀_ne_one : g₀ ≠ 1 := by
    intro h1
    have h0 : ((p ^ k : ℕ) : ZMod N) = 0 := congrArg Multiplicative.toAdd h1
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hlt : p ^ k < N := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (pow_pos hp.pos k) h0)
  have hBNe : B ≠ ⊥ := by
    intro hBot
    have hmem : g₀ ∈ B := Subgroup.mem_zpowers g₀
    rw [hBot, Subgroup.mem_bot] at hmem
    exact hg₀_ne_one hmem
  have hFinBij : Function.Bijective (fun i : Fin p =>
      (⟨g₀ ^ i.val, Subgroup.pow_mem B (Subgroup.mem_zpowers g₀) i.val⟩ : B)) := by
    refine ⟨fun i j hij => ?_, fun b => ?_⟩
    · have hEq : g₀ ^ i.val = g₀ ^ j.val := congrArg Subtype.val hij
      have hSubAux : ∀ {x y : ℕ}, x < p → y ≤ x → g₀ ^ x = g₀ ^ y → x = y := by
        intro x y hx hy hxy
        have hSub : g₀ ^ (x - y) = 1 := by
          apply mul_right_cancel (b := g₀ ^ y)
          rw [← pow_add, Nat.sub_add_cancel hy, one_mul, hxy]
        have h0 : (((x - y) * p ^ k : ℕ) : ZMod N) = 0 := by
          have hEq' := congrArg Multiplicative.toAdd hSub
          simpa [g₀, toAdd_pow, nsmul_eq_mul, Nat.cast_mul] using hEq'
        rw [ZMod.natCast_eq_zero_iff] at h0
        have hdvd : p * p ^ k ∣ (x - y) * p ^ k := by
          simpa [N, pow_succ, mul_comm] using h0
        have hp_dvd : p ∣ x - y := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k)).mp hdvd
        have hlt : x - y < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
        have hsub0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd hlt
        exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub0) hy
      rcases le_total j.val i.val with hle | hle
      · exact Fin.ext (hSubAux i.isLt hle hEq)
      · exact Fin.ext (hSubAux j.isLt hle hEq.symm).symm
    · obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp b.2
      let iMod : ZMod p := (z : ZMod p)
      let r : ℕ := iMod.val
      have hr_lt : r < p := ZMod.val_lt iMod
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      ext1
      change g₀ ^ r = (b : CyclicCarrier N)
      rw [← hz]
      have hSubCast : ((z - (r : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - (r : ℤ)) p).mp hSubCast
      have hz_eq : z = (r : ℤ) + (p : ℤ) * q := by linarith
      rw [hz_eq, zpow_add, zpow_mul, zpow_natCast g₀ r, zpow_natCast g₀ p,
        hg₀_pow_p, one_zpow, mul_one]
  have hSumRange : (∑ i ∈ Finset.range p,
      polyToCyclicModel N ((Polynomial.X ^ p ^ k) ^ i)) =
      Ideal.Quotient.mk (cyclicModelIdeal N) (modelSubgroupSum B) := by
    rw [← Fin.sum_univ_eq_sum_range, modelSubgroupSum_eq_sum, map_sum]
    refine Finset.sum_bij (fun (i : Fin p) _ =>
        (⟨g₀ ^ i.val, Subgroup.pow_mem B (Subgroup.mem_zpowers g₀) i.val⟩ : B))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => hFinBij.1 h)
      (fun b _ => let ⟨i, hi⟩ := hFinBij.2 b; ⟨i, Finset.mem_univ _, hi⟩) ?_
    intro i _
    rw [map_pow, map_pow, polyToCyclicModel_X, ← pow_mul, cyclicModelGen, ← map_pow,
      MonoidAlgebra.single_pow, one_pow]
    congr 2
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    push_cast
    ring
  rw [hSumRange, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨B, hBNe, rfl⟩

private theorem polyToCyclicModel_cyclotomic_eq_zero_of_eq {n m : ℕ} [NeZero n] [NeZero m]
    (hnm : n = m) (h : polyToCyclicModel m (Polynomial.cyclotomic m ℤ) = 0) :
    polyToCyclicModel n (Polynomial.cyclotomic n ℤ) = 0 := by
  subst hnm
  convert h

private theorem polyToCyclicModel_cyclotomic_eq_zero :
    ∀ n : ℕ, [NeZero n] → polyToCyclicModel n (Polynomial.cyclotomic n ℤ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hNeZero
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases hn1 : n = 1
    · subst hn1
      rw [Polynomial.cyclotomic_one, map_sub, map_one, polyToCyclicModel_X, cyclicModelGen]
      have h1 : Multiplicative.ofAdd (1 : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h1]
      exact sub_self _
    · have hn_gt1 : 1 < n := by omega
      let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let a : ℕ := n.factorization p
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have ha_pos : 0 < a := hp.dvd_iff_one_le_factorization (NeZero.ne n) |>.mp hp_dvd
      let m₁ : ℕ := p ^ a
      let m₂ : ℕ := n / m₁
      have hm₁_dvd : m₁ ∣ n := Nat.ordProj_dvd n p
      have hm₁m₂ : m₁ * m₂ = n := Nat.mul_div_cancel' hm₁_dvd
      have hcop : Nat.Coprime m₁ m₂ := (Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left a
      have hm₁_gt1 : 1 < m₁ := by
        calc 1 < p ^ 1 := by simpa using hp.one_lt
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
      have hm₂_pos : 0 < m₂ := by
        by_contra hm₂0
        have hm₂0' : m₂ = 0 := Nat.eq_zero_of_not_pos hm₂0
        rw [hm₂0', mul_zero] at hm₁m₂
        exact (NeZero.ne n) hm₁m₂.symm
      by_cases hm₂1 : m₂ = 1
      · have hn_eq : n = p ^ ((a - 1) + 1) := by
          have ha' : (a - 1) + 1 = a := Nat.sub_add_cancel ha_pos
          rw [ha', ← mul_one (p ^ a), ← hm₂1, hm₁m₂]
        have : NeZero (p ^ ((a - 1) + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        exact polyToCyclicModel_cyclotomic_eq_zero_of_eq hn_eq
          (polyToCyclicModel_prime_pow_cyclotomic p (a - 1) hp)
      · have hm₂_gt1 : 1 < m₂ := by omega
        have hm₁_lt : m₁ < n := by nlinarith
        have hm₂_lt : m₂ < n := by nlinarith
        let : NeZero m₁ := ⟨by omega⟩
        let : NeZero m₂ := ⟨by omega⟩
        have ih₁ := ih m₁ hm₁_lt
        have ih₂ := ih m₂ hm₂_lt
        have hEval₁ : Polynomial.eval₂ (algebraMap ℤ (CyclicModelQuotient m₁))
            (cyclicModelGen m₁) (Polynomial.cyclotomic m₁ ℤ) = 0 := by
          rw [← Polynomial.aeval_def]
          exact ih₁
        have hEval₂ : Polynomial.eval₂ (algebraMap ℤ (CyclicModelQuotient m₂))
            (cyclicModelGen m₂) (Polynomial.cyclotomic m₂ ℤ) = 0 := by
          rw [← Polynomial.aeval_def]
          exact ih₂
        let lift₁ : AdjoinRoot (Polynomial.cyclotomic m₁ ℤ) →+* CyclicModelQuotient m₁ :=
          AdjoinRoot.lift (algebraMap ℤ (CyclicModelQuotient m₁)) (cyclicModelGen m₁) hEval₁
        let lift₂ : AdjoinRoot (Polynomial.cyclotomic m₂ ℤ) →+* CyclicModelQuotient m₂ :=
          AdjoinRoot.lift (algebraMap ℤ (CyclicModelQuotient m₂)) (cyclicModelGen m₂) hEval₂
        let ψ₁ : AdjoinRoot (Polynomial.cyclotomic m₁ ℤ) →ₐ[ℤ] CyclicModelQuotient n :=
          ((factorQuotientHom m₂ hm₂_pos hm₁m₂).comp lift₁).toIntAlgHom
        let ψ₂ : AdjoinRoot (Polynomial.cyclotomic m₂ ℤ) →ₐ[ℤ] CyclicModelQuotient n :=
          ((factorQuotientHom m₁ (by omega) (mul_comm m₂ m₁ ▸ hm₁m₂)).comp lift₂).toIntAlgHom
        let β : (AdjoinRoot (Polynomial.cyclotomic m₁ ℤ) ⊗[ℤ]
            AdjoinRoot (Polynomial.cyclotomic m₂ ℤ)) →ₐ[ℤ] CyclicModelQuotient n :=
          Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)
        have hβ_surj : Function.Surjective β := by
          have hGenInRange : cyclicModelGen n ∈ β.toRingHom.range := by
            have hBez := Nat.gcd_eq_gcd_ab m₂ m₁
            rw [hcop.symm.gcd_eq_one] at hBez
            let u : ℕ := ((Nat.gcdA m₂ m₁ % (n : ℤ)) + (n : ℤ)).toNat
            let v : ℕ := ((Nat.gcdB m₂ m₁ % (n : ℤ)) + (n : ℤ)).toNat
            have hu_nonneg : 0 ≤ (Nat.gcdA m₂ m₁ % (n : ℤ)) + (n : ℤ) := by
              have := Int.emod_nonneg (Nat.gcdA m₂ m₁) (Nat.cast_ne_zero.mpr (NeZero.ne n))
              linarith
            have hv_nonneg : 0 ≤ (Nat.gcdB m₂ m₁ % (n : ℤ)) + (n : ℤ) := by
              have := Int.emod_nonneg (Nat.gcdB m₂ m₁) (Nat.cast_ne_zero.mpr (NeZero.ne n))
              linarith
            have hCongZ : ((m₂ * u + m₁ * v : ℕ) : ZMod n) = 1 := by
              have huZ : ((u : ℤ) : ZMod n) = (Nat.gcdA m₂ m₁ : ZMod n) := by
                have h1 : (u : ℤ) = Nat.gcdA m₂ m₁ % (n : ℤ) + (n : ℤ) :=
                  Int.toNat_of_nonneg hu_nonneg
                rw [h1, Int.cast_add, ZMod.intCast_mod, Int.cast_natCast, ZMod.natCast_self,
                  add_zero]
              have hvZ : ((v : ℤ) : ZMod n) = (Nat.gcdB m₂ m₁ : ZMod n) := by
                have h1 : (v : ℤ) = Nat.gcdB m₂ m₁ % (n : ℤ) + (n : ℤ) :=
                  Int.toNat_of_nonneg hv_nonneg
                rw [h1, Int.cast_add, ZMod.intCast_mod, Int.cast_natCast, ZMod.natCast_self,
                  add_zero]
              have hBezCast := congrArg (Int.cast : ℤ → ZMod n) hBez
              push_cast at hBezCast ⊢
              rw [← Int.cast_natCast u, ← Int.cast_natCast v, huZ, hvZ]
              exact hBezCast.symm
            have hModOne : (m₂ * u + m₁ * v) % n = 1 := by
              have hEqVal := congrArg ZMod.val hCongZ
              rw [ZMod.val_natCast, ZMod.val_one'' hn1] at hEqVal
              exact hEqVal
            refine ⟨(AdjoinRoot.root (Polynomial.cyclotomic m₁ ℤ) ^ u) ⊗ₜ[ℤ]
                (AdjoinRoot.root (Polynomial.cyclotomic m₂ ℤ) ^ v), ?_⟩
            have hβ_tmul : β ((AdjoinRoot.root (Polynomial.cyclotomic m₁ ℤ) ^ u) ⊗ₜ[ℤ]
                (AdjoinRoot.root (Polynomial.cyclotomic m₂ ℤ) ^ v)) = cyclicModelGen n := by
              simp only [β, Algebra.TensorProduct.lift_tmul, map_pow]
              have hψ₁ : ψ₁ (AdjoinRoot.root (Polynomial.cyclotomic m₁ ℤ)) =
                  cyclicModelGen n ^ m₂ := by
                change factorQuotientHom m₂ hm₂_pos hm₁m₂
                  (AdjoinRoot.lift (algebraMap ℤ (CyclicModelQuotient m₁)) (cyclicModelGen m₁) _
                    (AdjoinRoot.root (Polynomial.cyclotomic m₁ ℤ))) = _
                rw [AdjoinRoot.lift_root, factorQuotientHom_gen m₂ hm₂_pos hm₁m₂]
              have hψ₂ : ψ₂ (AdjoinRoot.root (Polynomial.cyclotomic m₂ ℤ)) =
                  cyclicModelGen n ^ m₁ := by
                change factorQuotientHom m₁ (by omega) (mul_comm m₂ m₁ ▸ hm₁m₂)
                  (AdjoinRoot.lift (algebraMap ℤ (CyclicModelQuotient m₂)) (cyclicModelGen m₂) _
                    (AdjoinRoot.root (Polynomial.cyclotomic m₂ ℤ))) = _
                rw [AdjoinRoot.lift_root,
                  factorQuotientHom_gen m₁ (by omega) (mul_comm m₂ m₁ ▸ hm₁m₂)]
              rw [hψ₁, hψ₂, ← pow_mul, ← pow_mul, ← pow_add]
              have hdiv := Nat.div_add_mod (m₂ * u + m₁ * v) n
              rw [← hdiv, pow_add, pow_mul, cyclicModelGen_pow_eq_one, one_pow, one_mul,
                hModOne, pow_one]
            exact hβ_tmul
          intro q
          obtain ⟨P, rfl⟩ := polyToCyclicModel_surjective n q
          induction P using Polynomial.induction_on' with
          | add f g hf hg =>
            rw [map_add]
            exact β.toRingHom.range.add_mem hf hg
          | monomial d c =>
            have hmon : Polynomial.monomial d c = Polynomial.C c * Polynomial.X ^ d :=
              Polynomial.C_mul_X_pow_eq_monomial.symm
            rw [hmon, map_mul, map_pow, polyToCyclicModel_X]
            have hc : polyToCyclicModel n (Polynomial.C c) ∈ β.toRingHom.range := by
              refine ⟨algebraMap ℤ _ c, ?_⟩
              simp [polyToCyclicModel]
            exact β.toRingHom.range.mul_mem hc (β.toRingHom.range.pow_mem hGenInRange d)
        have hπ_surj : Function.Surjective (cyclicModelToAdjoinRoot n) := by
          intro y
          induction y using AdjoinRoot.induction_on with
          | ih P =>
            refine ⟨polyToCyclicModel n P, ?_⟩
            rw [← RingHom.comp_apply, cyclicModelToAdjoinRoot_comp_poly]
        let b₁ := AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic m₁ ℤ)
        let b₂ := AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic m₂ ℤ)
        let b₁₂ := b₁.tensorProduct b₂
        let bn := AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic n ℤ)
        have hcard : Fintype.card
            (Fin (Polynomial.cyclotomic m₁ ℤ).natDegree ×
              Fin (Polynomial.cyclotomic m₂ ℤ).natDegree) =
            Fintype.card (Fin (Polynomial.cyclotomic n ℤ).natDegree) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Polynomial.natDegree_cyclotomic]
          rw [← hm₁m₂, Nat.totient_mul hcop]
        let compLin : (AdjoinRoot (Polynomial.cyclotomic m₁ ℤ) ⊗[ℤ]
            AdjoinRoot (Polynomial.cyclotomic m₂ ℤ)) →ₗ[ℤ]
            AdjoinRoot (Polynomial.cyclotomic n ℤ) :=
          ((cyclicModelToAdjoinRoot n).toIntAlgHom.comp β).toLinearMap
        have hCompInj : Function.Injective compLin :=
          injective_of_surjective_of_basis_card_eq b₁₂ bn hcard compLin
            (hπ_surj.comp hβ_surj)
        have hπ_inj : Function.Injective (cyclicModelToAdjoinRoot n) := by
          intro x y hxy
          obtain ⟨u, rfl⟩ := hβ_surj x
          obtain ⟨v, rfl⟩ := hβ_surj y
          exact congrArg β (hCompInj hxy)
        apply hπ_inj
        rw [map_zero, ← RingHom.comp_apply, cyclicModelToAdjoinRoot_comp_poly,
          AdjoinRoot.mk_self]

private noncomputable def cyclicModelQuotientEquivCyclotomic (n : ℕ) [NeZero n] :
    CyclicModelQuotient n ≃+* Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ} := by
  have hKer : RingHom.ker (polyToCyclicModel n) =
      Ideal.span {Polynomial.cyclotomic n ℤ} := by
    refine le_antisymm (ker_polyToCyclicModel_le_cyclotomic n) ?_
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact polyToCyclicModel_cyclotomic_eq_zero n
  exact (RingHom.quotientKerEquivOfSurjective (polyToCyclicModel_surjective n)).symm.trans
    (Ideal.quotEquivOfEq hKer)

end CyclicModel

section MainCyclicResults

private noncomputable def cyclicGroupEquivZMod {G : Type u} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} [NeZero n] (hn : Nat.card G = n) :
    G ≃* Multiplicative (ZMod n) := by
  let g : G := Classical.choose (IsCyclic.exists_generator (α := G))
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := G))
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
  have hord : orderOf g = n := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hn]
  have hg_pow : g ^ n = 1 := hord ▸ pow_orderOf_eq_one g
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
        have hval : (Multiplicative.toAdd (x * y)).val =
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n := by
          rw [toAdd_mul]
          exact ZMod.val_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        rw [← pow_add, ← hdiv, pow_add, pow_mul, hg_pow, one_pow, one_mul, hval] }
  have hInj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hdvd' : orderOf g ∣ (Multiplicative.toAdd x).val :=
      orderOf_dvd_iff_pow_eq_one.mpr hx
    have hdvd : n ∣ (Multiplicative.toAdd x).val := hord ▸ hdvd'
    have hval0 : (Multiplicative.toAdd x).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
    have hZ0 : Multiplicative.toAdd x = 0 :=
      ZMod.val_injective n (hval0.trans ZMod.val_zero.symm)
    exact Multiplicative.toAdd.injective hZ0
  let : Fintype G := Fintype.ofFinite G
  have hCardEq : Fintype.card (Multiplicative (ZMod n)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G), hn, Fintype.card_multiplicative, ZMod.card]
  have hBij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hInj, hCardEq⟩
  exact (MulEquiv.ofBijective φ hBij).symm

/-- For any finite cyclic group `G` of order `n` and any algebraically closed field `k` in which
`n ≠ 0`, the ring of non-induced representations `Q_k(G)` is isomorphic to
`ℤ[X] ⧸ (Φ_n(X))`. -/
theorem nonInducedRepRing_cyclic_equiv_cyclotomic (k : Type u) [Field k] [IsAlgClosed k]
    (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (hchar : (n : k) ≠ 0) :
    Nonempty (nonInducedRepRing k G ≃+*
      Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) := by
  let : CommGroup G := IsCyclic.commGroup
  have hn_pos : 0 < n := hn ▸ Nat.card_pos
  let : NeZero n := ⟨hn_pos.ne'⟩
  have hCardNe : (Nat.card G : k) ≠ 0 := hn ▸ hchar
  let : Invertible (Nat.card G : k) := invertibleOfNonzero hCardNe
  let : NeZero (Nat.card G : k) := ⟨hCardNe⟩
  have : HasEnoughRootsOfUnity k (Nat.card G) := inferInstance
  obtain ⟨eCharG⟩ := IsCyclic.monoidHom_equiv_self G k
  let eChar : (G →* kˣ) ≃* CyclicCarrier n := eCharG.trans (cyclicGroupEquivZMod hn)
  let domEqv : MonoidAlgebra ℤ (G →* kˣ) ≃+* MonoidAlgebra ℤ (CyclicCarrier n) :=
    MonoidAlgebra.mapDomainRingEquiv ℤ eChar
  let Jchar : Ideal (MonoidAlgebra ℤ (G →* kˣ)) :=
    Ideal.span { z : MonoidAlgebra ℤ (G →* kˣ) |
      ∃ B : Subgroup (G →* kˣ), B ≠ ⊥ ∧ z = subgroupSum (k := k) B }
  have hComap : Ideal.comap (abelianRepRingEquivMonoidAlgebra k).toRingHom
      (fullInducedIdeal k G) = Jchar :=
    comap_fullInducedIdeal_eq_span_subgroupSum k (G := G)
  have hMapEq : fullInducedIdeal k G =
      Ideal.map (abelianRepRingEquivMonoidAlgebra k).toRingHom Jchar := by
    rw [← hComap]
    exact (Ideal.map_comap_of_surjective (abelianRepRingEquivMonoidAlgebra k).toRingHom
      (abelianRepRingEquivMonoidAlgebra k).surjective _).symm
  let eqv1 : nonInducedRepRing k G ≃+* MonoidAlgebra ℤ (G →* kˣ) ⧸ Jchar :=
    (Ideal.quotientEquiv Jchar (fullInducedIdeal k G)
      (abelianRepRingEquivMonoidAlgebra k) hMapEq).symm
  have hMapDom : Ideal.map domEqv.toRingHom Jchar = cyclicModelIdeal n := by
    simp only [Jchar, cyclicModelIdeal, Ideal.map_span]
    congr 1
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, ⟨B, hB, rfl⟩, rfl⟩
      let B' : Subgroup (CyclicCarrier n) := B.map eChar.toMonoidHom
      let : Fintype B := Fintype.ofFinite B
      let : Fintype B' := Fintype.ofFinite B'
      have hB'Ne : B' ≠ ⊥ := by
        intro hBot
        apply hB
        ext χ
        simp only [Subgroup.mem_bot]
        refine ⟨fun hχ => ?_, fun hχ => hχ ▸ B.one_mem⟩
        have hm : eChar χ ∈ B' := Subgroup.mem_map_of_mem _ hχ
        rw [hBot, Subgroup.mem_bot] at hm
        exact eChar.injective (hm.trans (map_one _).symm)
      refine ⟨B', hB'Ne, ?_⟩
      rw [subgroupSum_eq_sum, map_sum, modelSubgroupSum_eq_sum]
      let eB : B ≃* B' :=
        Subgroup.equivMapOfInjective B eChar.toMonoidHom (fun _ _ h => eChar.injective h)
      refine Fintype.sum_equiv eB.toEquiv _ _ fun b => ?_
      have hDomSingle : domEqv.toRingHom (MonoidAlgebra.single (b : G →* kˣ) 1) =
          MonoidAlgebra.single (eChar (b : G →* kˣ)) 1 := by
        simp [domEqv]
      rw [hDomSingle]
      rfl
    · rintro ⟨B', hB', rfl⟩
      let B : Subgroup (G →* kˣ) := B'.map eChar.symm.toMonoidHom
      let : Fintype B := Fintype.ofFinite B
      let : Fintype B' := Fintype.ofFinite B'
      have hBNe : B ≠ ⊥ := by
        intro hBot
        apply hB'
        ext m
        simp only [Subgroup.mem_bot]
        refine ⟨fun hm => ?_, fun hm => hm ▸ B'.one_mem⟩
        have hm' : eChar.symm m ∈ B := Subgroup.mem_map_of_mem _ hm
        rw [hBot, Subgroup.mem_bot] at hm'
        exact eChar.symm.injective (hm'.trans (map_one _).symm)
      refine ⟨subgroupSum (k := k) B, ⟨B, hBNe, rfl⟩, ?_⟩
      rw [subgroupSum_eq_sum, map_sum, modelSubgroupSum_eq_sum]
      have hBB' : B.map eChar.toMonoidHom = B' := by
        ext m
        simp only [B, Subgroup.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩
          simpa using hb'
        · intro hm
          exact ⟨eChar.symm m, ⟨m, hm, rfl⟩, eChar.apply_symm_apply m⟩
      let eB : B ≃* B' :=
        (Subgroup.equivMapOfInjective B eChar.toMonoidHom (fun _ _ h => eChar.injective h)).trans
          (MulEquiv.subgroupCongr hBB')
      refine Fintype.sum_equiv eB.toEquiv _ _ fun b => ?_
      have hDomSingle : domEqv.toRingHom (MonoidAlgebra.single (b : G →* kˣ) 1) =
          MonoidAlgebra.single (eChar (b : G →* kˣ)) 1 := by
        simp [domEqv]
      rw [hDomSingle]
      rfl
  let eqv2 : MonoidAlgebra ℤ (G →* kˣ) ⧸ Jchar ≃+* CyclicModelQuotient n :=
    Ideal.quotientEquiv Jchar (cyclicModelIdeal n) domEqv hMapDom.symm
  exact ⟨(eqv1.trans eqv2).trans (cyclicModelQuotientEquivCyclotomic n)⟩

/-- Whenever `G` is cyclic of order `n` and `(n : k) ≠ 0` in an algebraically closed field `k`,
`Q_k(G)` is a free `ℤ`-module of rank `φ(n)`. -/
theorem finrank_nonInducedRepRing_cyclic (k : Type u) [Field k] [IsAlgClosed k]
    (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (hchar : (n : k) ≠ 0) :
    Module.Free ℤ (nonInducedRepRing k G) ∧
      Module.finrank ℤ (nonInducedRepRing k G) = Nat.totient n := by
  obtain ⟨eqv⟩ := nonInducedRepRing_cyclic_equiv_cyclotomic k G hn hchar
  let linEqv : nonInducedRepRing k G ≃ₗ[ℤ] AdjoinRoot (Polynomial.cyclotomic n ℤ) :=
    eqv.toIntAlgEquiv.toLinearEquiv
  let b := (AdjoinRoot.powerBasisAux' (Polynomial.cyclotomic.monic n ℤ)).map linEqv.symm
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Polynomial.natDegree_cyclotomic]

/-- For a cyclic group `G` of order `n` and an algebraically closed field `k` of characteristic
`0`, the ring of non-induced representations `Q_k(G)` is isomorphic to `ℤ[X] ⧸ (Φ_n(X))`. -/
theorem nonInducedRepRing_cyclic_charZero (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    Nonempty (nonInducedRepRing k G ≃+*
      Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) :=
  nonInducedRepRing_cyclic_equiv_cyclotomic k G hn
    (Nat.cast_ne_zero.mpr (hn ▸ Nat.pos_iff_ne_zero.mp Nat.card_pos))

/-- For a cyclic group `G` of order `n` over an algebraically closed field `k` of characteristic
`0`, `Q_k(G)` is a free `ℤ`-module of rank `φ(n)`. -/
theorem finrank_nonInducedRepRing_cyclic_charZero (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    Module.Free ℤ (nonInducedRepRing k G) ∧
      Module.finrank ℤ (nonInducedRepRing k G) = Nat.totient n :=
  finrank_nonInducedRepRing_cyclic k G hn
    (Nat.cast_ne_zero.mpr (hn ▸ Nat.pos_iff_ne_zero.mp Nat.card_pos))

/-- For a cyclic group `G` of order `n` and an algebraically closed field `k` of characteristic `p`
with `p ∤ n`, the ring of non-induced representations `Q_k(G)` is isomorphic to
`ℤ[X] ⧸ (Φ_n(X))`. -/
theorem nonInducedRepRing_cyclic_charP (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [CharP k p]
    (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (hp : ¬ p ∣ n) :
    Nonempty (nonInducedRepRing k G ≃+*
      Polynomial ℤ ⧸ Ideal.span {Polynomial.cyclotomic n ℤ}) :=
  nonInducedRepRing_cyclic_equiv_cyclotomic k G hn
    (fun h0 => hp ((CharP.cast_eq_zero_iff k p n).mp h0))

/-- For a cyclic group `G` of order `n` over an algebraically closed field `k` of characteristic `p`
with `p ∤ n`, `Q_k(G)` is a free `ℤ`-module of rank `φ(n)`. -/
theorem finrank_nonInducedRepRing_cyclic_charP (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [CharP k p]
    (G : Type u) [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (hp : ¬ p ∣ n) :
    Module.Free ℤ (nonInducedRepRing k G) ∧
      Module.finrank ℤ (nonInducedRepRing k G) = Nat.totient n :=
  finrank_nonInducedRepRing_cyclic k G hn
    (fun h0 => hp ((CharP.cast_eq_zero_iff k p n).mp h0))

end MainCyclicResults

end Papers.arxiv_2610_33086
