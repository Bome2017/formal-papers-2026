module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Weil Character Sum Bound for Polynomial Powers

Sharp Weil bound for multiplicative character sums of polynomial powers over `ZMod p`, proved for
nontrivial `χ : MulChar (ZMod p) ℂ`, nonempty `A : Finset (ZMod p)`, and `e : ZMod p → ℕ` with
`0 < e a` and `Nat.Coprime (orderOf χ) (e a)` on `A`, then specialized to cubic characters
(`orderOf χ = 3`, `e a ∈ {1, 2}`):
$$
  \left\|\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \chi\!\left(\prod_{a \in A} (x - a)^{e(a)}\right)
  \right\| \le (|A| - 1)\sqrt{p}.
$$

## Main declarations

- `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_sub_le_of_coprime`
- `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_add_le_of_coprime`
- `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_sub_le`
- `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_add_le`
- `Papers.«arxiv-2610.32000».nonvacuity_cubic_mod_seven`

## Source correspondence

`main.tex` (`\label{prop:cubic}`, part (b)):
- `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_sub_le`,
  `Papers.«arxiv-2610.32000».norm_sum_mulChar_prod_pow_add_le`,
  `Papers.«arxiv-2610.32000».nonvacuity_cubic_mod_seven`.
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace Papers.arxiv_2610_32000

variable {p : ℕ} [Fact p.Prime]

section MonicWeightedLSeries

private noncomputable def mkMonic (n : ℕ) (c : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private lemma coeff_mkMonic {n : ℕ} (c : Fin n → ZMod p) (k : ℕ) :
    (mkMonic n c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  simp only [mkMonic, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [dite_eq_left hlt, ite_eq_right hlt.ne, zero_add, sum_eq_single ⟨k, hlt⟩
      (fun i _ hi ↦ by simp [show k ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)])
      (fun h ↦ absurd (mem_univ _) h)]; simp
  · simp [show ∀ i : Fin k, k ≠ i.1 from fun i ↦ i.isLt.ne']
  · simp [not_lt.mpr hgt.le, hgt.ne', show ∀ i : Fin n, k ≠ i.1 from fun i ↦ by omega]

private lemma mkMonic_natDegree {n : ℕ} (c : Fin n → ZMod p) : (mkMonic n c).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_mkMonic]; simp [not_lt.mpr hk.le, hk.ne'])
    (le_natDegree_of_ne_zero (by rw [coeff_mkMonic]; simp))

private lemma mkMonic_injective (n : ℕ) : Function.Injective (mkMonic (p := p) n) :=
  fun _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa only [coeff_mkMonic, hk, ↓reduceDIte] using congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) h

private noncomputable def evalLowEquiv (A : Finset (ZMod p)) :
    (Fin A.card → ZMod p) ≃ (A → ZMod p) := by
  let f : (Fin A.card → ZMod p) → (A → ZMod p) :=
    fun c a ↦ (∑ i : Fin A.card, C (c i) * X ^ (i : ℕ)).eval a.1
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun c₁ c₂ h ↦ ?_, by simp⟩)
  set P : (ZMod p)[X] := ∑ i : Fin A.card, C (c₁ i - c₂ i) * X ^ (i : ℕ)
  have hP0 : P = 0 := by_contra fun hne ↦ by
    have hle : A.card ≤ P.natDegree := (card_le_card fun a ha ↦ by
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      simpa [P, eval_sum, map_sub, sub_mul, sum_sub_distrib, sub_eq_zero] using
        congrFun h ⟨a, ha⟩).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
    have hhi : ∀ k, A.card ≤ k → P.coeff k = 0 := fun k hk ↦ by
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
      exact sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ by have := j.isLt; omega
    exact leadingCoeff_ne_zero.mpr hne (hhi P.natDegree hle)
  ext i; have hi := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i.1) hP0
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
  rw [sum_eq_single i (fun j _ hj ↦ by simp [show i.1 ≠ j.1 from fun e ↦ hj (Fin.ext e.symm)])
    (fun hm ↦ absurd (mem_univ _) hm)] at hi; simpa [sub_eq_zero] using hi

private noncomputable def weightedMixedWeight (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (g : (ZMod p)[X]) : ℂ :=
  χ ((-1 : ZMod p) ^ ((∑ a ∈ A, e a) * g.natDegree) * ∏ a ∈ A, (g.eval a) ^ e a)

private lemma weightedMixedWeight_one (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) : weightedMixedWeight χ A e 1 = 1 := by simp [weightedMixedWeight]

private lemma weightedMixedWeight_mul (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) {g₁ g₂ : (ZMod p)[X]} (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    weightedMixedWeight χ A e (g₁ * g₂) =
      weightedMixedWeight χ A e g₁ * weightedMixedWeight χ A e g₂ := by
  simp only [weightedMixedWeight, h₁.natDegree_mul h₂, mul_add, pow_add, eval_mul, mul_pow,
    prod_mul_distrib]; rw [← map_mul]; congr 1; ring

private lemma coeff_one_weightedMixedLSeries (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) : PowerSeries.coeff 1 (ZMod.monicLSeries (weightedMixedWeight χ A e)) =
      ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a) := by
  rw [ZMod.coeff_monicLSeries, ZMod.monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) h]
  refine sum_congr rfl fun x _ ↦ ?_
  have hprod :
      (-1 : ZMod p) ^ (∑ a ∈ A, e a) * ∏ a ∈ A, (a - x) ^ e a = ∏ a ∈ A, (x - a) ^ e a := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ ↦ by rw [← mul_pow]; congr 1; ring
  simp only [weightedMixedWeight, natDegree_X_sub_C, mul_one, eval_sub, eval_X, eval_C, hprod]

private lemma coeff_weightedMixedLSeries_eq_zero {χ : MulChar (ZMod p) ℂ}
    {A : Finset (ZMod p)} (e : ZMod p → ℕ) (he_pos : ∀ a ∈ A, 0 < e a)
    (hχ_pow : ∃ a₀ ∈ A, χ ^ e a₀ ≠ 1) {n : ℕ} (hn : A.card ≤ n) :
    PowerSeries.coeff n (ZMod.monicLSeries (weightedMixedWeight χ A e)) = 0 := by
  rw [ZMod.coeff_monicLSeries, ZMod.monicPolys_def]
  change ∑ g ∈ univ.image (mkMonic (p := p) n), weightedMixedWeight χ A e g = 0
  rw [sum_image fun _ _ _ _ h ↦ mkMonic_injective n h]; set r := A.card
  let splitEquiv : (Fin r → ZMod p) × (Fin (n - r) → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun ⟨c₁, c₂⟩ i ↦ if hi : i.1 < r then c₁ ⟨i.1, hi⟩ else c₂ ⟨i.1 - r, by omega⟩
      invFun := fun c ↦ (fun i ↦ c ⟨i.1, by omega⟩, fun j ↦ c ⟨r + j.1, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ r + j.1 < r by omega])
      right_inv := fun c ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg c (Fin.ext (by change r + (i.1 - r) = i.1; omega)) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]; refine sum_eq_zero fun c₂ _ ↦ ?_
  set polyHi : (ZMod p)[X] := X ^ n + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.1)
  have hdecomp : ∀ c₁, mkMonic n (splitEquiv (c₁, c₂)) =
      polyHi + ∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ) := fun c₁ ↦ by
    have hsplit : ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) =
        (∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ)) + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.1) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hn)), Fin.sum_univ_add]; congr 1
      · exact sum_congr rfl fun i _ ↦ by simp [splitEquiv, Fin.castAdd, i.isLt]
      · exact sum_congr rfl fun j _ ↦ by simp [splitEquiv, Fin.natAdd, show ¬ r + j.1 < r by omega]
    rw [mkMonic, hsplit]; simp only [polyHi]; ring
  have hfac : ∑ c₁, weightedMixedWeight χ A e (mkMonic n (splitEquiv (c₁, c₂))) =
      χ ((-1 : ZMod p) ^ ((∑ a ∈ A, e a) * n)) *
        ∑ c₁, χ (∏ a : A, (polyHi.eval a.1 + evalLowEquiv A c₁ a) ^ e a.1) := by
    rw [mul_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [weightedMixedWeight, mkMonic_natDegree, ← map_mul]; congr 2; rw [← prod_coe_sort A]
    exact prod_congr rfl fun a _ ↦ by rw [hdecomp c₁, eval_add]; rfl
  have hshift : ∑ v : A → ZMod p, χ (∏ a : A, (polyHi.eval a.1 + v a) ^ e a.1) =
      ∑ v : A → ZMod p, χ (∏ a : A, (v a) ^ e a.1) :=
    Equiv.sum_comp (Equiv.addLeft fun a : A ↦ polyHi.eval a.1) (fun v ↦ χ (∏ a : A, (v a) ^ e a.1))
  rw [hfac, Equiv.sum_comp (evalLowEquiv A)
    (fun v : A → ZMod p ↦ χ (∏ a : A, (polyHi.eval a.1 + v a) ^ e a.1)), hshift]
  have hterm : ∀ v : A → ZMod p, χ (∏ a : A, (v a) ^ e a.1) = ∏ a : A, (χ ^ e a.1) (v a) :=
    fun v ↦ (map_prod _ _ _).trans <| prod_congr rfl fun a _ ↦ by
      rw [MulChar.pow_apply' χ (he_pos a.1 a.2).ne' (v a), map_pow]
  simp_rw [hterm, ← Fintype.prod_sum]; obtain ⟨a₀, ha₀, hne⟩ := hχ_pow
  rw [prod_eq_zero (mem_univ (⟨a₀, ha₀⟩ : A)) (MulChar.sum_eq_zero_of_ne_one hne), mul_zero]

private noncomputable def weightedMixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) : ℂ[X] :=
  ∑ i ∈ range A.card,
    monomial i (PowerSeries.coeff i (ZMod.monicLSeries (weightedMixedWeight χ A e)))

private lemma coeff_weightedMixedLPoly (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (k : ℕ) : (weightedMixedLPoly χ A e).coeff k =
      if k < A.card then PowerSeries.coeff k (ZMod.monicLSeries (weightedMixedWeight χ A e))
      else 0 := by
  simp only [weightedMixedLPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    sum_ite_eq', mem_range]

private lemma coe_weightedMixedLPoly_zero_eq {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) (he_pos : ∀ a ∈ A, 0 < e a) (hχ_pow : ∃ a₀ ∈ A, χ ^ e a₀ ≠ 1) :
    ((weightedMixedLPoly χ A e : ℂ[X]) : PowerSeries ℂ) =
      ZMod.monicLSeries (weightedMixedWeight χ A e) := by
  ext n; rw [coeff_coe, coeff_weightedMixedLPoly]; split_ifs with hlt
  · exact rfl
  · exact (coeff_weightedMixedLSeries_eq_zero e he_pos hχ_pow (not_lt.mp hlt)).symm

end MonicWeightedLSeries

section KummerCover

private lemma norm_residue_prod_pow_X_sub_C_adicOfIrreducible {q : (ZMod p)[X]}
    (hq : Irreducible q) (hqm : q.Monic) (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    (hf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ e a) ∈
      (Place.adicOfIrreducible hq).integers) :
    Algebra.norm (ZMod p) (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨_, hf⟩) =
      (-1 : ZMod p) ^ ((∑ a ∈ A, e a) * q.natDegree) * ∏ a ∈ A, (q.eval a) ^ e a := by
  revert hf; rw [Place.adicOfIrreducible_def hq]; intro hf
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hf⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (∏ a ∈ A, (X - C a) ^ e a) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm (ZMod p) (AdjoinRoot.mk q (∏ a ∈ A, (X - C a) ^ e a)) = _
  rw [map_prod, map_prod]; have _ : Fact (Irreducible q) := ⟨hq⟩
  have hfr : Module.finrank (ZMod p) (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim hq.ne_zero]
  have heach : ∀ a : ZMod p, Algebra.norm (ZMod p) (AdjoinRoot.mk q (X - C a)) =
      (-1 : ZMod p) ^ q.natDegree * q.eval a := fun a ↦ by
    rw [show AdjoinRoot.mk q (X - C a) = algebraMap (ZMod p) (AdjoinRoot q) (-1) *
        (AdjoinRoot.of q a - AdjoinRoot.root q) by simp [map_sub, map_neg],
      map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm a]
  simp_rw [map_pow]; rw [prod_congr rfl fun a _ ↦ by rw [heach a, mul_pow, ← pow_mul],
    prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, mul_comm q.natDegree]

private lemma ord_adicOfIrreducible_prod_pow_eq {q : (ZMod p)[X]} (hqi : Irreducible q)
    {A : Finset (ZMod p)} (e : ZMod p → ℕ) {a : ZMod p} (ha : a ∈ A) (hqeq : q = X - C a) :
    (Place.adicOfIrreducible hqi).ord
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ b ∈ A, (X - C b) ^ e b)) = (e a : ℤ) := by
  set g : (ZMod p)[X] := ∏ b ∈ A.erase a, (X - C b) ^ e b
  have hdecomp : (∏ b ∈ A, (X - C b) ^ e b) = q ^ e a * g := by
    rw [hqeq, ← mul_prod_erase A (fun b ↦ (X - C b) ^ e b) ha]
  have hndvd : ¬ q ∣ g := fun ⟨r, hr⟩ ↦ by
    have h0 : g.eval a = 0 := by simp [hr, hqeq]
    rw [eval_prod, prod_eq_zero_iff] at h0; obtain ⟨b, hb, hba⟩ := h0
    simp only [eval_pow, eval_sub, eval_X, eval_C] at hba
    exact (mem_erase.mp hb).1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hba)).symm
  set P := Place.adicOfIrreducible hqi
  rw [hdecomp, map_mul, P.ord_mul (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hqi.ne_zero))
      (RatFunc.algebraMap_ne_zero (prod_ne_zero_iff.mpr fun b _ ↦ pow_ne_zero _
        (X_sub_C_ne_zero b))), map_pow, P.ord_pow,
    Place.ord_adicOfIrreducible_algebraMap_irreducible hqi hqi, ite_eq_left (Associated.refl q),
    mul_one, Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hndvd,
    Nat.cast_zero, add_zero]

private lemma exists_mem_eq_X_sub_C_of_dvd_prod_pow {q : (ZMod p)[X]} (hqm : q.Monic)
    (hqi : Irreducible q) {A : Finset (ZMod p)} (e : ZMod p → ℕ)
    (hdvd : q ∣ ∏ a ∈ A, (X - C a) ^ e a) : ∃ a ∈ A, q = X - C a := by
  obtain ⟨a, haA, hqa⟩ := (Prime.dvd_finsetProd_iff hqi.prime _).mp hdvd
  exact ⟨a, haA, eq_of_monic_of_associated hqm (monic_X_sub_C a)
    (hqi.associated_of_dvd (irreducible_X_sub_C a) (hqi.prime.dvd_of_dvd_pow hqa))⟩

private structure IsPowKummerCover (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    (y : K) : Prop where
  gen : (RatFunc (ZMod p))⟮y⟯ = ⊤
  pow_eq : y ^ orderOf χ = algebraMap (RatFunc (ZMod p)) K
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ e a))
  minpoly_eq : minpoly (RatFunc (ZMod p)) y =
    X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ e a))
  finrank_eq : Module.finrank (RatFunc (ZMod p)) K = orderOf χ

variable {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} {e : ZMod p → ℕ}

private lemma pow_kummer_fibre_sum {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] {y : K} (hcov : IsPowKummerCover χ A e K y)
    (he : ∀ a ∈ A, 0 < e a ∧ Nat.Coprime (orderOf χ) (e a)) {n : ℕ} (hn : 0 < n)
    {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    let F := RatFunc (ZMod p)
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
        (Place.adicOfIrreducible hqi)).toFinset, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
    (if q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
      ∑ j ∈ Ico 1 (orderOf χ), if q.natDegree ∣ n then
        (q.natDegree : ℂ) * (weightedMixedWeight (χ ^ j) A e q) ^ (n / q.natDegree) else 0 := by
  classical
  intro F; set d := orderOf χ; have hd_pos := ExponentialSum.orderOf_mulChar_pos χ
  set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a) ^ e a; set u : F := algebraMap (ZMod p)[X] F f
  have hf_mon : f.Monic := prod_induction _ (fun r : (ZMod p)[X] ↦ r.Monic)
    (fun _ _ h₁ h₂ ↦ h₁.mul h₂) monic_one fun a _ ↦ (monic_X_sub_C a).pow _
  have hF := IsFunctionField.ratFunc (ZMod p); have hK := hF.finite_extension (E := K)
  set P := Place.adicOfIrreducible hqi; have hP_deg := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  set fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
  by_cases hqn : q.natDegree ∣ n
  · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
    have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
    have hterm : ∀ Q ∈ fib, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) = (q.natDegree : ℂ) *
        (if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := fun Q hQ ↦ by
      have hQdeg : Q.degree = q.natDegree * Place.relativeDegree (ZMod p) F Q := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
          (Set.Finite.mem_toFinset _).mp hQ, hP_deg]
      have hdvd : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
        rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
      by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
      · rw [ite_eq_left (hdvd.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
      · simp [hdiv, mt hdvd.mp hdiv]
    rw [sum_congr rfl hterm, ← mul_sum]
    by_cases hqf : q ∣ f
    · obtain ⟨a, haA, hqeq⟩ := exists_mem_eq_X_sub_C_of_dvd_prod_pow hqm hqi e hqf
      obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
        (F' := K) hF hK P
      have htr := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q₀) (ZMod p) F
        hcov.finrank_eq hcov.pow_eq hd_pos.ne' (by dsimp only at hQ₀; rw [hQ₀,
          ord_adicOfIrreducible_prod_pow_eq hqi e haA hqeq]; exact_mod_cast (he a haA).2)
      have hfib_eq : fib = {Q₀} := by
        ext Q; simp only [fib, Set.Finite.mem_toFinset, mem_singleton]
        exact ⟨fun hQ ↦ Place.eq_of_isTotallyRamified (ZMod p) F htr (hQ.trans hQ₀.symm), (· ▸ hQ₀)⟩
      have hprod0 : ∏ b ∈ A, (q.eval b) ^ e b = 0 :=
        hqeq ▸ prod_eq_zero haA (by simp [(he a haA).1.ne'])
      rw [hfib_eq, sum_singleton, Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) F htr]
      simp [weightedMixedWeight, hprod0, MulChar.map_zero, hk_pos.ne']
    · have hPord0 : P.ord u = 0 := by
        rw [Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hqf,
          Nat.cast_zero]
      have hu_mem : u ∈ P.integers := by rw [Place.mem_integers_iff_ord_nonneg, hPord0]
      set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
      have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
        have hpos := (P.mem_maximalIdeal_iff_ord_pos (RatFunc.algebraMap_ne_zero hf_mon.ne_zero)).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp h0)
        change 0 < P.ord u at hpos; omega
      set φ : P.integers[X] := X ^ d - C ⟨u, hu_mem⟩
      have hφ_min : φ.map (algebraMap P.integers F) = minpoly F y := by
        rw [hcov.minpoly_eq]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
        rfl
      have _ := P.finiteDimensional_residueField hF
      have _ : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
      have hdL : (d : P.ResidueField) ≠ 0 := by
        rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
        exact (_root_.map_ne_zero _).mpr (ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one
          (by simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ))
      have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
      have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
      set Sfac := (UniqueFactorizationMonoid.normalizedFactors
        (X ^ d - C c₀ : P.ResidueField[X])).toFinset
      have hmem := fun i : Sfac ↦
        (Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp (Multiset.mem_toFinset.mp i.2)
      have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
          φ.map (IsLocalRing.residue P.integers) := by
        rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
          prod_coe_sort Sfac (fun γ ↦ γ), prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr
            ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
              hmonP.ne_zero).mp hsep.squarefree),
          Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
          hmonP.normalize_eq_self]
      obtain ⟨e_fib, he_fib⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
        (k' := ZMod p) hF P hcov.gen hφ_min (ι := Sfac) (γ := Subtype.val)
        (fun i ↦ (hmem i).2.1) (fun i ↦ (hmem i).1) Subtype.val_injective hprod_fac
      have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
          ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
        (Finset.sum_bij (fun γ hγ ↦ (e_fib ⟨γ, hγ⟩).1)
          (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e_fib ⟨γ, hγ⟩).2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (e_fib.injective (Subtype.ext h)))
          (fun Q hQ ↦ ⟨(e_fib.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).1,
            (e_fib.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).2, by simp⟩)
          fun γ hγ ↦ by rw [he_fib ⟨γ, hγ⟩]).symm
      rw [hsum_fib, ExponentialSum.sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk_pos,
        mul_add, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      rw [weightedMixedWeight, norm_residue_prod_pow_X_sub_C_adicOfIrreducible hqi hqm A e hu_mem]
  · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
    exact sum_eq_zero fun Q hQ ↦ ite_eq_right fun hdvd ↦ hqn <| dvd_trans (dvd_mul_right _ _)
      (by rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
        (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd; exact hdvd)

private lemma pow_kummer_finite_place_sum {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] {y : K} [DecidableEq (Place (ZMod p) K)]
    (hcov : IsPowKummerCover χ A e K y) (he : ∀ a ∈ A, 0 < e a ∧ Nat.Coprime (orderOf χ) (e a))
    {n : ℕ} (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let hK : IsFunctionField (ZMod p) K := (IsFunctionField.ratFunc (ZMod p)).finite_extension
    let Sinf : Finset (Place (ZMod p) K) :=
      (Place.finite_setOf_restrict_eq (ZMod p) F (Place.infty (ZMod p))).toFinset
    (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf),
      if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
    ZMod.monicTraceSum (ZMod.trivWeight (p := p) 0) n +
      ∑ j ∈ Ico 1 (orderOf χ), ZMod.monicTraceSum (weightedMixedWeight (χ ^ j) A e) n := by
  classical
  intro F hK Sinf; set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)
  let toPoly : Place (ZMod p) K → (ZMod p)[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F) with
    | none => 0 | some q => q.1
  have htoPoly : ∀ Q : Place (ZMod p) K, Q ∉ Sinf →
      ∃ (q : (ZMod p)[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict (ZMod p) F ≠ Place.infty (ZMod p) :=
      (hQ <| (Set.Finite.mem_toFinset _).mpr ·)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F)
      with _ | ⟨q, hqm, hqi⟩ <;>
      have h := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
    · rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at h; exact absurd h hne
    · rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at h
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], h⟩
  rw [← sum_fiberwise_of_maps_to (t := (ZMod.monicIrredsLe n : Finset (ZMod p)[X])) (g := toPoly)
    fun Q hQ ↦ by
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q (mem_filter.mp hQ).2
      rw [hto, ZMod.mem_monicIrredsLe]
      refine ⟨hqm, hqi, le_trans ?_ ((Set.Finite.mem_toFinset _).mp (mem_filter.mp hQ).1)⟩
      rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
        Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
      exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q)]
  have hmatch : ∀ q ∈ (ZMod.monicIrredsLe n : Finset (ZMod p)[X]),
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) * (ZMod.trivWeight 0 q) ^ (n / q.natDegree)
        else 0) + ∑ j ∈ Ico 1 (orderOf χ), if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (weightedMixedWeight (χ ^ j) A e q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := ZMod.mem_monicIrredsLe.mp hq
    simp only [ZMod.trivWeight_zero_left, one_pow, mul_one]
    rw [← pow_kummer_fibre_sum hcov he hn hqm hqi]
    refine sum_subset (fun Q hQ ↦ ?_) fun Q hQ hnot ↦ ite_eq_right fun hdvd ↦ hnot <| ?_
    · obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
      obtain ⟨q', _, _, hto', hres'⟩ := htoPoly Q (mem_filter.mp hQT).2
      have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hres'
    · have hQr : Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi :=
        (Set.Finite.mem_toFinset _).mp hQ
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        (Nat.le_of_dvd hn hdvd), fun hm ↦ Place.adicOfIrreducible_ne_infty hqi
          (hQr.symm.trans ((Set.Finite.mem_toFinset _).mp hm))⟩, ?_⟩
      simp only [toPoly, hQr,
        Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨q, hqm, hqi⟩]
  rw [sum_congr rfl hmatch, sum_add_distrib, sum_comm]; simp only [ZMod.monicTraceSum_def]

private lemma pow_kummer_sum_bound_zero {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] {y : K} (hχ : χ ≠ 1) (hA : A.Nonempty)
    (he : ∀ a ∈ A, 0 < e a ∧ Nat.Coprime (orderOf χ) (e a)) (hcov : IsPowKummerCover χ A e K y)
    (hex : IsIntegrallyClosedIn (ZMod p) K) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  classical
  set d := orderOf χ; set F := RatFunc (ZMod p)
  have hd_ge2 : 2 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_ne (ExponentialSum.orderOf_mulChar_pos χ)
    fun h ↦ hχ (orderOf_eq_one_iff.mp h.symm))
  have hF := IsFunctionField.ratFunc (ZMod p); have hK := hF.finite_extension (E := K)
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hseq_eq : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum (ZMod p) K n : ℂ) =
      (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ZMod.monicTraceSum (ZMod.trivWeight (p := p) 0) n +
        ∑ j ∈ Ico 1 d, ZMod.monicTraceSum (weightedMixedWeight (χ ^ j) A e) n := fun {n} hn ↦ by
    classical
    have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
        if Q.degree ∣ n then Q.degree else 0) ⊆
        ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place (ZMod p) K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
    have hKsum : (placeDegreeDivSum (ZMod p) K n : ℂ) =
        ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset,
          if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hKsum, ← sum_filter_add_sum_filter_not _ (· ∈ Sinf),
      sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) fun Q hQ hnot ↦ ite_eq_right fun hdvd ↦ hnot
        (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩),
      pow_kummer_finite_place_sum hcov he hn, add_assoc]
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
      (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
        ZMod.monicLSeries (ZMod.trivWeight (p := p) 0) *
        ∏ j ∈ Ico 1 d, ZMod.monicLSeries (weightedMixedWeight (χ ^ j) A e) := by
    rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) = PowerSeries.map
        (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries (ZMod p) K)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hK, ZMod.map_ratCast_seqZeta,
      show (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) = PowerSeries.seqZeta
        (fun n ↦ ∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) by
        rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun Q hQ ↦ ?_
        rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ Q.degree) =
            PowerSeries.eulerFactor ℂ Q.degree by ext k; simp [PowerSeries.coeff_eulerFactor],
          PowerSeries.eulerFactor_eq_seqZeta (hS_pos Q hQ), ZMod.map_ratCast_seqZeta]
        exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp,
      ZMod.monicLSeries_eq_seqZeta (ZMod.trivWeight_one 0) (fun _ _ ↦ ZMod.trivWeight_mul 0)]
    simp_rw [fun j ↦ ZMod.monicLSeries_eq_seqZeta (weightedMixedWeight_one (χ ^ j) A e)
      (fun _ _ ↦ weightedMixedWeight_mul (χ ^ j) A e)]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ by simpa using hseq_eq (Nat.pos_of_ne_zero hn)
  have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
    rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
      clearedZetaSeries_def]; simp
  have hpow_ne1 : ∀ j ∈ Ico 1 d, ∃ a₀ ∈ A, (χ ^ j) ^ e a₀ ≠ 1 := fun j hj ↦ by
    obtain ⟨a₀, ha₀⟩ := hA; refine ⟨a₀, ha₀, fun h1 ↦ ?_⟩; rw [← pow_mul] at h1
    have hdj : d ∣ j := (he a₀ ha₀).2.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one h1)
    have ⟨_, _⟩ := mem_Ico.mp hj; have := Nat.le_of_dvd (by omega) hdj; omega
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((1 - (X : ℂ[X])) *
          ∏ j ∈ Ico 1 d, weightedMixedLPoly (χ ^ j) A e : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl fun j hj ↦
        coe_weightedMixedLPoly_zero_eq e (fun a ha ↦ (he a ha).1) (hpow_ne1 j hj),
      hLK_coe, hZ_K]
    calc _ = (1 - PowerSeries.X) * ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
            (ZMod.monicLSeries (ZMod.trivWeight (p := p) 0) *
              (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
            ∏ j ∈ Ico 1 d, ZMod.monicLSeries (weightedMixedWeight (χ ^ j) A e) := by ring
      _ = _ := by rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
            ZMod.monicLSeries_trivWeight_zero_mul, mul_one, mul_one]
  set P := weightedMixedLPoly χ A e
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    exact (pow_one χ ▸ dvd_prod_of_mem (fun j ↦ weightedMixedLPoly (χ ^ j) A e)
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)).mul_left _
  have hcoe_P := coe_weightedMixedLPoly_zero_eq e (fun a ha ↦ (he a ha).1)
    (by simpa only [pow_one] using hpow_ne1 1 (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩))
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hcoe_P
    rwa [coeff_coe, ZMod.coeff_zero_monicLSeries, weightedMixedWeight_one] at h
  have hP_c1 : P.coeff 1 = ∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a) := by
    have h := congrArg (PowerSeries.coeff 1) hcoe_P
    rwa [coeff_coe, coeff_one_weightedMixedLSeries] at h
  have hP_deg : P.natDegree ≤ A.card - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_weightedMixedLPoly]; simp [show ¬ k < A.card by have := hA.card_pos; omega]
  rw [← hP_c1, ← Nat.cast_pred hA.card_pos]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0 hP_deg fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  rcases mul_eq_zero.mp (show ((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ)).eval ω⁻¹ *
      (∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 by
    rw [← eval_mul, hR, eval_mul, hω_eval, zero_mul]) with hLK0 | hinf0
  · have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex
      (by rw [aeval_def, ← eval_map]; exact hLK0)
    rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have hnorm_inv : ‖ω⁻¹‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (hS_pos Q hQ).ne').mp (by rw [← norm_pow, hQ0.symm, norm_one])
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)

end KummerCover

section MainBounds

/-- **Sharp Weil bound for multiplicative character sums of polynomial powers** over `ZMod p`:
for any prime `p`, nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`, nonempty
`A : Finset (ZMod p)`, and exponent map `e : ZMod p → ℕ` with `0 < e a` and
`Nat.Coprime (orderOf χ) (e a)` for all `a ∈ A`,
`‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p`. -/
theorem norm_sum_mulChar_prod_pow_sub_le_of_coprime {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, 0 < e a ∧ Nat.Coprime (orderOf χ) (e a)) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  classical
  set d := orderOf χ; have hd_pos := ExponentialSum.orderOf_mulChar_pos χ
  have hd_cast : (d : ZMod p) ≠ 0 := ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one
    (by simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ)
  set F := RatFunc (ZMod p); set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a) ^ e a
  set u : F := algebraMap (ZMod p)[X] F f; obtain ⟨a₀, ha₀⟩ := hA
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
  have hgcd : Int.gcd d (P₀.ord u) = 1 := by
    rw [ord_adicOfIrreducible_prod_pow_eq (irreducible_X_sub_C a₀) e ha₀ rfl]
    exact_mod_cast (he a₀ ha₀).2
  have hirr : Irreducible (X ^ d - C u : F[X]) :=
    Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one P₀.valuation hd_pos.ne'
      (by simpa [Place.ord_valuation] using hgcd)
  have _ : Fact (Irreducible (X ^ d - C u : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : F[X]); set y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hy : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional F K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hfr : Module.finrank F K = d := (AdjoinRoot.powerBasis hirr.ne_zero).finrank.trans
    (by rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C])
  have hmin : minpoly F y = X ^ d - C u := (minpoly.eq_of_irreducible_of_monic hirr
    (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) (monic_X_pow_sub_C u hd_pos.ne')).symm
  exact pow_kummer_sum_bound_zero hχ ⟨a₀, ha₀⟩ he ⟨hgen, hy, hmin, hfr⟩
    (isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one (IsFunctionField.ratFunc (ZMod p))
      isIntegrallyClosedIn_ratFunc hgen hy hd_cast P₀ hgcd)

/-- Additive-shift variant of `norm_sum_mulChar_prod_pow_sub_le_of_coprime`. -/
theorem norm_sum_mulChar_prod_pow_add_le_of_coprime {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, 0 < e a ∧ Nat.Coprime (orderOf χ) (e a)) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  rw [show (∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ e a)) =
      ∑ x : ZMod p, χ (∏ b ∈ A.image (Neg.neg : ZMod p → ZMod p), (x - b) ^ e (-b)) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image fun _ _ _ _ h ↦ neg_injective h]
      congr 1; exact prod_congr rfl fun a _ ↦ by simp [sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  refine norm_sum_mulChar_prod_pow_sub_le_of_coprime hχ (hA.image _) (fun b ↦ e (-b)) fun b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; simpa using he a ha

/-- Sharp Weil bound for multiplicative character sums of polynomial powers over `ZMod p`:
for any prime `p`, multiplicative character `χ : MulChar (ZMod p) ℂ` of order `3`, nonempty
`A : Finset (ZMod p)`, and exponent map `e : ZMod p → ℕ` with `e a ∈ {1, 2}` for all `a ∈ A`,
`‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p`. -/
theorem norm_sum_mulChar_prod_pow_sub_le {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 3)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, e a = 1 ∨ e a = 2) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p :=
  norm_sum_mulChar_prod_pow_sub_le_of_coprime (fun h ↦ by simp [h] at hχ) hA e fun a ha ↦ by
    rcases he a ha with h | h <;> rw [h, hχ] <;> decide

/-- Additive-shift variant of `norm_sum_mulChar_prod_pow_sub_le`. -/
theorem norm_sum_mulChar_prod_pow_add_le {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 3)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (e : ZMod p → ℕ)
    (he : ∀ a ∈ A, e a = 1 ∨ e a = 2) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a) ^ e a)‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p :=
  norm_sum_mulChar_prod_pow_add_le_of_coprime (fun h ↦ by simp [h] at hχ) hA e fun a ha ↦ by
    rcases he a ha with h | h <;> rw [h, hχ] <;> decide

end MainBounds

section Nonvacuity

private def cubicMod7Idx (x : ZMod 7) : ℕ :=
  if x = 1 ∨ x = 6 then 0 else if x = 3 ∨ x = 4 then 1 else 2

/-- Non-vacuity witness (`p = 7`, cubic character of order `3`, `A = {0, 1}`, exponents `1` and
`2`): all hypotheses of `norm_sum_mulChar_prod_pow_sub_le` hold simultaneously and the character
sum equals `-1`, with `‖-1‖ = 1 ≤ (2 - 1) * √7`. -/
theorem nonvacuity_cubic_mod_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (χ : MulChar (ZMod 7) ℂ), orderOf χ = 3 ∧
      (∑ x : ZMod 7, χ (∏ a ∈ ({0, 1} : Finset (ZMod 7)),
        (x - a) ^ (if a = 0 then 1 else 2))) = -1 ∧
      ‖∑ x : ZMod 7, χ (∏ a ∈ ({0, 1} : Finset (ZMod 7)),
        (x - a) ^ (if a = 0 then 1 else 2))‖ ≤
        ((({0, 1} : Finset (ZMod 7)).card : ℝ) - 1) * Real.sqrt 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω_sq : ω ^ 2 + ω + 1 = 0 := Complex.ext (by
    simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re]
    rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3) ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num) (by simp [ω, sq]; ring)
  have hω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hpow_mod : ∀ a b : ℕ, a % 3 = b % 3 → ω ^ a = ω ^ b := fun a b hab ↦ by
    rw [← Nat.div_add_mod a 3, ← Nat.div_add_mod b 3, pow_add, pow_add, pow_mul, pow_mul,
      hω_cube, one_pow, one_pow, one_mul, one_mul, hab]
  let χ : MulChar (ZMod 7) ℂ :=
    { toFun := fun x ↦ if x = 0 then 0 else ω ^ cubicMod7Idx x
      map_one' := by simp [cubicMod7Idx]
      map_mul' := fun a b ↦ by
        by_cases ha : a = 0; · simp [ha]
        by_cases hb : b = 0; · simp [hb]
        simp [ha, hb, ← pow_add, hpow_mod _ _ ((by decide : ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 →
          cubicMod7Idx (x * y) % 3 = (cubicMod7Idx x + cubicMod7Idx y) % 3) a b ha hb)]
      map_nonunit' := fun a ha ↦ by
        simp [not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)] }
  have hχ3 : χ ^ 3 = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (if (u : ZMod 7) = 0 then 0 else ω ^ cubicMod7Idx u) ^ 3 = 1
    rw [ite_eq_right u.ne_zero, ← pow_mul]
    exact (hpow_mod (cubicMod7Idx u * 3) 0 (by simp)).trans (pow_zero ω)
  have hord : orderOf χ = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one hχ3) |>.resolve_left fun h1 ↦ by
      have h3 := congrArg (fun ψ : MulChar (ZMod 7) ℂ ↦ ψ 3) (orderOf_eq_one_iff.mp h1)
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3 : ZMod 7) ≠ 0))] at h3
      have hre := congrArg Complex.re (show ω = 1 by
        simpa [χ, show (3 : ZMod 7) ≠ 0 by decide, show cubicMod7Idx 3 = 1 by decide] using h3)
      norm_num [ω] at hre
  have hsum_val : (∑ x : ZMod 7, χ (∏ a ∈ ({0, 1} : Finset (ZMod 7)),
      (x - a) ^ (if a = 0 then 1 else 2))) = -1 := by
    have hp (x : ZMod 7) : (∏ a ∈ ({0, 1} : Finset (ZMod 7)),
        (x - a) ^ (if a = 0 then 1 else 2)) = x * (x - 1) ^ 2 := by
      rw [prod_pair (by decide : (0 : ZMod 7) ≠ 1)]; simp
    have hc (k : ZMod 7) (hk : k ≠ 0) : χ k = ω ^ cubicMod7Idx k := by
      change (if k = 0 then 0 else ω ^ cubicMod7Idx k) = _; rw [ite_eq_right hk]
    rcases (by decide : ((0 : ZMod 7) * (0 - 1) ^ 2 = 0 ∧ (1 : ZMod 7) * (1 - 1) ^ 2 = 0 ∧
        (2 : ZMod 7) * (2 - 1) ^ 2 = 2 ∧ (3 : ZMod 7) * (3 - 1) ^ 2 = 5 ∧
        (4 : ZMod 7) * (4 - 1) ^ 2 = 1 ∧ (5 : ZMod 7) * (5 - 1) ^ 2 = 3 ∧
        (6 : ZMod 7) * (6 - 1) ^ 2 = 3) ∧ cubicMod7Idx 2 = 2 ∧ cubicMod7Idx 5 = 2 ∧
        cubicMod7Idx 3 = 1 ∧ (2 : ZMod 7) ≠ 0 ∧ (5 : ZMod 7) ≠ 0 ∧ (3 : ZMod 7) ≠ 0)
      with ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, i2, i5, i3, n2, n5, n3⟩
    have hs : ∀ f : ZMod 7 → ℂ, (∑ x : ZMod 7, f x) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := Fin.sum_univ_seven
    simp_rw [hp]; rw [hs, h0, h1, h2, h3, h4, h5, h6, MulChar.map_zero, MulChar.map_one,
      hc 2 n2, hc 5 n5, hc 3 n3, i2, i5, i3]
    linear_combination 2 * hω_sq
  exact ⟨χ, hord, hsum_val, norm_sum_mulChar_prod_pow_sub_le hord (by simp) _ fun a ha ↦ by
    rcases mem_insert.mp ha with rfl | ha
    exacts [Or.inl rfl, Or.inr (by simp [mem_singleton.mp ha])]⟩

end Nonvacuity

end Papers.arxiv_2610_32000
