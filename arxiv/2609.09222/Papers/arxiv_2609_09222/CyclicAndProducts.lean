module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.MainDecomposition

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Spectral Algebras of Cyclic Cayley Graphs

This module formalizes Section 9 of `arXiv:2609.09222`:

1. **Cyclic group case (Theorem 9.1)**: for $n \ge 2$,
   $G = \mathbb{Z}/n\mathbb{Z}$, and $S = \{1, -1\}$, proves that
   $$\mathcal{A}_{\mathbb{Q}}(C_n) \;\simeq_a[\mathbb{Q}]\; \prod_{d \mid n}
     \mathbb{Q}(\zeta_d)^+$$
   (`spectralAlgebra_cyclic_equiv_prod`), with dimension $\lfloor n/2 \rfloor + 1$
   (`finrank_spectralAlgebra_cyclic`) and $2^{\tau(n)}$ idempotents
   (`card_isIdempotentElem_spectralAlgebra_cyclic`).
2. **Selected cyclic decompositions (Example 9.2)**: proves the explicit $\mathbb{Q}$-algebra
   isomorphisms, dimensions, and idempotent counts for $C_{10}$ (`example_cyclic_10`),
   $C_{12}$ (`example_cyclic_12`), and $C_{30}$ (`example_cyclic_30`).

## Main declarations

- `Papers.arxiv_2609_09222.cyclicConnectionSet`,
  `Papers.arxiv_2609_09222.isSymmetricConnectionSet_cyclicConnectionSet`,
  `Papers.arxiv_2609_09222.spectralAlgebra_cyclic_equiv_prod`,
  `Papers.arxiv_2609_09222.spectralAlgebra_cyclic_equiv_prod_apply_adjMatrix`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_cyclic`,
  `Papers.arxiv_2609_09222.card_isIdempotentElem_spectralAlgebra_cyclic`,
  `Papers.arxiv_2609_09222.example_cyclic_10`,
  `Papers.arxiv_2609_09222.example_cyclic_12`,
  `Papers.arxiv_2609_09222.example_cyclic_30`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`), Section 9
(Theorem 9.1, Example 9.2).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 9: The Cyclic Group Case -/

section CyclicGroup

/-- The standard cyclic connection set $\{1, -1\} \subseteq \mathbb{Z}/n\mathbb{Z}$ generating the
cycle graph $C_n$. -/
@[expose] def cyclicConnectionSet (n : ℕ) : Finset (ZMod n) :=
  {(1 : ZMod n), (-1 : ZMod n)}

/-- Definitional unfolding of `cyclicConnectionSet`. -/
lemma cyclicConnectionSet_def (n : ℕ) :
    cyclicConnectionSet n = {(1 : ZMod n), (-1 : ZMod n)} :=
  rfl

/-- Membership characterization for `cyclicConnectionSet`. -/
@[simp]
lemma mem_cyclicConnectionSet_iff (n : ℕ) (x : ZMod n) :
    x ∈ cyclicConnectionSet n ↔ x = 1 ∨ x = -1 := by
  simp [cyclicConnectionSet_def]

/-- For $n \ge 2$, $\{1, -1\} \subseteq \mathbb{Z}/n\mathbb{Z}$ is a symmetric connection set. -/
theorem isSymmetricConnectionSet_cyclicConnectionSet {n : ℕ} (hn : 2 ≤ n) :
    IsSymmetricConnectionSet (cyclicConnectionSet n : Set (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega) hdvd
  refine ⟨?_, ?_⟩
  · simp [h10, Ne.symm h10]
  · ext x
    simp only [Set.mem_neg, Finset.mem_coe, mem_cyclicConnectionSet_iff,
      neg_eq_iff_eq_neg, neg_neg]
    exact or_comm

/-- Additive character on `ZMod n` sending `j ↦ ζ ^ (k * j.val)`. -/
@[expose] def zmodCharOfPow {n : ℕ} [NeZero n] {R : Type*} [CommMonoid R]
    (ζ : R) (hζ : ζ ^ n = 1) (k : ℕ) : AddChar (ZMod n) R where
  toFun j := ζ ^ (k * j.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add, ← pow_add, ← mul_add]
    have hmod : k * ((a.val + b.val) % n) ≡ k * (a.val + b.val) [MOD n] :=
      Nat.ModEq.mul_left k (Nat.mod_modEq _ n)
    exact pow_eq_pow_of_modEq hmod hζ

@[simp]
lemma zmodCharOfPow_apply {n : ℕ} [NeZero n] {R : Type*} [CommMonoid R]
    (ζ : R) (hζ : ζ ^ n = 1) (k : ℕ) (j : ZMod n) :
    zmodCharOfPow ζ hζ k j = ζ ^ (k * j.val) :=
  rfl

lemma exists_zmodCharOfPow_eq {n : ℕ} [NeZero n] {K : Type*} [Field K]
    (hchar : ¬ (ringChar K ∣ n)) (ω : AlgebraicClosure K) (hω : IsPrimitiveRoot ω n)
    (ψ : AddChar (ZMod n) (AlgebraicClosure K)) :
    ∃ k < n, ψ = zmodCharOfPow ω hω.pow_eq_one k := by
  classical
  let P : (AlgebraicClosure K)[X] := X ^ n - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero (NeZero.pos n) 1
  have hnL : (n : AlgebraicClosure K) ≠ 0 := by
    have hnK : (n : K) ≠ 0 := fun h ↦ hchar ((CharP.cast_eq_zero_iff K (ringChar K) n).mp h)
    have hcast : (n : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) (n : K) :=
      (map_natCast (algebraMap K (AlgebraicClosure K)) n).symm
    rw [hcast]
    exact fun h ↦ hnK ((RingHom.injective (algebraMap K (AlgebraicClosure K)))
      (h.trans (map_zero _).symm))
  have hP_sep : P.Separable := by
    simpa [P] using Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure K) hnL one_ne_zero
  have hP_card : P.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hP_sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits P),
      show P.natDegree = n by simpa [P] using natDegree_X_pow_sub_C (1 : AlgebraicClosure K)]
  let imgs : Finset (AlgebraicClosure K) := (Finset.range n).image (fun k ↦ ω ^ k)
  have himgs_sub : imgs ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero, ← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one, one_pow]
  have himgs_card : imgs.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb hab ↦ hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have himgs_eq : imgs = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himgs_sub (by rw [himgs_card, hP_card])
  have hψ1_mem : ψ 1 ∈ imgs := by
    rw [himgs_eq, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot, eval_sub, eval_pow, eval_X,
      eval_one, sub_eq_zero]
    simpa using addChar_apply_pow_card_eq_one ψ 1
  rcases Finset.mem_image.mp hψ1_mem with ⟨k, hk_lt, hk_eq⟩
  refine ⟨k, Finset.mem_range.mp hk_lt, ?_⟩
  ext j
  rw [zmodCharOfPow_apply, pow_mul, hk_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.natCast_val, ZMod.cast_id', id_eq]

lemma charSum_cyclicConnectionSet_of_two {R : Type*} [CommRing R]
    (ζ : R) (hζ : ζ ^ 2 = 1) (k : ℕ) :
    charSum (cyclicConnectionSet 2) (zmodCharOfPow ζ hζ k) = ζ ^ k := by
  have h1 : (1 : ZMod 2) = (-1 : ZMod 2) := by decide
  rw [charSum_def, cyclicConnectionSet_def, ← h1, Finset.pair_eq_singleton, Finset.sum_singleton,
    zmodCharOfPow_apply]
  have hv : (1 : ZMod 2).val = 1 := rfl
  rw [hv, mul_one]

lemma charSum_cyclicConnectionSet_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {R : Type*} [Field R] (ζ : R) (hζ : ζ ^ n = 1) (k : ℕ) :
    charSum (cyclicConnectionSet n) (zmodCharOfPow ζ hζ k) = ζ ^ k + (ζ ^ k)⁻¹ := by
  have hne : (1 : ZMod n) ≠ (-1 : ZMod n) := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      have hsum : (1 : ZMod n) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr h
      rw [← Nat.cast_one, ← Nat.cast_add] at hsum
      exact hsum
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hdvd
  rw [charSum_def, cyclicConnectionSet_def, Finset.sum_pair hne, zmodCharOfPow_apply,
    zmodCharOfPow_apply]
  have : Fact (1 < n) := ⟨by omega⟩
  have hv1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have hvm1 : ((-1 : ZMod n)).val = n - 1 := by
    rcases n with _ | m
    · exact (NeZero.ne 0 rfl).elim
    · exact ZMod.val_neg_one m
  rw [hv1, mul_one, hvm1]
  congr 1
  have hmul1 : ζ ^ (k * (n - 1)) * ζ ^ k = 1 := by
    rw [← pow_add]
    have hexp : k * (n - 1) + k = n * k := by
      zify [show 1 ≤ n by omega]
      ring
    rw [hexp, pow_mul, hζ, one_pow]
  exact (inv_eq_of_mul_eq_one_left hmul1).symm

lemma finrank_maximalRealSubfield_cyclotomic_nat (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) =
      max 1 (d.totient / 2) := by
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.finiteDimensional {d} ℚ (CyclotomicField d ℚ)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have htot : Module.finrank ℚ (CyclotomicField 1 ℚ) = 1 := by
      rw [IsCyclotomicExtension.finrank (CyclotomicField 1 ℚ)
        (Polynomial.cyclotomic.irreducible_rat Nat.zero_lt_one)]; simp
    have hdvd : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 1 ℚ)) ∣ 1 :=
      ⟨Module.finrank (NumberField.maximalRealSubfield (CyclotomicField 1 ℚ))
        (CyclotomicField 1 ℚ), by rw [Module.finrank_mul_finrank, htot]⟩
    simp [Nat.eq_one_of_dvd_one hdvd]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2) with rfl | hd3
    · have htot : Module.finrank ℚ (CyclotomicField 2 ℚ) = 1 := by
        rw [IsCyclotomicExtension.finrank (CyclotomicField 2 ℚ)
          (Polynomial.cyclotomic.irreducible_rat Nat.zero_lt_two)]; simp
      have hdvd : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 2 ℚ)) ∣ 1 :=
        ⟨Module.finrank (NumberField.maximalRealSubfield (CyclotomicField 2 ℚ))
          (CyclotomicField 2 ℚ), by rw [Module.finrank_mul_finrank, htot]⟩
      simp [Nat.eq_one_of_dvd_one hdvd]
    · have hd3' : 3 ≤ d := Nat.succ_le_of_lt hd3
      have hfin := finrank_maximalRealSubfield_cyclotomicField (ZMod d) (by simpa using hd3')
      rw [ZMod.card] at hfin
      have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
      rcases Nat.totient_even (by omega : 2 < d) with ⟨m, hm⟩
      rw [Nat.max_eq_right (by omega : 1 ≤ d.totient / 2)]
      exact hfin

lemma finrank_adjoin_zeta_add_inv_eq {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {ζ : CyclotomicField d ℚ} (hζ : IsPrimitiveRoot ζ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set (CyclotomicField d ℚ))) =
      d.totient / 2 := by
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.finiteDimensional {d} ℚ (CyclotomicField d ℚ)
  let Kplus : Subfield (CyclotomicField d ℚ) :=
    NumberField.maximalRealSubfield (CyclotomicField d ℚ)
  let KplusField : IntermediateField ℚ (CyclotomicField d ℚ) :=
    Kplus.toIntermediateField
      (fun q ↦ by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem Kplus q)
  let E : IntermediateField ℚ (CyclotomicField d ℚ) :=
    IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set (CyclotomicField d ℚ))
  have hmem_plus : ζ + ζ⁻¹ ∈ Kplus := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hnorm : ‖φ ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).mp
        (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
    have hstar : star (φ ζ) = (φ ζ)⁻¹ :=
      (inv_eq_of_mul_eq_one_right
        (by rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow])).symm
    rw [map_add, star_add, hstar, map_inv₀, star_inv₀, hstar, inv_inv, add_comm]
  have hE_le : E ≤ KplusField :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hmem_plus
  have hfin_le : Module.finrank ℚ E ≤ d.totient / 2 := by
    have h1 : Module.finrank ℚ E ≤ Module.finrank ℚ KplusField :=
      Submodule.finrank_mono (show E.toSubmodule ≤ KplusField.toSubmodule from hE_le)
    have h2 : Module.finrank ℚ KplusField = Module.finrank ℚ Kplus := rfl
    have h3 : Module.finrank ℚ Kplus = d.totient / 2 := by
      have h := finrank_maximalRealSubfield_cyclotomicField (ZMod d) (by simpa using hd)
      rwa [ZMod.card] at h
    omega
  let β : E := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hq_mon : (X ^ 2 - C β * X + 1 : E[X]).Monic := by monicity!
  have hq_deg : (X ^ 2 - C β * X + 1 : E[X]).natDegree = 2 := by compute_degree!
  have hq_root : Polynomial.aeval ζ (X ^ 2 - C β * X + 1 : E[X]) = 0 := by
    simp only [map_add, map_sub, Polynomial.aeval_X_pow, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_one]
    change ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
    rw [add_mul, inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne d))]
    ring
  have hζ_int : IsIntegral E ζ := ⟨X ^ 2 - C β * X + 1, hq_mon, hq_root⟩
  have hmin_deg : (minpoly E ζ).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd E ζ hq_root) hq_mon.ne_zero).trans hq_deg.le
  let F := IntermediateField.adjoin E ({ζ} : Set (CyclotomicField d ℚ))
  have hQ_le_F : IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ)) ≤
      F.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
  have hfin_Q_F : d.totient ≤ Module.finrank ℚ F := by
    have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ))) =
        (minpoly ℚ ζ).natDegree :=
      ((IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)).finrank).trans
        (IntermediateField.adjoin.powerBasis_dim _)
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)),
      Polynomial.natDegree_cyclotomic] at h1
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ))) ≤
        Module.finrank ℚ (F.restrictScalars ℚ) :=
      Submodule.finrank_mono
        (show (IntermediateField.adjoin ℚ ({ζ} : Set (CyclotomicField d ℚ))).toSubmodule ≤
          (F.restrictScalars ℚ).toSubmodule from hQ_le_F)
    have h3 : Module.finrank ℚ (F.restrictScalars ℚ) = Module.finrank ℚ F := rfl
    omega
  have hfin_EF : Module.finrank E F ≤ 2 := by
    have h1 : Module.finrank E F = (minpoly E ζ).natDegree :=
      ((IntermediateField.adjoin.powerBasis hζ_int).finrank).trans
        (IntermediateField.adjoin.powerBasis_dim _)
    omega
  have hmul : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
    Module.finrank_mul_finrank ℚ E F
  have hfin_ge : d.totient / 2 ≤ Module.finrank ℚ E := by
    have : d.totient ≤ Module.finrank ℚ E * 2 :=
      hfin_Q_F.trans (hmul ▸ Nat.mul_le_mul_left _ hfin_EF)
    omega
  exact le_antisymm hfin_le hfin_ge

lemma add_inv_eq_add_inv_imp {F : Type*} [Field F] {z₁ z₂ : F}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (h : z₁ + z₁⁻¹ = z₂ + z₂⁻¹) :
    z₁ = z₂ ∨ z₁ = z₂⁻¹ := by
  have h3 : z₁ * z₁⁻¹ = 1 := mul_inv_cancel₀ hz₁
  have h4 : z₂ * z₂⁻¹ = 1 := mul_inv_cancel₀ hz₂
  have h2 : z₁ ^ 2 * z₂ + z₂ = z₁ * z₂ ^ 2 + z₁ := by
    have hm : (z₁ + z₁⁻¹) * (z₁ * z₂) = (z₂ + z₂⁻¹) * (z₁ * z₂) := congrArg (· * (z₁ * z₂)) h
    calc
      z₁ ^ 2 * z₂ + z₂ = z₁ ^ 2 * z₂ + (z₁ * z₁⁻¹) * z₂ := by rw [h3, one_mul]
      _ = (z₁ + z₁⁻¹) * (z₁ * z₂) := by ring
      _ = (z₂ + z₂⁻¹) * (z₁ * z₂) := hm
      _ = z₁ * z₂ ^ 2 + z₁ * (z₂ * z₂⁻¹) := by ring
      _ = z₁ * z₂ ^ 2 + z₁ := by rw [h4, mul_one]
  have hprod : (z₁ - z₂) * (z₁ * z₂ - 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp hprod with hsub | hmul1
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hmul1))

private noncomputable def spectralAlgebra_cyclic_equiv_prod_aux (n : ℕ) [NeZero n]
    (hn : 2 ≤ n) :
    {e : spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) ≃ₐ[ℚ]
        ∀ d : n.divisors, NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ) //
      ∀ d : n.divisors,
        let : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
        let : IsCyclotomicExtension {d.1} ℚ (CyclotomicField d.1 ℚ) :=
          @CyclotomicField.isCyclotomicExtension d.1 inferInstance ℚ _ _
        let ζd := IsCyclotomicExtension.zeta d.1 ℚ (CyclotomicField d.1 ℚ)
        ((e ⟨(SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))).adjMatrix ℚ,
            Algebra.subset_adjoin rfl⟩ d :
          NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) :
          CyclotomicField d.1 ℚ) = if n = 2 then ζd else ζd + ζd⁻¹} := by
  classical
  have hS : IsSymmetricConnectionSet (cyclicConnectionSet n : Set (ZMod n)) :=
    isSymmetricConnectionSet_cyclicConnectionSet hn
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card (ZMod n)) := by simp [NeZero.ne n]
  let L := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ L :=
    @CyclotomicField.isCyclotomicExtension n inferInstance ℚ _ _
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have hgal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have : Normal ℚ L := hgal.to_normal
  let autEquiv : (L ≃ₐ[ℚ] L) ≃* (ZMod n)ˣ :=
    @IsCyclotomicExtension.autEquivPow n inferInstance ℚ _ L _ _ _ _
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  let ζ : L := IsCyclotomicExtension.zeta n ℚ L
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ L
  let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ω : AlgebraicClosure ℚ := φ ζ
  have hω : IsPrimitiveRoot ω n := hζ.map_of_injective φ.injective
  let eigDiv (d : n.divisors) : L :=
    charSum (cyclicConnectionSet n) (zmodCharOfPow ζ hζ.pow_eq_one (n / d.1))
  have heigDiv_mem : ∀ d : n.divisors,
      φ (eigDiv d) ∈ cayleyEigenvalues ℚ (ZMod n) (cyclicConnectionSet n) := by
    intro d
    rw [mem_cayleyEigenvalues_iff]
    refine ⟨zmodCharOfPow ω hω.pow_eq_one (n / d.1), ?_⟩
    dsimp [eigDiv]
    rw [charSum_def, charSum_def, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zmodCharOfPow_apply, zmodCharOfPow_apply, map_pow]
  have heigDiv_inj : Function.Injective (fun d : n.divisors ↦ galoisOrbit ℚ (φ (eigDiv d))) := by
    intro d₁ d₂ horb
    have hd₁_dvd : d₁.1 ∣ n := Nat.dvd_of_mem_divisors d₁.2
    have hd₂_dvd : d₂.1 ∣ n := Nat.dvd_of_mem_divisors d₂.2
    have hd₁_pos : 0 < d₁.1 := Nat.pos_of_mem_divisors d₁.2
    have hd₂_pos : 0 < d₂.1 := Nat.pos_of_mem_divisors d₂.2
    have hmem_orb : φ (eigDiv d₁) ∈ galoisOrbit ℚ (φ (eigDiv d₂)) := by
      have h1 : galoisOrbit ℚ (φ (eigDiv d₁)) = galoisOrbit ℚ (φ (eigDiv d₂)) := horb
      rw [← h1]
      exact self_mem_galoisOrbit ℚ (φ (eigDiv d₁))
    have hmin_eq : minpoly ℚ (eigDiv d₁) = minpoly ℚ (eigDiv d₂) := by
      have h1 := (mem_galoisOrbit_iff_minpoly_eq ℚ (φ (eigDiv d₂)) (φ (eigDiv d₁))).mp hmem_orb
      rwa [minpoly.algHom_eq φ φ.injective (eigDiv d₁),
        minpoly.algHom_eq φ φ.injective (eigDiv d₂)] at h1
    obtain ⟨σ, hσ⟩ :=
      (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (x := eigDiv d₂) (y := eigDiv d₁)).mp
        hmin_eq.symm
    change σ (eigDiv d₁) = eigDiv d₂ at hσ
    let a : (ZMod n)ˣ := autEquiv σ
    have hσ_pow : ∀ m : ℕ, σ (ζ ^ m) = ζ ^ ((a : ZMod n).val * m) := by
      intro m
      rw [map_pow, @IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one n inferInstance ℚ _ L
        _ _ _ _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) σ ζ hζ.pow_eq_one,
        ← pow_mul]
    have hord_eq : ∀ (d : ℕ), d ∣ n → 0 < d →
        orderOf (ζ ^ (n / d)) = d := by
      intro d hd hd_pos
      have hprim : IsPrimitiveRoot (ζ ^ (n / d)) d := by
        simpa [Nat.div_div_self hd (NeZero.ne n)] using
          hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hd).symm
      exact hprim.eq_orderOf.symm
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
      have hd1_cases : d₁.1 = 1 ∨ d₁.1 = 2 := by
        have hm : d₁.1 ∈ ({1, 2} : Finset ℕ) := by simpa [hdiv2] using d₁.2
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      have hd2_cases : d₂.1 = 1 ∨ d₂.1 = 2 := by
        have hm : d₂.1 ∈ ({1, 2} : Finset ℕ) := by simpa [hdiv2] using d₂.2
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      have h1_val : eigDiv ⟨1, by decide⟩ = 1 := by
        dsimp [eigDiv]; rw [charSum_cyclicConnectionSet_of_two ζ hζ.pow_eq_one, hζ.pow_eq_one]
      have h2_val : eigDiv ⟨2, by decide⟩ = -1 := by
        dsimp [eigDiv]; rw [charSum_cyclicConnectionSet_of_two ζ hζ.pow_eq_one]
        simpa using hζ.eq_neg_one_of_two_right
      apply Subtype.ext
      rcases hd1_cases with h1 | h1 <;> rcases hd2_cases with h2 | h2
      · rw [h1, h2]
      · exfalso
        have he1 : eigDiv d₁ = 1 := by
          have hd1_sub : d₁ = ⟨1, by decide⟩ := Subtype.ext h1
          rw [hd1_sub]; exact h1_val
        have he2 : eigDiv d₂ = -1 := by
          have hd2_sub : d₂ = ⟨2, by decide⟩ := Subtype.ext h2
          rw [hd2_sub]; exact h2_val
        rw [he1, he2, map_one] at hσ
        have h20 : (2 : L) = 0 := by linear_combination hσ
        exact two_ne_zero h20
      · exfalso
        have he1 : eigDiv d₁ = -1 := by
          have hd1_sub : d₁ = ⟨2, by decide⟩ := Subtype.ext h1
          rw [hd1_sub]; exact h2_val
        have he2 : eigDiv d₂ = 1 := by
          have hd2_sub : d₂ = ⟨1, by decide⟩ := Subtype.ext h2
          rw [hd2_sub]; exact h1_val
        rw [he1, he2, map_neg, map_one] at hσ
        have h20 : (2 : L) = 0 := by linear_combination -hσ
        exact two_ne_zero h20
      · rw [h1, h2]
    · dsimp [eigDiv] at hσ
      rw [charSum_cyclicConnectionSet_of_three_le hn3 ζ hζ.pow_eq_one,
        charSum_cyclicConnectionSet_of_three_le hn3 ζ hζ.pow_eq_one,
        map_add, map_inv₀, hσ_pow] at hσ
      have hz₁_ne : ζ ^ ((a : ZMod n).val * (n / d₁.1)) ≠ 0 :=
        pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
      have hz₂_ne : ζ ^ (n / d₂.1) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
      have hor := add_inv_eq_add_inv_imp hz₁_ne hz₂_ne hσ
      have hcop : Nat.Coprime ((a : ZMod n).val) d₁.1 :=
        (ZMod.val_coe_unit_coprime a).coprime_dvd_right hd₁_dvd
      have : Fact (1 < n) := ⟨by omega⟩
      have hval_ne : (a : ZMod n).val ≠ 0 :=
        fun h ↦ (Units.ne_zero a) ((ZMod.val_eq_zero _).mp h)
      have hord_z₁ : orderOf (ζ ^ ((a : ZMod n).val * (n / d₁.1))) = d₁.1 := by
        rw [mul_comm, pow_mul, orderOf_pow' _ hval_ne, hord_eq d₁.1 hd₁_dvd hd₁_pos,
          hcop.symm.gcd_eq_one, Nat.div_one]
      have hord_z₂ : orderOf (ζ ^ (n / d₂.1)) = d₂.1 := hord_eq d₂.1 hd₂_dvd hd₂_pos
      have hord_inv : orderOf (ζ ^ (n / d₂.1))⁻¹ = orderOf (ζ ^ (n / d₂.1)) :=
        orderOf_eq_orderOf_iff.mpr fun m ↦ by rw [inv_pow, inv_eq_one]
      apply Subtype.ext
      rcases hor with heq | heq
      · rw [← hord_z₁, heq, hord_z₂]
      · rw [← hord_z₁, heq, hord_inv, hord_z₂]
  have heigDiv_surj :
      Function.Surjective (fun d : n.divisors ↦
        (⟨galoisOrbit ℚ (φ (eigDiv d)),
          mem_orbitPartition_iff.mpr ⟨φ (eigDiv d), heigDiv_mem d, rfl⟩⟩ :
          orbitPartition ℚ (ZMod n) (cyclicConnectionSet n))) := by
    intro 𝒪
    obtain ⟨y, hy_eig, hy_orb⟩ := mem_orbitPartition_iff.mp 𝒪.2
    obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ (ZMod n) (cyclicConnectionSet n) y).mp hy_eig
    have hchar_n : ¬ (ringChar ℚ ∣ n) := by simpa using hchar
    obtain ⟨k, hk_lt, rfl⟩ := exists_zmodCharOfPow_eq hchar_n ω hω ψ
    let g := Nat.gcd k n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (NeZero.pos n)
    have hg_dvd : g ∣ n := Nat.gcd_dvd_right k n
    let d := n / g
    have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hg_dvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg_dvd) hg_pos
    have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, NeZero.ne n⟩
    have hn_div_d : n / d = g := Nat.div_div_self hg_dvd (NeZero.ne n)
    have hcop_kd : Nat.Coprime (k / g) d := Nat.coprime_div_gcd_div_gcd hg_pos
    have : NeZero d := ⟨by omega⟩
    let u_d : (ZMod d)ˣ := ZMod.unitOfCoprime (k / g) hcop_kd
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hd_dvd u_d
    have ha_mod : (a : ZMod n).val * g ≡ k [MOD n] := by
      have ha_cast : ZMod.cast (a : ZMod n) = ((k / g : ℕ) : ZMod d) := by
        have h1 := congrArg Units.val ha
        simpa [ZMod.unitsMap_def, u_d] using h1
      have ha_cast' : ((a : ZMod n).val : ZMod d) = ((k / g : ℕ) : ZMod d) := by
        rw [← ha_cast]
        have hnat : (((a : ZMod n).val : ℕ) : ZMod n) = (a : ZMod n) := ZMod.natCast_zmod_val _
        calc
          (((a : ZMod n).val : ℕ) : ZMod d) = ZMod.cast (((a : ZMod n).val : ℕ) : ZMod n) :=
            (ZMod.cast_natCast hd_dvd _).symm
          _ = ZMod.cast (a : ZMod n) := by rw [hnat]
      have ha_d : (a : ZMod n).val % d = (k / g) % d := by
        have h1 := congrArg ZMod.val ha_cast'
        rw [ZMod.val_natCast, ZMod.val_natCast] at h1
        exact h1
      have hkg_lt : k / g < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_div_cancel' hg_dvd])
      have ha_rem : (a : ZMod n).val % d = k / g := ha_d.trans (Nat.mod_eq_of_lt hkg_lt)
      have hkg : k / g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k n)
      have hdg : d * g = n := Nat.div_mul_cancel hg_dvd
      have ha_eq : (a : ZMod n).val * g = n * ((a : ZMod n).val / d) + k := by
        calc
          (a : ZMod n).val * g = (d * ((a : ZMod n).val / d) + (a : ZMod n).val % d) * g := by
            rw [Nat.div_add_mod]
          _ = (d * ((a : ZMod n).val / d) + k / g) * g := by rw [ha_rem]
          _ = (d * g) * ((a : ZMod n).val / d) + k / g * g := by ring
          _ = n * ((a : ZMod n).val / d) + k := by rw [hdg, hkg]
      rw [ha_eq]
      exact Nat.mul_add_mod_self_left n ((a : ZMod n).val / d) k
    let σ : L ≃ₐ[ℚ] L := autEquiv.symm a
    have hσ_eig : σ (eigDiv ⟨d, hd_mem⟩) =
        charSum (cyclicConnectionSet n) (zmodCharOfPow ζ hζ.pow_eq_one k) := by
      dsimp [eigDiv]
      rw [hn_div_d, charSum_def, charSum_def, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [zmodCharOfPow_apply, zmodCharOfPow_apply, map_pow,
        @IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one n inferInstance ℚ _ L
          _ _ _ _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) σ ζ hζ.pow_eq_one]
      have haval : (autEquiv σ : ZMod n).val = (a : ZMod n).val := by
        dsimp [σ]
        rw [autEquiv.apply_symm_apply]
      rw [haval, ← pow_mul]
      refine pow_eq_pow_of_modEq ?_ hζ.pow_eq_one
      calc
        (a : ZMod n).val * (g * s.val) = ((a : ZMod n).val * g) * s.val := by ring
        _ ≡ k * s.val [MOD n] := ha_mod.mul_right s.val
    refine ⟨⟨d, hd_mem⟩, Subtype.ext ?_⟩
    dsimp only
    rw [← hy_orb]
    have h1 : minpoly ℚ (φ (eigDiv ⟨d, hd_mem⟩)) = minpoly ℚ (eigDiv ⟨d, hd_mem⟩) :=
      minpoly.algHom_eq φ φ.injective (eigDiv ⟨d, hd_mem⟩)
    have h2 : minpoly ℚ (charSum (cyclicConnectionSet n) (zmodCharOfPow ω hω.pow_eq_one k)) =
        minpoly ℚ (charSum (cyclicConnectionSet n) (zmodCharOfPow ζ hζ.pow_eq_one k)) := by
      have hmap : φ (charSum (cyclicConnectionSet n) (zmodCharOfPow ζ hζ.pow_eq_one k)) =
          charSum (cyclicConnectionSet n) (zmodCharOfPow ω hω.pow_eq_one k) := by
        rw [charSum_def, charSum_def, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [zmodCharOfPow_apply, zmodCharOfPow_apply, map_pow]
      rw [← hmap]
      exact minpoly.algHom_eq φ φ.injective _
    have hmin_eq' :
        minpoly ℚ (φ (eigDiv ⟨d, hd_mem⟩)) =
          minpoly ℚ (charSum (cyclicConnectionSet n) (zmodCharOfPow ω hω.pow_eq_one k)) := by
      rw [h1, h2, ← hσ_eig, minpoly.algEquiv_eq σ]
    ext z
    rw [mem_galoisOrbit_iff_minpoly_eq, mem_galoisOrbit_iff_minpoly_eq, hmin_eq']
  let eDiv : n.divisors ≃ orbitPartition ℚ (ZMod n) (cyclicConnectionSet n) :=
    Equiv.ofBijective
      (fun d : n.divisors ↦
        ⟨galoisOrbit ℚ (φ (eigDiv d)),
          mem_orbitPartition_iff.mpr ⟨φ (eigDiv d), heigDiv_mem d, rfl⟩⟩)
      ⟨fun d₁ d₂ h ↦ heigDiv_inj (congrArg Subtype.val h), heigDiv_surj⟩
  let summandEquivPair (d : n.divisors) :
      {f : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) ≃ₐ[ℚ]
          NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ) //
        let : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
        let : IsCyclotomicExtension {d.1} ℚ (CyclotomicField d.1 ℚ) :=
          @CyclotomicField.isCyclotomicExtension d.1 inferInstance ℚ _ _
        let ζd := IsCyclotomicExtension.zeta d.1 ℚ (CyclotomicField d.1 ℚ)
        (f (Ideal.Quotient.mk
            (Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) X) :
          CyclotomicField d.1 ℚ) = if n = 2 then ζd else ζd + ζd⁻¹} := by
    have hd_dvd : d.1 ∣ n := Nat.dvd_of_mem_divisors d.2
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    let : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
    let Kd := CyclotomicField d.1 ℚ
    let KdPlus := NumberField.maximalRealSubfield Kd
    let : IsCyclotomicExtension {d.1} ℚ (CyclotomicField d.1 ℚ) :=
      @CyclotomicField.isCyclotomicExtension d.1 inferInstance ℚ _ _
    have : FiniteDimensional ℚ Kd := IsCyclotomicExtension.finiteDimensional {d.1} ℚ Kd
    let ζd : Kd := IsCyclotomicExtension.zeta d.1 ℚ Kd
    have hζd : IsPrimitiveRoot ζd d.1 := IsCyclotomicExtension.zeta_spec d.1 ℚ Kd
    have hζ_pow_prim : IsPrimitiveRoot (ζ ^ (n / d.1)) d.1 :=
      hζ.pow (NeZero.pos n) (Nat.div_mul_cancel hd_dvd).symm
    let β : Kd := if n = 2 then ζd else ζd + ζd⁻¹
    have hmin_β : minpoly ℚ β = orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1 := by
      let φd : Kd →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
      have hmin_prim : minpoly ℚ (φ (ζ ^ (n / d.1))) = minpoly ℚ (φd ζd) := by
        have h1 := hζ_pow_prim.minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat hd_pos)
        have h2 := hζd.minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat hd_pos)
        rw [minpoly.algHom_eq φd φd.injective ζd,
          minpoly.algHom_eq φ φ.injective (ζ ^ (n / d.1))]
        exact h1.symm.trans h2
      obtain ⟨τ, hτ⟩ :=
        (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (x := φ (ζ ^ (n / d.1))) (y := φd ζd)).mp
          hmin_prim
      let emb_d : Kd →ₐ[ℚ] AlgebraicClosure ℚ := τ.toAlgHom.comp φd
      have hemb_β : emb_d β = φ (eigDiv d) := by
        have hgen : emb_d ζd = φ (ζ ^ (n / d.1)) := hτ
        dsimp [β, eigDiv]
        split_ifs with hn2
        · subst hn2
          rw [hgen, charSum_cyclicConnectionSet_of_two ζ hζ.pow_eq_one, map_pow]
        · have hn3 : 3 ≤ n := by omega
          rw [map_add, map_inv₀, hgen,
            charSum_cyclicConnectionSet_of_three_le hn3 ζ hζ.pow_eq_one, map_add, map_inv₀]
      rw [orbitMinpoly_eq_minpoly_of_mem (eDiv d).2 (self_mem_galoisOrbit ℚ (φ (eigDiv d))),
        ← hemb_β, minpoly.algHom_eq emb_d emb_d.injective β]
    have hβ_mem : β ∈ KdPlus := by
      rw [NumberField.mem_maximalRealSubfield_iff]
      intro ψ
      have hpow1 : (ψ ζd) ^ d.1 = 1 := by rw [← map_pow, hζd.pow_eq_one, map_one]
      have hnorm : ‖ψ ζd‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d.1)).mp
          (by rw [← norm_pow, hpow1, norm_one])
      have hstar : star (ψ ζd) = (ψ ζd)⁻¹ := by
        have hm : ψ ζd * star (ψ ζd) = 1 := by
          rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
        exact (inv_eq_of_mul_eq_one_right hm).symm
      dsimp [β]
      split_ifs with hn2
      · have hd_le2 : d.1 ≤ 2 := hn2 ▸ Nat.le_of_dvd (by omega) hd_dvd
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd1
        · have hζ1 : ζd = 1 := by simpa [← hd1] using hζd.pow_eq_one
          simp [hζ1]
        · have hd2 : d.1 = 2 := by omega
          have hζd2 : IsPrimitiveRoot ζd 2 := hd2 ▸ hζd
          have hζm1 : ζd = -1 := hζd2.eq_neg_one_of_two_right
          simp [hζm1]
      · have hstar' : (starRingEnd ℂ) (ψ ζd) = (ψ ζd)⁻¹ := hstar
        rw [map_add, map_add, hstar', map_inv₀, map_inv₀, hstar', inv_inv, add_comm]
    let βPlus : KdPlus := ⟨β, hβ_mem⟩
    have hmin_βPlus :
        minpoly ℚ βPlus = orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1 := by
      have h1 : minpoly ℚ (IsScalarTower.toAlgHom ℚ KdPlus Kd βPlus) = minpoly ℚ βPlus :=
        minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ KdPlus Kd) Subtype.val_injective βPlus
      exact h1.symm.trans hmin_β
    let ι : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1})
        →ₐ[ℚ] KdPlus :=
      Ideal.Quotient.liftₐ _ (Polynomial.aeval βPlus) fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        rw [map_mul, ← hmin_βPlus, minpoly.aeval, zero_mul]
    have hm_ne : orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1 ≠ 0 :=
      (monic_orbitMinpoly (eDiv d).2).ne_zero
    let eAdj : AdjoinRoot (orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1) ≃ₗ[ℚ]
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite ℚ
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) := by
      have := (AdjoinRoot.powerBasis hm_ne).finite
      exact Module.Finite.equiv eAdj
    have hfin_lhs : Module.finrank ℚ
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) =
        (orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1).natDegree := by
      rw [← eAdj.finrank_eq, (AdjoinRoot.powerBasis hm_ne).finrank, AdjoinRoot.powerBasis_dim]
    have hfin_rhs : Module.finrank ℚ KdPlus = max 1 (d.1.totient / 2) :=
      finrank_maximalRealSubfield_cyclotomic_nat d.1 hd_pos
    have hinj_ι : Function.Injective ι.toLinearMap := RingHom.injective ι.toRingHom
    have hfin_eq : Module.finrank ℚ
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) (eDiv d).1}) =
        Module.finrank ℚ KdPlus := by
      have hdeg_le_rhs : (minpoly ℚ β).natDegree ≤ Module.finrank ℚ KdPlus := by
        have hle := LinearMap.finrank_le_finrank_of_injective hinj_ι
        rwa [hfin_lhs, ← hmin_β] at hle
      rw [hfin_lhs, hfin_rhs, ← hmin_β]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd1
      · have hpos : 0 < (minpoly ℚ β).natDegree :=
          minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
        have hrhs1 : Module.finrank ℚ KdPlus = 1 := by rw [hfin_rhs, ← hd1]; simp
        simp [← hd1]; omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd1) with hd2 | hd3
        · have hpos : 0 < (minpoly ℚ β).natDegree :=
            minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
          have hrhs1 : Module.finrank ℚ KdPlus = 1 := by rw [hfin_rhs, ← hd2]; simp
          simp [← hd2]; omega
        · have hn_ne2 : n ≠ 2 := by
            rintro rfl
            have := Nat.le_of_dvd (by decide) hd_dvd
            omega
          have hd3' : 3 ≤ d.1 := Nat.succ_le_of_lt hd3
          have hβ_eq : β = ζd + ζd⁻¹ := ite_eq_right_iff.mpr fun h ↦ (hn_ne2 h).elim
          have hdeg_β : (minpoly ℚ β).natDegree =
              Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set Kd)) :=
            (((IntermediateField.adjoin.powerBasis
              (Algebra.IsIntegral.isIntegral (R := ℚ) β)).finrank).trans
              (IntermediateField.adjoin.powerBasis_dim _)).symm
          rw [hdeg_β, hβ_eq]
          have hfin_adjoin := finrank_adjoin_zeta_add_inv_eq hd3' hζd
          have hpos : 0 < d.1.totient := Nat.totient_pos.mpr (by omega)
          rcases Nat.totient_even (by omega : 2 < d.1) with ⟨m, hm⟩
          rw [Nat.max_eq_right (by omega)]
          exact hfin_adjoin
    have : FiniteDimensional ℚ KdPlus :=
      FiniteDimensional.of_injective (IsScalarTower.toAlgHom ℚ KdPlus Kd).toLinearMap
        Subtype.val_injective
    have hsurj : Function.Surjective ι :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_ι
    refine ⟨AlgEquiv.ofBijective ι ⟨RingHom.injective ι.toRingHom, hsurj⟩, ?_⟩
    change (ι (Ideal.Quotient.mk _ X) : Kd) = β
    have hX : ι (Ideal.Quotient.mk _ X) = Polynomial.aeval βPlus X := rfl
    rw [hX, Polynomial.aeval_X]
  let summandEquiv (d : n.divisors) := (summandEquivPair d).1
  let ePi := (AlgEquiv.piCongrLeft ℚ
    (fun 𝒪 : orbitPartition ℚ (ZMod n) (cyclicConnectionSet n) ↦
      ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod n) (cyclicConnectionSet n) 𝒪.1}) eDiv).symm.trans
    (AlgEquiv.piCongrRight summandEquiv)
  refine ⟨(spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar).trans ePi, fun d ↦ ?_⟩
  have hA : (⟨(SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))).adjMatrix ℚ,
      Algebra.subset_adjoin rfl⟩ :
      spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n)))) =
      aevalSpectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) X :=
    Subtype.ext (Polynomial.aeval_X _).symm
  rw [hA, AlgEquiv.trans_apply]
  have h1 : ePi (spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar
      (aevalSpectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) X))
      d = summandEquiv d (Ideal.Quotient.mk _ X) := by
    change ((AlgEquiv.piCongrLeft ℚ _ eDiv).symm.trans (AlgEquiv.piCongrRight summandEquiv))
        (spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar
          (aevalSpectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n)))
            X)) d = summandEquiv d (Ideal.Quotient.mk _ X)
    rw [AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply, AlgEquiv.piCongrLeft_symm_apply,
      Equiv.piCongrLeft_symm_apply, spectralAlgebraEquivPiOrbitQuotient_aeval]
  rw [h1]
  exact (summandEquivPair d).2

/-- Theorem 9.1: for $n \ge 2$, $G = \mathbb{Z}/n\mathbb{Z}$, and
$S = \{1, -1\}$, the rational spectral algebra of $C_n = \mathrm{Cay}(\mathbb{Z}/n\mathbb{Z}, S)$
decomposes as the product of maximal real cyclotomic subfields over all positive divisors
$d \mid n$:
$$\mathcal{A}_{\mathbb{Q}}(C_n) \;\simeq_a[\mathbb{Q}]\; \prod_{d \mid n}
  \mathbb{Q}(\zeta_d)^+.$$ -/
noncomputable def spectralAlgebra_cyclic_equiv_prod (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) ≃ₐ[ℚ]
      ∀ d : n.divisors, NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ) :=
  (spectralAlgebra_cyclic_equiv_prod_aux n hn).1

/-- Image of the adjacency matrix $A_{C_n}$ under `spectralAlgebra_cyclic_equiv_prod`: in the
$d$-th factor $\mathbb{Q}(\zeta_d)^+$, $A_{C_n}$ maps to $\zeta_d$ when $n = 2$ and to
$\zeta_d + \zeta_d^{-1} = 2 \cos(2\pi / d)$ when $n \ge 3$. -/
theorem spectralAlgebra_cyclic_equiv_prod_apply_adjMatrix (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (d : n.divisors) :
    let : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
    let : IsCyclotomicExtension {d.1} ℚ (CyclotomicField d.1 ℚ) :=
      @CyclotomicField.isCyclotomicExtension d.1 inferInstance ℚ _ _
    let ζd := IsCyclotomicExtension.zeta d.1 ℚ (CyclotomicField d.1 ℚ)
    ((spectralAlgebra_cyclic_equiv_prod n hn
      ⟨(SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))).adjMatrix ℚ,
        Algebra.subset_adjoin rfl⟩ d :
      NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) :
      CyclotomicField d.1 ℚ) = if n = 2 then ζd else ζd + ζd⁻¹ :=
  (spectralAlgebra_cyclic_equiv_prod_aux n hn).2 d

/-- Theorem 9.1 (dimension): for $n \ge 2$,
$\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(C_n) = \lfloor n/2 \rfloor + 1$. -/
theorem finrank_spectralAlgebra_cyclic (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Module.finrank ℚ
        (spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n)))) =
      n / 2 + 1 := by
  have h1 : Module.finrank ℚ
      (spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n)))) =
      ∑ d : n.divisors,
        Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) := by
    rw [(spectralAlgebra_cyclic_equiv_prod n hn).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
  have hsort :
      (∑ d : n.divisors,
        Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))) =
      ∑ d ∈ n.divisors,
        Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) :=
    Finset.sum_coe_sort n.divisors
      (fun d : ℕ ↦ Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)))
  rw [h1, hsort]
  have hsum_eq :
      ∑ d ∈ n.divisors, Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) =
        ∑ d ∈ n.divisors, max 1 (d.totient / 2) :=
    Finset.sum_congr rfl fun d hd ↦ by
      have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
      exact finrank_maximalRealSubfield_cyclotomic_nat d (Nat.pos_of_mem_divisors hd)
  rw [hsum_eq]
  have htwo : 2 * ∑ d ∈ n.divisors, max 1 (d.totient / 2) =
      ∑ d ∈ n.divisors, (d.totient + (if d = 1 ∨ d = 2 then 1 else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rcases eq_or_lt_of_le hd_pos with rfl | hd2
    · simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2) with rfl | hd3
      · simp
      · have hd3' : 3 ≤ d := Nat.succ_le_of_lt hd3
        have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
        rcases Nat.totient_even (by omega : 2 < d) with ⟨m, hm⟩
        have hne1 : d ≠ 1 := by omega
        have hne2 : d ≠ 2 := by omega
        simp only [hne1, hne2, or_self, ↓reduceIte, add_zero]
        omega
  rw [Finset.sum_add_distrib, Nat.sum_totient n] at htwo
  by_cases h2dvd : 2 ∣ n
  · have hmem1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (NeZero.ne n)
    have hmem2 : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨h2dvd, NeZero.ne n⟩
    have hcorr : ∑ d ∈ n.divisors, (if d = 1 ∨ d = 2 then 1 else 0) = 2 := by
      have : (n.divisors.filter (fun d ↦ d = 1 ∨ d = 2)) = {1, 2} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [← Finset.sum_filter, this, Finset.sum_pair (by decide)]
    rw [hcorr] at htwo
    rcases h2dvd with ⟨k, rfl⟩
    omega
  · have hmem1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (NeZero.ne n)
    have hcorr : ∑ d ∈ n.divisors, (if d = 1 ∨ d = 2 then 1 else 0) = 1 := by
      have : (n.divisors.filter (fun d ↦ d = 1 ∨ d = 2)) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdn, _⟩, rfl | rfl⟩
          · rfl
          · exact (h2dvd hdn).elim
        · rintro rfl
          exact ⟨⟨one_dvd n, NeZero.ne n⟩, Or.inl rfl⟩
      rw [← Finset.sum_filter, this, Finset.sum_singleton]
    rw [hcorr] at htwo
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (h2dvd ⟨k, by omega⟩).elim
    · omega

private noncomputable def cyclicIdempotentEquivPiBool (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    {e : spectralAlgebra ℚ
      (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) // IsIdempotentElem e} ≃
      (n.divisors → Bool) := by
  classical
  let e2 := spectralAlgebra_cyclic_equiv_prod n hn
  let boolEquiv (F : Type) [Field F] [DecidableEq F] :
      {a : F // IsIdempotentElem a} ≃ Bool :=
    { toFun := fun a ↦ decide (a.1 = 1),
      invFun := fun b ↦ if b then ⟨1, mul_one 1⟩ else ⟨0, mul_zero 0⟩,
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub_one]; exact sub_eq_zero.mpr ha)
          with rfl | h1
        · simp
        · simp [sub_eq_zero.mp h1],
      right_inv := fun b ↦ by cases b <;> simp }
  let eIdem :
      {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) // IsIdempotentElem e} ≃
      (∀ d : n.divisors,
        {a : NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ) // IsIdempotentElem a}) :=
    { toFun := fun e d ↦
        ⟨e2 e.1 d, congrFun (show e2 e.1 * e2 e.1 = e2 e.1 by rw [← map_mul, e.2]) d⟩,
      invFun := fun f ↦ ⟨e2.symm (fun d ↦ (f d).1), by
        apply e2.injective
        ext d
        rw [map_mul, e2.apply_symm_apply]
        exact congrArg Subtype.val (f d).2⟩,
      left_inv := fun e ↦ Subtype.ext (e2.symm_apply_apply e.1),
      right_inv := fun f ↦ funext fun d ↦ Subtype.ext (congrFun (e2.apply_symm_apply _) d) }
  let eBool := Equiv.piCongrRight fun d : n.divisors ↦
    boolEquiv ↥(NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
  exact eIdem.trans eBool

/-- Theorem 9.1 (idempotent count): for $n \ge 2$,
$\mathcal{A}_{\mathbb{Q}}(C_n)$ has $2^{\tau(n)}$ idempotents, where
$\tau(n) = |n.\mathrm{divisors}|$. -/
theorem card_isIdempotentElem_spectralAlgebra_cyclic (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    [instF : Fintype {e : spectralAlgebra ℚ
      (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) // IsIdempotentElem e}] :
    @Fintype.card _ instF = 2 ^ n.divisors.card := by
  rw [@Fintype.card_congr _ _ instF inferInstance (cyclicIdempotentEquivPiBool n hn),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma natCard_idempotent_cyclic (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Nat.card {e : spectralAlgebra ℚ
      (SimpleGraph.addCayley (cyclicConnectionSet n : Set (ZMod n))) // IsIdempotentElem e} =
      2 ^ n.divisors.card := by
  rw [Nat.card_congr (cyclicIdempotentEquivPiBool n hn), Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_coe]

private def piSumAlgEquivProd (R : Type*) [CommSemiring R] {α β : Type*}
    (F : α ⊕ β → Type*) [∀ x, Semiring (F x)] [∀ x, Algebra R (F x)] :
    (∀ x : α ⊕ β, F x) ≃ₐ[R] (∀ a : α, F (.inl a)) × (∀ b : β, F (.inr b)) where
  toFun f := (fun a ↦ f (.inl a), fun b ↦ f (.inr b))
  invFun p x := match x with
    | .inl a => p.1 a
    | .inr b => p.2 b
  left_inv f := funext fun x ↦ by cases x <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma rat_sq_ne_prime {p : ℕ} (hp : p.Prime) (x : ℚ) : x ^ 2 ≠ p := by
  intro hx
  have hq : (x.num : ℚ) ^ 2 = (p : ℚ) * (x.den : ℚ) ^ 2 := by
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hnum := Rat.num_div_den x
    rw [← hnum, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at hx
    exact hx
  have hz : x.num.natAbs ^ 2 = p * x.den ^ 2 := by
    zify
    rw [sq_abs]
    exact_mod_cast hq
  have hp_num : p ∣ x.num.natAbs := hp.dvd_of_dvd_pow ⟨x.den ^ 2, hz⟩
  obtain ⟨k, hk⟩ := show p ∣ x.num.natAbs from hp_num
  have hden_sq : p * k ^ 2 = x.den ^ 2 := by
    have hmul : p * (p * k ^ 2) = p * x.den ^ 2 := by
      calc
        p * (p * k ^ 2) = (p * k) ^ 2 := by ring
        _ = p * x.den ^ 2 := by rw [← hk, hz]
    exact Nat.mul_left_cancel hp.pos hmul
  have hp_den : p ∣ x.den := hp.dvd_of_dvd_pow ⟨k ^ 2, hden_sq.symm⟩
  exact hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hp_num hp_den)

private lemma irreducible_X_sq_sub_prime (p : ℕ) (hp : p.Prime) :
    Irreducible (X ^ 2 - (p : ℚ[X])) := by
  have hdeg : (X ^ 2 - (p : ℚ[X])).natDegree ∈ Finset.Icc 1 3 := by
    have hp_cast : (p : ℚ[X]) = C (p : ℚ) := by simp
    rw [hp_cast]
    have hd : (X ^ 2 - C (p : ℚ)).natDegree = 2 := by compute_degree!
    rw [hd]
    decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg fun x hx ↦ ?_
  rw [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_natCast, sub_eq_zero] at hx
  exact rat_sq_ne_prime hp x hx

private lemma maximalRealSubfield_equiv_rat_of_finrank_one (d : ℕ) [NeZero d]
    (hfin :
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) = 1) :
    Nonempty (NumberField.maximalRealSubfield (CyclotomicField d ℚ) ≃ₐ[ℚ] ℚ) := by
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.finiteDimensional {d} ℚ (CyclotomicField d ℚ)
  let Kplus := NumberField.maximalRealSubfield (CyclotomicField d ℚ)
  have : FiniteDimensional ℚ Kplus :=
    FiniteDimensional.of_injective
      (IsScalarTower.toAlgHom ℚ Kplus (CyclotomicField d ℚ)).toLinearMap
      Subtype.val_injective
  let f : ℚ →ₐ[ℚ] Kplus := Algebra.ofId ℚ Kplus
  have hinj : Function.Injective f := RingHom.injective f.toRingHom
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [Module.finrank_self, hfin])).mp hinj
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

private lemma add_inv_mem_maximalRealSubfield (d k : ℕ) [NeZero k]
    {z : CyclotomicField d ℚ} (hz : z ^ k = 1) :
    z + z⁻¹ ∈ NumberField.maximalRealSubfield (CyclotomicField d ℚ) := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  have hnorm : ‖φ z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k)).mp
      (by rw [← norm_pow, ← map_pow, hz, map_one, norm_one])
  have hstar : star (φ z) = (φ z)⁻¹ :=
    (inv_eq_of_mul_eq_one_right
      (by rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow])).symm
  rw [map_add, star_add, hstar, map_inv₀, star_inv₀, hstar, inv_inv, add_comm]

private lemma maximalRealSubfield_equiv_quot_sq_sub (d p : ℕ) [NeZero d] (hp : p.Prime)
    (hfin :
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d ℚ)) = 2)
    (α : NumberField.maximalRealSubfield (CyclotomicField d ℚ)) (hα : α ^ 2 = (p : _)) :
    Nonempty (NumberField.maximalRealSubfield (CyclotomicField d ℚ) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {X ^ 2 - (p : ℚ[X])})) := by
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    @CyclotomicField.isCyclotomicExtension d inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.finiteDimensional {d} ℚ (CyclotomicField d ℚ)
  let Kplus := NumberField.maximalRealSubfield (CyclotomicField d ℚ)
  have : FiniteDimensional ℚ Kplus :=
    FiniteDimensional.of_injective
      (IsScalarTower.toAlgHom ℚ Kplus (CyclotomicField d ℚ)).toLinearMap
      Subtype.val_injective
  let f : ℚ[X] := X ^ 2 - (p : ℚ[X])
  have hirr : Irreducible f := irreducible_X_sq_sub_prime p hp
  let : Fact (Irreducible f) := ⟨hirr⟩
  let Q := ℚ[X] ⧸ Ideal.span {f}
  let : Field Q := Ideal.Quotient.field (Ideal.span {f})
  let ι : Q →ₐ[ℚ] Kplus :=
    Ideal.Quotient.liftₐ (Ideal.span {f}) (Polynomial.aeval α) fun g hg ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      have haev : Polynomial.aeval α f = 0 := by
        simp only [f, map_sub, map_pow, Polynomial.aeval_X, map_natCast, hα, sub_self]
      rw [map_mul, haev, zero_mul]
  have hf_ne : f ≠ 0 := hirr.ne_zero
  let eAdj : AdjoinRoot f ≃ₗ[ℚ] Q :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℚ Q := by
    have := (AdjoinRoot.powerBasis hf_ne).finite
    exact Module.Finite.equiv eAdj
  have hf_deg : f.natDegree = 2 := by
    have hp_cast : (p : ℚ[X]) = C (p : ℚ) := by simp
    dsimp [f]
    rw [hp_cast]
    compute_degree!
  have hfin_Q : Module.finrank ℚ Q = 2 := by
    rw [← eAdj.finrank_eq, (AdjoinRoot.powerBasis hf_ne).finrank, AdjoinRoot.powerBasis_dim,
      hf_deg]
  have hinj : Function.Injective ι := RingHom.injective ι.toRingHom
  have hsurj : Function.Surjective ι :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ι.toLinearMap)
      (hfin_Q.trans hfin.symm)).mp hinj
  exact ⟨(AlgEquiv.ofBijective ι ⟨hinj, hsurj⟩).symm⟩

private lemma maximalRealSubfield_5_equiv_quot :
    Nonempty (NumberField.maximalRealSubfield (CyclotomicField 5 ℚ) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})) := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 5 inferInstance ℚ _ _
  let ζ : CyclotomicField 5 ℚ := IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ)
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  have hcyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have h := hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
      (by decide))
    have haev := minpoly.aeval ℚ ζ
    rw [← h, Polynomial.cyclotomic_five] at haev
    simpa [add_assoc] using haev
  have hmem : ζ + ζ⁻¹ ∈ NumberField.maximalRealSubfield (CyclotomicField 5 ℚ) :=
    add_inv_mem_maximalRealSubfield 5 5 hζ.pow_eq_one
  let α : NumberField.maximalRealSubfield (CyclotomicField 5 ℚ) :=
    2 * ⟨ζ + ζ⁻¹, hmem⟩ + 1
  have hα : α ^ 2 = (5 : _) := by
    apply Subtype.ext
    change (2 * (ζ + ζ⁻¹) + 1) ^ 2 = (5 : CyclotomicField 5 ℚ)
    have hmul : ((2 * (ζ + ζ⁻¹) + 1) ^ 2 - 5) * ζ ^ 2 = 0 := by
      have hinv : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ (hζ.ne_zero (by decide))
      have hz : (ζ + ζ⁻¹) * ζ = ζ ^ 2 + 1 := by rw [add_mul, hinv]; ring
      calc
        ((2 * (ζ + ζ⁻¹) + 1) ^ 2 - 5) * ζ ^ 2
            = 4 * ((ζ + ζ⁻¹) * ζ) ^ 2 + 4 * ((ζ + ζ⁻¹) * ζ) * ζ - 4 * ζ ^ 2 := by ring
        _ = 4 * (ζ ^ 2 + 1) ^ 2 + 4 * (ζ ^ 2 + 1) * ζ - 4 * ζ ^ 2 := by rw [hz]
        _ = 4 * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
        _ = 0 := by rw [hcyc, mul_zero]
    have hsub0 : (2 * (ζ + ζ⁻¹) + 1) ^ 2 - 5 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 (hζ.ne_zero (by decide)))
    exact sub_eq_zero.mp hsub0
  have hfin : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)) = 2 := by
    rw [finrank_maximalRealSubfield_cyclotomic_nat 5 (by decide)]
    decide
  exact maximalRealSubfield_equiv_quot_sq_sub 5 5 (by decide) hfin α hα

private lemma maximalRealSubfield_10_equiv_quot :
    Nonempty (NumberField.maximalRealSubfield (CyclotomicField 10 ℚ) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})) := by
  have : IsCyclotomicExtension {10} ℚ (CyclotomicField 10 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 10 inferInstance ℚ _ _
  let ζ : CyclotomicField 10 ℚ := IsCyclotomicExtension.zeta 10 ℚ (CyclotomicField 10 ℚ)
  have hζ : IsPrimitiveRoot ζ 10 := IsCyclotomicExtension.zeta_spec 10 ℚ (CyclotomicField 10 ℚ)
  let ω := ζ ^ 2
  have hω : IsPrimitiveRoot ω 5 := hζ.pow (by decide) (by decide)
  have hcyc : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0 := by
    have h := hω.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
      (by decide))
    have haev := minpoly.aeval ℚ ω
    rw [← h, Polynomial.cyclotomic_five] at haev
    simpa [add_assoc] using haev
  have hmem : ω + ω⁻¹ ∈ NumberField.maximalRealSubfield (CyclotomicField 10 ℚ) :=
    add_inv_mem_maximalRealSubfield 10 5 hω.pow_eq_one
  let α : NumberField.maximalRealSubfield (CyclotomicField 10 ℚ) :=
    2 * ⟨ω + ω⁻¹, hmem⟩ + 1
  have hα : α ^ 2 = (5 : _) := by
    apply Subtype.ext
    change (2 * (ω + ω⁻¹) + 1) ^ 2 = (5 : CyclotomicField 10 ℚ)
    have hmul : ((2 * (ω + ω⁻¹) + 1) ^ 2 - 5) * ω ^ 2 = 0 := by
      have hinv : ω⁻¹ * ω = 1 := inv_mul_cancel₀ (hω.ne_zero (by decide))
      have hz : (ω + ω⁻¹) * ω = ω ^ 2 + 1 := by rw [add_mul, hinv]; ring
      calc
        ((2 * (ω + ω⁻¹) + 1) ^ 2 - 5) * ω ^ 2
            = 4 * ((ω + ω⁻¹) * ω) ^ 2 + 4 * ((ω + ω⁻¹) * ω) * ω - 4 * ω ^ 2 := by ring
        _ = 4 * (ω ^ 2 + 1) ^ 2 + 4 * (ω ^ 2 + 1) * ω - 4 * ω ^ 2 := by rw [hz]
        _ = 4 * (ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1) := by ring
        _ = 0 := by rw [hcyc, mul_zero]
    have hsub0 : (2 * (ω + ω⁻¹) + 1) ^ 2 - 5 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 (hω.ne_zero (by decide)))
    exact sub_eq_zero.mp hsub0
  have hfin : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 10 ℚ)) = 2 := by
    rw [finrank_maximalRealSubfield_cyclotomic_nat 10 (by decide)]
    decide
  exact maximalRealSubfield_equiv_quot_sq_sub 10 5 (by decide) hfin α hα

private lemma maximalRealSubfield_12_equiv_quot :
    Nonempty (NumberField.maximalRealSubfield (CyclotomicField 12 ℚ) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {X ^ 2 - (3 : ℚ[X])})) := by
  have : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 12 inferInstance ℚ _ _
  let ζ : CyclotomicField 12 ℚ := IsCyclotomicExtension.zeta 12 ℚ (CyclotomicField 12 ℚ)
  have hζ : IsPrimitiveRoot ζ 12 := IsCyclotomicExtension.zeta_spec 12 ℚ (CyclotomicField 12 ℚ)
  have hcyc : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
    have h := hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
      (by decide))
    have haev := minpoly.aeval ℚ ζ
    rw [← h, Polynomial.cyclotomic_twelve] at haev
    simpa using haev
  have hmem : ζ + ζ⁻¹ ∈ NumberField.maximalRealSubfield (CyclotomicField 12 ℚ) :=
    add_inv_mem_maximalRealSubfield 12 12 hζ.pow_eq_one
  let α : NumberField.maximalRealSubfield (CyclotomicField 12 ℚ) := ⟨ζ + ζ⁻¹, hmem⟩
  have hα : α ^ 2 = (3 : _) := by
    apply Subtype.ext
    change (ζ + ζ⁻¹) ^ 2 = (3 : CyclotomicField 12 ℚ)
    have hmul : ((ζ + ζ⁻¹) ^ 2 - 3) * ζ ^ 2 = 0 := by
      have hinv : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ (hζ.ne_zero (by decide))
      have hz : (ζ + ζ⁻¹) * ζ = ζ ^ 2 + 1 := by rw [add_mul, hinv]; ring
      calc
        ((ζ + ζ⁻¹) ^ 2 - 3) * ζ ^ 2 = ((ζ + ζ⁻¹) * ζ) ^ 2 - 3 * ζ ^ 2 := by ring
        _ = (ζ ^ 2 + 1) ^ 2 - 3 * ζ ^ 2 := by rw [hz]
        _ = ζ ^ 4 - ζ ^ 2 + 1 := by ring
        _ = 0 := hcyc
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 (hζ.ne_zero (by decide))))
  have hfin : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 12 ℚ)) = 2 := by
    rw [finrank_maximalRealSubfield_cyclotomic_nat 12 (by decide)]
    decide
  exact maximalRealSubfield_equiv_quot_sq_sub 12 3 (by decide) hfin α hα

/-- Example 9.2 ($n = 10$): $\mathcal{A}_{\mathbb{Q}}(C_{10}) \simeq_a[\mathbb{Q}]
\mathbb{Q}^2 \times (\mathbb{Q}[X]/(X^2 - 5))^2 \simeq_a[\mathbb{Q}]
\mathbb{Q}^2 \times (\mathbb{Q}(\zeta_5)^+)^2$, with dimension $6$ and $16$ idempotents. -/
theorem example_cyclic_10 :
    Module.finrank ℚ
        (spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10)))) = 6 ∧
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10))) //
          IsIdempotentElem e} = 16 ∧
      Nonempty (spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10))) ≃ₐ[ℚ]
          ((Fin 2 → ℚ) × (Fin 2 → (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})))) ∧
      Nonempty (spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10))) ≃ₐ[ℚ]
          ((Fin 2 → ℚ) × (Fin 2 → NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)))) := by
  have hdim :
      Module.finrank ℚ
          (spectralAlgebra ℚ
            (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10)))) = 6 := by
    rw [finrank_spectralAlgebra_cyclic 10 (by decide)]
  have hidem :
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 10 : Set (ZMod 10))) //
          IsIdempotentElem e} = 16 := by
    rw [natCard_idempotent_cyclic 10 (by decide)]
    decide
  obtain ⟨e1⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 1
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 1 (by decide)]; decide)
  obtain ⟨e2⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 2
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 2 (by decide)]; decide)
  obtain ⟨e5⟩ := maximalRealSubfield_5_equiv_quot
  obtain ⟨e10⟩ := maximalRealSubfield_10_equiv_quot
  let eIdx : Fin 2 ⊕ Fin 2 ≃ (10 : ℕ).divisors :=
    { toFun := fun
        | .inl ⟨0, _⟩ => ⟨1, by decide⟩
        | .inl ⟨1, _⟩ => ⟨2, by decide⟩
        | .inr ⟨0, _⟩ => ⟨5, by decide⟩
        | .inr ⟨1, _⟩ => ⟨10, by decide⟩
      invFun := fun d ↦
        if d.1 = 1 then .inl 0
        else if d.1 = 2 then .inl 1
        else if d.1 = 5 then .inr 0
        else .inr 1
      left_inv := fun x ↦ by rcases x with a | b <;> [fin_cases a; fin_cases b] <;> rfl
      right_inv := fun ⟨d, hd⟩ ↦ by
        have hmem : d ∈ ({1, 2, 5, 10} : Finset ℕ) := by
          simpa [show (10 : ℕ).divisors = {1, 2, 5, 10} by decide] using hd
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_singleton.mp hmem with rfl
        rfl }
  let eProd := (spectralAlgebra_cyclic_equiv_prod 10 (by decide)).trans
    ((AlgEquiv.piCongrLeft ℚ
      (fun d : (10 : ℕ).divisors ↦ NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
      eIdx).symm.trans
    (piSumAlgEquivProd ℚ
      (fun x ↦ NumberField.maximalRealSubfield (CyclotomicField (eIdx x).1 ℚ))))
  let eLeft : (∀ a : Fin 2, NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inl a)).1 ℚ))
      ≃ₐ[ℚ] (Fin 2 → ℚ) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => e1
      | ⟨1, _⟩ => e2
  let eRightQ :
      (∀ b : Fin 2, NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr b)).1 ℚ))
        ≃ₐ[ℚ] (Fin 2 → (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => e5
      | ⟨1, _⟩ => e10
  let eRightK :
      (∀ b : Fin 2, NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr b)).1 ℚ))
        ≃ₐ[ℚ] (Fin 2 → NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => AlgEquiv.refl
      | ⟨1, _⟩ => e10.trans e5.symm
  exact ⟨hdim, hidem, ⟨eProd.trans (AlgEquiv.prodCongr eLeft eRightQ)⟩,
    ⟨eProd.trans (AlgEquiv.prodCongr eLeft eRightK)⟩⟩

/-- Example 9.2 ($n = 12$): $\mathcal{A}_{\mathbb{Q}}(C_{12}) \simeq_a[\mathbb{Q}]
\mathbb{Q}^5 \times (\mathbb{Q}[X]/(X^2 - 3))$, with dimension $7$ and $64$ idempotents. -/
theorem example_cyclic_12 :
    Module.finrank ℚ
        (spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet 12 : Set (ZMod 12)))) = 7 ∧
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 12 : Set (ZMod 12))) //
          IsIdempotentElem e} = 64 ∧
      Nonempty (spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 12 : Set (ZMod 12))) ≃ₐ[ℚ]
          ((Fin 5 → ℚ) × (ℚ[X] ⧸ Ideal.span {X ^ 2 - (3 : ℚ[X])}))) := by
  have hdim :
      Module.finrank ℚ
          (spectralAlgebra ℚ
            (SimpleGraph.addCayley (cyclicConnectionSet 12 : Set (ZMod 12)))) = 7 := by
    rw [finrank_spectralAlgebra_cyclic 12 (by decide)]
  have hidem :
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 12 : Set (ZMod 12))) //
          IsIdempotentElem e} = 64 := by
    rw [natCard_idempotent_cyclic 12 (by decide)]
    decide
  obtain ⟨e1⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 1
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 1 (by decide)]; decide)
  obtain ⟨e2⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 2
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 2 (by decide)]; decide)
  obtain ⟨e3⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 3
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 3 (by decide)]; decide)
  obtain ⟨e4⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 4
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 4 (by decide)]; decide)
  obtain ⟨e6⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 6
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 6 (by decide)]; decide)
  obtain ⟨e12⟩ := maximalRealSubfield_12_equiv_quot
  let eIdx : Fin 5 ⊕ Unit ≃ (12 : ℕ).divisors :=
    { toFun := fun
        | .inl ⟨0, _⟩ => ⟨1, by decide⟩
        | .inl ⟨1, _⟩ => ⟨2, by decide⟩
        | .inl ⟨2, _⟩ => ⟨3, by decide⟩
        | .inl ⟨3, _⟩ => ⟨4, by decide⟩
        | .inl ⟨4, _⟩ => ⟨6, by decide⟩
        | .inr () => ⟨12, by decide⟩
      invFun := fun d ↦
        if d.1 = 1 then .inl 0
        else if d.1 = 2 then .inl 1
        else if d.1 = 3 then .inl 2
        else if d.1 = 4 then .inl 3
        else if d.1 = 6 then .inl 4
        else .inr ()
      left_inv := fun x ↦ by
        rcases x with a | b
        · fin_cases a <;> rfl
        · rfl
      right_inv := fun ⟨d, hd⟩ ↦ by
        have hmem : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
          simpa [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide] using hd
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        rcases Finset.mem_singleton.mp hmem with rfl
        rfl }
  let eProd := (spectralAlgebra_cyclic_equiv_prod 12 (by decide)).trans
    ((AlgEquiv.piCongrLeft ℚ
      (fun d : (12 : ℕ).divisors ↦ NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
      eIdx).symm.trans
    (piSumAlgEquivProd ℚ
      (fun x ↦ NumberField.maximalRealSubfield (CyclotomicField (eIdx x).1 ℚ))))
  let eLeft : (∀ a : Fin 5, NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inl a)).1 ℚ))
      ≃ₐ[ℚ] (Fin 5 → ℚ) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => e1
      | ⟨1, _⟩ => e2
      | ⟨2, _⟩ => e3
      | ⟨3, _⟩ => e4
      | ⟨4, _⟩ => e6
  let eRight : (∀ _ : Unit,
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr ())).1 ℚ)) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {X ^ 2 - (3 : ℚ[X])}) :=
    (AlgEquiv.funUnique ℚ Unit _).trans e12
  exact ⟨hdim, hidem, ⟨eProd.trans (AlgEquiv.prodCongr eLeft eRight)⟩⟩

/-- Example 9.2 ($n = 30$): $\mathcal{A}_{\mathbb{Q}}(C_{30}) \simeq_a[\mathbb{Q}]
\mathbb{Q}^4 \times (\mathbb{Q}[X]/(X^2 - 5))^2 \times \mathbb{Q}(\zeta_{15})^+ \times
\mathbb{Q}(\zeta_{30})^+$, with dimension $16$ and $256$ idempotents. -/
theorem example_cyclic_30 :
    Module.finrank ℚ
        (spectralAlgebra ℚ (SimpleGraph.addCayley (cyclicConnectionSet 30 : Set (ZMod 30)))) =
      16 ∧
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 30 : Set (ZMod 30))) //
          IsIdempotentElem e} = 256 ∧
      Nonempty (spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 30 : Set (ZMod 30))) ≃ₐ[ℚ]
          ((Fin 4 → ℚ) × (Fin 2 → (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})) ×
            NumberField.maximalRealSubfield (CyclotomicField 15 ℚ) ×
            NumberField.maximalRealSubfield (CyclotomicField 30 ℚ))) := by
  have hdim :
      Module.finrank ℚ
          (spectralAlgebra ℚ
            (SimpleGraph.addCayley (cyclicConnectionSet 30 : Set (ZMod 30)))) = 16 := by
    rw [finrank_spectralAlgebra_cyclic 30 (by decide)]
  have hidem :
      Nat.card {e : spectralAlgebra ℚ
        (SimpleGraph.addCayley (cyclicConnectionSet 30 : Set (ZMod 30))) //
          IsIdempotentElem e} = 256 := by
    rw [natCard_idempotent_cyclic 30 (by decide)]
    decide
  obtain ⟨e1⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 1
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 1 (by decide)]; decide)
  obtain ⟨e2⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 2
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 2 (by decide)]; decide)
  obtain ⟨e3⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 3
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 3 (by decide)]; decide)
  obtain ⟨e6⟩ := maximalRealSubfield_equiv_rat_of_finrank_one 6
    (by rw [finrank_maximalRealSubfield_cyclotomic_nat 6 (by decide)]; decide)
  obtain ⟨e5⟩ := maximalRealSubfield_5_equiv_quot
  obtain ⟨e10⟩ := maximalRealSubfield_10_equiv_quot
  let eIdx : Fin 4 ⊕ (Fin 2 ⊕ (Unit ⊕ Unit)) ≃ (30 : ℕ).divisors :=
    { toFun := fun
        | .inl ⟨0, _⟩ => ⟨1, by decide⟩
        | .inl ⟨1, _⟩ => ⟨2, by decide⟩
        | .inl ⟨2, _⟩ => ⟨3, by decide⟩
        | .inl ⟨3, _⟩ => ⟨6, by decide⟩
        | .inr (.inl ⟨0, _⟩) => ⟨5, by decide⟩
        | .inr (.inl ⟨1, _⟩) => ⟨10, by decide⟩
        | .inr (.inr (.inl ())) => ⟨15, by decide⟩
        | .inr (.inr (.inr ())) => ⟨30, by decide⟩
      invFun := fun d ↦
        if d.1 = 1 then .inl 0
        else if d.1 = 2 then .inl 1
        else if d.1 = 3 then .inl 2
        else if d.1 = 6 then .inl 3
        else if d.1 = 5 then .inr (.inl 0)
        else if d.1 = 10 then .inr (.inl 1)
        else if d.1 = 15 then .inr (.inr (.inl ()))
        else .inr (.inr (.inr ()))
      left_inv := fun x ↦ by
        rcases x with a | (b | (u1 | u2))
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
        · rfl
        · rfl
      right_inv := fun ⟨d, hd⟩ ↦ by
        have hmem : d ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
          simpa [show (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} by decide] using hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl }
  let eProd := (spectralAlgebra_cyclic_equiv_prod 30 (by decide)).trans
    ((AlgEquiv.piCongrLeft ℚ
      (fun d : (30 : ℕ).divisors ↦ NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
      eIdx).symm.trans
    (piSumAlgEquivProd ℚ
      (fun x ↦ NumberField.maximalRealSubfield (CyclotomicField (eIdx x).1 ℚ))))
  let e14 : (∀ a : Fin 4, NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inl a)).1 ℚ))
      ≃ₐ[ℚ] (Fin 4 → ℚ) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => e1
      | ⟨1, _⟩ => e2
      | ⟨2, _⟩ => e3
      | ⟨3, _⟩ => e6
  let eTail1 := piSumAlgEquivProd ℚ
    (fun y : Fin 2 ⊕ (Unit ⊕ Unit) ↦
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr y)).1 ℚ))
  let e510 : (∀ b : Fin 2,
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr (.inl b))).1 ℚ)) ≃ₐ[ℚ]
      (Fin 2 → (ℚ[X] ⧸ Ideal.span {X ^ 2 - (5 : ℚ[X])})) :=
    AlgEquiv.piCongrRight fun
      | ⟨0, _⟩ => e5
      | ⟨1, _⟩ => e10
  let eTail2 := piSumAlgEquivProd ℚ
    (fun z : Unit ⊕ Unit ↦
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr (.inr z))).1 ℚ))
  let e15 : (∀ _ : Unit,
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr (.inr (.inl ())))).1 ℚ)) ≃ₐ[ℚ]
      NumberField.maximalRealSubfield (CyclotomicField 15 ℚ) :=
    AlgEquiv.funUnique ℚ Unit _
  let e30 : (∀ _ : Unit,
      NumberField.maximalRealSubfield (CyclotomicField (eIdx (.inr (.inr (.inr ())))).1 ℚ)) ≃ₐ[ℚ]
      NumberField.maximalRealSubfield (CyclotomicField 30 ℚ) :=
    AlgEquiv.funUnique ℚ Unit _
  exact ⟨hdim, hidem, ⟨eProd.trans (AlgEquiv.prodCongr e14
    (eTail1.trans (AlgEquiv.prodCongr e510
      (eTail2.trans (AlgEquiv.prodCongr e15 e30)))))⟩⟩

end CyclicGroup

end Papers.arxiv_2609_09222
