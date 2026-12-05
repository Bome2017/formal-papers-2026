module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Several classes of
   permutation pentanomials", arXiv:2606.31262, https://arxiv.org/abs/2606.31262. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2606_31262.EightTermTools

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Linear Equivalence of Permutation Pentanomials over Quadratic Finite Field Extensions

This module formalizes $F_q$-linear equivalence, explicit classifications of $F_q$-linear
isomorphisms between $F_{q^2}$ and $F_q \times F_q$, the linear equivalence decompositions of the
$r = Q + R + S$ pentanomial families, and the resulting alternative proof of the $r = Q + R + S$
permutation classifications from Zhiguo Ding's *"Several classes of permutation pentanomials"*
(`arXiv:2606.31262`), proved under standard Lean axioms:

- `IsLinearlyEquivalent`, `IsLinearlyEquivalentSum`, `equivalence_isLinearlyEquivalentSum`,
  `IsLinearlyEquivalent.bijective_iff`: $F_q$-linear equivalence of self-maps on $F_q$-modules,
  its equivalence relation structure on $(F_{q^2} \to F_{q^2}) \oplus (F_q^2 \to F_q^2)$, and
  invariance of bijectivity.
- `linearAutFq2Of`, `exists_linearAut_fq2_iff`, `linearIsoProdToFq2Of`,
  `exists_linearIso_prod_to_fq2_iff`, `algebraMap_trace_eq_add_pow_natCard`,
  `linearIsoFq2ToProdOf`, `exists_linearIso_fq2_to_prod_iff`: explicit characterizations of all
  $F_q$-linear isomorphisms $F_{q^2} \simeq_{F_q} F_{q^2}$,
  $F_q \times F_q \simeq_{F_q} F_{q^2}$, and $F_{q^2} \simeq_{F_q} F_q \times F_q$.
- `isLinearlyEquivalent_mth_of_modEq_one`, `isLinearlyEquivalent_mth_of_modEq_neg_one`,
  `isLinearlyEquivalent_mth_prime_of_modEq_one`,
  `isLinearlyEquivalent_mth_prime_of_modEq_neg_one`: linear equivalence of $X^{Q+R+S} B(X^{q-1})$
  to monomial and bivariate power maps on $F_{q^2}$ and $F_q \times F_q$.
- `isPermutation_mth_r_eq_sum_via_equiv`, `isPermutation_mth_prime_r_eq_sum_via_equiv`:
  alternative derivation of the $r = Q + R + S$ permutation characterizations via linear
  equivalence and power-map bijectivity criteria.

## Source correspondence

- `powermapcoeffs1_followup.tex`:
  Definition 236 (`IsLinearlyEquivalent`), Remark 240 (`IsLinearlyEquivalent.refl`,
  `IsLinearlyEquivalent.symm`, `IsLinearlyEquivalent.trans`, `IsLinearlyEquivalentSum`,
  `equivalence_isLinearlyEquivalentSum`, `IsLinearlyEquivalent.bijective_iff`),
  `\label{iso}` (`linearAutFq2Of`, `exists_linearAut_fq2_iff`, `linearIsoProdToFq2Of`,
  `exists_linearIso_prod_to_fq2_iff`, `algebraMap_trace_eq_add_pow_natCard`,
  `linearIsoFq2ToProdOf`, `exists_linearIso_fq2_to_prod_iff`),
  `\label{equiv}` (`isLinearlyEquivalent_mth_of_modEq_one`,
  `isLinearlyEquivalent_mth_of_modEq_neg_one`,
  `isLinearlyEquivalent_mth_prime_of_modEq_one`,
  `isLinearlyEquivalent_mth_prime_of_modEq_neg_one`),
  Remark 259 (`isPermutation_mth_r_eq_sum_via_equiv`,
  `isPermutation_mth_prime_r_eq_sum_via_equiv`).
-/

public section

namespace Papers.arxiv_2606_31262

open Polynomial

/-! ### 1. $F_q$-Linear Equivalence of Self-Maps -/

section LinearEquivalenceRelation

/-- Two self-maps $f : U \to U$ and $g : V \to V$ on $F_q$-modules are $F_q$-linearly equivalent
if $f = \rho \circ g \circ \eta$ for some $F_q$-linear isomorphisms $\rho : V \simeq_{F_q} U$ and
$\eta : U \simeq_{F_q} V$. -/
def IsLinearlyEquivalent (Fq : Type*) {U V : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    (f : U → U) (g : V → V) : Prop :=
  ∃ (ρ : V ≃ₗ[Fq] U) (η : U ≃ₗ[Fq] V), f = ⇑ρ ∘ g ∘ ⇑η

/-- Definitional unfolding of `IsLinearlyEquivalent`. -/
theorem isLinearlyEquivalent_def (Fq : Type*) {U V : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    (f : U → U) (g : V → V) :
    IsLinearlyEquivalent Fq f g = ∃ (ρ : V ≃ₗ[Fq] U) (η : U ≃ₗ[Fq] V), f = ⇑ρ ∘ g ∘ ⇑η := by
  rfl

/-- Characterization of `IsLinearlyEquivalent`. -/
@[simp, grind =]
theorem isLinearlyEquivalent_iff {Fq U V : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    {f : U → U} {g : V → V} :
    IsLinearlyEquivalent Fq f g ↔ ∃ (ρ : V ≃ₗ[Fq] U) (η : U ≃ₗ[Fq] V), f = ⇑ρ ∘ g ∘ ⇑η := by
  rfl

/-- Every self-map on an $F_q$-module is $F_q$-linearly equivalent to itself. -/
theorem IsLinearlyEquivalent.refl {Fq U : Type*} [Semiring Fq] [AddCommMonoid U] [Module Fq U]
    (f : U → U) : IsLinearlyEquivalent Fq f f :=
  ⟨LinearEquiv.refl Fq U, LinearEquiv.refl Fq U, rfl⟩

/-- $F_q$-linear equivalence of self-maps is symmetric. -/
theorem IsLinearlyEquivalent.symm {Fq U V : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    {f : U → U} {g : V → V} (h : IsLinearlyEquivalent Fq f g) :
    IsLinearlyEquivalent Fq g f := by
  obtain ⟨ρ, η, rfl⟩ := h
  exact ⟨ρ.symm, η.symm, funext fun y ↦ by simp⟩

/-- $F_q$-linear equivalence of self-maps is transitive across $F_q$-modules. -/
theorem IsLinearlyEquivalent.trans {Fq U V W : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    [AddCommMonoid W] [Module Fq W]
    {f : U → U} {g : V → V} {h : W → W}
    (hfg : IsLinearlyEquivalent Fq f g) (hgh : IsLinearlyEquivalent Fq g h) :
    IsLinearlyEquivalent Fq f h := by
  obtain ⟨ρ₁, η₁, rfl⟩ := hfg
  obtain ⟨ρ₂, η₂, rfl⟩ := hgh
  exact ⟨ρ₂.trans ρ₁, η₁.trans η₂, funext fun x ↦ by simp⟩

/-- $F_q$-linear equivalence preserves bijectivity of self-maps. -/
theorem IsLinearlyEquivalent.bijective_iff {Fq U V : Type*} [Semiring Fq]
    [AddCommMonoid U] [Module Fq U] [AddCommMonoid V] [Module Fq V]
    {f : U → U} {g : V → V} (h : IsLinearlyEquivalent Fq f g) :
    Function.Bijective f ↔ Function.Bijective g := by
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨ρ', η', rfl⟩ := h.symm
    exact ρ'.bijective.comp (hf.comp η'.bijective)
  · obtain ⟨ρ, η, rfl⟩ := h
    exact ρ.bijective.comp (hg.comp η.bijective)

/-- $F_q$-linear equivalence on the disjoint union of self-maps $F_{q^2} \to F_{q^2}$ and
$F_q \times F_q \to F_q \times F_q$. -/
def IsLinearlyEquivalentSum (Fq Fq2 : Type*) [Semiring Fq]
    [AddCommMonoid Fq2] [Module Fq Fq2] :
    ((Fq2 → Fq2) ⊕ ((Fq × Fq) → (Fq × Fq))) →
      ((Fq2 → Fq2) ⊕ ((Fq × Fq) → (Fq × Fq))) → Prop
  | Sum.inl f, Sum.inl g => IsLinearlyEquivalent Fq f g
  | Sum.inl f, Sum.inr g => IsLinearlyEquivalent Fq f g
  | Sum.inr f, Sum.inl g => IsLinearlyEquivalent Fq f g
  | Sum.inr f, Sum.inr g => IsLinearlyEquivalent Fq f g

/-- Definitional unfolding of `IsLinearlyEquivalentSum`. -/
theorem isLinearlyEquivalentSum_def (Fq Fq2 : Type*) [Semiring Fq]
    [AddCommMonoid Fq2] [Module Fq Fq2]
    (x y : (Fq2 → Fq2) ⊕ ((Fq × Fq) → (Fq × Fq))) :
    IsLinearlyEquivalentSum Fq Fq2 x y =
      match x, y with
      | Sum.inl f, Sum.inl g => IsLinearlyEquivalent Fq f g
      | Sum.inl f, Sum.inr g => IsLinearlyEquivalent Fq f g
      | Sum.inr f, Sum.inl g => IsLinearlyEquivalent Fq f g
      | Sum.inr f, Sum.inr g => IsLinearlyEquivalent Fq f g := by
  cases x <;> cases y <;> rfl

/-- Characterization of `IsLinearlyEquivalentSum` across all four disjoint-union cases. -/
@[simp, grind =]
theorem isLinearlyEquivalentSum_iff {Fq Fq2 : Type*} [Semiring Fq]
    [AddCommMonoid Fq2] [Module Fq Fq2]
    (x y : (Fq2 → Fq2) ⊕ ((Fq × Fq) → (Fq × Fq))) :
    IsLinearlyEquivalentSum Fq Fq2 x y ↔
      match x, y with
      | Sum.inl f, Sum.inl g => ∃ (ρ : Fq2 ≃ₗ[Fq] Fq2) (η : Fq2 ≃ₗ[Fq] Fq2), f = ⇑ρ ∘ g ∘ ⇑η
      | Sum.inl f, Sum.inr g =>
        ∃ (ρ : (Fq × Fq) ≃ₗ[Fq] Fq2) (η : Fq2 ≃ₗ[Fq] (Fq × Fq)), f = ⇑ρ ∘ g ∘ ⇑η
      | Sum.inr f, Sum.inl g =>
        ∃ (ρ : Fq2 ≃ₗ[Fq] (Fq × Fq)) (η : (Fq × Fq) ≃ₗ[Fq] Fq2), f = ⇑ρ ∘ g ∘ ⇑η
      | Sum.inr f, Sum.inr g =>
        ∃ (ρ : (Fq × Fq) ≃ₗ[Fq] (Fq × Fq)) (η : (Fq × Fq) ≃ₗ[Fq] (Fq × Fq)), f = ⇑ρ ∘ g ∘ ⇑η := by
  cases x <;> cases y <;> rfl

/-- `IsLinearlyEquivalentSum Fq Fq2` is an equivalence relation on the disjoint union of
self-maps $F_{q^2} \to F_{q^2}$ and $F_q \times F_q \to F_q \times F_q$. -/
theorem equivalence_isLinearlyEquivalentSum (Fq Fq2 : Type*) [Semiring Fq]
    [AddCommMonoid Fq2] [Module Fq Fq2] :
    Equivalence (IsLinearlyEquivalentSum Fq Fq2) :=
  { refl := by rintro (f | f) <;> exact IsLinearlyEquivalent.refl f
    symm := by rintro (f | f) (g | g) h <;> exact h.symm
    trans := by rintro (f | f) (g | g) (k | k) hfg hgk <;> exact hfg.trans hgk }

end LinearEquivalenceRelation

/-! ### 2. Explicit Classifications of $F_q$-Linear Isomorphisms -/

section LinearIsomorphismClassifications

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite β] {f : α → β}
    (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have _ : Finite α := Finite.of_injective f hinj
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩

private lemma add_pow_natCard_local {Fq K : Type*} [Field Fq] [Finite Fq] [CommRing K]
    [Algebra Fq K] (a b : K) : (a + b) ^ Nat.card Fq = a ^ Nat.card Fq + b ^ Nat.card Fq := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom Fq K) a b

private lemma exists_pow_natCard_sub_one_of_mem_muSet
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {y : Fq2} (hy : y ∈ muSet Fq Fq2) :
    ∃ w : Fq2, w ≠ 0 ∧ w ^ (Nat.card Fq - 1) = y := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hnorm_eq : algebraMap Fq Fq2 (Algebra.norm Fq y) = 1 := by
    rw [FiniteField.algebraMap_norm_eq_pow,
      show (Nat.card Fq2 - 1) / (Nat.card Fq - 1) = q + 1 by
        rw [Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg,
          show Nat.card Fq = q from rfl,
          show q ^ 2 - 1 = (q + 1) * (q - 1) by
            zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring,
          Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq_gt)]]
    exact mem_muSet.mp hy
  obtain ⟨u, hu⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one y).mp
    ((algebraMap Fq Fq2).injective (hnorm_eq.trans (map_one _).symm))
  exact ⟨u, u.ne_zero, hu⟩

private noncomputable def linearEndFq2 (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (c d : Fq2) : Fq2 →ₗ[Fq] Fq2 where
  toFun x := c * x ^ Nat.card Fq + d * x
  map_add' x y := by rw [add_pow_natCard_local]; ring
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow,
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr ⟨r, rfl⟩]
    ring

private lemma linearEndFq2_bijective_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (c d : Fq2) :
    Function.Bijective (linearEndFq2 Fq Fq2 c d) ↔
      c ^ (Nat.card Fq + 1) ≠ d ^ (Nat.card Fq + 1) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  let _ : Fintype Fq2ˣ := Fintype.ofFinite Fq2ˣ
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  constructor
  · intro hbij heq
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_pow (Nat.succ_ne_zero _)] at heq
      have hd0 : d = 0 := eq_zero_of_pow_eq_zero heq.symm
      subst hd0
      exact one_ne_zero (hbij.1 (by simp [linearEndFq2]))
    · have hy_mu : (-d / c) ∈ muSet Fq Fq2 := by
        rw [mem_muSet, div_pow, neg_eq_neg_one_mul, mul_pow,
          neg_one_pow_natCard_add_one Fq Fq2, one_mul, ← heq, div_self (pow_ne_zero _ hc0)]
      obtain ⟨w, hw0, hw⟩ := exists_pow_natCard_sub_one_of_mem_muSet hdeg hy_mu
      have hw_eval : linearEndFq2 Fq Fq2 c d w = 0 := by
        change c * w ^ q + d * w = 0
        rw [show w ^ q = (-d / c) * w by rw [← hw, ← pow_succ, Nat.sub_add_cancel (by omega)]]
        field_simp [hc0]; ring
      exact hw0 (hbij.1 (hw_eval.trans (map_zero _).symm))
  · intro hcd
    refine Finite.injective_iff_bijective.mp ?_
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    change c * x ^ q + d * x = 0 at hx
    by_contra hx0
    have hx_eq : c * x ^ (q - 1) + d = 0 := mul_right_cancel₀ hx0 (by
      calc (c * x ^ (q - 1) + d) * x
          = c * (x ^ (q - 1) * x) + d * x := by ring
        _ = c * x ^ q + d * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = 0 * x := by rw [hx, zero_mul])
    have hd_eq : d = (-1 : Fq2) * c * x ^ (q - 1) := by linear_combination hx_eq
    have hcard_units : Fintype.card Fq2ˣ = (q - 1) * (q + 1) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units,
        Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg, show Nat.card Fq = q from rfl]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    have hunit_pow : (x ^ (q - 1)) ^ (q + 1) = 1 := by
      rw [← pow_mul, ← hcard_units]
      simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        (pow_card_eq_one : Units.mk0 x hx0 ^ Fintype.card Fq2ˣ = 1)
    exact hcd (by rw [hd_eq, mul_pow, mul_pow, neg_one_pow_natCard_add_one Fq Fq2, one_mul,
      hunit_pow, mul_one])

private lemma linearEndFq2_surjective
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) :
    Function.Surjective (fun p : Fq2 × Fq2 ↦ linearEndFq2 Fq Fq2 p.1 p.2) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have _ : Module.Finite Fq (Fq2 →ₗ[Fq] Fq2) :=
    Module.finite_of_finrank_pos (by rw [Module.finrank_linearMap, hdeg]; omega)
  have _ : Finite (Fq2 →ₗ[Fq] Fq2) := Module.finite_of_finite Fq
  let _ : Fintype Fq2 := Fintype.ofFinite Fq2
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hcard2 : Nat.card Fq2 = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg]
  have hcard_eq : Nat.card (Fq2 × Fq2) = Nat.card (Fq2 →ₗ[Fq] Fq2) := by
    rw [Nat.card_prod, hcard2, Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2 →ₗ[Fq] Fq2),
      Module.finrank_linearMap, hdeg, show Nat.card Fq = q from rfl]
    ring
  refine (bijective_of_injective_of_natCard_eq ?_ hcard_eq).2
  rintro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
  let P : Fq2[X] := C (c₁ - c₂) * X ^ q + C (d₁ - d₂) * X
  have hdvd : (X ^ Fintype.card Fq2 - X : Fq2[X]) ∣ P :=
    FiniteField.X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero.mpr fun x ↦ by
      have hx := LinearMap.congr_fun h x
      change c₁ * x ^ q + d₁ * x = c₂ * x ^ q + d₂ * x at hx
      simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hx
  have hP0 : P = 0 := by
    by_contra hP_ne
    have hdeg_P : P.natDegree ≤ q :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le q))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))))
    have hfcard : Fintype.card Fq2 = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hcard2]
    have hdeg_mod : (X ^ Fintype.card Fq2 - X : Fq2[X]).natDegree = q ^ 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_X_pow, natDegree_X, hfcard]; nlinarith), natDegree_X_pow, hfcard]
    have hle := natDegree_le_of_dvd hdvd hP_ne
    rw [hdeg_mod] at hle
    nlinarith
  have hc : c₁ - c₂ = 0 := by
    have hcq := congrArg (fun f : Fq2[X] ↦ f.coeff q) hP0
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, ↓reduceIte,
      show ¬(1 = q) by omega, mul_one, mul_zero, add_zero, coeff_zero] at hcq
    exact hcq
  have hd : d₁ - d₂ = 0 := by
    have hc1 := congrArg (fun f : Fq2[X] ↦ f.coeff 1) hP0
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, ↓reduceIte,
      show ¬(1 = q) by omega, mul_one, mul_zero, zero_add, coeff_zero] at hc1
    exact hc1
  exact Prod.ext (sub_eq_zero.mp hc) (sub_eq_zero.mp hd)

/-- The $F_q$-linear automorphism $x \mapsto c x^q + d x$ of a quadratic extension $F_{q^2} / F_q$
associated with $c, d \in F_{q^2}$ satisfying $c^{q+1} \neq d^{q+1}$. -/
noncomputable def linearAutFq2Of
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hcd : c ^ (Nat.card Fq + 1) ≠ d ^ (Nat.card Fq + 1)) :
    Fq2 ≃ₗ[Fq] Fq2 :=
  LinearEquiv.ofBijective (linearEndFq2 Fq Fq2 c d)
    ((linearEndFq2_bijective_iff hdeg c d).mpr hcd)

/-- Underlying function characterization of `linearAutFq2Of`. -/
theorem linearAutFq2Of_def
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hcd : c ^ (Nat.card Fq + 1) ≠ d ^ (Nat.card Fq + 1)) :
    ⇑(linearAutFq2Of hdeg hcd) = fun x : Fq2 ↦ c * x ^ Nat.card Fq + d * x := by
  rfl

/-- Pointwise evaluation of `linearAutFq2Of`. -/
@[simp, grind =]
theorem linearAutFq2Of_apply
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hcd : c ^ (Nat.card Fq + 1) ≠ d ^ (Nat.card Fq + 1)) (x : Fq2) :
    linearAutFq2Of hdeg hcd x = c * x ^ Nat.card Fq + d * x := by
  rfl

/-- Explicit classification of $F_q$-linear automorphisms of $F_{q^2}$: a map $f : F_{q^2} \to
F_{q^2}$ is an $F_q$-linear automorphism if and only if $f(x) = c x^q + d x$ for some
$c, d \in F_{q^2}$ with $c^{q+1} \neq d^{q+1}$. -/
theorem exists_linearAut_fq2_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (f : Fq2 → Fq2) :
    (∃ e : Fq2 ≃ₗ[Fq] Fq2, ⇑e = f) ↔
      ∃ c d : Fq2, c ^ (Nat.card Fq + 1) ≠ d ^ (Nat.card Fq + 1) ∧
        ∀ x : Fq2, f x = c * x ^ Nat.card Fq + d * x := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨⟨c, d⟩, hcd_eq⟩ := linearEndFq2_surjective hdeg e.toLinearMap
    have hbij : Function.Bijective (linearEndFq2 Fq Fq2 c d) := by
      rw [show ⇑(linearEndFq2 Fq Fq2 c d) = ⇑e from funext fun x ↦ LinearMap.congr_fun hcd_eq x]
      exact e.bijective
    exact ⟨c, d, (linearEndFq2_bijective_iff hdeg c d).mp hbij,
      fun x ↦ (LinearMap.congr_fun hcd_eq x).symm⟩
  · rintro ⟨c, d, hcd, hf⟩
    exact ⟨linearAutFq2Of hdeg hcd, funext fun x ↦ (hf x).symm⟩

private noncomputable def linearProdToFq2 (Fq Fq2 : Type*) [Field Fq] [Field Fq2]
    [Algebra Fq Fq2] (c d : Fq2) : (Fq × Fq) →ₗ[Fq] Fq2 where
  toFun p := c * algebraMap Fq Fq2 p.1 + d * algebraMap Fq Fq2 p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r p := by rcases p with ⟨x, y⟩; simp [Algebra.smul_def]; ring

private lemma linearProdToFq2_bijective_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (c d : Fq2) :
    Function.Bijective (linearProdToFq2 Fq Fq2 c d) ↔
      c ≠ 0 ∧ d ≠ 0 ∧ c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  let _ : Fintype Fq := Fintype.ofFinite Fq
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hcard_eq : Nat.card (Fq × Fq) = Nat.card Fq2 := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg]
    ring
  refine ⟨fun hbij ↦ ?_, fun ⟨hc, hd, hcd⟩ ↦ bijective_of_injective_of_natCard_eq ?_ hcard_eq⟩
  · have hker : ∀ p, linearProdToFq2 Fq Fq2 c d p = 0 → p = 0 := fun p hp ↦
      hbij.1 (hp.trans (map_zero _).symm)
    have hc : c ≠ 0 := fun hc0 ↦
      one_ne_zero (congrArg Prod.fst (hker (1, 0) (by simp [linearProdToFq2, hc0])))
    have hd : d ≠ 0 := fun hd0 ↦
      one_ne_zero (congrArg Prod.snd (hker (0, 1) (by simp [linearProdToFq2, hd0])))
    refine ⟨hc, hd, fun hpow ↦ ?_⟩
    have hw_q : (c / d) ^ q = c / d := by
      calc (c / d) ^ q = (c / d) ^ (q - 1) * (c / d) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = (c ^ (q - 1) / d ^ (q - 1)) * (c / d) := by rw [div_pow]
        _ = c / d := by rw [hpow, div_self (pow_ne_zero _ hd), one_mul]
    obtain ⟨x₀, hx₀⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (c / d)).mp hw_q
    have hc_eq : c = d * algebraMap Fq Fq2 x₀ := by
      rw [hx₀, mul_comm, div_mul_cancel₀ c hd]
    have hmem : linearProdToFq2 Fq Fq2 c d (1, -x₀) = 0 := by
      change c * algebraMap Fq Fq2 1 + d * algebraMap Fq Fq2 (-x₀) = 0
      rw [hc_eq, map_one, map_neg]; ring
    exact one_ne_zero (congrArg Prod.fst (hker (1, -x₀) hmem))
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [LinearMap.mem_ker] at hxy
    change c * algebraMap Fq Fq2 x + d * algebraMap Fq Fq2 y = 0 at hxy
    by_cases hy : y = 0
    · subst hy
      rw [map_zero, mul_zero, add_zero, mul_eq_zero] at hxy
      exact Prod.ext ((algebraMap Fq Fq2).injective
        ((hxy.resolve_left hc).trans (map_zero _).symm)) rfl
    · exfalso
      have hx : x ≠ 0 := by
        rintro rfl
        rw [map_zero, mul_zero, zero_add, mul_eq_zero] at hxy
        exact hy ((algebraMap Fq Fq2).injective ((hxy.resolve_left hd).trans (map_zero _).symm))
      have hdiv : c / d = algebraMap Fq Fq2 (-y / x) := by
        have hx' : algebraMap Fq Fq2 x ≠ 0 :=
          fun h ↦ hx ((algebraMap Fq Fq2).injective (h.trans (map_zero _).symm))
        rw [map_div₀, map_neg, div_eq_div_iff hd hx']
        linear_combination hxy
      have hqm1 : (-y / x : Fq) ^ (q - 1) = 1 := by
        rw [show q = Fintype.card Fq from Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero (neg_ne_zero.mpr hy) hx)
      have h1 : (c / d) ^ (q - 1) = 1 := by rw [hdiv, ← map_pow, hqm1, map_one]
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hd)] at h1
      exact hcd h1

/-- The $F_q$-linear isomorphism $(x, y) \mapsto c x + d y$ from $F_q \times F_q$ onto a quadratic
extension $F_{q^2} / F_q$ associated with $c, d \in F_{q^2}^*$ satisfying
$c^{q-1} \neq d^{q-1}$. -/
noncomputable def linearIsoProdToFq2Of
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) :
    (Fq × Fq) ≃ₗ[Fq] Fq2 :=
  LinearEquiv.ofBijective (linearProdToFq2 Fq Fq2 c d)
    ((linearProdToFq2_bijective_iff hdeg c d).mpr ⟨hc, hd, hcd⟩)

/-- Underlying function characterization of `linearIsoProdToFq2Of`. -/
theorem linearIsoProdToFq2Of_def
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) :
    ⇑(linearIsoProdToFq2Of hdeg hc hd hcd) =
      fun p : Fq × Fq ↦ c * algebraMap Fq Fq2 p.1 + d * algebraMap Fq Fq2 p.2 := by
  rfl

/-- Pointwise evaluation of `linearIsoProdToFq2Of`. -/
@[simp, grind =]
theorem linearIsoProdToFq2Of_apply
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1))
    (p : Fq × Fq) :
    linearIsoProdToFq2Of hdeg hc hd hcd p =
      c * algebraMap Fq Fq2 p.1 + d * algebraMap Fq Fq2 p.2 := by
  rfl

/-- Explicit classification of $F_q$-linear isomorphisms $F_q \times F_q \to F_{q^2}$: a map
$f : F_q \times F_q \to F_{q^2}$ is an $F_q$-linear isomorphism if and only if
$f(x, y) = c x + d y$ for some $c, d \in F_{q^2}^*$ satisfying $c^{q-1} \neq d^{q-1}$. -/
theorem exists_linearIso_prod_to_fq2_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (f : Fq × Fq → Fq2) :
    (∃ e : (Fq × Fq) ≃ₗ[Fq] Fq2, ⇑e = f) ↔
      ∃ c d : Fq2, c ≠ 0 ∧ d ≠ 0 ∧ c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1) ∧
        ∀ p : Fq × Fq, f p = c * algebraMap Fq Fq2 p.1 + d * algebraMap Fq Fq2 p.2 := by
  constructor
  · rintro ⟨e, rfl⟩
    set c : Fq2 := e (1, 0)
    set d : Fq2 := e (0, 1)
    have he_eq : e.toLinearMap = linearProdToFq2 Fq Fq2 c d := by
      refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      change e (x, y) = c * algebraMap Fq Fq2 x + d * algebraMap Fq Fq2 y
      rw [show (x, y) = x • ((1 : Fq), (0 : Fq)) + y • ((0 : Fq), (1 : Fq)) by simp,
        map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      dsimp only [c, d]; ring
    have hbij : Function.Bijective (linearProdToFq2 Fq Fq2 c d) := by
      rw [show ⇑(linearProdToFq2 Fq Fq2 c d) = ⇑e from
        funext fun p ↦ (LinearMap.congr_fun he_eq p).symm]
      exact e.bijective
    obtain ⟨hc, hd, hcd⟩ := (linearProdToFq2_bijective_iff hdeg c d).mp hbij
    exact ⟨c, d, hc, hd, hcd, fun p ↦ LinearMap.congr_fun he_eq p⟩
  · rintro ⟨c, d, hc, hd, hcd, hf⟩
    exact ⟨linearIsoProdToFq2Of hdeg hc hd hcd, funext fun p ↦ (hf p).symm⟩

/-- Over a quadratic finite field extension $F_{q^2} / F_q$, the relative trace embeds into
$F_{q^2}$ as $\mathrm{Tr}_{F_{q^2}/F_q}(u) = u + u^q$. -/
theorem algebraMap_trace_eq_add_pow_natCard
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (u : Fq2) :
    algebraMap Fq Fq2 (Algebra.trace Fq Fq2 u) = u + u ^ Nat.card Fq := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private noncomputable def traceMulForm (Fq Fq2 : Type*) [Field Fq] [Field Fq2] [Algebra Fq Fq2]
    (c : Fq2) : Fq2 →ₗ[Fq] Fq :=
  (Algebra.trace Fq Fq2).comp (LinearMap.mulLeft Fq c)

private lemma traceMulForm_surjective
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) :
    Function.Surjective (traceMulForm Fq Fq2) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have _ : Module.Finite Fq (Fq2 →ₗ[Fq] Fq) :=
    Module.finite_of_finrank_pos (by rw [Module.finrank_linearMap_self, hdeg]; omega)
  have _ : Finite (Fq2 →ₗ[Fq] Fq) := Module.finite_of_finite Fq
  have hcard : Nat.card Fq2 = Nat.card (Fq2 →ₗ[Fq] Fq) := by
    rw [Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2),
      Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2 →ₗ[Fq] Fq),
      Module.finrank_linearMap_self]
  refine (bijective_of_injective_of_natCard_eq ?_ hcard).2
  intro c₁ c₂ h
  by_contra hc_ne
  have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc_ne
  obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := Fq) (L := Fq2) (1 : Fq)
  have hx := LinearMap.congr_fun h ((c₁ - c₂)⁻¹ * y)
  change Algebra.trace Fq Fq2 (c₁ * ((c₁ - c₂)⁻¹ * y)) =
    Algebra.trace Fq Fq2 (c₂ * ((c₁ - c₂)⁻¹ * y)) at hx
  have hdiff : Algebra.trace Fq Fq2 ((c₁ - c₂) * ((c₁ - c₂)⁻¹ * y)) = 0 := by
    rw [sub_mul, map_sub, hx, sub_self]
  rw [mul_inv_cancel_left₀ hsub, hy] at hdiff
  exact one_ne_zero hdiff

private noncomputable def linearFq2ToProd (Fq Fq2 : Type*) [Field Fq] [Field Fq2]
    [Algebra Fq Fq2] (c d : Fq2) : Fq2 →ₗ[Fq] (Fq × Fq) :=
  LinearMap.prod (traceMulForm Fq Fq2 c) (traceMulForm Fq Fq2 d)

private lemma linearFq2ToProd_bijective_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (c d : Fq2) :
    Function.Bijective (linearFq2ToProd Fq Fq2 c d) ↔
      c ≠ 0 ∧ d ≠ 0 ∧ c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hcard_eq : Nat.card Fq2 = Nat.card (Fq × Fq) := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg]
    ring
  have hker_ne_bot : LinearMap.ker (Algebra.trace Fq Fq2) ≠ ⊥ := fun hbot ↦ by
    have hfr := FiniteField.finrank_ker_trace (K := Fq) (L := Fq2)
    rw [hbot, finrank_bot, hdeg] at hfr; omega
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  rw [LinearMap.mem_ker] at hz_mem
  refine ⟨fun hbij ↦ ?_, fun ⟨hc, hd, hcd⟩ ↦ bijective_of_injective_of_natCard_eq ?_ hcard_eq⟩
  · have hker : ∀ x, linearFq2ToProd Fq Fq2 c d x = 0 → x = 0 := fun x hx ↦
      hbij.1 (hx.trans (map_zero _).symm)
    have hc : c ≠ 0 := fun hc0 ↦ by
      by_cases hd0 : d = 0
      · exact one_ne_zero (hker 1 (by simp [linearFq2ToProd, traceMulForm, hc0, hd0]))
      · exact mul_ne_zero (inv_ne_zero hd0) hz0 (hker (d⁻¹ * z)
          (by simp [linearFq2ToProd, traceMulForm, hc0, mul_inv_cancel_left₀ hd0, hz_mem]))
    have hd : d ≠ 0 := fun hd0 ↦
      mul_ne_zero (inv_ne_zero hc) hz0 (hker (c⁻¹ * z)
        (by simp [linearFq2ToProd, traceMulForm, hd0, mul_inv_cancel_left₀ hc, hz_mem]))
    refine ⟨hc, hd, fun hpow ↦ ?_⟩
    have hw_q : (c / d) ^ q = c / d := by
      calc (c / d) ^ q = (c / d) ^ (q - 1) * (c / d) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = (c ^ (q - 1) / d ^ (q - 1)) * (c / d) := by rw [div_pow]
        _ = c / d := by rw [hpow, div_self (pow_ne_zero _ hd), one_mul]
    obtain ⟨a₀, ha₀⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (c / d)).mp hw_q
    have hc_eq : c = a₀ • d := by
      rw [Algebra.smul_def, ha₀, div_mul_cancel₀ c hd]
    refine mul_ne_zero (inv_ne_zero hd) hz0 (hker (d⁻¹ * z) ?_)
    ext
    · change Algebra.trace Fq Fq2 (c * (d⁻¹ * z)) = 0
      rw [hc_eq, smul_mul_assoc, map_smul, mul_inv_cancel_left₀ hd, hz_mem, smul_zero]
    · change Algebra.trace Fq Fq2 (d * (d⁻¹ * z)) = 0
      rw [mul_inv_cancel_left₀ hd, hz_mem]
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hcx0 : algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (c * x)) = 0 := by
      simpa [linearFq2ToProd, traceMulForm] using
        congrArg (fun p : Fq × Fq ↦ algebraMap Fq Fq2 p.1) hx
    have hdx0 : algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (d * x)) = 0 := by
      simpa [linearFq2ToProd, traceMulForm] using
        congrArg (fun p : Fq × Fq ↦ algebraMap Fq Fq2 p.2) hx
    rw [algebraMap_trace_eq_add_pow_natCard hdeg, mul_pow] at hcx0 hdx0
    by_contra hx0
    have hrel : (d * c ^ q - c * d ^ q) * x ^ q = 0 := by
      linear_combination d * hcx0 - c * hdx0
    have hcd_q : d * c ^ q = c * d ^ q :=
      sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right (pow_ne_zero q hx0))
    have hcd_qm1 : (c * d) * c ^ (q - 1) = (c * d) * d ^ (q - 1) := by
      have hcq : c ^ q = c ^ (q - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hdq : d ^ q = d ^ (q - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hcq, hdq] at hcd_q
      linear_combination hcd_q
    exact hcd (mul_left_cancel₀ (mul_ne_zero hc hd) hcd_qm1)

/-- The $F_q$-linear isomorphism $x \mapsto (\mathrm{Tr}_{F_{q^2}/F_q}(c x),
\mathrm{Tr}_{F_{q^2}/F_q}(d x))$ from a quadratic extension $F_{q^2} / F_q$ onto $F_q \times F_q$
associated with $c, d \in F_{q^2}^*$ satisfying $c^{q-1} \neq d^{q-1}$. -/
noncomputable def linearIsoFq2ToProdOf
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) :
    Fq2 ≃ₗ[Fq] (Fq × Fq) :=
  LinearEquiv.ofBijective (linearFq2ToProd Fq Fq2 c d)
    ((linearFq2ToProd_bijective_iff hdeg c d).mpr ⟨hc, hd, hcd⟩)

/-- Underlying function characterization of `linearIsoFq2ToProdOf`. -/
theorem linearIsoFq2ToProdOf_def
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) :
    ⇑(linearIsoFq2ToProdOf hdeg hc hd hcd) =
      fun x : Fq2 ↦ (Algebra.trace Fq Fq2 (c * x), Algebra.trace Fq Fq2 (d * x)) := by
  rfl

/-- Pointwise evaluation of `linearIsoFq2ToProdOf`. -/
@[simp, grind =]
theorem linearIsoFq2ToProdOf_apply
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) (x : Fq2) :
    linearIsoFq2ToProdOf hdeg hc hd hcd x =
      (Algebra.trace Fq Fq2 (c * x), Algebra.trace Fq Fq2 (d * x)) := by
  rfl

/-- First coordinate of `linearIsoFq2ToProdOf` embedded into $F_{q^2}$ equals
$c x + (c x)^q$. -/
theorem algebraMap_linearIsoFq2ToProdOf_fst
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) (x : Fq2) :
    algebraMap Fq Fq2 (linearIsoFq2ToProdOf hdeg hc hd hcd x).1 =
      c * x + (c * x) ^ Nat.card Fq := by
  rw [linearIsoFq2ToProdOf_apply, algebraMap_trace_eq_add_pow_natCard hdeg]

/-- Second coordinate of `linearIsoFq2ToProdOf` embedded into $F_{q^2}$ equals
$d x + (d x)^q$. -/
theorem algebraMap_linearIsoFq2ToProdOf_snd
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {c d : Fq2}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1)) (x : Fq2) :
    algebraMap Fq Fq2 (linearIsoFq2ToProdOf hdeg hc hd hcd x).2 =
      d * x + (d * x) ^ Nat.card Fq := by
  rw [linearIsoFq2ToProdOf_apply, algebraMap_trace_eq_add_pow_natCard hdeg]

/-- Explicit classification of $F_q$-linear isomorphisms $F_{q^2} \to F_q \times F_q$: a map
$f : F_{q^2} \to F_q \times F_q$ is an $F_q$-linear isomorphism if and only if its coordinates
embed into $F_{q^2}$ as $(c x + (c x)^q, d x + (d x)^q)$ for some $c, d \in F_{q^2}^*$
satisfying $c^{q-1} \neq d^{q-1}$. -/
theorem exists_linearIso_fq2_to_prod_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (f : Fq2 → Fq × Fq) :
    (∃ e : Fq2 ≃ₗ[Fq] (Fq × Fq), ⇑e = f) ↔
      ∃ c d : Fq2, c ≠ 0 ∧ d ≠ 0 ∧ c ^ (Nat.card Fq - 1) ≠ d ^ (Nat.card Fq - 1) ∧
        ∀ x : Fq2,
          algebraMap Fq Fq2 (f x).1 = c * x + (c * x) ^ Nat.card Fq ∧
          algebraMap Fq Fq2 (f x).2 = d * x + (d * x) ^ Nat.card Fq := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨c, hc_eq⟩ := traceMulForm_surjective hdeg
      ((LinearMap.fst Fq Fq Fq).comp e.toLinearMap)
    obtain ⟨d, hd_eq⟩ := traceMulForm_surjective hdeg
      ((LinearMap.snd Fq Fq Fq).comp e.toLinearMap)
    have he_eq : e.toLinearMap = linearFq2ToProd Fq Fq2 c d := by
      ext x
      · exact (LinearMap.congr_fun hc_eq x).symm
      · exact (LinearMap.congr_fun hd_eq x).symm
    have hbij : Function.Bijective (linearFq2ToProd Fq Fq2 c d) := by
      rw [show ⇑(linearFq2ToProd Fq Fq2 c d) = ⇑e from
        funext fun x ↦ (LinearMap.congr_fun he_eq x).symm]
      exact e.bijective
    obtain ⟨hc, hd, hcd⟩ := (linearFq2ToProd_bijective_iff hdeg c d).mp hbij
    refine ⟨c, d, hc, hd, hcd, fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun he_eq x
    change e x = (Algebra.trace Fq Fq2 (c * x), Algebra.trace Fq Fq2 (d * x)) at hx
    rw [hx, algebraMap_trace_eq_add_pow_natCard hdeg, algebraMap_trace_eq_add_pow_natCard hdeg]
    exact ⟨rfl, rfl⟩
  · rintro ⟨c, d, hc, hd, hcd, hf⟩
    refine ⟨linearIsoFq2ToProdOf hdeg hc hd hcd, funext fun x ↦ Prod.ext ?_ ?_⟩
    · exact (algebraMap Fq Fq2).injective
        ((algebraMap_linearIsoFq2ToProdOf_fst hdeg hc hd hcd x).trans (hf x).1.symm)
    · exact (algebraMap Fq Fq2).injective
        ((algebraMap_linearIsoFq2ToProdOf_snd hdeg hc hd hcd x).trans (hf x).2.symm)

end LinearIsomorphismClassifications

/-! ### 3. Linear Equivalence of Eight-Term and Pentanomial Families -/

section PentanomialLinearEquivalence

private lemma reflect_eightTerm_factor_plus {K : Type*} [CommRing K] (v : K) (n : ℕ) :
    ((C v * X + 1 : K[X]) ^ n - C v * (X + C v) ^ n).reflect n =
      (X + C v) ^ n - C v * (C v * X + 1) ^ n := by
  have hA_deg : (C v * X + 1 : K[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le v _).trans natDegree_X_le) (by simp))
  have hB_deg : (X + C v : K[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  have hA_ref : (C v * X + 1 : K[X]).reflect 1 = X + C v := by
    rw [reflect_add, reflect_C_mul, reflect_one_X, reflect_one, pow_one, mul_one, add_comm]
  have hB_ref : (X + C v : K[X]).reflect 1 = C v * X + 1 := by
    rw [reflect_add, reflect_one_X, reflect_C, pow_one, add_comm]
  have hsub (f g : K[X]) : (f - g).reflect n = f.reflect n - g.reflect n := by ext; simp
  rw [hsub, reflect_C_mul]
  have h1 := reflect_pow (C v * X + 1) hA_deg n
  have h2 := reflect_pow (X + C v) hB_deg n
  simp only [Nat.mul_one, hA_ref, hB_ref] at h1 h2
  rw [h1, h2]

private lemma reflect_eightTerm_factor_minus {K : Type*} [CommRing K] (v : K) (A B : ℕ) :
    ((C v * X + 1 : K[X]) ^ A * (X + C v) ^ B -
        C v * (X + C v) ^ A * (C v * X + 1) ^ B).reflect (A + B) =
      (X + C v) ^ A * (C v * X + 1) ^ B - C v * (C v * X + 1) ^ A * (X + C v) ^ B := by
  have h1_deg : (C v * X + 1 : K[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le v _).trans natDegree_X_le) (by simp))
  have h2_deg : (X + C v : K[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  have h1_ref : (C v * X + 1 : K[X]).reflect 1 = X + C v := by
    rw [reflect_add, reflect_C_mul, reflect_one_X, reflect_one, pow_one, mul_one, add_comm]
  have h2_ref : (X + C v : K[X]).reflect 1 = C v * X + 1 := by
    rw [reflect_add, reflect_one_X, reflect_C, pow_one, add_comm]
  have hsub (f g : K[X]) : (f - g).reflect (A + B) = f.reflect (A + B) - g.reflect (A + B) := by
    ext; simp
  have hd1 (k : ℕ) : ((C v * X + 1 : K[X]) ^ k).natDegree ≤ k := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le k h1_deg
  have hd2 (k : ℕ) : ((X + C v : K[X]) ^ k).natDegree ≤ k := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le k h2_deg
  have hr1 (k : ℕ) : ((C v * X + 1 : K[X]) ^ k).reflect k = (X + C v) ^ k := by
    simpa only [Nat.mul_one, h1_ref] using reflect_pow _ h1_deg k
  have hr2 (k : ℕ) : ((X + C v : K[X]) ^ k).reflect k = (C v * X + 1) ^ k := by
    simpa only [Nat.mul_one, h2_ref] using reflect_pow _ h2_deg k
  rw [hsub, mul_assoc (C v), reflect_C_mul,
    reflect_mul _ _ (hd1 A) (hd2 B), reflect_mul _ _ (hd2 A) (hd1 B),
    hr1, hr2, hr1, hr2, ← mul_assoc (C v)]

private lemma eta_fq2_identities
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2}
    (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (x : Fq2) :
    let q := Nat.card Fq
    let u := x ^ (q - 1)
    (x ^ q + v * x = (u + v) * x) ∧ ((x ^ q + v * x) ^ q = (v * u + 1) * x) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hvq : v ^ q = v :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_r
  have hxqq : (x ^ q) ^ q = x := TauCeti.FiniteField.pow_natCard_pow_natCard x
  have hxq : x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨by rw [hxq]; ring, ?_⟩
  rw [add_pow_natCard_local, mul_pow, hxqq, hvq, hxq]
  ring

private lemma linearAut_conds_of_mem_range
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {v a : Fq2} (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0) :
    (1 : Fq2) ^ (Nat.card Fq + 1) ≠ v ^ (Nat.card Fq + 1) ∧
      a ^ (Nat.card Fq + 1) ≠ (-a * v) ^ (Nat.card Fq + 1) ∧
      (-a * v) ^ (Nat.card Fq + 1) ≠ a ^ (Nat.card Fq + 1) := by
  have hvq : v ^ Nat.card Fq = v :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_r
  have h1 : (-a * v) ^ (Nat.card Fq + 1) = a ^ (Nat.card Fq + 1) * v ^ 2 := by
    rw [show -a * v = (-1 : Fq2) * a * v by ring, mul_pow, mul_pow,
      neg_one_pow_natCard_add_one Fq Fq2, one_mul, pow_succ v, hvq, sq]
  have hne : a ^ (Nat.card Fq + 1) ≠ a ^ (Nat.card Fq + 1) * v ^ 2 := fun h ↦
    hv2 (mul_left_cancel₀ (pow_ne_zero _ ha) (by rw [mul_one]; exact h.symm))
  refine ⟨by rw [one_pow, pow_succ, hvq, ← sq]; exact hv2.symm, ?_⟩
  rw [h1]
  exact ⟨hne, hne.symm⟩

private lemma isLinearlyEquivalent_eightTermPlus_of_mem_range
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v a : Fq2} (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0)
    {B : Fq2[X]}
    (hB : B = C a * eightTermDPlus Q R S v ∨
      B = C a * (eightTermDPlus Q R S v).reflect (Q + R + S)) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ (Q + R + S) * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun x : Fq2 ↦ x ^ (Q + R + S)) := by
  obtain ⟨hη_cond, hρ1_cond, hρ2_cond⟩ := linearAut_conds_of_mem_range hv_r hv2 ha
  let η : Fq2 ≃ₗ[Fq] Fq2 := linearAutFq2Of hdeg hη_cond
  have hD := eightTermDPlus_eq hp hk hq hQ hR hS v
  rcases hB with rfl | rfl
  · refine ⟨linearAutFq2Of hdeg hρ1_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨hη1, hηq⟩ := eta_fq2_identities hdeg hv_r x
    simp only [Function.comp_apply, η, linearAutFq2Of_apply, one_mul, hD, eval_mul, eval_add,
      eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [pow_right_comm (x ^ Nat.card Fq + v * x) (Q + R + S) (Nat.card Fq), hηq, hη1,
      mul_pow, mul_pow]
    ring
  · refine ⟨linearAutFq2Of hdeg hρ2_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨hη1, hηq⟩ := eta_fq2_identities hdeg hv_r x
    have hD_ref : (eightTermDPlus Q R S v).reflect (Q + R + S) =
        (X + C v) ^ (Q + R + S) - C v * (C v * X + 1) ^ (Q + R + S) := by
      rw [hD]; exact reflect_eightTerm_factor_plus v (Q + R + S)
    simp only [Function.comp_apply, η, linearAutFq2Of_apply, one_mul, hD_ref, eval_mul, eval_add,
      eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [pow_right_comm (x ^ Nat.card Fq + v * x) (Q + R + S) (Nat.card Fq), hηq, hη1,
      mul_pow, mul_pow]
    ring

private lemma isLinearlyEquivalent_eightTermMinus_of_mem_range
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v a : Fq2} (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0)
    {B : Fq2[X]}
    (hB : B = C a * eightTermDMinus Q R S v ∨
      B = C a * (eightTermDMinus Q R S v).reflect (Q + R + S)) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ (Q + R + S) * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun x : Fq2 ↦ x ^ (Q + R + Nat.card Fq * S)) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  obtain ⟨hη_cond, hρ1_cond, hρ2_cond⟩ := linearAut_conds_of_mem_range hv_r hv2 ha
  let η : Fq2 ≃ₗ[Fq] Fq2 := linearAutFq2Of hdeg hη_cond
  have hD := eightTermDMinus_eq hp hk hq hQ hR hS v
  have hg_pow (y : Fq2) : y ^ (Q + R + Nat.card Fq * S) = y ^ (Q + R) * (y ^ Nat.card Fq) ^ S ∧
      (y ^ (Q + R + Nat.card Fq * S)) ^ Nat.card Fq =
        (y ^ Nat.card Fq) ^ (Q + R) * y ^ S := by
    have hyqq : (y ^ Nat.card Fq) ^ Nat.card Fq = y :=
      TauCeti.FiniteField.pow_natCard_pow_natCard y
    have h1 : y ^ (Q + R + Nat.card Fq * S) = y ^ (Q + R) * (y ^ Nat.card Fq) ^ S := by
      rw [pow_add, pow_mul]
    exact ⟨h1, by rw [h1, mul_pow, pow_right_comm y (Q + R) _, pow_right_comm _ S _, hyqq]⟩
  rcases hB with rfl | rfl
  · refine ⟨linearAutFq2Of hdeg hρ1_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨hη1, hηq⟩ := eta_fq2_identities hdeg hv_r x
    obtain ⟨hg1, hgq⟩ := hg_pow (x ^ Nat.card Fq + v * x)
    simp only [Function.comp_apply, η, linearAutFq2Of_apply, one_mul, hD, eval_mul, eval_add,
      eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [hgq, hg1, hηq, hη1]
    simp only [mul_pow, pow_add]
    ring
  · refine ⟨linearAutFq2Of hdeg hρ2_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨hη1, hηq⟩ := eta_fq2_identities hdeg hv_r x
    obtain ⟨hg1, hgq⟩ := hg_pow (x ^ Nat.card Fq + v * x)
    have hD_ref : (eightTermDMinus Q R S v).reflect (Q + R + S) =
        (X + C v) ^ (Q + R) * (C v * X + 1) ^ S -
          C v * (C v * X + 1) ^ (Q + R) * (X + C v) ^ S := by
      rw [hD]; exact reflect_eightTerm_factor_minus v (Q + R) S
    simp only [Function.comp_apply, η, linearAutFq2Of_apply, one_mul, hD_ref, eval_mul, eval_add,
      eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [hgq, hg1, hηq, hη1]
    simp only [mul_pow, pow_add]
    ring

private lemma muSet_iso_params
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v a : Fq2}
    (hv_m : v ∈ muSet Fq Fq2) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0) (n : ℕ) :
    ∃ w : Fq2, w ≠ 0 ∧ w ^ Nat.card Fq ≠ 0 ∧
      w ^ (Nat.card Fq - 1) = v ∧
      w ^ (Nat.card Fq - 1) ≠ (w ^ Nat.card Fq) ^ (Nat.card Fq - 1) ∧
      a * (w ^ n)⁻¹ ≠ 0 ∧ -(a * (w ^ n)⁻¹) * v ≠ 0 ∧
      (a * (w ^ n)⁻¹) ^ (Nat.card Fq - 1) ≠ (-(a * (w ^ n)⁻¹) * v) ^ (Nat.card Fq - 1) := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hv0 : v ≠ 0 := ne_zero_of_mem_muSet hv_m
  obtain ⟨w, hw0, hu⟩ := exists_pow_natCard_sub_one_of_mem_muSet hdeg hv_m
  have hwq0 : w ^ q ≠ 0 := pow_ne_zero q hw0
  have hvq : v ^ q = v⁻¹ := pow_natCard_eq_inv_of_mem_muSet hv_m
  have hwwq : w ^ (q - 1) ≠ (w ^ q) ^ (q - 1) := by
    rw [pow_right_comm w q (q - 1), hu, hvq]
    exact fun h ↦ hv2 (by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ hv0)
  set a' : Fq2 := a * (w ^ n)⁻¹
  have ha'0 : a' ≠ 0 := mul_ne_zero ha (inv_ne_zero (pow_ne_zero n hw0))
  have ha'v0 : -a' * v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha'0) hv0
  have hneg1_qm1 : (-1 : Fq2) ^ (q - 1) = 1 := by
    have h1 : (-1 : Fq) ^ (q - 1) = 1 := by
      rw [show q = Fintype.card Fq from Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one (-1 : Fq) (neg_ne_zero.mpr one_ne_zero)
    simpa only [map_neg, map_one, map_pow] using congrArg (algebraMap Fq Fq2) h1
  have hv_qm1_ne : v ^ (q - 1) ≠ 1 := fun hv1 ↦ hv2 (by
    have h1 : v ^ (q + 1) = v ^ 2 := by
      rw [show q + 1 = (q - 1) + 2 by omega, pow_add, hv1, one_mul]
    exact (h1.symm.trans (mem_muSet.mp hv_m)))
  have ha'_cond : a' ^ (q - 1) ≠ (-a' * v) ^ (q - 1) := fun h ↦ hv_qm1_ne <| by
    have hmul : (-a' * v) ^ (q - 1) = a' ^ (q - 1) * v ^ (q - 1) := by
      rw [show -a' * v = (-1 : Fq2) * (a' * v) by ring,
        mul_pow (-1) (a' * v), mul_pow a' v, hneg1_qm1, one_mul]
    exact mul_left_cancel₀ (pow_ne_zero _ ha'0) (by rw [mul_one, ← hmul, h])
  exact ⟨w, hw0, hwq0, hu, hwwq, ha'0, ha'v0, ha'_cond⟩

private lemma eta_prod_identities
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v w : Fq2}
    (hw_v : w ^ (Nat.card Fq - 1) = v) (x : Fq2) :
    let q := Nat.card Fq
    let u := x ^ (q - 1)
    (w * x + (w * x) ^ q = (v * u + 1) * w * x) ∧
      (w ^ q * x + (w ^ q * x) ^ q = (u + v) * w * x) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hwq : w ^ q = v * w := by rw [← hw_v, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hwqq : (w ^ q) ^ q = w := TauCeti.FiniteField.pow_natCard_pow_natCard w
  have hxq : x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact ⟨by rw [mul_pow, hwq, hxq]; ring, by rw [mul_pow, hwqq, hwq, hxq]; ring⟩

private lemma isLinearlyEquivalent_eightTermPlus_of_mem_muSet
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v a : Fq2} (hv_m : v ∈ muSet Fq Fq2) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0)
    {B : Fq2[X]}
    (hB : B = C a * eightTermDPlus Q R S v ∨
      B = C a * (eightTermDPlus Q R S v).reflect (Q + R + S)) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ (Q + R + S) * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun z : Fq × Fq ↦ (z.1 ^ (Q + R + S), z.2 ^ (Q + R + S))) := by
  set n := Q + R + S
  obtain ⟨w, hw0, hwq0, hw_v, hwwq, ha'0, ha'v0, ha'_cond⟩ :=
    muSet_iso_params hdeg hv_m hv2 ha n
  let η : Fq2 ≃ₗ[Fq] (Fq × Fq) := linearIsoFq2ToProdOf hdeg hw0 hwq0 hwwq
  have hwn : (w ^ n)⁻¹ * w ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero n hw0)
  have hD := eightTermDPlus_eq hp hk hq hQ hR hS v
  rcases hB with rfl | rfl
  · refine ⟨linearIsoProdToFq2Of hdeg ha'0 ha'v0 ha'_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := eta_prod_identities hdeg hw_v x
    simp only [Function.comp_apply, linearIsoProdToFq2Of_apply, map_pow, hD, eval_mul, eval_add,
      eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [algebraMap_linearIsoFq2ToProdOf_fst hdeg hw0 hwq0 hwwq x,
      algebraMap_linearIsoFq2ToProdOf_snd hdeg hw0 hwq0 hwwq x, h1, h2]
    simp only [mul_pow]
    linear_combination -a * x ^ n * ((v * x ^ (Nat.card Fq - 1) + 1) ^ n -
      v * (x ^ (Nat.card Fq - 1) + v) ^ n) * hwn
  · refine ⟨linearIsoProdToFq2Of hdeg ha'v0 ha'0 ha'_cond.symm, η, funext fun x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := eta_prod_identities hdeg hw_v x
    have hD_ref : (eightTermDPlus Q R S v).reflect n =
        (X + C v) ^ n - C v * (C v * X + 1) ^ n := by
      rw [hD]; exact reflect_eightTerm_factor_plus v n
    simp only [Function.comp_apply, linearIsoProdToFq2Of_apply, map_pow, hD_ref, eval_mul,
      eval_add, eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [algebraMap_linearIsoFq2ToProdOf_fst hdeg hw0 hwq0 hwwq x,
      algebraMap_linearIsoFq2ToProdOf_snd hdeg hw0 hwq0 hwwq x, h1, h2]
    simp only [mul_pow]
    linear_combination -a * x ^ n * ((x ^ (Nat.card Fq - 1) + v) ^ n -
      v * (v * x ^ (Nat.card Fq - 1) + 1) ^ n) * hwn

private lemma isLinearlyEquivalent_eightTermMinus_of_mem_muSet
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v a : Fq2} (hv_m : v ∈ muSet Fq Fq2) (hv2 : v ^ 2 ≠ 1) (ha : a ≠ 0)
    {B : Fq2[X]}
    (hB : B = C a * eightTermDMinus Q R S v ∨
      B = C a * (eightTermDMinus Q R S v).reflect (Q + R + S)) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ (Q + R + S) * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun z : Fq × Fq ↦ (z.1 ^ (Q + R) * z.2 ^ S, z.2 ^ (Q + R) * z.1 ^ S)) := by
  set n := Q + R + S
  obtain ⟨w, hw0, hwq0, hw_v, hwwq, ha'0, ha'v0, ha'_cond⟩ :=
    muSet_iso_params hdeg hv_m hv2 ha n
  let η : Fq2 ≃ₗ[Fq] (Fq × Fq) := linearIsoFq2ToProdOf hdeg hw0 hwq0 hwwq
  have hwn : (w ^ n)⁻¹ * (w ^ (Q + R) * w ^ S) = 1 := by
    rw [← pow_add]; exact inv_mul_cancel₀ (pow_ne_zero n hw0)
  have hD := eightTermDMinus_eq hp hk hq hQ hR hS v
  rcases hB with rfl | rfl
  · refine ⟨linearIsoProdToFq2Of hdeg ha'0 ha'v0 ha'_cond, η, funext fun x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := eta_prod_identities hdeg hw_v x
    simp only [Function.comp_apply, linearIsoProdToFq2Of_apply, map_mul, map_pow, hD, eval_mul,
      eval_add, eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [algebraMap_linearIsoFq2ToProdOf_fst hdeg hw0 hwq0 hwwq x,
      algebraMap_linearIsoFq2ToProdOf_snd hdeg hw0 hwq0 hwwq x, h1, h2,
      show x ^ n = x ^ (Q + R) * x ^ S by rw [pow_add]]
    simp only [mul_pow]
    linear_combination -a * (x ^ (Q + R) * x ^ S) *
      ((v * x ^ (Nat.card Fq - 1) + 1) ^ (Q + R) * (x ^ (Nat.card Fq - 1) + v) ^ S -
        v * (x ^ (Nat.card Fq - 1) + v) ^ (Q + R) * (v * x ^ (Nat.card Fq - 1) + 1) ^ S) * hwn
  · refine ⟨linearIsoProdToFq2Of hdeg ha'v0 ha'0 ha'_cond.symm, η, funext fun x ↦ ?_⟩
    obtain ⟨h1, h2⟩ := eta_prod_identities hdeg hw_v x
    have hD_ref : (eightTermDMinus Q R S v).reflect n =
        (X + C v) ^ (Q + R) * (C v * X + 1) ^ S -
          C v * (C v * X + 1) ^ (Q + R) * (X + C v) ^ S := by
      rw [hD]; exact reflect_eightTerm_factor_minus v (Q + R) S
    simp only [Function.comp_apply, linearIsoProdToFq2Of_apply, map_mul, map_pow, hD_ref, eval_mul,
      eval_add, eval_sub, eval_pow, eval_comp, eval_C, eval_X, eval_one]
    rw [algebraMap_linearIsoFq2ToProdOf_fst hdeg hw0 hwq0 hwwq x,
      algebraMap_linearIsoFq2ToProdOf_snd hdeg hw0 hwq0 hwwq x, h1, h2,
      show x ^ n = x ^ (Q + R) * x ^ S by rw [pow_add]]
    simp only [mul_pow]
    linear_combination -a * (x ^ (Q + R) * x ^ S) *
      ((x ^ (Nat.card Fq - 1) + v) ^ (Q + R) * (v * x ^ (Nat.card Fq - 1) + 1) ^ S -
        v * (v * x ^ (Nat.card Fq - 1) + 1) ^ (Q + R) * (x ^ (Nat.card Fq - 1) + v) ^ S) * hwn

private lemma zpow_eq_of_intModEq {K : Type*} [Field K] {v : K} {m : ℕ}
    (hv0 : v ≠ 0) (hvm : v ^ m = 1) {a b : ℤ} (hab : a ≡ b [ZMOD m]) :
    v ^ a = v ^ b := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hab
  rw [show b = a + (m : ℤ) * t by omega, zpow_add₀ hv0, zpow_mul, zpow_natCast, hvm, one_zpow,
    mul_one]

private lemma pow_eq_of_modEq_one {K : Type*} [Field K] {v : K} {m N : ℕ}
    (hv0 : v ≠ 0) (hvm : v ^ m = 1) (hN : (N : ℤ) ≡ 1 [ZMOD m]) : v ^ N = v := by
  simpa using zpow_eq_of_intModEq hv0 hvm hN

private lemma pow_eq_inv_of_modEq_neg_one {K : Type*} [Field K] {v : K} {m N : ℕ}
    (hv0 : v ≠ 0) (hvm : v ^ m = 1) (hN : (N : ℤ) ≡ -1 [ZMOD m]) : v ^ N = v⁻¹ := by
  simpa using zpow_eq_of_intModEq hv0 hvm hN

private lemma primRoot_basic {K : Type*} [Field K] {v : K} {m : ℕ}
    (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m) :
    v ≠ 0 ∧ v ^ 2 ≠ 1 ∧ v ^ 3 - v ≠ 0 ∧ v ^ 2 - 1 ≠ 0 ∧ 1 - v⁻¹ ^ 2 ≠ 0 ∧ v - v⁻¹ ≠ 0 := by
  have hv0 : v ≠ 0 := hv.ne_zero (by omega)
  have hv2 : v ^ 2 ≠ 1 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 2 h); omega
  have hv2_sub : v ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hv2
  have hv3 : v ^ 3 - v ≠ 0 := by
    rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]; exact mul_ne_zero hv0 hv2_sub
  have hv_inv2 : 1 - v⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 - v⁻¹ ^ 2 = v⁻¹ ^ 2 * (v ^ 2 - 1) by field_simp [hv0]]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hv0)) hv2_sub
  have hv_sub_inv : v - v⁻¹ ≠ 0 := by
    rw [show v - v⁻¹ = v⁻¹ * (v ^ 2 - 1) by field_simp [hv0]]
    exact mul_ne_zero (inv_ne_zero hv0) hv2_sub
  exact ⟨hv0, hv2, hv3, hv2_sub, hv_inv2, hv_sub_inv⟩

private lemma reflect_term {K : Type*} [Ring K] (c : K) {n e d : ℕ} (h : e + d = n) :
    (C c * X ^ e).reflect n = C c * X ^ d := by
  rw [reflect_C_mul_X_pow, revAt_le (by omega), show n - e = d by omega]

private lemma reflect_eightTermDPlus_explicit {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDPlus Q R S v).reflect (Q + R + S) =
      C (1 - v ^ (Q + R + S + 1)) * X ^ (Q + R + S) + C (v ^ S - v ^ (Q + R + 1)) * X ^ (Q + R) +
        C (v ^ R - v ^ (Q + S + 1)) * X ^ (Q + S) + C (v ^ Q - v ^ (R + S + 1)) * X ^ (R + S) +
        C (v ^ (R + S) - v ^ (Q + 1)) * X ^ Q + C (v ^ (Q + S) - v ^ (R + 1)) * X ^ R +
        C (v ^ (Q + R) - v ^ (S + 1)) * X ^ S + C (v ^ (Q + R + S) - v) := by
  rw [eightTermDPlus_def]
  simp only [reflect_add, reflect_C,
    reflect_term _ (show (Q + R + S) + 0 = Q + R + S by omega),
    reflect_term _ (show (Q + R) + S = Q + R + S by omega),
    reflect_term _ (show (Q + S) + R = Q + R + S by omega),
    reflect_term _ (show (R + S) + Q = Q + R + S by omega),
    reflect_term _ (show Q + (R + S) = Q + R + S by omega),
    reflect_term _ (show R + (Q + S) = Q + R + S by omega),
    reflect_term _ (show S + (Q + R) = Q + R + S by omega), pow_zero, mul_one]
  abel

private lemma reflect_eightTermDMinus_explicit {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDMinus Q R S v).reflect (Q + R + S) =
      C (v ^ S - v ^ (Q + R + 1)) * X ^ (Q + R + S) + C (1 - v ^ (Q + R + S + 1)) * X ^ (Q + R) +
        C (v ^ (R + S) - v ^ (Q + 1)) * X ^ (Q + S) +
        C (v ^ (Q + S) - v ^ (R + 1)) * X ^ (R + S) + C (v ^ R - v ^ (Q + S + 1)) * X ^ Q +
        C (v ^ Q - v ^ (R + S + 1)) * X ^ R + C (v ^ (Q + R + S) - v) * X ^ S +
        C (v ^ (Q + R) - v ^ (S + 1)) := by
  rw [eightTermDMinus_def]
  simp only [reflect_add, reflect_C,
    reflect_term _ (show (Q + R + S) + 0 = Q + R + S by omega),
    reflect_term _ (show (Q + R) + S = Q + R + S by omega),
    reflect_term _ (show (Q + S) + R = Q + R + S by omega),
    reflect_term _ (show (R + S) + Q = Q + R + S by omega),
    reflect_term _ (show Q + (R + S) = Q + R + S by omega),
    reflect_term _ (show R + (Q + S) = Q + R + S by omega),
    reflect_term _ (show S + (Q + R) = Q + R + S by omega), pow_zero, mul_one]
  abel

private lemma inv_scale_of_eq {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {D P : K[X]}
    (h : D = C c * P) : P = C c⁻¹ * D := by
  rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

private lemma mth_poly_eq_eightTermPlus {K : Type*} [Field K] {Q R S m : ℕ}
    (hm : 3 ≤ m) {v : K} (hv : IsPrimitiveRoot v m) {B : K[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    ∃ a : K, a ≠ 0 ∧
      (B = C a * eightTermDPlus Q R S v ∨
        B = C a * (eightTermDPlus Q R S v).reflect (Q + R + S)) := by
  obtain ⟨hv0, _, hv3, hv2_sub, hv_inv2, hv_sub_inv⟩ := primRoot_basic hv hm
  have hc1 : (1 - (v * v * v) * v : K) = (v ^ 3 - v) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv3]
  have hc2 : v⁻¹ * v⁻¹ * v⁻¹ - v = (1 - v⁻¹ ^ 2) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  have hc3 : v⁻¹ - v * v * v = (v ^ 2 - 1) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  have hc4 : v⁻¹ * v⁻¹ - v * v = (v - v⁻¹) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  rcases hB with ⟨rfl, htrip⟩ | ⟨rfl, htrip⟩
  · rw [tripleModEqPM_iff] at htrip
    rcases htrip with ⟨hQ1, hR1, hS1⟩ | ⟨hQn, hRn, hSn⟩
    · refine ⟨(v ^ 3 - v)⁻¹, inv_ne_zero hv3, Or.inl (inv_scale_of_eq hv3 ?_)⟩
      rw [eightTermDPlus_def, pentanomialB1_def]
      simp only [pow_add v, pow_one v, pow_eq_of_modEq_one hv0 hv.pow_eq_one hQ1,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hR1, pow_eq_of_modEq_one hv0 hv.pow_eq_one hS1,
        hc1, C_sub, C_mul, C_pow]
      ring
    · refine ⟨(1 - v⁻¹ ^ 2)⁻¹, inv_ne_zero hv_inv2, Or.inr (inv_scale_of_eq hv_inv2 ?_)⟩
      rw [reflect_eightTermDPlus_explicit, pentanomialB1_def]
      simp only [pow_add v, pow_one v, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hRn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hSn,
        inv_mul_cancel_right₀ hv0, inv_mul_cancel₀ hv0, hc2, C_sub, C_mul, C_pow, C_1]
      ring
  · rw [tripleModEqPM_iff] at htrip
    rcases htrip with ⟨hQ1, hR1, hSn⟩ | ⟨hQn, hRn, hS1⟩
    · refine ⟨(v ^ 2 - 1)⁻¹, inv_ne_zero hv2_sub, Or.inl (inv_scale_of_eq hv2_sub ?_)⟩
      rw [eightTermDPlus_def, pentanomialB2_def]
      simp only [pow_add v, pow_one v, pow_eq_of_modEq_one hv0 hv.pow_eq_one hQ1,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hR1,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hSn,
        mul_inv_cancel_right₀ hv0, mul_inv_cancel₀ hv0, inv_mul_cancel₀ hv0,
        hc3, C_sub, C_mul, C_pow, C_1]
      ring
    · simp only [neg_neg, Int.reduceNeg] at hQn hRn hS1
      refine ⟨(v - v⁻¹)⁻¹, inv_ne_zero hv_sub_inv, Or.inr (inv_scale_of_eq hv_sub_inv ?_)⟩
      rw [reflect_eightTermDPlus_explicit, pentanomialB2_def]
      simp only [pow_add v, pow_one v, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hRn,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hS1,
        inv_mul_cancel_right₀ hv0, inv_mul_cancel₀ hv0, one_mul, hc4, C_sub, C_mul]
      ring

private lemma mth_prime_poly_eq_eightTermMinus {K : Type*} [Field K] {Q R S m : ℕ}
    (hm : 3 ≤ m) {v : K} (hv : IsPrimitiveRoot v m) {B : K[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    ∃ a : K, a ≠ 0 ∧
      (B = C a * eightTermDMinus Q R S v ∨
        B = C a * (eightTermDMinus Q R S v).reflect (Q + R + S)) := by
  obtain ⟨hv0, _, hv3, hv2_sub, hv_inv2, hv_sub_inv⟩ := primRoot_basic hv hm
  have hc1 : (1 - (v * v * v) * v : K) = (v ^ 3 - v) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv3]
  have hc2 : v⁻¹ * v⁻¹ * v⁻¹ - v = (1 - v⁻¹ ^ 2) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  have hc3 : v⁻¹ - v * v * v = (v ^ 2 - 1) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  have hc4 : v⁻¹ * v⁻¹ - v * v = (v - v⁻¹) * rootUnityCoeff v := by
    rw [rootUnityCoeff_def]; field_simp [hv0, hv3]
  rcases hB with ⟨rfl, htrip⟩ | ⟨rfl, htrip⟩ | ⟨rfl, htrip⟩
  · rw [tripleModEqPM_iff] at htrip
    rcases htrip with ⟨hQ1, hR1, hS1⟩ | ⟨hQn, hRn, hSn⟩
    · refine ⟨(v ^ 3 - v)⁻¹, inv_ne_zero hv3, Or.inl (inv_scale_of_eq hv3 ?_)⟩
      rw [eightTermDMinus_def, pentanomialB2_def]
      simp only [pow_add v, pow_one v, pow_eq_of_modEq_one hv0 hv.pow_eq_one hQ1,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hR1, pow_eq_of_modEq_one hv0 hv.pow_eq_one hS1,
        hc1, C_sub, C_mul, C_pow]
      ring
    · refine ⟨(1 - v⁻¹ ^ 2)⁻¹, inv_ne_zero hv_inv2, Or.inr (inv_scale_of_eq hv_inv2 ?_)⟩
      rw [reflect_eightTermDMinus_explicit, pentanomialB2_def]
      simp only [pow_add v, pow_one v, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hRn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hSn,
        inv_mul_cancel_right₀ hv0, inv_mul_cancel₀ hv0, hc2, C_sub, C_mul, C_pow, C_1]
      ring
  · rw [tripleModEqPM_iff] at htrip
    rcases htrip with ⟨hQ1, hRn, hS1⟩ | ⟨hQn, hR1, hSn⟩
    · refine ⟨(v ^ 2 - 1)⁻¹, inv_ne_zero hv2_sub, Or.inr (inv_scale_of_eq hv2_sub ?_)⟩
      rw [reflect_eightTermDMinus_explicit, pentanomialB3_def]
      simp only [pow_add v, pow_one v, pow_eq_of_modEq_one hv0 hv.pow_eq_one hQ1,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hRn,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hS1,
        mul_inv_cancel₀ hv0, inv_mul_cancel₀ hv0, one_mul, hc3, C_sub, C_mul, C_pow, C_1]
      ring
    · simp only [neg_neg, Int.reduceNeg] at hQn hR1 hSn
      refine ⟨(v - v⁻¹)⁻¹, inv_ne_zero hv_sub_inv, Or.inl (inv_scale_of_eq hv_sub_inv ?_)⟩
      rw [eightTermDMinus_def, pentanomialB3_def]
      simp only [pow_add v, pow_one v, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQn,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hR1,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hSn,
        inv_mul_cancel_right₀ hv0, mul_inv_cancel₀ hv0, inv_mul_cancel₀ hv0,
        one_mul, hc4, C_sub, C_mul]
      ring
  · rw [tripleModEqPM_iff] at htrip
    rcases htrip with ⟨hQ1, hR1, hSn⟩ | ⟨hQn, hRn, hS1⟩
    · refine ⟨(v ^ 2 - 1)⁻¹, inv_ne_zero hv2_sub, Or.inl (inv_scale_of_eq hv2_sub ?_)⟩
      rw [eightTermDMinus_def, pentanomialB1_def]
      simp only [pow_add v, pow_one v, pow_eq_of_modEq_one hv0 hv.pow_eq_one hQ1,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hR1,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hSn,
        mul_inv_cancel_right₀ hv0, mul_inv_cancel₀ hv0, inv_mul_cancel₀ hv0,
        hc3, C_sub, C_mul, C_pow, C_1]
      ring
    · simp only [neg_neg, Int.reduceNeg] at hQn hRn hS1
      refine ⟨(v - v⁻¹)⁻¹, inv_ne_zero hv_sub_inv, Or.inr (inv_scale_of_eq hv_sub_inv ?_)⟩
      rw [reflect_eightTermDMinus_explicit, pentanomialB1_def]
      simp only [pow_add v, pow_one v, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQn,
        pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hRn,
        pow_eq_of_modEq_one hv0 hv.pow_eq_one hS1,
        inv_mul_cancel_right₀ hv0, inv_mul_cancel₀ hv0, one_mul, hc4, C_sub, C_mul]
      ring

private lemma mem_range_of_primRoot_modEq_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {m : ℕ} (hm : 3 ≤ m) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (hq1 : (Nat.card Fq : ℤ) ≡ 1 [ZMOD m]) :
    v ∈ Set.range (algebraMap Fq Fq2) :=
  (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mp
    (pow_eq_of_modEq_one (hv.ne_zero (by omega)) hv.pow_eq_one hq1)

private lemma mem_muSet_of_primRoot_modEq_neg_one
    {Fq Fq2 : Type*} [Field Fq2] {m : ℕ} (hm : 3 ≤ m) {v : Fq2}
    (hv : IsPrimitiveRoot v m) (hq1 : (Nat.card Fq : ℤ) ≡ -1 [ZMOD m]) :
    v ∈ muSet Fq Fq2 := by
  have hv0 : v ≠ 0 := hv.ne_zero (by omega)
  rw [mem_muSet, pow_succ, pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hq1,
    inv_mul_cancel₀ hv0]

/-- When $r = Q + R + S$ and $q \equiv 1 \pmod m$, the pentanomial map $X^r B(X^{q-1})$ of the
sum-exponent family is $F_q$-linearly equivalent to $x \mapsto x^{Q+R+S}$ on $F_{q^2}$. -/
theorem isLinearlyEquivalent_mth_of_modEq_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hq1 : (Nat.card Fq : ℤ) ≡ 1 [ZMOD m])
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun x : Fq2 ↦ x ^ (Q + R + S)) := by
  subst hr
  obtain ⟨_, hv2, _⟩ := primRoot_basic hv hm
  obtain ⟨a, ha, hBa⟩ := mth_poly_eq_eightTermPlus hm hv hB
  exact isLinearlyEquivalent_eightTermPlus_of_mem_range hdeg hp hk hq hQ hR hS
    (mem_range_of_primRoot_modEq_one hm hv hq1) hv2 ha hBa

/-- When $r = Q + R + S$ and $q \equiv -1 \pmod m$, the pentanomial map $X^r B(X^{q-1})$ of the
sum-exponent family is $F_q$-linearly equivalent to $(x, y) \mapsto (x^{Q+R+S}, y^{Q+R+S})$ on
$F_q \times F_q$. -/
theorem isLinearlyEquivalent_mth_of_modEq_neg_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hq1 : (Nat.card Fq : ℤ) ≡ -1 [ZMOD m])
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun z : Fq × Fq ↦ (z.1 ^ (Q + R + S), z.2 ^ (Q + R + S))) := by
  subst hr
  obtain ⟨_, hv2, _⟩ := primRoot_basic hv hm
  obtain ⟨a, ha, hBa⟩ := mth_poly_eq_eightTermPlus hm hv hB
  exact isLinearlyEquivalent_eightTermPlus_of_mem_muSet hdeg hp hk hq hQ hR hS
    (mem_muSet_of_primRoot_modEq_neg_one hm hv hq1) hv2 ha hBa

/-- When $r = Q + R + S$ and $q \equiv 1 \pmod m$, the pentanomial map $X^r B(X^{q-1})$ of the
mixed-exponent family is $F_q$-linearly equivalent to $x \mapsto x^{Q+R+qS}$ on $F_{q^2}$. -/
theorem isLinearlyEquivalent_mth_prime_of_modEq_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hq1 : (Nat.card Fq : ℤ) ≡ 1 [ZMOD m])
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun x : Fq2 ↦ x ^ (Q + R + Nat.card Fq * S)) := by
  subst hr
  obtain ⟨_, hv2, _⟩ := primRoot_basic hv hm
  obtain ⟨a, ha, hBa⟩ := mth_prime_poly_eq_eightTermMinus hm hv hB
  exact isLinearlyEquivalent_eightTermMinus_of_mem_range hdeg hp hk hq hQ hR hS
    (mem_range_of_primRoot_modEq_one hm hv hq1) hv2 ha hBa

/-- When $r = Q + R + S$ and $q \equiv -1 \pmod m$, the pentanomial map $X^r B(X^{q-1})$ of the
mixed-exponent family is $F_q$-linearly equivalent to
$(x, y) \mapsto (x^{Q+R} y^S, y^{Q+R} x^S)$ on $F_q \times F_q$. -/
theorem isLinearlyEquivalent_mth_prime_of_modEq_neg_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hq1 : (Nat.card Fq : ℤ) ≡ -1 [ZMOD m])
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    IsLinearlyEquivalent Fq
      (fun x : Fq2 ↦ (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).eval x)
      (fun z : Fq × Fq ↦ (z.1 ^ (Q + R) * z.2 ^ S, z.2 ^ (Q + R) * z.1 ^ S)) := by
  subst hr
  obtain ⟨_, hv2, _⟩ := primRoot_basic hv hm
  obtain ⟨a, ha, hBa⟩ := mth_prime_poly_eq_eightTermMinus hm hv hB
  exact isLinearlyEquivalent_eightTermMinus_of_mem_muSet hdeg hp hk hq hQ hR hS
    (mem_muSet_of_primRoot_modEq_neg_one hm hv hq1) hv2 ha hBa

end PentanomialLinearEquivalence

/-! ### 4. Alternative Proof of the $r = Q + R + S$ Permutation Classifications -/

section AlternativePermutationProof

private lemma not_modEq_one_and_neg_one_local {m : ℕ} (hm : 3 ≤ m) (a : ℤ) :
    ¬ (a ≡ 1 [ZMOD m] ∧ a ≡ -1 [ZMOD m]) := by
  rintro ⟨h1, h2⟩
  have hdvd : (m : ℤ) ∣ ((2 : ℕ) : ℤ) := by
    simpa using Int.modEq_iff_dvd.mp (h2.symm.trans h1)
  have hm_le : m ≤ 2 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd)
  omega

private lemma coprime_natCard_fq2_sub_one_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) (n : ℕ) :
    Nat.Coprime n (Nat.card Fq2 - 1) ↔
      Nat.Coprime n (Nat.card Fq - 1) ∧ Nat.Coprime n (Nat.card Fq + 1) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hcard : Nat.card Fq2 - 1 = (q - 1) * (q + 1) := by
    rw [Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg, show Nat.card Fq = q from rfl]
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hcard, Nat.coprime_mul_iff_right]

private lemma bijective_prod_pow_iff {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun z : Fq × Fq ↦ (z.1 ^ n, z.2 ^ n)) ↔
      Nat.Coprime n (Nat.card Fq - 1) := by
  rw [← FiniteField.isPermutation_X_pow_iff (K := Fq) hn, Polynomial.isPermutation_iff]
  simp only [eval_pow, eval_X]
  constructor
  · intro hbij
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · dsimp only at hx
      have hp : (fun z : Fq × Fq ↦ (z.1 ^ n, z.2 ^ n)) (x₁, 0) =
          (fun z : Fq × Fq ↦ (z.1 ^ n, z.2 ^ n)) (x₂, 0) := by simp [hx]
      exact congrArg Prod.fst (hbij.1 hp)
    · obtain ⟨⟨x, _⟩, hx⟩ := hbij.2 (y, 0)
      exact ⟨x, congrArg Prod.fst hx⟩
  · intro hbij
    exact ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦
        Prod.ext (hbij.1 (congrArg Prod.fst h)) (hbij.1 (congrArg Prod.snd h)),
      fun ⟨y₁, y₂⟩ ↦ by
        obtain ⟨x₁, rfl⟩ := hbij.2 y₁
        obtain ⟨x₂, rfl⟩ := hbij.2 y₂
        exact ⟨(x₁, x₂), rfl⟩⟩

private lemma not_bijective_mixed_prod_pow {Fq : Type*} [Field Fq] {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) :
    ¬ Function.Bijective (fun z : Fq × Fq ↦ (z.1 ^ A * z.2 ^ B, z.2 ^ A * z.1 ^ B)) := by
  intro hbij
  have h01 : ((0 : Fq), (0 : Fq)) = (1, 0) :=
    hbij.1 (by simp [zero_pow hA.ne', zero_pow hB.ne'])
  exact zero_ne_one (congrArg Prod.fst h01)

private lemma int_gcd_add_mul_eq_one_iff (a s b : ℤ) :
    Int.gcd (a + s * b) b = 1 ↔ Int.gcd a b = 1 := by
  simp only [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨fun ⟨u, w, h⟩ ↦ ⟨u, u * s + w, by linear_combination h⟩,
    fun ⟨u, w, h⟩ ↦ ⟨u, w - u * s, by linear_combination h⟩⟩

/-- Alternative proof via $F_q$-linear equivalence and power-map bijectivity of the
$r = Q + R + S$ permutation classification for the sum-exponent pentanomial family. -/
theorem isPermutation_mth_r_eq_sum_via_equiv
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1)
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have hn_pos : 0 < Q + R + S := by
    rcases hQ with ⟨i, rfl⟩
    exact Nat.add_pos_left (Nat.add_pos_left (pow_pos hp.pos i) R) S
  have hnot_both := not_modEq_one_and_neg_one_local hm (Nat.card Fq)
  rw [Polynomial.isPermutation_iff, modEqPM_iff] at *
  rcases hqm with hq1 | hqn1
  · have hequiv := isLinearlyEquivalent_mth_of_modEq_one hdeg hp hk hq hQ hR hS hr hm hq1 hv hB
    have hpow_perm : Function.Bijective (fun x : Fq2 ↦ x ^ (Q + R + S)) ↔
        Nat.Coprime (Q + R + S) (Nat.card Fq2 - 1) := by
      simpa only [Polynomial.isPermutation_iff, eval_pow, eval_X] using
        FiniteField.isPermutation_X_pow_iff (K := Fq2) hn_pos
    have hnot_neg : ¬ ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m]) := fun h ↦ hnot_both ⟨hq1, h⟩
    rw [hequiv.bijective_iff, hpow_perm, coprime_natCard_fq2_sub_one_iff hdeg, hr]
    simp [hq1, hnot_neg]
  · have hequiv := isLinearlyEquivalent_mth_of_modEq_neg_one hdeg hp hk hq hQ hR hS hr hm hqn1
      hv hB
    have hnot_pos : ¬ ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m]) := fun h ↦ hnot_both ⟨h, hqn1⟩
    rw [hequiv.bijective_iff, bijective_prod_pow_iff hn_pos, hr]
    simp [hqn1, hnot_pos]

/-- Alternative proof via $F_q$-linear equivalence and power-map bijectivity of the
$r = Q + R + S$ permutation classification for the mixed-exponent pentanomial family. -/
theorem isPermutation_mth_prime_r_eq_sum_via_equiv
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : r = Q + R + S) (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1)
    {v : Fq2} (hv : IsPrimitiveRoot v m) {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧
        Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  have hQR_pos : 0 < Q + R := by
    rcases hQ with ⟨i, rfl⟩
    exact Nat.add_pos_left (pow_pos hp.pos i) R
  have hS_pos : 0 < S := by
    rcases hS with ⟨l, rfl⟩
    exact pow_pos hp.pos l
  have hm_pos : 0 < Q + R + q * S := Nat.add_pos_left hQR_pos (q * S)
  have hnot_both := not_modEq_one_and_neg_one_local hm q
  rw [Polynomial.isPermutation_iff, modEqPM_iff] at *
  rcases hqm with hq1 | hqn1
  · have hequiv := isLinearlyEquivalent_mth_prime_of_modEq_one hdeg hp hk hq hQ hR hS hr hm hq1
      hv hB
    have hpow_perm : Function.Bijective (fun x : Fq2 ↦ x ^ (Q + R + q * S)) ↔
        Nat.Coprime (Q + R + q * S) (Nat.card Fq2 - 1) := by
      simpa only [Polynomial.isPermutation_iff, eval_pow, eval_X] using
        FiniteField.isPermutation_X_pow_iff (K := Fq2) hm_pos
    have hcop_qm1 : Nat.Coprime (Q + R + q * S) (q - 1) ↔
        Nat.Coprime (Q + R + S) (q - 1) := by
      rw [show Q + R + q * S = (Q + R + S) + S * (q - 1) by
        zify [show 1 ≤ q by omega]; ring]
      exact Nat.coprime_add_mul_right_left (Q + R + S) (q - 1) S
    have hcop_qp1 : Nat.Coprime (Q + R + q * S) (q + 1) ↔
        Int.gcd ((Q : ℤ) + R - S) (q + 1) = 1 := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast,
        show ((Q + R + q * S : ℕ) : ℤ) = ((Q : ℤ) + R - S) + (S : ℤ) * ((q + 1 : ℕ) : ℤ) by
          push_cast; ring,
        int_gcd_add_mul_eq_one_iff, Nat.cast_add, Nat.cast_one]
    rw [hequiv.bijective_iff, hpow_perm, coprime_natCard_fq2_sub_one_iff hdeg, hcop_qm1,
      show Nat.card Fq = q from rfl, hcop_qp1, hr]
    simp [hq1]
  · have hequiv := isLinearlyEquivalent_mth_prime_of_modEq_neg_one hdeg hp hk hq hQ hR hS hr hm
      hqn1 hv hB
    have hnot_pos : ¬ ((q : ℤ) ≡ 1 [ZMOD m]) := fun h ↦ hnot_both ⟨h, hqn1⟩
    rw [hequiv.bijective_iff]
    exact iff_of_false (not_bijective_mixed_prod_pow hQR_pos hS_pos) (fun h ↦ hnot_pos h.1)

end AlternativePermutationProof

end Papers.arxiv_2606_31262
