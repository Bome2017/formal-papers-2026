/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Papers.arxiv_2608_21102.MayerVietoris

import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Monomial and Coordinate-Axes Examples for Regular Denominators

This module formalizes the monomial and coordinate-axes examples from Section 2 and Section 5 of
Elena Caviglia and Amartya Goswami, *A Mayer-Vietoris calculus for regular denominators*
(`arXiv:2608.21102`, `paper.tex`, lines 262–302 and 658–667), under
standard Lean axioms.

## Main declarations

* Monomial counterexample (`monomialex`):
  `monomialEx_inf_eq`, `monomialEx_inf_colon_eq`, `monomialEx_u_mem_regDenomSet_inf`,
  `monomialEx_left_colon_eq`, `monomialEx_right_colon_eq`, `monomialEx_colon_sup_eq`,
  `monomialEx_sup_eq`, `monomialEx_colon_sup_ne_sup`, `monomialEx_u_notMem_regDenomSet_inter`,
  and `propChain_second_inclusion_ssubset`.
* Coordinate axes counterexample:
  `coordAxes_inf_eq`, `coordAxes_add_mem_regDenomSet_left`,
  `coordAxes_add_mem_regDenomSet_right`, `coordAxes_add_mem_regDenomSet_inter`,
  `coordAxes_add_mem_regDenomSet_inf`, `coordAxes_add_notMem_regDenomSet_sup`, and
  `propChain_first_inclusion_ssubset`.

## Source correspondence

* Section 2, Example 2.4 (`monomialex`, lines 262–274), Example 2.7 (lines 300–302), and
  Section 5, Example 5.3 (lines 658–667): `monomialEx_inf_eq`, `monomialEx_inf_colon_eq`,
  `monomialEx_u_mem_regDenomSet_inf`, `monomialEx_left_colon_eq`, `monomialEx_right_colon_eq`,
  `monomialEx_colon_sup_eq`, `monomialEx_sup_eq`, `monomialEx_colon_sup_ne_sup`,
  `monomialEx_u_notMem_regDenomSet_inter`, `propChain_second_inclusion_ssubset`.
* Section 2, Example 2.6 (lines 296–298): `coordAxes_inf_eq`,
  `coordAxes_add_mem_regDenomSet_left`, `coordAxes_add_mem_regDenomSet_right`,
  `coordAxes_add_mem_regDenomSet_inter`, `coordAxes_add_mem_regDenomSet_inf`,
  `coordAxes_add_notMem_regDenomSet_sup`, `propChain_first_inclusion_ssubset`.
-/

namespace Papers.arxiv_2608_21102

open MvPolynomial

section Helpers

private lemma mem_span_pair_monomial_iff {σ R : Type*} [CommRing R]
    (e₁ e₂ : σ →₀ ℕ) (f : MvPolynomial σ R) :
    f ∈ Ideal.span {monomial e₁ (1 : R), monomial e₂ (1 : R)} ↔
      ∀ m ∈ f.support, e₁ ≤ m ∨ e₂ ≤ m := by
  have hset : ({monomial e₁ (1 : R), monomial e₂ (1 : R)} : Set (MvPolynomial σ R)) =
      (fun s ↦ monomial s (1 : R)) '' {e₁, e₂} := by
    rw [Set.image_pair]
  rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    rcases h m hm with ⟨s, hs, hsm⟩
    rcases Set.mem_insert_iff.mp hs with rfl | rfl
    · exact Or.inl hsm
    · exact Or.inr hsm
  · intro h m hm
    rcases h m hm with h1 | h2
    · exact ⟨e₁, Set.mem_insert e₁ {e₂}, h1⟩
    · exact ⟨e₂, Set.mem_insert_of_mem e₁ rfl, h2⟩

private lemma mem_span_triple_monomial_iff {σ R : Type*} [CommRing R]
    (e₁ e₂ e₃ : σ →₀ ℕ) (f : MvPolynomial σ R) :
    f ∈ Ideal.span {monomial e₁ (1 : R), monomial e₂ (1 : R), monomial e₃ (1 : R)} ↔
      ∀ m ∈ f.support, e₁ ≤ m ∨ e₂ ≤ m ∨ e₃ ≤ m := by
  have hset : ({monomial e₁ (1 : R), monomial e₂ (1 : R), monomial e₃ (1 : R)} :
      Set (MvPolynomial σ R)) = (fun s ↦ monomial s (1 : R)) '' {e₁, e₂, e₃} := by
    ext p
    simp
  rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    rcases h m hm with ⟨s, hs, hsm⟩
    rcases Set.mem_insert_iff.mp hs with rfl | hs'
    · exact Or.inl hsm
    · rcases Set.mem_insert_iff.mp hs' with rfl | rfl
      · exact Or.inr (Or.inl hsm)
      · exact Or.inr (Or.inr hsm)
  · intro h m hm
    rcases h m hm with h1 | h2 | h3
    · exact ⟨e₁, by simp, h1⟩
    · exact ⟨e₂, by simp, h2⟩
    · exact ⟨e₃, by simp, h3⟩

private lemma mem_span_singleton_monomial_iff {σ R : Type*} [CommRing R]
    (e : σ →₀ ℕ) (f : MvPolynomial σ R) :
    f ∈ Ideal.span {monomial e (1 : R)} ↔ ∀ m ∈ f.support, e ≤ m := by
  have hset : ({monomial e (1 : R)} : Set (MvPolynomial σ R)) =
      (fun s ↦ monomial s (1 : R)) '' {e} := by
    rw [Set.image_singleton]
  rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
  simp

private lemma X_mul_X_eq_monomial {σ R : Type*} [CommRing R] (i j : σ) :
    (X i : MvPolynomial σ R) * X j =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : R) := by
  simp only [X, monomial_mul_monomial, mul_one]

private lemma single_add_single_le_fin3_01 (m : Fin 3 →₀ ℕ) :
    Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≤ m ↔ 1 ≤ m 0 ∧ 1 ≤ m 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

private lemma single_add_single_le_fin3_02 (m : Fin 3 →₀ ℕ) :
    Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≤ m ↔ 1 ≤ m 0 ∧ 1 ≤ m 2 := by
  rw [Finsupp.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

private lemma single_add_single_le_fin3_12 (m : Fin 3 →₀ ℕ) :
    Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 ≤ m ↔ 1 ≤ m 1 ∧ 1 ≤ m 2 := by
  rw [Finsupp.le_def, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

private lemma single_add_single_le_fin2_01 (m : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ m ↔ 1 ≤ m 0 ∧ 1 ≤ m 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]
  simp

end Helpers

section MonomialExample

private lemma mem_monomialEx_left_iff {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 3) k) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ↔
      ∀ m ∈ f.support, (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ (1 ≤ m 1 ∧ 1 ≤ m 2) := by
  rw [X_mul_X_eq_monomial 0 1, X_mul_X_eq_monomial 1 2, mem_span_pair_monomial_iff]
  simp_rw [single_add_single_le_fin3_01, single_add_single_le_fin3_12]

private lemma mem_monomialEx_right_iff {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 3) k) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} ↔
      ∀ m ∈ f.support, (1 ≤ m 0 ∧ 1 ≤ m 2) ∨ (1 ≤ m 1 ∧ 1 ≤ m 2) := by
  rw [X_mul_X_eq_monomial 0 2, X_mul_X_eq_monomial 1 2, mem_span_pair_monomial_iff]
  simp_rw [single_add_single_le_fin3_02, single_add_single_le_fin3_12]

private lemma mem_monomialEx_xy_iff {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin 3) k) :
    f ∈ Ideal.span {(X 1 : MvPolynomial (Fin 3) k) * X 2} ↔
      ∀ m ∈ f.support, 1 ≤ m 1 ∧ 1 ≤ m 2 := by
  rw [X_mul_X_eq_monomial 1 2, mem_span_singleton_monomial_iff]
  simp_rw [single_add_single_le_fin3_12]

private lemma mem_monomialEx_var_iff {k : Type*} [CommRing k] (i : Fin 3)
    (f : MvPolynomial (Fin 3) k) :
    f ∈ Ideal.span {(X i : MvPolynomial (Fin 3) k)} ↔ ∀ m ∈ f.support, 1 ≤ m i := by
  have hX : (X i : MvPolynomial (Fin 3) k) = monomial (Finsupp.single i 1) 1 := rfl
  rw [hX, mem_span_singleton_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

public section

variable {k : Type*} [Field k]

/-- In `k[u, x, y]`, `(u * x, x * y) ⊓ (u * y, x * y) = (x * y)`. -/
theorem monomialEx_inf_eq :
    Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊓
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} =
      Ideal.span {(X 1 : MvPolynomial (Fin 3) k) * X 2} := by
  ext f
  rw [Ideal.mem_inf, mem_monomialEx_left_iff, mem_monomialEx_right_iff, mem_monomialEx_xy_iff]
  constructor
  · rintro ⟨h1, h2⟩ m hm
    obtain ⟨_, hm1⟩ | ⟨hm1, _⟩ := h1 m hm <;> obtain ⟨_, hm2⟩ | ⟨_, hm2⟩ := h2 m hm <;>
      exact ⟨hm1, hm2⟩
  · intro h
    refine ⟨fun m hm ↦ Or.inr (h m hm), fun m hm ↦ Or.inr (h m hm)⟩

/-- In `k[u, x, y]`, `(((u * x, x * y) ⊓ (u * y, x * y)) : u)` equals the intersection itself. -/
theorem monomialEx_inf_colon_eq :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}).colon {X 0} =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} := by
  rw [monomialEx_inf_eq]
  ext f
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm f (X 0), mem_monomialEx_xy_iff,
    mem_monomialEx_xy_iff, support_X_mul]
  constructor
  · intro h m hm
    have hm' := h (Finsupp.single 0 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
    simpa using hm'
  · intro h m hm
    rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    simpa using h d hd

/-- In `k[u, x, y]`, `u` is a regular denominator for `(u * x, x * y) ⊓ (u * y, x * y)`. -/
theorem monomialEx_u_mem_regDenomSet_inf :
    (X 0 : MvPolynomial (Fin 3) k) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}) :=
  (mem_regDenomSet_iff_colon_eq _ _).mpr monomialEx_inf_colon_eq

/-- In `k[u, x, y]`, `((u * x, x * y) : u) = (x)`. -/
theorem monomialEx_left_colon_eq :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2}).colon {X 0} =
      Ideal.span {(X 1 : MvPolynomial (Fin 3) k)} := by
  ext f
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm f (X 0), mem_monomialEx_left_iff,
    mem_monomialEx_var_iff 1, support_X_mul]
  constructor
  · intro h m hm
    rcases h (Finsupp.single 0 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩) with ⟨_, hm1⟩ | ⟨hm1, _⟩
    · simpa using hm1
    · simpa using hm1
  · intro h m hm
    rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    exact Or.inl ⟨by simp, by simpa using h d hd⟩

/-- In `k[u, x, y]`, `((u * y, x * y) : u) = (y)`. -/
theorem monomialEx_right_colon_eq :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}).colon {X 0} =
      Ideal.span {(X 2 : MvPolynomial (Fin 3) k)} := by
  ext f
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm f (X 0), mem_monomialEx_right_iff,
    mem_monomialEx_var_iff 2, support_X_mul]
  constructor
  · intro h m hm
    rcases h (Finsupp.single 0 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩) with ⟨_, hm2⟩ | ⟨_, hm2⟩
    · simpa using hm2
    · simpa using hm2
  · intro h m hm
    rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    exact Or.inl ⟨by simp, by simpa using h d hd⟩

/-- In `k[u, x, y]`, `((u * x, x * y) : u) + ((u * y, x * y) : u) = (x, y)`. -/
theorem monomialEx_colon_sup_eq :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2}).colon {X 0} ⊔
      (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}).colon {X 0} =
      Ideal.span {(X 1 : MvPolynomial (Fin 3) k), X 2} := by
  rw [monomialEx_left_colon_eq, monomialEx_right_colon_eq, ← Ideal.span_union]
  simp [Set.pair_comm]

/-- In `k[u, x, y]`, `(u * x, x * y) + (u * y, x * y) = (u * x, u * y, x * y)`. -/
theorem monomialEx_sup_eq :
    Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊔
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 0 * X 2, X 1 * X 2} := by
  rw [← Ideal.span_union]
  congr 1
  ext p
  simp [or_left_comm]

/-- In `k[u, x, y]`, `((u * x, x * y) : u) + ((u * y, x * y) : u)` strictly contains
`(u * x, x * y) + (u * y, x * y)`. -/
theorem monomialEx_colon_sup_ne_sup :
    (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2}).colon {X 0} ⊔
      (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}).colon {X 0} ≠
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊔
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} := by
  intro h
  have hx_mem : (X 1 : MvPolynomial (Fin 3) k) ∈
      Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊔
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2} := by
    rw [← h, monomialEx_colon_sup_eq]
    exact Ideal.subset_span (by simp)
  rw [monomialEx_sup_eq, X_mul_X_eq_monomial 0 1, X_mul_X_eq_monomial 0 2,
    X_mul_X_eq_monomial 1 2, mem_span_triple_monomial_iff] at hx_mem
  have hsupp : Finsupp.single (1 : Fin 3) 1 ∈ (X 1 : MvPolynomial (Fin 3) k).support := by
    rw [support_X]
    exact Finset.mem_singleton_self _
  have hle := hx_mem (Finsupp.single 1 1) hsupp
  rw [single_add_single_le_fin3_01, single_add_single_le_fin3_02,
    single_add_single_le_fin3_12] at hle
  simp at hle

/-- By the colon-sum criterion (`mem_regDenomSet_inter_iff_colon_sup_eq`), `u` is not a common
regular denominator for `(u * x, x * y)` and `(u * y, x * y)`. -/
theorem monomialEx_u_notMem_regDenomSet_inter :
    (X 0 : MvPolynomial (Fin 3) k) ∉
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2}) :
          Set (MvPolynomial (Fin 3) k)) ∩
        regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}) := by
  rw [mem_regDenomSet_inter_iff_colon_sup_eq _ _ monomialEx_u_mem_regDenomSet_inf]
  exact monomialEx_colon_sup_ne_sup

/-- Strictness of the inclusion `S_I ∩ S_J ⊂ S_{I ⊓ J}` witnessed by `I = (u * x, x * y)` and
`J = (u * y, x * y)` in `k[u, x, y]`. -/
theorem propChain_second_inclusion_ssubset :
    (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2}) :
        Set (MvPolynomial (Fin 3) k)) ∩
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}) ⊂
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 1, X 1 * X 2} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 3) k) * X 2, X 1 * X 2}) :
        Set (MvPolynomial (Fin 3) k)) := by
  refine Set.ssubset_iff_of_subset
    (regDenomSet_inter_subset_regDenomSet_inf _ _) |>.mpr ?_
  exact ⟨X 0, monomialEx_u_mem_regDenomSet_inf, monomialEx_u_notMem_regDenomSet_inter⟩

end

end MonomialExample

section CoordinateAxesExample

private lemma mem_coordAxes_var_iff {k : Type*} [CommRing k] (i : Fin 2)
    (f : MvPolynomial (Fin 2) k) :
    f ∈ Ideal.span {(X i : MvPolynomial (Fin 2) k)} ↔ ∀ m ∈ f.support, 1 ≤ m i := by
  have hX : (X i : MvPolynomial (Fin 2) k) = monomial (Finsupp.single i 1) 1 := rfl
  rw [hX, mem_span_singleton_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

private lemma mem_coordAxes_xy_iff {k : Type*} [CommRing k] (f : MvPolynomial (Fin 2) k) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1} ↔
      ∀ m ∈ f.support, 1 ≤ m 0 ∧ 1 ≤ m 1 := by
  rw [X_mul_X_eq_monomial 0 1, mem_span_singleton_monomial_iff]
  simp_rw [single_add_single_le_fin2_01]

public section

variable {k : Type*} [Field k]

/-- In `k[x, y]`, `(x) ⊓ (y) = (x * y)`. -/
theorem coordAxes_inf_eq :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1} := by
  ext f
  rw [Ideal.mem_inf, mem_coordAxes_var_iff 0, mem_coordAxes_var_iff 1, mem_coordAxes_xy_iff]
  exact ⟨fun ⟨h0, h1⟩ m hm ↦ ⟨h0 m hm, h1 m hm⟩,
    fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩⟩

/-- In `k[x, y]`, `x + y ∈ S_{(x)}`. -/
theorem coordAxes_add_mem_regDenomSet_left :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  refine le_antisymm (fun f hf ↦ ?_)
    (fun f hf ↦ Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hf))
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_add] at hf
  have hx : f * X 0 ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} :=
    Ideal.mul_mem_left _ f (Ideal.subset_span rfl)
  have hy : X 1 * f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} := by
    rw [mul_comm]
    exact (Ideal.add_mem_iff_right _ hx).mp hf
  rw [mem_coordAxes_var_iff 0, support_X_mul] at hy
  rw [mem_coordAxes_var_iff 0]
  intro m hm
  have hm' := hy (Finsupp.single 1 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
  simpa using hm'

/-- In `k[x, y]`, `x + y ∈ S_{(y)}`. -/
theorem coordAxes_add_mem_regDenomSet_right :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
      regDenomSet (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  refine le_antisymm (fun f hf ↦ ?_)
    (fun f hf ↦ Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hf))
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_add] at hf
  have hy : f * X 1 ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} :=
    Ideal.mul_mem_left _ f (Ideal.subset_span rfl)
  have hx : X 0 * f ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} := by
    rw [mul_comm]
    exact (Ideal.add_mem_iff_left _ hy).mp hf
  rw [mem_coordAxes_var_iff 1, support_X_mul] at hx
  rw [mem_coordAxes_var_iff 1]
  intro m hm
  have hm' := hx (Finsupp.single 0 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
  simpa using hm'

/-- In `k[x, y]`, `x + y ∈ S_{(x)} ∩ S_{(y)}`. -/
theorem coordAxes_add_mem_regDenomSet_inter :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) : Set (MvPolynomial (Fin 2) k)) ∩
        regDenomSet (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) :=
  ⟨coordAxes_add_mem_regDenomSet_left, coordAxes_add_mem_regDenomSet_right⟩

/-- In `k[x, y]`, `x + y ∈ S_{(x) ⊓ (y)}`. -/
theorem coordAxes_add_mem_regDenomSet_inf :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) :=
  regDenomSet_inter_subset_regDenomSet_inf _ _ coordAxes_add_mem_regDenomSet_inter

/-- In `k[x, y]`, `x + y ∉ S_{(x) ⊔ (y)}`. -/
theorem coordAxes_add_notMem_regDenomSet_sup :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∉
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  intro hcol
  have h1col : (1 : MvPolynomial (Fin 2) k) ∈
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}).colon {X 0 + X 1} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
    exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  rw [hcol] at h1col
  have hsup : Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
      Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} =
      Ideal.span (X '' (Set.univ : Set (Fin 2)) : Set (MvPolynomial (Fin 2) k)) := by
    rw [← Ideal.span_union]
    congr 1
    ext p
    simp [Fin.exists_fin_two, or_comm, eq_comm]
  rw [hsup, MvPolynomial.mem_ideal_span_X_image] at h1col
  have h0supp : (0 : Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 2) k).support := by
    rw [support_one]
    exact Finset.mem_singleton_self 0
  obtain ⟨i, _, hi⟩ := h1col 0 h0supp
  simp at hi

/-- Strictness of the inclusion `S_{I ⊓ J} ∩ S_{I ⊔ J} ⊂ S_I ∩ S_J` witnessed by `I = (x)` and
`J = (y)` in `k[x, y]`. -/
theorem propChain_first_inclusion_ssubset :
    (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) : Set (MvPolynomial (Fin 2) k)) ∩
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) ⊂
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) : Set (MvPolynomial (Fin 2) k)) ∩
        regDenomSet (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) := by
  refine Set.ssubset_iff_of_subset
    (regDenomSet_inf_inter_regDenomSet_sup_subset _ _) |>.mpr ?_
  refine ⟨X 0 + X 1, coordAxes_add_mem_regDenomSet_inter, ?_⟩
  rintro ⟨_, hsup⟩
  exact coordAxes_add_notMem_regDenomSet_sup hsup

end

end CoordinateAxesExample

end Papers.arxiv_2608_21102
