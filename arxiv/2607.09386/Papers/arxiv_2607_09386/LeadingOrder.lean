/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Terpai, "A note on numerical symmetry
   of the product-zero variety", arXiv:2607.09386 (v1), https://arxiv.org/abs/2607.09386.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Leading-Order Equivalence, Generating Polynomials, and `Φ_L` (`arXiv:2607.09386`, Sec. 2)

This module formalizes the first part of Section 2 (`\label{sec:trunk}`) of Tamás Terpai's
*A note on numerical symmetry of the product-zero variety* (`symm.tex`, `arXiv:2607.09386v1`):

1. **Minimal-`y`-degree equivalence `~` on `ℤ[y][x]`**:
   - Coefficient nonnegativity predicates `HasNonnegCoeffs` and `BivarNonneg` (`ℤ_{≥ 0}[y][x]`),
   - Leading (minimal `y`-degree) equality `PolyLeadingEq` on `ℤ[y]` and `LeadingSim` (`~`) on
     `ℤ[y][x]`, with equivalence-relation and nonnegative-sum / product compatibility lemmas,
   - Trailing degree and trailing coefficient formulas for nonnegative sums `∑ p ∈ t, y^{w p}`.
2. **Rank sequences, codimension `δ`, and generating polynomial `F_d`**:
   - Admissible rank sequences `IsAdmissibleRankSeq d r` and finite subtype `AdmissibleRankSeq d`,
   - Ambient quiver space dimension `ambientDim d` and codimension formula
     `codimDelta d r = ∑ j : Fin n, (r j.castSucc - r j.succ) * (d j.succ - r j.succ)` with
     recursion `\eqref{eq:rec}` (`codimDelta_snoc`) and bound `codimDelta_le_ambientDim`,
   - Generating polynomial `genPoly d : Polynomial (ℤ[X])`, exact extraction of
     `(genPoly d).coeff 0` over `ZeroRankSeq d`, and its `natTrailingDegree` / `trailingCoeff`.
3. **Reduction operators `Φ_L`**:
   - The `ℤ[y]`-linear operator `phiOp L`,
   - Recursive factorization `genPoly_snoc : genPoly (Fin.snoc d d_n) = phiOp d_n (genPoly d)` and
     iterated composition `genPoly_eq_foldl_phiOp`,
   - Congruence `phiOp_leadingSim_of_nonneg` and large-`N` tail expansion `phiOp_X_pow_large`.

## Source correspondence

- `\label{eq:rec}`: `codimDelta_snoc`.
- Generating polynomial `F_{\vec d}` and `x^0`-coefficient interpretation (`symm.tex` lines 69–75):
  `genPoly`, `coeff_zero_genPoly`, `natTrailingDegree_coeff_zero_genPoly`,
  `trailingCoeff_coeff_zero_genPoly`.
- Operators `\Phi_{d_n}` and reduction `F_{\vec d} = \Phi_{d_n}(F_{\vec{d'}})` (`symm.tex` lines
  88–104): `phiOp`, `genPoly_snoc`, `genPoly_eq_foldl_phiOp`, `phiOp_leadingSim_of_nonneg`,
  `phiOp_X_pow_large`.

-/

@[expose] public section

namespace Papers.arxiv_2607_09386

open scoped BigOperators
open Polynomial

/-! ### Nonnegative polynomials and minimal `y`-degree equivalence `~` -/

section PolyOrder

/-- Predicate asserting a polynomial `p : ℤ[X]` has nonnegative coefficients (`∈ ℤ_{≥ 0}[y]`). -/
def HasNonnegCoeffs (p : ℤ[X]) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

/-- Predicate asserting a bivariate polynomial `f : (ℤ[X])[X]` (`ℤ[y][x]`) lies in
`ℤ_{≥ 0}[y][x]`. -/
def BivarNonneg (f : Polynomial (ℤ[X])) : Prop :=
  ∀ i : ℕ, HasNonnegCoeffs (f.coeff i)

/-- Minimal `y`-degree and leading (lowest-`y`-degree) coefficient match for two `ℤ[y]`
polynomials: either both are `0`, or both are nonzero with equal `natTrailingDegree` and equal
`trailingCoeff`. -/
def PolyLeadingEq (p q : ℤ[X]) : Prop :=
  (p = 0 ∧ q = 0) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ p.natTrailingDegree = q.natTrailingDegree ∧
    p.trailingCoeff = q.trailingCoeff)

/-- Equivalence relation `f ~ g` on `ℤ[y][x]` (`Polynomial (Polynomial ℤ)`): every `x^i`-coefficient
has the same minimal `y`-degree monomial (or both vanish). -/
def LeadingSim (f g : Polynomial (ℤ[X])) : Prop :=
  ∀ i : ℕ, PolyLeadingEq (f.coeff i) (g.coeff i)

theorem hasNonnegCoeffs_def {p : ℤ[X]} :
    HasNonnegCoeffs p ↔ ∀ k : ℕ, 0 ≤ p.coeff k :=
  Iff.rfl

theorem bivarNonneg_def {f : Polynomial (ℤ[X])} :
    BivarNonneg f ↔ ∀ i : ℕ, HasNonnegCoeffs (f.coeff i) :=
  Iff.rfl

theorem polyLeadingEq_def (p q : ℤ[X]) :
    PolyLeadingEq p q ↔
      (p = 0 ∧ q = 0) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ p.natTrailingDegree = q.natTrailingDegree ∧
        p.trailingCoeff = q.trailingCoeff) :=
  Iff.rfl

theorem leadingSim_def (f g : Polynomial (ℤ[X])) :
    LeadingSim f g ↔ ∀ i : ℕ, PolyLeadingEq (f.coeff i) (g.coeff i) :=
  Iff.rfl

/-- Reflexivity of `PolyLeadingEq`. -/
@[refl]
theorem polyLeadingEq_refl (p : ℤ[X]) : PolyLeadingEq p p := by
  by_cases hp : p = 0
  · exact Or.inl ⟨hp, hp⟩
  · exact Or.inr ⟨hp, hp, rfl, rfl⟩

/-- Symmetry of `PolyLeadingEq`. -/
theorem polyLeadingEq_symm {p q : ℤ[X]} (h : PolyLeadingEq p q) : PolyLeadingEq q p := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq, hdeg, hcoeff⟩
  · exact Or.inl ⟨hq, hp⟩
  · exact Or.inr ⟨hq, hp, hdeg.symm, hcoeff.symm⟩

/-- Transitivity of `PolyLeadingEq`. -/
theorem polyLeadingEq_trans {p q r : ℤ[X]} (hpq : PolyLeadingEq p q) (hqr : PolyLeadingEq q r) :
    PolyLeadingEq p r := by
  rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq, hdeg1, hcoeff1⟩ <;>
    rcases hqr with ⟨hq', hr⟩ | ⟨hq', hr, hdeg2, hcoeff2⟩
  · exact Or.inl ⟨hp, hr⟩
  · exact absurd hq hq'
  · exact absurd hq' hq
  · exact Or.inr ⟨hp, hr, hdeg1.trans hdeg2, hcoeff1.trans hcoeff2⟩

/-- Reflexivity of `LeadingSim`. -/
@[refl]
theorem leadingSim_refl (f : Polynomial (ℤ[X])) : LeadingSim f f :=
  fun i ↦ polyLeadingEq_refl (f.coeff i)

/-- Symmetry of `LeadingSim`. -/
theorem leadingSim_symm {f g : Polynomial (ℤ[X])} (h : LeadingSim f g) : LeadingSim g f :=
  fun i ↦ polyLeadingEq_symm (h i)

/-- Transitivity of `LeadingSim`. -/
theorem leadingSim_trans {f g h : Polynomial (ℤ[X])} (hfg : LeadingSim f g)
    (hgh : LeadingSim g h) : LeadingSim f h :=
  fun i ↦ polyLeadingEq_trans (hfg i) (hgh i)

/-- Two `PolyLeadingEq`-equivalent polynomials vanish simultaneously. -/
theorem polyLeadingEq_zero_iff {p q : ℤ[X]} (h : PolyLeadingEq p q) : p = 0 ↔ q = 0 := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq, _⟩
  · simp [hp, hq]
  · simp [hp, hq]

/-- The zero polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_zero : HasNonnegCoeffs 0 := fun _ ↦ le_rfl

/-- Every monomial `y^k` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_X_pow (k : ℕ) : HasNonnegCoeffs ((X : ℤ[X]) ^ k) := fun m ↦ by
  rw [coeff_X_pow]
  split_ifs <;> decide

/-- Addition preserves `HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_add {p q : ℤ[X]} (hp : HasNonnegCoeffs p) (hq : HasNonnegCoeffs q) :
    HasNonnegCoeffs (p + q) := fun k ↦ by
  rw [coeff_add]
  exact add_nonneg (hp k) (hq k)

/-- Finite sums preserve `HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, HasNonnegCoeffs (f i)) : HasNonnegCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasNonnegCoeffs_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasNonnegCoeffs_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Multiplication preserves `HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_mul {p q : ℤ[X]} (hp : HasNonnegCoeffs p) (hq : HasNonnegCoeffs q) :
    HasNonnegCoeffs (p * q) := fun k ↦ by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ⟨a, b⟩ _ ↦ mul_nonneg (hp a) (hq b)

/-- The zero bivariate polynomial lies in `ℤ_{≥ 0}[y][x]`. -/
theorem bivarNonneg_zero : BivarNonneg 0 := fun _ ↦ by
  rw [coeff_zero]
  exact hasNonnegCoeffs_zero

/-- Addition preserves `BivarNonneg`. -/
theorem bivarNonneg_add {f g : Polynomial (ℤ[X])} (hf : BivarNonneg f) (hg : BivarNonneg g) :
    BivarNonneg (f + g) := fun i ↦ by
  rw [coeff_add]
  exact hasNonnegCoeffs_add (hf i) (hg i)

/-- Constant bivariate polynomials with nonnegative coefficients satisfy `BivarNonneg`. -/
theorem bivarNonneg_C {p : ℤ[X]} (hp : HasNonnegCoeffs p) : BivarNonneg (C p) := fun i ↦ by
  rw [coeff_C]
  split_ifs
  · exact hp
  · exact hasNonnegCoeffs_zero

/-- Monomials in `x` with nonnegative `y`-polynomial coefficients satisfy `BivarNonneg`. -/
theorem bivarNonneg_monomial {i : ℕ} {p : ℤ[X]} (hp : HasNonnegCoeffs p) :
    BivarNonneg (monomial i p) := fun k ↦ by
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact hp
  · exact hasNonnegCoeffs_zero

/-- Finite sums preserve `BivarNonneg`. -/
theorem bivarNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ℤ[X]))
    (hf : ∀ a ∈ s, BivarNonneg (f a)) : BivarNonneg (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using bivarNonneg_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bivarNonneg_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Addition respects `PolyLeadingEq` on polynomials with nonnegative coefficients. -/
theorem polyLeadingEq_add_of_nonneg {p₁ q₁ p₂ q₂ : ℤ[X]}
    (hp₁ : HasNonnegCoeffs p₁) (hq₁ : HasNonnegCoeffs q₁)
    (hp₂ : HasNonnegCoeffs p₂) (hq₂ : HasNonnegCoeffs q₂)
    (h1 : PolyLeadingEq p₁ q₁) (h2 : PolyLeadingEq p₂ q₂) :
    PolyLeadingEq (p₁ + p₂) (q₁ + q₂) := by
  have add_eq_zero_iff (a b : ℤ[X]) (ha : HasNonnegCoeffs a) (hb : HasNonnegCoeffs b) :
      a + b = 0 ↔ a = 0 ∧ b = 0 := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩
    · ext k
      have hk := congrArg (fun p : ℤ[X] ↦ p.coeff k) h
      rw [coeff_add, coeff_zero] at hk
      have h1' := ha k; have h2' := hb k; simp only [coeff_zero]; omega
    · ext k
      have hk := congrArg (fun p : ℤ[X] ↦ p.coeff k) h
      rw [coeff_add, coeff_zero] at hk
      have h1' := ha k; have h2' := hb k; simp only [coeff_zero]; omega
  have trailing_add_helper (a b : ℤ[X]) (ha : HasNonnegCoeffs a) (hb : HasNonnegCoeffs b)
      (hab : a + b ≠ 0) :
      (a + b).natTrailingDegree =
        min (if a = 0 then (a + b).natTrailingDegree else a.natTrailingDegree)
          (if b = 0 then (a + b).natTrailingDegree else b.natTrailingDegree) ∧
        (a + b).trailingCoeff =
          (if a ≠ 0 ∧ a.natTrailingDegree = (a + b).natTrailingDegree
            then a.trailingCoeff else 0) +
          (if b ≠ 0 ∧ b.natTrailingDegree = (a + b).natTrailingDegree
            then b.trailingCoeff else 0) := by
    by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_add, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      have hb0 : b ≠ 0 := by simpa using hab
      simp [hb0]
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [add_zero, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
        simp [ha0]
      · have hmin_le : min a.natTrailingDegree b.natTrailingDegree ≤ (a + b).natTrailingDegree := by
          refine le_natTrailingDegree hab fun m hm ↦ ?_
          rw [lt_min_iff] at hm
          rw [coeff_add, coeff_eq_zero_of_lt_natTrailingDegree hm.1,
            coeff_eq_zero_of_lt_natTrailingDegree hm.2, add_zero]
        have hpos_le : (a + b).natTrailingDegree ≤ min a.natTrailingDegree b.natTrailingDegree := by
          refine le_min ?_ ?_
          · refine natTrailingDegree_le_of_ne_zero ?_
            rw [coeff_add]
            have hca : 0 < a.coeff a.natTrailingDegree := by
              have hle := ha a.natTrailingDegree
              have hne := coeff_natTrailingDegree_ne_zero.2 ha0
              omega
            have hcb : 0 ≤ b.coeff a.natTrailingDegree := hb _
            omega
          · refine natTrailingDegree_le_of_ne_zero ?_
            rw [coeff_add]
            have hcb : 0 < b.coeff b.natTrailingDegree := by
              have hle := hb b.natTrailingDegree
              have hne := coeff_natTrailingDegree_ne_zero.2 hb0
              omega
            have hca : 0 ≤ a.coeff b.natTrailingDegree := ha _
            omega
        have hdeg : (a + b).natTrailingDegree = min a.natTrailingDegree b.natTrailingDegree :=
          le_antisymm hpos_le hmin_le
        refine ⟨by simp [ha0, hb0, hdeg], ?_⟩
        rw [trailingCoeff, coeff_add, hdeg]
        rcases lt_trichotomy a.natTrailingDegree b.natTrailingDegree with hlt | heq | hgt
        · have hmin : min a.natTrailingDegree b.natTrailingDegree = a.natTrailingDegree :=
            min_eq_left hlt.le
          rw [hmin, coeff_eq_zero_of_lt_natTrailingDegree hlt, add_zero]
          simp [ha0, hb0, hlt.ne', trailingCoeff]
        · have hmin : min a.natTrailingDegree b.natTrailingDegree = a.natTrailingDegree :=
            min_eq_left heq.le
          rw [hmin]
          simp [ha0, hb0, heq, trailingCoeff]
        · have hmin : min a.natTrailingDegree b.natTrailingDegree = b.natTrailingDegree :=
            min_eq_right hgt.le
          rw [hmin, coeff_eq_zero_of_lt_natTrailingDegree hgt, zero_add]
          simp [ha0, hb0, hgt.ne', trailingCoeff]
  by_cases hp12 : p₁ + p₂ = 0
  · have ⟨hp10, hp20⟩ := (add_eq_zero_iff p₁ p₂ hp₁ hp₂).1 hp12
    have hq10 : q₁ = 0 := (polyLeadingEq_zero_iff h1).1 hp10
    have hq20 : q₂ = 0 := (polyLeadingEq_zero_iff h2).1 hp20
    exact Or.inl ⟨hp12, by simp [hq10, hq20]⟩
  · have hq12 : q₁ + q₂ ≠ 0 := by
      intro hq0
      have ⟨hq10, hq20⟩ := (add_eq_zero_iff q₁ q₂ hq₁ hq₂).1 hq0
      have hp10 : p₁ = 0 := (polyLeadingEq_zero_iff h1).2 hq10
      have hp20 : p₂ = 0 := (polyLeadingEq_zero_iff h2).2 hq20
      exact hp12 (by simp [hp10, hp20])
    have ht1 := trailing_add_helper p₁ p₂ hp₁ hp₂ hp12
    have ht2 := trailing_add_helper q₁ q₂ hq₁ hq₂ hq12
    rcases h1 with ⟨hp10, hq10⟩ | ⟨hp10, hq10, hd1, hc1⟩ <;>
      rcases h2 with ⟨hp20, hq20⟩ | ⟨hp20, hq20, hd2, hc2⟩
    · exact absurd (by simp [hp10, hp20]) hp12
    · subst hp10 hq10
      simp only [zero_add] at *
      exact Or.inr ⟨hp20, hq20, hd2, hc2⟩
    · subst hp20 hq20
      simp only [add_zero] at *
      exact Or.inr ⟨hp10, hq10, hd1, hc1⟩
    · have hp_deg :
          (p₁ + p₂).natTrailingDegree = min p₁.natTrailingDegree p₂.natTrailingDegree := by
        simpa [hp10, hp20] using ht1.1
      have hq_deg :
          (q₁ + q₂).natTrailingDegree = min q₁.natTrailingDegree q₂.natTrailingDegree := by
        simpa [hq10, hq20] using ht2.1
      have hdeg_eq : (p₁ + p₂).natTrailingDegree = (q₁ + q₂).natTrailingDegree := by
        rw [hp_deg, hq_deg, hd1, hd2]
      refine Or.inr ⟨hp12, hq12, hdeg_eq, ?_⟩
      rw [ht1.2, ht2.2, hdeg_eq, hd1, hd2, hc1, hc2]
      simp [hp10, hq10, hp20, hq20]

/-- Addition respects `LeadingSim` on `ℤ_{≥ 0}[y][x]`. -/
theorem leadingSim_add_of_nonneg {f₁ g₁ f₂ g₂ : Polynomial (ℤ[X])}
    (hf₁ : BivarNonneg f₁) (hg₁ : BivarNonneg g₁)
    (hf₂ : BivarNonneg f₂) (hg₂ : BivarNonneg g₂)
    (h1 : LeadingSim f₁ g₁) (h2 : LeadingSim f₂ g₂) : LeadingSim (f₁ + f₂) (g₁ + g₂) := by
  intro i
  rw [coeff_add, coeff_add]
  exact polyLeadingEq_add_of_nonneg (hf₁ i) (hg₁ i) (hf₂ i) (hg₂ i) (h1 i) (h2 i)

/-- Finite sums respect `PolyLeadingEq` on polynomials with nonnegative coefficients. -/
theorem polyLeadingEq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X])
    (hf : ∀ a ∈ s, HasNonnegCoeffs (f a)) (hg : ∀ a ∈ s, HasNonnegCoeffs (g a))
    (hfg : ∀ a ∈ s, PolyLeadingEq (f a) (g a)) :
    PolyLeadingEq (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyLeadingEq_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact polyLeadingEq_add_of_nonneg
      (hf a (Finset.mem_insert_self a s))
      (hg a (Finset.mem_insert_self a s))
      (hasNonnegCoeffs_sum s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (hasNonnegCoeffs_sum s g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
      (hfg a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))

/-- Multiplication respects `PolyLeadingEq` on `ℤ[y]`. -/
theorem polyLeadingEq_mul {p₁ q₁ p₂ q₂ : ℤ[X]}
    (h1 : PolyLeadingEq p₁ q₁) (h2 : PolyLeadingEq p₂ q₂) :
    PolyLeadingEq (p₁ * p₂) (q₁ * q₂) := by
  rcases h1 with ⟨hp1, hq1⟩ | ⟨hp1, hq1, hd1, hc1⟩
  · subst hp1 hq1; simp [polyLeadingEq_refl]
  rcases h2 with ⟨hp2, hq2⟩ | ⟨hp2, hq2, hd2, hc2⟩
  · subst hp2 hq2; simp [polyLeadingEq_refl]
  have hp12 : p₁ * p₂ ≠ 0 := mul_ne_zero hp1 hp2
  have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq1 hq2
  refine Or.inr ⟨hp12, hq12, ?_, ?_⟩
  · rw [natTrailingDegree_mul hp1 hp2, natTrailingDegree_mul hq1 hq2, hd1, hd2]
  · rw [trailingCoeff, natTrailingDegree_mul hp1 hp2]
    conv_rhs => rw [trailingCoeff, natTrailingDegree_mul hq1 hq2]
    rw [coeff_mul_natTrailingDegree_add_natTrailingDegree,
      coeff_mul_natTrailingDegree_add_natTrailingDegree, hc1, hc2]

/-- Finite sums respect `LeadingSim` on `ℤ_{≥ 0}[y][x]`. -/
theorem leadingSim_sum_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → Polynomial (ℤ[X]))
    (hf : ∀ a ∈ s, BivarNonneg (f a)) (hg : ∀ a ∈ s, BivarNonneg (g a))
    (hfg : ∀ a ∈ s, LeadingSim (f a) (g a)) :
    LeadingSim (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  intro i
  simp only [finsetSum_coeff]
  exact polyLeadingEq_sum_of_nonneg s (fun a ↦ (f a).coeff i) (fun a ↦ (g a).coeff i)
    (fun a ha ↦ hf a ha i) (fun a ha ↦ hg a ha i) (fun a ha ↦ hfg a ha i)

/-- Multiplying on the left by `y^m` preserves `PolyLeadingEq`. -/
theorem polyLeadingEq_X_pow_mul {m : ℕ} {p q : ℤ[X]} (h : PolyLeadingEq p q) :
    PolyLeadingEq ((X : ℤ[X]) ^ m * p) ((X : ℤ[X]) ^ m * q) :=
  polyLeadingEq_mul (polyLeadingEq_refl _) h

/-- Adding a strictly higher-order `y`-polynomial preserves `PolyLeadingEq`. -/
theorem polyLeadingEq_self_add_of_natTrailingDegree_lt {p r : ℤ[X]} (hp : p ≠ 0)
    (hr : r = 0 ∨ p.natTrailingDegree < r.natTrailingDegree) :
    PolyLeadingEq p (p + r) := by
  rcases hr with rfl | hlt
  · rw [add_zero]
  · have hr_lt : ∀ m ≤ p.natTrailingDegree, r.coeff m = 0 :=
      fun m hm ↦ coeff_eq_zero_of_lt_natTrailingDegree (lt_of_le_of_lt hm hlt)
    have hpr0 : p + r ≠ 0 := by
      intro h0
      have hk := congrArg (fun q : ℤ[X] ↦ q.coeff p.natTrailingDegree) h0
      rw [coeff_add, hr_lt _ le_rfl, add_zero, coeff_zero] at hk
      exact coeff_natTrailingDegree_ne_zero.2 hp hk
    have hdeg : (p + r).natTrailingDegree = p.natTrailingDegree := by
      refine le_antisymm ?_ ?_
      · refine natTrailingDegree_le_of_ne_zero ?_
        rw [coeff_add, hr_lt _ le_rfl, add_zero]
        exact coeff_natTrailingDegree_ne_zero.2 hp
      · refine le_natTrailingDegree hpr0 fun m hm ↦ ?_
        rw [coeff_add, coeff_eq_zero_of_lt_natTrailingDegree hm,
          coeff_eq_zero_of_lt_natTrailingDegree (hm.trans hlt), add_zero]
    refine Or.inr ⟨hp, hpr0, hdeg.symm, ?_⟩
    rw [trailingCoeff, trailingCoeff, hdeg, coeff_add, hr_lt _ le_rfl, add_zero]

/-- Coefficient formula for a finite sum of `y^{w p}` terms. -/
private lemma coeff_sum_X_pow {α : Type*} (t : Finset α) (w : α → ℕ) (k : ℕ) :
    (∑ p ∈ t, (X : ℤ[X]) ^ w p).coeff k = ((t.filter (fun p ↦ w p = k)).card : ℤ) := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- A nonempty finite sum of monomials `y^{w p}` is nonzero. -/
private lemma sum_X_pow_ne_zero {α : Type*} (t : Finset α) (ht : t.Nonempty) (w : α → ℕ) :
    (∑ p ∈ t, (X : ℤ[X]) ^ w p) ≠ 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := ht
  intro h0
  have hc := coeff_sum_X_pow t w (w p₀)
  rw [h0, coeff_zero] at hc
  have hpos : 0 < (t.filter (fun p ↦ w p = w p₀)).card :=
    Finset.card_pos.2 ⟨p₀, Finset.mem_filter.2 ⟨hp₀, rfl⟩⟩
  omega

/-- Minimal `y`-degree of a nonempty finite sum of monomials `y^{w p}`. -/
private lemma natTrailingDegree_sum_X_pow {α : Type*} (t : Finset α) (ht : t.Nonempty) (w : α → ℕ)
    (p₀ : α) (hp₀ : p₀ ∈ t) (hp₀_min : ∀ q ∈ t, w p₀ ≤ w q) :
    (∑ p ∈ t, (X : ℤ[X]) ^ w p).natTrailingDegree = w p₀ := by
  classical
  have hne0 := sum_X_pow_ne_zero t ht w
  refine le_antisymm ?_ ?_
  · refine natTrailingDegree_le_of_ne_zero ?_
    rw [coeff_sum_X_pow]
    have hpos : 0 < (t.filter (fun p ↦ w p = w p₀)).card :=
      Finset.card_pos.2 ⟨p₀, Finset.mem_filter.2 ⟨hp₀, rfl⟩⟩
    omega
  · refine le_natTrailingDegree hne0 fun k hk ↦ ?_
    rw [coeff_sum_X_pow]
    have hfilt : t.filter (fun p ↦ w p = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hwp
      have := hp₀_min p hp
      omega
    simp [hfilt]

/-- Trailing coefficient of a nonempty finite sum of monomials `y^{w p}` equals the number of
minimizers. -/
private lemma trailingCoeff_sum_X_pow {α : Type*} (t : Finset α) (ht : t.Nonempty)
    (w : α → ℕ) (p₀ : α) (hp₀ : p₀ ∈ t) (hp₀_min : ∀ q ∈ t, w p₀ ≤ w q) :
    (∑ p ∈ t, (X : ℤ[X]) ^ w p).trailingCoeff =
      (((t.filter (fun p ↦ w p = w p₀)).card : ℕ) : ℤ) := by
  classical
  rw [trailingCoeff, natTrailingDegree_sum_X_pow t ht w p₀ hp₀ hp₀_min, coeff_sum_X_pow]

/-- Two nonempty finite sums of monomials `y^{f p}` and `y^{g p}` satisfy `PolyLeadingEq` when
their minimal exponents agree and their sets of minimizers are in bijection. -/
theorem polyLeadingEq_sum_X_pow_iff {α : Type*} (s₁ s₂ : Finset α)
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (f : α → ℕ) (g : α → ℕ)
    (hmin : ∃ p₁ ∈ s₁, ∃ p₂ ∈ s₂, f p₁ = g p₂ ∧ (∀ q₁ ∈ s₁, f p₁ ≤ f q₁) ∧
      (∀ q₂ ∈ s₂, g p₂ ≤ g q₂))
    (hbij : ∃ _ : {p : α // p ∈ s₁ ∧ ∀ q ∈ s₁, f p ≤ f q} ≃
      {p : α // p ∈ s₂ ∧ ∀ q ∈ s₂, g p ≤ g q}, True) :
    PolyLeadingEq (∑ p ∈ s₁, (X : ℤ[X]) ^ f p) (∑ p ∈ s₂, (X : ℤ[X]) ^ g p) := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, hfeq, hmin₁, hmin₂⟩ := hmin
  obtain ⟨e, -⟩ := hbij
  refine Or.inr ⟨sum_X_pow_ne_zero s₁ hs₁ f, sum_X_pow_ne_zero s₂ hs₂ g, ?_, ?_⟩
  · rw [natTrailingDegree_sum_X_pow s₁ hs₁ f p₁ hp₁ hmin₁,
      natTrailingDegree_sum_X_pow s₂ hs₂ g p₂ hp₂ hmin₂, hfeq]
  · rw [trailingCoeff_sum_X_pow s₁ hs₁ f p₁ hp₁ hmin₁,
      trailingCoeff_sum_X_pow s₂ hs₂ g p₂ hp₂ hmin₂]
    congr 1
    have hc1 : s₁.filter (fun p ↦ f p = f p₁) = s₁.filter (fun p ↦ ∀ q ∈ s₁, f p ≤ f q) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right fun hp ↦ ⟨fun h q hq ↦ h.symm ▸ hmin₁ q hq,
        fun h ↦ le_antisymm (h p₁ hp₁) (hmin₁ p hp)⟩
    have hc2 : s₂.filter (fun p ↦ g p = g p₂) = s₂.filter (fun p ↦ ∀ q ∈ s₂, g p ≤ g q) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right fun hp ↦ ⟨fun h q hq ↦ h.symm ▸ hmin₂ q hq,
        fun h ↦ le_antisymm (h p₂ hp₂) (hmin₂ p hp)⟩
    rw [hc1, hc2, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.trans
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.1 x.2).1, (Finset.mem_filter.1 x.2).2⟩,
       fun x ↦ ⟨x.1, Finset.mem_filter.2 x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
      (e.trans
      ⟨fun x ↦ ⟨x.1, Finset.mem_filter.2 x.2⟩,
       fun x ↦ ⟨x.1, (Finset.mem_filter.1 x.2).1, (Finset.mem_filter.1 x.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩))

end PolyOrder

/-! ### Rank sequences, codimension `δ`, generating polynomial `F`, and operators `Φ_L` -/

section RankSequences

/-- Admissible rank sequences `(r_0, ..., r_n)` for a dimension vector `d = (d_0, ..., d_n)`:
`r_0 = d_0`, `r` is antitone (`r_0 ≥ r_1 ≥ ... ≥ r_n`), and `r_j ≤ d_j` for all `j`. -/
def IsAdmissibleRankSeq {n : ℕ} (d r : Fin (n + 1) → ℕ) : Prop :=
  r 0 = d 0 ∧ Antitone r ∧ ∀ j : Fin (n + 1), r j ≤ d j

@[simp]
theorem isAdmissibleRankSeq_iff {n : ℕ} (d r : Fin (n + 1) → ℕ) :
    IsAdmissibleRankSeq d r ↔ r 0 = d 0 ∧ Antitone r ∧ ∀ j : Fin (n + 1), r j ≤ d j :=
  Iff.rfl

/-- On a 1-vertex quiver (`n = 0`), admissibility uniquely forces `r = d`. -/
theorem isAdmissibleRankSeq_zero_iff (d r : Fin 1 → ℕ) :
    IsAdmissibleRankSeq d r ↔ r = d := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl := Fin.eq_zero i
    exact h.1
  · subst h
    exact ⟨rfl, fun i j _ ↦ by
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      exact le_rfl, fun _ ↦ le_rfl⟩

/-- Finitary subtype of admissible rank sequences bounded entrywise by `d`, with `Fintype` instance
via embedding into `Π j, Fin (d j + 1)`. -/
def AdmissibleRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) : Type :=
  { r : Fin (n + 1) → ℕ // IsAdmissibleRankSeq d r }

instance instDecidablePredIsAdmissibleRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) :
    DecidablePred (IsAdmissibleRankSeq d) := fun r ↦
  inferInstanceAs (Decidable (r 0 = d 0 ∧ Antitone r ∧ ∀ j : Fin (n + 1), r j ≤ d j))

instance instFiniteAdmissibleRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Finite (AdmissibleRankSeq d) := by
  refine Finite.of_injective
    (fun (r : AdmissibleRankSeq d) (j : Fin (n + 1)) ↦
      (⟨r.1 j, Nat.lt_succ_of_le (r.2.2.2 j)⟩ : Fin (d j + 1))) ?_
  intro a b hab
  refine Subtype.ext (funext fun j ↦ ?_)
  exact Fin.ext_iff.1 (congrFun hab j)

noncomputable instance instFintypeAdmissibleRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Fintype (AdmissibleRankSeq d) :=
  Fintype.ofFinite _

/-- Admissibility of an extended rank sequence `Fin.snoc r' rn1` for `Fin.snoc d dn1`. -/
theorem isAdmissibleRankSeq_snoc_iff {n : ℕ} (d : Fin (n + 1) → ℕ) (dn1 : ℕ)
    (r' : Fin (n + 1) → ℕ) (rn1 : ℕ) :
    IsAdmissibleRankSeq (Fin.snoc d dn1) (Fin.snoc r' rn1) ↔
      IsAdmissibleRankSeq d r' ∧ rn1 ≤ r' (Fin.last n) ∧ rn1 ≤ dn1 := by
  constructor
  · rintro ⟨h0, hanti, hle⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [Fin.snoc_castSucc] using h0
    · intro i j hij
      have := hanti (Fin.castSucc_le_castSucc_iff.2 hij)
      simpa only [Fin.snoc_castSucc] using this
    · intro j
      simpa only [Fin.snoc_castSucc] using hle j.castSucc
    · have h1 := hanti (Fin.le_last (Fin.last n).castSucc)
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h1
    · simpa only [Fin.snoc_last] using hle (Fin.last (n + 1))
  · rintro ⟨⟨h0, hanti, hle⟩, hr_le, hd_le⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Fin.snoc_castSucc] using h0
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        obtain rfl : j = Fin.last (n + 1) := le_antisymm (Fin.le_last j) hij
        exact le_rfl
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
            le_trans hr_le (hanti (Fin.le_last i'))
        | cast j' =>
          have hij' : i' ≤ j' := Fin.castSucc_le_castSucc_iff.1 hij
          simpa only [Fin.snoc_castSucc] using hanti hij'
    · intro j
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hd_le
      | cast j' => simpa only [Fin.snoc_castSucc] using hle j'

/-- Ambient dimension `∑_{j=1}^n d_{j-1} d_j` of the quiver representation space `H_d`. -/
def ambientDim {n : ℕ} (d : Fin (n + 1) → ℕ) : ℕ :=
  ∑ j : Fin n, d j.castSucc * d j.succ

/-- Unfolding lemma for `ambientDim`. -/
theorem ambientDim_def {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ambientDim d = ∑ j : Fin n, d j.castSucc * d j.succ :=
  rfl

@[simp]
theorem ambientDim_zero (d : Fin 1 → ℕ) : ambientDim d = 0 := by
  simp [ambientDim]

/-- Reversing the dimension vector preserves `ambientDim d`. -/
theorem ambientDim_rev {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ambientDim (d ∘ Fin.rev) = ambientDim d := by
  rw [ambientDim, ambientDim]
  refine Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
  have h1 : j.castSucc.rev = j.rev.succ := by
    ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  have h2 : j.succ.rev = j.rev.castSucc := by
    ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  simp only [Function.comp_apply, Equiv.coe_fn_mk, h1, h2, mul_comm]

/-- Codimension formula `δ(d, r) = ∑_{j=1}^n (r_{j-1} - r_j) * (d_j - r_j)`. -/
def codimDelta {n : ℕ} (d r : Fin (n + 1) → ℕ) : ℕ :=
  ∑ j : Fin n, (r j.castSucc - r j.succ) * (d j.succ - r j.succ)

/-- Unfolding lemma for `codimDelta`. -/
theorem codimDelta_def {n : ℕ} (d r : Fin (n + 1) → ℕ) :
    codimDelta d r = ∑ j : Fin n, (r j.castSucc - r j.succ) * (d j.succ - r j.succ) :=
  rfl

@[simp]
theorem codimDelta_zero (d r : Fin 1 → ℕ) : codimDelta d r = 0 := by
  simp [codimDelta]

/-- For every admissible rank sequence `r`, `codimDelta d r ≤ ambientDim d`. -/
theorem codimDelta_le_ambientDim {n : ℕ} {d r : Fin (n + 1) → ℕ}
    (hr : IsAdmissibleRankSeq d r) : codimDelta d r ≤ ambientDim d := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (hr.2.2 j.castSucc)) (Nat.sub_le _ _)

/-- Recursive formula `\eqref{eq:rec}`: `δ(d', r') + (r_{n-1} - r_n) * (d_n - r_n)`. -/
theorem codimDelta_snoc {n : ℕ} (d : Fin (n + 1) → ℕ) (dn1 : ℕ)
    (r : Fin (n + 1) → ℕ) (rn1 : ℕ) :
    codimDelta (Fin.snoc d dn1) (Fin.snoc r rn1) =
      codimDelta d r + (r (Fin.last n) - rn1) * (dn1 - rn1) := by
  simp only [codimDelta, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcs : (j.castSucc : Fin (n + 1)).castSucc = (j.castSucc).castSucc := rfl
    have hsucc_cs : (j.castSucc.succ : Fin (n + 2)) = (j.succ).castSucc := by
      ext; simp [Fin.val_castSucc, Fin.val_succ]
    rw [hcs, Fin.snoc_castSucc, hsucc_cs, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have hlast_cs : (Fin.last n : Fin (n + 1)).castSucc = (Fin.last n).castSucc := rfl
    have hlast_succ : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := by
      ext; simp
    rw [hlast_cs, Fin.snoc_castSucc, hlast_succ, Fin.snoc_last, Fin.snoc_last]

/-- Equivalence between `AdmissibleRankSeq (Fin.snoc d dn1)` and pairs
`(r' : AdmissibleRankSeq d, r_n ≤ min (r' (Fin.last n)) dn1)`. -/
noncomputable def admissibleRankSeqSnocEquiv {n : ℕ} (d : Fin (n + 1) → ℕ) (dn1 : ℕ) :
    AdmissibleRankSeq (Fin.snoc d dn1) ≃
      Σ r' : AdmissibleRankSeq d, Fin (min (r'.1 (Fin.last n)) dn1 + 1) where
  toFun r :=
    have hsnoc : r.1 = Fin.snoc (Fin.init r.1) (r.1 (Fin.last (n + 1))) :=
      (Fin.snoc_init_self r.1).symm
    have hcond := (isAdmissibleRankSeq_snoc_iff d dn1 (Fin.init r.1)
      (r.1 (Fin.last (n + 1)))).1 (hsnoc ▸ r.2)
    ⟨⟨Fin.init r.1, hcond.1⟩, ⟨r.1 (Fin.last (n + 1)), by
      change r.1 (Fin.last (n + 1)) < min ((Fin.init r.1) (Fin.last n)) dn1 + 1
      omega⟩⟩
  invFun p :=
    ⟨Fin.snoc p.1.1 p.2.1,
      (isAdmissibleRankSeq_snoc_iff d dn1 p.1.1 p.2.1).2
        ⟨p.1.2, by omega, by omega⟩⟩
  left_inv r := Subtype.ext <| by
    funext j
    simp [Fin.snoc_init_self]
  right_inv p := by
    rcases p with ⟨r', y⟩
    refine Sigma.ext (Subtype.ext ?_) ?_
    · funext j; simp [Fin.init_snoc]
    · simp only [Fin.snoc_last]
      exact Fin.heq_ext_iff (by simp [Fin.init_snoc]) |>.2 rfl

/-- Admissible rank sequences ending at `r_n = 0`. -/
def ZeroRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) : Type :=
  { r : AdmissibleRankSeq d // r.1 (Fin.last n) = 0 }

noncomputable instance instFintypeZeroRankSeq {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Fintype (ZeroRankSeq d) := by
  classical
  exact Subtype.fintype _

/-- `ZeroRankSeq d` is nonempty if and only if `1 ≤ n` or `d 0 = 0`. -/
theorem nonempty_zeroRankSeq_iff {n : ℕ} (d : Fin (n + 1) → ℕ) :
    Nonempty (ZeroRankSeq d) ↔ 1 ≤ n ∨ d 0 = 0 := by
  constructor
  · rintro ⟨⟨⟨r, hr⟩, hrn⟩⟩
    cases n with
    | zero =>
      right
      rw [← hr.1]
      exact hrn
    | succ m =>
      left
      omega
  · intro h
    let r : Fin (n + 1) → ℕ := fun j ↦ if j = 0 then d 0 else 0
    have hr : IsAdmissibleRankSeq d r := by
      refine ⟨by simp [r], ?_, fun j ↦ ?_⟩
      · intro a b hab
        dsimp only [r]
        split_ifs with hb0 ha0
        · exact le_rfl
        · exact absurd (le_antisymm (hb0 ▸ hab) (Fin.zero_le a)) ha0
        · exact Nat.zero_le _
        · exact le_rfl
      · dsimp only [r]
        split_ifs with hj0
        · rw [hj0]
        · exact Nat.zero_le _
    have hrn : r (Fin.last n) = 0 := by
      dsimp only [r]
      split_ifs with h0
      · have hn0 : n = 0 := by simpa [Fin.ext_iff] using h0
        rcases h with hn | hd0
        · omega
        · exact hd0
      · rfl
    exact ⟨⟨⟨r, hr⟩, hrn⟩⟩

/-- Clean unconditional construction when `1 ≤ n ∨ d 0 = 0` gives nonempty `ZeroRankSeq d`. -/
theorem nonempty_zeroRankSeq_of_one_le {n : ℕ} (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ) :
    Nonempty (ZeroRankSeq d) :=
  (nonempty_zeroRankSeq_iff d).2 (Or.inl hn)

/-- Generating polynomial `F_d(x, y) = ∑_r x^{r_n} y^{δ(d, r)} ∈ ℤ[y][x]`. -/
noncomputable def genPoly {n : ℕ} (d : Fin (n + 1) → ℕ) : Polynomial (ℤ[X]) :=
  ∑ r : AdmissibleRankSeq d, monomial (r.1 (Fin.last n)) ((X : ℤ[X]) ^ codimDelta d r.1)

/-- `F_d` has nonnegative `y`-coefficients. -/
theorem genPoly_bivarNonneg {n : ℕ} (d : Fin (n + 1) → ℕ) : BivarNonneg (genPoly d) := by
  refine bivarNonneg_sum Finset.univ _ fun r _ ↦ ?_
  exact bivarNonneg_monomial (hasNonnegCoeffs_X_pow _)

/-- Base case `n = 0`: `F_{(d_0)}(x, y) = x^{d_0}`. -/
theorem genPoly_zero (d : Fin 1 → ℕ) :
    genPoly d = monomial (d 0) (1 : ℤ[X]) := by
  classical
  let dSeq : AdmissibleRankSeq d := ⟨d, (isAdmissibleRankSeq_zero_iff d d).2 rfl⟩
  have huniv : (Finset.univ : Finset (AdmissibleRankSeq d)) = {dSeq} := by
    ext r
    simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    exact Subtype.ext ((isAdmissibleRankSeq_zero_iff d r.1).1 r.2)
  rw [genPoly, huniv, Finset.sum_singleton]
  simp [dSeq, codimDelta_zero]

/-- Exact `x^0`-coefficient formula: `F_d(x, y).coeff 0 = ∑_{r : ZeroRankSeq d} y^{δ(d, r)}`. -/
theorem coeff_zero_genPoly {n : ℕ} (d : Fin (n + 1) → ℕ) :
    (genPoly d).coeff 0 = ∑ r : ZeroRankSeq d, (X : ℤ[X]) ^ codimDelta d r.1.1 := by
  classical
  rw [genPoly, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  have hfilt : (∑ r : AdmissibleRankSeq d,
      if r.1 (Fin.last n) = 0 then (X : ℤ[X]) ^ codimDelta d r.1 else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : AdmissibleRankSeq d ↦ r.1 (Fin.last n) = 0),
        (X : ℤ[X]) ^ codimDelta d r.1 := by
    rw [Finset.sum_filter]
  rw [hfilt]
  exact Finset.sum_subtype (Finset.univ.filter (fun r : AdmissibleRankSeq d ↦ r.1 (Fin.last n) = 0))
    (p := fun r : AdmissibleRankSeq d ↦ r.1 (Fin.last n) = 0)
    (fun r ↦ by simp)
    (fun r ↦ (X : ℤ[X]) ^ codimDelta d r.1)

/-- `(genPoly d).coeff 0` is nonzero if and only if `ZeroRankSeq d` is nonempty. -/
theorem coeff_zero_genPoly_ne_zero_iff {n : ℕ} (d : Fin (n + 1) → ℕ) :
    (genPoly d).coeff 0 ≠ 0 ↔ Nonempty (ZeroRankSeq d) := by
  rw [coeff_zero_genPoly]
  constructor
  · intro hne
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by simp)
  · rintro ⟨r₀⟩
    exact sum_X_pow_ne_zero Finset.univ ⟨r₀, Finset.mem_univ _⟩ (fun r ↦ codimDelta d r.1.1)

/-- Minimal `codimDelta` achieved among `r : ZeroRankSeq d` (when `ZeroRankSeq d` is nonempty,
this equals `((genPoly d).coeff 0).natTrailingDegree`). -/
theorem natTrailingDegree_coeff_zero_genPoly {n : ℕ} (d : Fin (n + 1) → ℕ)
    (r₀ : ZeroRankSeq d) (hr₀ : ∀ r : ZeroRankSeq d, codimDelta d r₀.1.1 ≤ codimDelta d r.1.1) :
    ((genPoly d).coeff 0).natTrailingDegree = codimDelta d r₀.1.1 := by
  rw [coeff_zero_genPoly]
  exact natTrailingDegree_sum_X_pow Finset.univ ⟨r₀, Finset.mem_univ _⟩
    (fun r ↦ codimDelta d r.1.1) r₀ (Finset.mem_univ _) fun r _ ↦ hr₀ r

/-- The trailing coefficient of `(genPoly d).coeff 0` equals the number of `ZeroRankSeq d` elements
achieving minimal `codimDelta`. -/
theorem trailingCoeff_coeff_zero_genPoly {n : ℕ} (d : Fin (n + 1) → ℕ)
    (r₀ : ZeroRankSeq d) (hr₀ : ∀ r : ZeroRankSeq d, codimDelta d r₀.1.1 ≤ codimDelta d r.1.1) :
    ((genPoly d).coeff 0).trailingCoeff =
      (((Finset.univ.filter (fun r : ZeroRankSeq d ↦
        codimDelta d r.1.1 = codimDelta d r₀.1.1)).card : ℕ) : ℤ) := by
  classical
  rw [coeff_zero_genPoly]
  exact trailingCoeff_sum_X_pow Finset.univ ⟨r₀, Finset.mem_univ _⟩
    (fun r ↦ codimDelta d r.1.1) r₀ (Finset.mem_univ _) fun r _ ↦ hr₀ r

/-- The `ℤ[y]`-linear operator `Φ_L : ℤ[y][x] →ₗ[ℤ[y]] ℤ[y][x]` defined on basis monomials by
`Φ_L(x^s) = ∑_{r=0}^{min s L} x^r y^{(s-r)(L-r)}`. -/
noncomputable def phiOp (L : ℕ) : Polynomial (ℤ[X]) →ₗ[ℤ[X]] Polynomial (ℤ[X]) :=
  Polynomial.lsum fun s ↦
    LinearMap.id.smulRight
      (∑ r ∈ Finset.range (min s L + 1), monomial r ((X : ℤ[X]) ^ ((s - r) * (L - r))))

/-- Basis-expansion formula for `phiOp L` on `X^s`. -/
theorem phiOp_X_pow (L s : ℕ) :
    phiOp L (monomial s (1 : ℤ[X])) =
      ∑ r ∈ Finset.range (min s L + 1), monomial r ((X : ℤ[X]) ^ ((s - r) * (L - r))) := by
  simp [phiOp, Polynomial.sum_monomial_index]

/-- Action of `phiOp L` on `monomial s p`. -/
theorem phiOp_monomial (L s : ℕ) (p : ℤ[X]) :
    phiOp L (monomial s p) =
      ∑ r ∈ Finset.range (min s L + 1), monomial r (p * (X : ℤ[X]) ^ ((s - r) * (L - r))) := by
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
  have h1 : (X : Polynomial (ℤ[X])) ^ s = monomial s 1 := by simp [monomial_one_right_eq_X_pow]
  rw [h1, phiOp_X_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_monomial, smul_eq_mul]

/-- Explicit `x^r`-coefficient formula for `phiOp L f`. -/
theorem coeff_phiOp (L : ℕ) (f : Polynomial (ℤ[X])) (r : ℕ) :
    (phiOp L f).coeff r =
      if r ≤ L then ∑ s ∈ Finset.Icc r f.natDegree,
        f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r))
      else 0 := by
  conv_lhs => rw [as_sum_range' f (f.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, finsetSum_coeff]
  have hterm (s : ℕ) : (phiOp L (monomial s (f.coeff s))).coeff r =
      if r ≤ L ∧ r ≤ s then f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) else 0 := by
    rw [phiOp_monomial, finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    by_cases hrs : r ≤ L ∧ r ≤ s
    · rw [Finset.sum_eq_single r]
      · simp [hrs]
      · intro k _ hk; simp [hk]
      · intro hr; exact absurd (Finset.mem_range.2 (by omega)) hr
    · rw [Finset.sum_eq_zero]
      · simp [hrs]
      · intro k hk
        simp only [Finset.mem_range] at hk
        split_ifs with hkr
        · subst hkr; omega
        · rfl
  simp_rw [hterm]
  split_ifs with hrL
  · have hfilt : (∑ s ∈ Finset.range (f.natDegree + 1),
        if r ≤ L ∧ r ≤ s then f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) else 0) =
      ∑ s ∈ Finset.filter (fun s ↦ r ≤ s) (Finset.range (f.natDegree + 1)),
        f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [hrL]
    rw [hfilt]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp [Finset.mem_Icc, Finset.mem_range, and_comm]
  · simp [hrL]

/-- Degree-free `x^r`-coefficient formula summing over `s ∈ f.support` with `r ≤ s`. -/
theorem coeff_phiOp_support (L : ℕ) (f : Polynomial (ℤ[X])) (r : ℕ) :
    (phiOp L f).coeff r =
      if r ≤ L then ∑ s ∈ f.support with r ≤ s,
        f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r))
      else 0 := by
  rw [coeff_phiOp]
  split_ifs with hrL
  · have hleft : ∑ s ∈ Finset.Icc r f.natDegree,
        f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) =
      ∑ s ∈ Finset.range (f.natDegree + 1) with r ≤ s,
        f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp [Finset.mem_Icc, Finset.mem_range, and_comm]
    rw [hleft]
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro s hs
      simp only [Finset.mem_filter, mem_support_iff, ne_eq] at hs
      simp [Nat.lt_succ_of_le (le_natDegree_of_ne_zero hs.1), hs.2]
    · intro s hs
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_support_iff, ne_eq, not_and] at hs
      have hs0 : f.coeff s = 0 := by
        by_contra hne
        exact hs.2 hne hs.1.2
      simp [hs0]
  · rfl

/-- `phiOp L` preserves `BivarNonneg`. -/
theorem phiOp_bivarNonneg {L : ℕ} {f : Polynomial (ℤ[X])} (hf : BivarNonneg f) :
    BivarNonneg (phiOp L f) := by
  intro r
  rw [coeff_phiOp_support]
  split_ifs
  · exact hasNonnegCoeffs_sum _ _ fun s _ ↦ hasNonnegCoeffs_mul (hf s) (hasNonnegCoeffs_X_pow _)
  · exact hasNonnegCoeffs_zero

/-- Recursive step for the generating polynomial: `F_{(d, d_n)} = Φ_{d_n}(F_d)`. -/
theorem genPoly_snoc {n : ℕ} (d : Fin (n + 1) → ℕ) (dn1 : ℕ) :
    genPoly (Fin.snoc d dn1) = phiOp dn1 (genPoly d) := by
  rw [genPoly, genPoly, map_sum]
  rw [← (admissibleRankSeqSnocEquiv d dn1).symm.sum_comp]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  change (∑ y : Fin (min (r'.1 (Fin.last n)) dn1 + 1),
      monomial ((Fin.snoc (α := fun _ ↦ ℕ) r'.1 (y : ℕ)) (Fin.last (n + 1)))
        ((X : ℤ[X]) ^ codimDelta (Fin.snoc d dn1) (Fin.snoc r'.1 (y : ℕ)))) =
    phiOp dn1 (monomial (r'.1 (Fin.last n)) ((X : ℤ[X]) ^ codimDelta d r'.1))
  simp_rw [Fin.snoc_last, codimDelta_snoc]
  rw [phiOp_monomial, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pow_add]

/-- Iterated operator formula: `F_d = Φ_{d_n}(... Φ_{d_1}(x^{d_0}) ...)`. -/
theorem genPoly_eq_foldl_phiOp :
    ∀ (n : ℕ) (d : Fin (n + 1) → ℕ),
      genPoly d =
        (List.ofFn (fun j : Fin n ↦ d j.succ)).foldl (fun acc L ↦ phiOp L acc)
          (monomial (d 0) (1 : ℤ[X])) := by
  intro n
  induction n with
  | zero =>
    intro d
    simp [genPoly_zero]
  | succ n ih =>
    intro d
    let d' : Fin (n + 1) → ℕ := Fin.init d
    have hd : d = Fin.snoc d' (d (Fin.last (n + 1))) := (Fin.snoc_init_self d).symm
    conv_lhs => rw [hd, genPoly_snoc]
    rw [ih d']
    have hlist : List.ofFn (fun j : Fin (n + 1) ↦ d j.succ) =
        List.ofFn (fun j : Fin n ↦ d' j.succ) ++ [d (Fin.last (n + 1))] := by
      have hf : (fun j : Fin (n + 1) ↦ d j.succ) =
          Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ d' j.succ) (d (Fin.last (n + 1))) := by
        ext j
        induction j using Fin.lastCases with
        | last => simp
        | cast k =>
          simp only [Fin.snoc_castSucc, d', Fin.init]
          exact congrArg d (Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ]))
      rw [hf, List.ofFn_succ', List.concat_eq_append, Fin.snoc_last]
      simp [Fin.snoc_castSucc]
    rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hd0 : d 0 = d' 0 := by simp [d', Fin.init]
    rw [hd0]

/-- Compatibility of `Φ_L` with `~` (`LeadingSim`) on nonnegative polynomials `ℤ_{≥ 0}[y][x]`. -/
theorem phiOp_leadingSim_of_nonneg (L : ℕ) {f g : Polynomial (ℤ[X])}
    (hf : BivarNonneg f) (hg : BivarNonneg g) (hfg : LeadingSim f g) :
    LeadingSim (phiOp L f) (phiOp L g) := by
  intro r
  rw [coeff_phiOp_support, coeff_phiOp_support]
  split_ifs with hrL
  · let S := f.support ∪ g.support
    have hf_sub : (∑ s ∈ f.support with r ≤ s, f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r))) =
        ∑ s ∈ S with r ≤ s, f.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
      refine Finset.sum_subset (fun s hs ↦ ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_union, S] at hs ⊢
        exact ⟨Or.inl hs.1, hs.2⟩
      · intro s hs1 hs2
        simp only [Finset.mem_filter, mem_support_iff, ne_eq, not_and] at hs1 hs2
        have hfs : f.coeff s = 0 := by
          by_contra hne
          exact hs2 hne hs1.2
        simp [hfs]
    have hg_sub : (∑ s ∈ g.support with r ≤ s, g.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r))) =
        ∑ s ∈ S with r ≤ s, g.coeff s * (X : ℤ[X]) ^ ((s - r) * (L - r)) := by
      refine Finset.sum_subset (fun s hs ↦ ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_union, S] at hs ⊢
        exact ⟨Or.inr hs.1, hs.2⟩
      · intro s hs1 hs2
        simp only [Finset.mem_filter, mem_support_iff, ne_eq, not_and] at hs1 hs2
        have hgs : g.coeff s = 0 := by
          by_contra hne
          exact hs2 hne hs1.2
        simp [hgs]
    rw [hf_sub, hg_sub]
    refine polyLeadingEq_sum_of_nonneg (S.filter (r ≤ ·)) _ _
      (fun s _ ↦ hasNonnegCoeffs_mul (hf s) (hasNonnegCoeffs_X_pow _))
      (fun s _ ↦ hasNonnegCoeffs_mul (hg s) (hasNonnegCoeffs_X_pow _))
      (fun s _ ↦ polyLeadingEq_mul (hfg s) (polyLeadingEq_refl _))
  · exact polyLeadingEq_refl 0

/-- Tail replacement for `d_0`: for any `N ≥ d_0`,
`Φ_{d_0}(x^N) = x^{d_0} + ∑_{r < d_0} x^r y^{(N-r)(d_0-r)}`. -/
theorem phiOp_X_pow_large (d₀ N : ℕ) (hN : d₀ ≤ N) :
    phiOp d₀ (monomial N (1 : ℤ[X])) =
      monomial d₀ (1 : ℤ[X]) +
        ∑ r ∈ Finset.range d₀, monomial r ((X : ℤ[X]) ^ ((N - r) * (d₀ - r))) := by
  rw [phiOp_X_pow, min_eq_right hN, Finset.sum_range_succ, add_comm]
  simp

end RankSequences

end Papers.arxiv_2607_09386
