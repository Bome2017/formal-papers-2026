module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2601_07137.Preliminaries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

/-!
# Sections 3, 5.1–5.3 & Appendix A: Pseudopolynomials, Pseudodegree, and Factor Multiplicities

Formalizes pseudoderivatives, pseudodegree, basic properties, base-`Λ` expansion
( and Appendix A ), monomial-basis equivalence,
the truncated pseudodegree test, factor multiplicity congruence (, Section 3
lines 888–937 & Section 5.2 lines 1622–1636), and high-multiplicity error-locator
pseudopolynomial existence (Section 5.3 lines 1643–1646) of Swastik Kopparty, *Recovering
polynomials over finite fields from noisy character values* (`arXiv:2601.07137v1`).

## Main declarations

* **Pseudoderivative (`Section 5.1`)**:
  - `Papers.arxiv_2601_07137.pseudoDeriv`, `Papers.arxiv_2601_07137.pseudoDeriv_def`
  - `Papers.arxiv_2601_07137.natDegree_pseudoDeriv_lt`,
    `Papers.arxiv_2601_07137.eval_pseudoDeriv`,
    `Papers.arxiv_2601_07137.eq_pseudoDeriv_of_natDegree_lt_of_eval_eq`
  - `Papers.arxiv_2601_07137.pseudoDeriv_add`, `Papers.arxiv_2601_07137.pseudoDeriv_sub`,
    `Papers.arxiv_2601_07137.pseudoDeriv_smul`,
    `Papers.arxiv_2601_07137.eval_pseudoDeriv_mul`,
    `Papers.arxiv_2601_07137.pseudoDeriv_mul_eq_sum_modByMonic`,
    `Papers.arxiv_2601_07137.pseudoDeriv_sum_mul_pow_card_sub_X`
* **Pseudodegree (`Section 5.1`)**:
  - `Papers.arxiv_2601_07137.pdeg`, `Papers.arxiv_2601_07137.pdeg_def`,
    `Papers.arxiv_2601_07137.pdeg_le_iff`, `Papers.arxiv_2601_07137.pdeg_lt_card`,
    `Papers.arxiv_2601_07137.pdeg_add_le`, `Papers.arxiv_2601_07137.pdeg_mul_le`,
    `Papers.arxiv_2601_07137.pdeg_le_natDegree`,
    `Papers.arxiv_2601_07137.pdeg_eq_natDegree_of_natDegree_lt`
* **Base-`Λ` expansion & monomial equivalence (`Appendix A`, `Section 5.1`)**:
  - `Papers.arxiv_2601_07137.baseLambdaCoeff`,
    `Papers.arxiv_2601_07137.eq_sum_baseLambdaCoeff`,
    `Papers.arxiv_2601_07137.eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero`,
    `Papers.arxiv_2601_07137.pdeg_eq_sup_baseLambdaCoeff`,
    `Papers.arxiv_2601_07137.pdeg_le_of_natDegree_lt_of_forall_natDegree_pseudoDeriv_le`,
    `Papers.arxiv_2601_07137.exists_sum_mul_X_pow_mul_card_of_pdeg_le`,
    `Papers.arxiv_2601_07137.pdeg_sum_mul_X_pow_mul_card_le`
* **Multiplicities & error-locator existence (`Section 3`, `Section 5.2`, `Section 5.3`)**:
  - `Papers.arxiv_2601_07137.natDegree_mod_card_le_pdeg`,
    `Papers.arxiv_2601_07137.mod_card_le_of_dvd_sum_mul_pow`,
    `Papers.arxiv_2601_07137.mod_card_le_of_dvd_of_pdeg_le`,
    `Papers.arxiv_2601_07137.exists_sum_mul_pow_vanishing_hasseDeriv`,
    `Papers.arxiv_2601_07137.exists_pseudopoly_vanishing_hasseDeriv`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 5 (lines 1533–1562): `pseudoDeriv`, `pdeg`.
* Section 5.1 (lines 1576–1617) & Appendix A (, lines 2068–2110):
  `pdeg_add_le`, `pdeg_mul_le`,  (`pdeg_eq_sup_baseLambdaCoeff`),
  monomial equivalence (`exists_sum_mul_X_pow_mul_card_of_pdeg_le`,
  `pdeg_sum_mul_X_pow_mul_card_le`), and truncated `pdeg` criterion
  (`pdeg_le_of_natDegree_lt_of_forall_natDegree_pseudoDeriv_le`).
* Section 3 (, lines 888–937) & Section 5.2 (lines 1622–1636):
  `mod_card_le_of_dvd_sum_mul_pow`, `mod_card_le_of_dvd_of_pdeg_le`, `natDegree_mod_card_le_pdeg`.
* Section 5.3 (lines 1643–1646): `exists_sum_mul_pow_vanishing_hasseDeriv`,
  `exists_pseudopoly_vanishing_hasseDeriv`.

## Formalization Notes

Section 5.3 (`lines 1643–1646`) omits the hypothesis `k ≤ Fintype.card F`, which is needed to
obtain a nonzero `A` with `A.natDegree < c * Fintype.card F` (see `README.md#formalization-notes`
and
`error_locator_counterexample` in `Errata.lean`); `exists_pseudopoly_vanishing_hasseDeriv` states
the sharp repaired bound with `hkq : k ≤ Fintype.card F`.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Pseudoderivative (`Section 5.1`) -/

section PseudoDeriv

/-- The `l`-th pseudoderivative of `A : F[X]` over a finite field `F`, defined as the remainder
`(hasseDeriv l A) %ₘ (X ^ Fintype.card F - X)`. -/
noncomputable def pseudoDeriv (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) : F[X] :=
  hasseDeriv l A %ₘ (X ^ Fintype.card F - X)

/-- Definitional unfolding of `pseudoDeriv`. -/
theorem pseudoDeriv_def (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    pseudoDeriv F l A = hasseDeriv l A %ₘ (X ^ Fintype.card F - X) := by
  simp only [pseudoDeriv]

private lemma X_pow_card_sub_X_ne_one (F : Type*) [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : F[X]) ≠ 1 := by
  intro h
  have hd := congrArg natDegree h
  rw [natDegree_X_pow_card_sub_X, natDegree_one] at hd
  have hlt := Fintype.one_lt_card (α := F)
  omega

/-- Over a finite field `F`, `(pseudoDeriv F l A).natDegree < Fintype.card F`. -/
theorem natDegree_pseudoDeriv_lt (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    (pseudoDeriv F l A).natDegree < Fintype.card F := by
  rw [pseudoDeriv_def]
  calc (hasseDeriv l A %ₘ (X ^ Fintype.card F - X)).natDegree
      < (X ^ Fintype.card F - X : F[X]).natDegree :=
        natDegree_modByMonic_lt _ (monic_X_pow_card_sub_X F) (X_pow_card_sub_X_ne_one F)
    _ = Fintype.card F := natDegree_X_pow_card_sub_X F

/-- Over a finite field `F`, `(pseudoDeriv F l A).degree < (X ^ Fintype.card F - X).degree`. -/
theorem degree_pseudoDeriv_lt (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    (pseudoDeriv F l A).degree < (X ^ Fintype.card F - X : F[X]).degree := by
  rw [pseudoDeriv_def]
  exact degree_modByMonic_lt _ (monic_X_pow_card_sub_X F)

/-- Over a finite field `F`, `(pseudoDeriv F l A).natDegree ≤ (hasseDeriv l A).natDegree`. -/
theorem natDegree_pseudoDeriv_le_hasseDeriv (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    (pseudoDeriv F l A).natDegree ≤ (hasseDeriv l A).natDegree := by
  rw [pseudoDeriv_def]
  exact natDegree_modByMonic_le_left

/-- Over a finite field `F`, `(pseudoDeriv F l A).natDegree ≤ A.natDegree`. -/
theorem natDegree_pseudoDeriv_le (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    (pseudoDeriv F l A).natDegree ≤ A.natDegree :=
  (natDegree_pseudoDeriv_le_hasseDeriv F l A).trans
    ((natDegree_hasseDeriv_le A l).trans (Nat.sub_le _ _))

/-- Pointwise on `F`, `pseudoDeriv F l A` agrees with `hasseDeriv l A`. -/
@[simp]
theorem eval_pseudoDeriv (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) (α : F) :
    (pseudoDeriv F l A).eval α = (hasseDeriv l A).eval α := by
  rw [pseudoDeriv_def]
  have hdiv := modByMonic_add_div (hasseDeriv l A) (X ^ Fintype.card F - X)
  have hev := congrArg (eval α) hdiv
  rw [eval_add, eval_mul, eval_X_pow_card_sub_X, zero_mul, add_zero] at hev
  exact hev

/-- Any polynomial `R : F[X]` with `R.natDegree < Fintype.card F` agreeing with
`hasseDeriv l A` on all `α : F` equals `pseudoDeriv F l A`. -/
theorem eq_pseudoDeriv_of_natDegree_lt_of_eval_eq {F : Type*} [Field F] [Fintype F] {l : ℕ}
    {A R : F[X]} (hR : R.natDegree < Fintype.card F)
    (heval : ∀ α : F, R.eval α = (hasseDeriv l A).eval α) :
    R = pseudoDeriv F l A := by
  classical
  by_contra hne
  set D : F[X] := R - pseudoDeriv F l A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg : D.natDegree < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hR (natDegree_pseudoDeriv_lt F l A))
  have hsub : (Finset.univ : Finset F) ⊆ D.roots.toFinset := by
    intro α _
    rw [Multiset.mem_toFinset, mem_roots hD0, IsRoot.def, eval_sub, heval α,
      eval_pseudoDeriv, sub_self]
  have hcard : Fintype.card F ≤ D.natDegree := by
    calc Fintype.card F = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := card_roots' D
  omega

/-- If `hasseDeriv l A ≡ R [MOD Λ]` with `R.natDegree < q`, then `pseudoDeriv F l A = R`. -/
theorem pseudoDeriv_eq_of_dvd_sub {F : Type*} [Field F] [Fintype F] {l : ℕ} {A R : F[X]}
    (hR : R.natDegree < Fintype.card F)
    (hdvd : (X ^ Fintype.card F - X : F[X]) ∣ hasseDeriv l A - R) :
    pseudoDeriv F l A = R := by
  refine (eq_pseudoDeriv_of_natDegree_lt_of_eval_eq hR fun α ↦ ?_).symm
  obtain ⟨Q, hQ⟩ := hdvd
  have h := congrArg (eval α) hQ
  rw [eval_sub, eval_mul, eval_X_pow_card_sub_X, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- `pseudoDeriv F l 0 = 0`. -/
@[simp]
theorem pseudoDeriv_zero (F : Type*) [Field F] [Fintype F] (l : ℕ) :
    pseudoDeriv F l (0 : F[X]) = 0 := by
  simp [pseudoDeriv_def]

/-- `pseudoDeriv F l` is additive. -/
theorem pseudoDeriv_add (F : Type*) [Field F] [Fintype F] (l : ℕ) (A B : F[X]) :
    pseudoDeriv F l (A + B) = pseudoDeriv F l A + pseudoDeriv F l B := by
  simp only [pseudoDeriv_def, map_add, add_modByMonic]

/-- `pseudoDeriv F l` commutes with negation. -/
theorem pseudoDeriv_neg (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    pseudoDeriv F l (-A) = -pseudoDeriv F l A := by
  refine (eq_pseudoDeriv_of_natDegree_lt_of_eval_eq (by
    rw [natDegree_neg]; exact natDegree_pseudoDeriv_lt F l A) fun α ↦ ?_).symm
  simp

/-- `pseudoDeriv F l` commutes with subtraction. -/
theorem pseudoDeriv_sub (F : Type*) [Field F] [Fintype F] (l : ℕ) (A B : F[X]) :
    pseudoDeriv F l (A - B) = pseudoDeriv F l A - pseudoDeriv F l B := by
  rw [sub_eq_add_neg, pseudoDeriv_add, pseudoDeriv_neg, ← sub_eq_add_neg]

/-- `pseudoDeriv F l` commutes with scalar multiplication by constants in `F`. -/
theorem pseudoDeriv_smul (F : Type*) [Field F] [Fintype F] (l : ℕ) (c : F) (A : F[X]) :
    pseudoDeriv F l (c • A) = c • pseudoDeriv F l A := by
  refine (eq_pseudoDeriv_of_natDegree_lt_of_eval_eq
    ((natDegree_smul_le c _).trans_lt (natDegree_pseudoDeriv_lt F l A)) fun α ↦ ?_).symm
  rw [eval_smul, eval_pseudoDeriv, map_smul, eval_smul]

/-- `pseudoDeriv F l` commutes with `C c * A`. -/
theorem pseudoDeriv_C_mul (F : Type*) [Field F] [Fintype F] (l : ℕ) (c : F) (A : F[X]) :
    pseudoDeriv F l (C c * A) = C c * pseudoDeriv F l A := by
  rw [← smul_eq_C_mul, pseudoDeriv_smul, smul_eq_C_mul]

/-- `pseudoDeriv F l` vanishes when `A.natDegree < l`. -/
theorem pseudoDeriv_eq_zero_of_lt_natDegree (F : Type*) [Field F] [Fintype F] {l : ℕ} {A : F[X]}
    (h : A.natDegree < l) : pseudoDeriv F l A = 0 := by
  rw [pseudoDeriv_def, hasseDeriv_eq_zero_of_lt_natDegree A l h, zero_modByMonic]

/-- If `A.natDegree < Fintype.card F`, then `pseudoDeriv F l A = hasseDeriv l A`. -/
theorem pseudoDeriv_of_natDegree_lt (F : Type*) [Field F] [Fintype F] (l : ℕ) {A : F[X]}
    (h : A.natDegree < Fintype.card F) : pseudoDeriv F l A = hasseDeriv l A := by
  rw [pseudoDeriv_def]
  refine (modByMonic_eq_self_iff (monic_X_pow_card_sub_X F)).mpr ?_
  by_cases h0 : hasseDeriv l A = 0
  · rw [h0, degree_zero, degree_eq_natDegree (monic_X_pow_card_sub_X F).ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree h0, degree_eq_natDegree (monic_X_pow_card_sub_X F).ne_zero,
      natDegree_X_pow_card_sub_X, Nat.cast_lt]
    exact (natDegree_hasseDeriv_le A l).trans_lt ((Nat.sub_le _ _).trans_lt h)

/-- Product rule at every point `α : F` for `pseudoDeriv`. -/
theorem eval_pseudoDeriv_mul (F : Type*) [Field F] [Fintype F] (l : ℕ) (A B : F[X]) (α : F) :
    (pseudoDeriv F l (A * B)).eval α =
      ∑ ij ∈ Finset.antidiagonal l,
        (pseudoDeriv F ij.1 A).eval α * (pseudoDeriv F ij.2 B).eval α := by
  rw [eval_pseudoDeriv, hasseDeriv_mul]
  simp only [← coe_evalRingHom, map_sum, map_mul]
  simp only [coe_evalRingHom, eval_pseudoDeriv]

/-- Remainder form of the product rule for `pseudoDeriv`. -/
theorem pseudoDeriv_mul_eq_sum_modByMonic (F : Type*) [Field F] [Fintype F] (l : ℕ) (A B : F[X]) :
    pseudoDeriv F l (A * B) =
      (∑ ij ∈ Finset.antidiagonal l, pseudoDeriv F ij.1 A * pseudoDeriv F ij.2 B) %ₘ
        (X ^ Fintype.card F - X) := by
  set Λ : F[X] := X ^ Fintype.card F - X
  set S : F[X] := ∑ ij ∈ Finset.antidiagonal l, pseudoDeriv F ij.1 A * pseudoDeriv F ij.2 B
  have hmod : S %ₘ Λ = pseudoDeriv F l (A * B) := by
    refine eq_pseudoDeriv_of_natDegree_lt_of_eval_eq (by
      calc (S %ₘ Λ).natDegree < Λ.natDegree :=
            natDegree_modByMonic_lt _ (monic_X_pow_card_sub_X F) (X_pow_card_sub_X_ne_one F)
        _ = Fintype.card F := natDegree_X_pow_card_sub_X F)
      fun α ↦ ?_
    have hdiv := modByMonic_add_div S Λ
    have hev := congrArg (eval α) hdiv
    rw [eval_add, eval_mul, eval_X_pow_card_sub_X, zero_mul, add_zero] at hev
    rw [hev, hasseDeriv_mul]
    dsimp only [S]
    simp only [← coe_evalRingHom, map_sum, map_mul]
    simp only [coe_evalRingHom, eval_pseudoDeriv]
  exact hmod.symm

/-- For `l < q` and `V.natDegree < q`, `pseudoDeriv F l (V * Λ^i) = (-1)^i * V^{[l - i]}`
(or `0` if `l < i`). -/
theorem pseudoDeriv_mul_pow_card_sub_X_pow {F : Type*} [Field F] [Fintype F] {V : F[X]}
    (hV : V.natDegree < Fintype.card F) (i : ℕ) {l : ℕ} (hl : l < Fintype.card F) :
    pseudoDeriv F l (V * (X ^ Fintype.card F - X) ^ i) =
      if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0 := by
  rw [pseudoDeriv_def]
  exact hasseDeriv_mul_X_pow_card_sub_X_pow_modByMonic hV i hl

/-- For `C = ∑ i ∈ range t, C_i * Λ^i` with `deg(C_i) < q` and `l < q`,
`pseudoDeriv F l C = ∑ i ∈ range t, if i ≤ l then (-1)^i * C_i^{[l-i]} else 0`. -/
theorem pseudoDeriv_sum_mul_pow_card_sub_X {F : Type*} [Field F] [Fintype F]
    {t l : ℕ} (hl : l < Fintype.card F) {C_coeff : ℕ → F[X]}
    (hdeg : ∀ i ∈ Finset.range t, (C_coeff i).natDegree < Fintype.card F) :
    pseudoDeriv F l (∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i) =
      ∑ i ∈ Finset.range t,
        if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) (C_coeff i) else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pseudoDeriv_add, ih (fun i hi ↦ hdeg i (by
      rw [Finset.mem_range] at hi ⊢; omega)), Finset.sum_range_succ,
      pseudoDeriv_mul_pow_card_sub_X_pow (hdeg t (Finset.mem_range.mpr (Nat.lt_succ_self t))) t hl]

end PseudoDeriv

/-! ### Pseudodegree (`Section 5.1`) -/

section Pseudodegree

/-- The pseudodegree `pdeg F A` of `A : F[X]`, defined as
`max_{l ≥ 0} (pseudoDeriv F l A).natDegree` (equivalently over `l ≤ A.natDegree`). -/
noncomputable def pdeg (F : Type*) [Field F] [Fintype F] (A : F[X]) : ℕ :=
  (Finset.range (A.natDegree + 1)).sup fun l ↦ (pseudoDeriv F l A).natDegree

/-- Definitional unfolding of `pdeg`. -/
theorem pdeg_def (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    pdeg F A = (Finset.range (A.natDegree + 1)).sup fun l ↦ (pseudoDeriv F l A).natDegree := by
  simp only [pdeg]

/-- For every `l : ℕ`, `(pseudoDeriv F l A).natDegree ≤ pdeg F A`. -/
theorem natDegree_pseudoDeriv_le_pdeg (F : Type*) [Field F] [Fintype F] (l : ℕ) (A : F[X]) :
    (pseudoDeriv F l A).natDegree ≤ pdeg F A := by
  by_cases hl : l ≤ A.natDegree
  · rw [pdeg_def]
    exact Finset.le_sup (f := fun j ↦ (pseudoDeriv F j A).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  · rw [pseudoDeriv_eq_zero_of_lt_natDegree F (by omega), natDegree_zero]
    exact Nat.zero_le _

/-- `pdeg F A ≤ k` if and only if `(pseudoDeriv F l A).natDegree ≤ k` for all `l : ℕ`. -/
theorem pdeg_le_iff {F : Type*} [Field F] [Fintype F] {A : F[X]} {k : ℕ} :
    pdeg F A ≤ k ↔ ∀ l : ℕ, (pseudoDeriv F l A).natDegree ≤ k := by
  refine ⟨fun h l ↦ (natDegree_pseudoDeriv_le_pdeg F l A).trans h, fun h ↦ ?_⟩
  rw [pdeg_def]
  exact Finset.sup_le fun l _ ↦ h l

/-- Over a finite field `F`, `pdeg F A < Fintype.card F`. -/
theorem pdeg_lt_card (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    pdeg F A < Fintype.card F := by
  rw [pdeg_def]
  exact (Finset.sup_lt_iff (Fintype.card_pos)).2 fun l _ ↦ natDegree_pseudoDeriv_lt F l A

/-- `pdeg F 0 = 0`. -/
@[simp]
theorem pdeg_zero (F : Type*) [Field F] [Fintype F] : pdeg F (0 : F[X]) = 0 := by
  apply Nat.le_zero.mp
  exact pdeg_le_iff.mpr fun l ↦ by simp

/-- `pdeg F (C c) = 0`. -/
@[simp]
theorem pdeg_C (F : Type*) [Field F] [Fintype F] (c : F) : pdeg F (C c) = 0 := by
  apply Nat.le_zero.mp
  refine pdeg_le_iff.mpr fun l ↦ ?_
  exact (natDegree_pseudoDeriv_le F l (C c)).trans (by simp)

/-- `pdeg F (X ^ Fintype.card F - X) = 0`. -/
@[simp]
theorem pdeg_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] :
    pdeg F (X ^ Fintype.card F - X) = 0 := by
  apply Nat.le_zero.mp
  refine pdeg_le_iff.mpr fun l ↦ ?_
  rw [pseudoDeriv_def, hasseDeriv_X_pow_card_sub_X]
  split_ifs
  · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow_card_sub_X F)).mpr dvd_rfl, natDegree_zero]
  · exact (natDegree_modByMonic_le_left).trans (by simp)
  · exact (natDegree_modByMonic_le_left).trans (by simp)
  · simp

/-- `pdeg F A ≤ A.natDegree` for every `A : F[X]`. -/
theorem pdeg_le_natDegree (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    pdeg F A ≤ A.natDegree :=
  pdeg_le_iff.mpr fun l ↦ natDegree_pseudoDeriv_le F l A

/-- If `A.natDegree < Fintype.card F`, then `pdeg F A = A.natDegree`. -/
theorem pdeg_eq_natDegree_of_natDegree_lt (F : Type*) [Field F] [Fintype F] {A : F[X]}
    (h : A.natDegree < Fintype.card F) : pdeg F A = A.natDegree := by
  refine le_antisymm (pdeg_le_natDegree F A) ?_
  have h0 := natDegree_pseudoDeriv_le_pdeg F 0 A
  rwa [pseudoDeriv_of_natDegree_lt F 0 h, hasseDeriv_zero'] at h0

/-- `pdeg F (A + B) ≤ max (pdeg F A) (pdeg F B)`. -/
theorem pdeg_add_le (F : Type*) [Field F] [Fintype F] (A B : F[X]) :
    pdeg F (A + B) ≤ max (pdeg F A) (pdeg F B) := by
  refine pdeg_le_iff.mpr fun l ↦ ?_
  rw [pseudoDeriv_add]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_pseudoDeriv_le_pdeg F l A).trans (le_max_left _ _))
    ((natDegree_pseudoDeriv_le_pdeg F l B).trans (le_max_right _ _)))

/-- `pdeg F (-A) = pdeg F A`. -/
@[simp]
theorem pdeg_neg (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    pdeg F (-A) = pdeg F A := by
  simp only [pdeg_def, natDegree_neg, pseudoDeriv_neg]

/-- `pdeg F (A - B) ≤ max (pdeg F A) (pdeg F B)`. -/
theorem pdeg_sub_le (F : Type*) [Field F] [Fintype F] (A B : F[X]) :
    pdeg F (A - B) ≤ max (pdeg F A) (pdeg F B) := by
  rw [sub_eq_add_neg]
  exact (pdeg_add_le F A (-B)).trans (by simp)

/-- `pdeg F (c • A) ≤ pdeg F A`. -/
theorem pdeg_smul_le (F : Type*) [Field F] [Fintype F] (c : F) (A : F[X]) :
    pdeg F (c • A) ≤ pdeg F A := by
  refine pdeg_le_iff.mpr fun l ↦ ?_
  rw [pseudoDeriv_smul]
  exact (natDegree_smul_le c _).trans (natDegree_pseudoDeriv_le_pdeg F l A)

/-- `pdeg F (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ pdeg F (f i))`. -/
theorem pdeg_sum_le {ι F : Type*} [Field F] [Fintype F] (s : Finset ι) (f : ι → F[X]) :
    pdeg F (∑ i ∈ s, f i) ≤ s.sup fun i ↦ pdeg F (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sup_insert]
    exact (pdeg_add_le F _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

/-- `pdeg F (A * B) ≤ pdeg F A + pdeg F B`. -/
theorem pdeg_mul_le (F : Type*) [Field F] [Fintype F] (A B : F[X]) :
    pdeg F (A * B) ≤ pdeg F A + pdeg F B := by
  refine pdeg_le_iff.mpr fun l ↦ ?_
  rw [pseudoDeriv_mul_eq_sum_modByMonic]
  refine (natDegree_modByMonic_le_left).trans ((natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij _ ↦ ?_⟩
  exact (natDegree_mul_le).trans
    (add_le_add (natDegree_pseudoDeriv_le_pdeg F ij.1 A) (natDegree_pseudoDeriv_le_pdeg F ij.2 B))

/-- `pdeg F (A ^ n) ≤ n * pdeg F A`. -/
theorem pdeg_pow_le (F : Type*) [Field F] [Fintype F] (A : F[X]) (n : ℕ) :
    pdeg F (A ^ n) ≤ n * pdeg F A := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1, pdeg_C]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (pdeg_mul_le F (A ^ n) A).trans (add_le_add ih le_rfl)

end Pseudodegree

/-! ### Base-`Λ` expansion and Appendix A characterization (`lem:pdeg-baselambda`) -/

section BaseLambda

/-- The `i`-th base-`Λ` digit of `A : F[X]`, where `Λ = X ^ Fintype.card F - X`. -/
noncomputable def baseLambdaCoeff (F : Type*) [Field F] [Fintype F] : ℕ → F[X] → F[X]
  | 0, A => A %ₘ (X ^ Fintype.card F - X)
  | i + 1, A => baseLambdaCoeff F i (A /ₘ (X ^ Fintype.card F - X))

/-- `baseLambdaCoeff F 0 A = A %ₘ (X ^ Fintype.card F - X)`. -/
@[simp]
theorem baseLambdaCoeff_zero (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    baseLambdaCoeff F 0 A = A %ₘ (X ^ Fintype.card F - X) := by
  simp only [baseLambdaCoeff]

/-- `baseLambdaCoeff F (i + 1) A = baseLambdaCoeff F i (A /ₘ (X ^ Fintype.card F - X))`. -/
@[simp]
theorem baseLambdaCoeff_succ (F : Type*) [Field F] [Fintype F] (i : ℕ) (A : F[X]) :
    baseLambdaCoeff F (i + 1) A = baseLambdaCoeff F i (A /ₘ (X ^ Fintype.card F - X)) := by
  simp only [baseLambdaCoeff]

/-- Every base-`Λ` digit has degree `< Fintype.card F`. -/
theorem natDegree_baseLambdaCoeff_lt (F : Type*) [Field F] [Fintype F] (i : ℕ) (A : F[X]) :
    (baseLambdaCoeff F i A).natDegree < Fintype.card F := by
  induction i generalizing A with
  | zero =>
    rw [baseLambdaCoeff_zero]
    calc (A %ₘ (X ^ Fintype.card F - X)).natDegree
        < (X ^ Fintype.card F - X : F[X]).natDegree :=
          natDegree_modByMonic_lt _ (monic_X_pow_card_sub_X F) (X_pow_card_sub_X_ne_one F)
      _ = Fintype.card F := natDegree_X_pow_card_sub_X F
  | succ i ih =>
    rw [baseLambdaCoeff_succ]
    exact ih _

/-- `baseLambdaCoeff F i 0 = 0`. -/
@[simp]
theorem baseLambdaCoeff_zero_poly (F : Type*) [Field F] [Fintype F] (i : ℕ) :
    baseLambdaCoeff F i (0 : F[X]) = 0 := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- If `A.natDegree < i * Fintype.card F`, then `baseLambdaCoeff F i A = 0`. -/
theorem baseLambdaCoeff_eq_zero_of_natDegree_lt (F : Type*) [Field F] [Fintype F] :
    ∀ (i : ℕ) (A : F[X]), A.natDegree < i * Fintype.card F → baseLambdaCoeff F i A = 0
  | 0, _, h => by simp at h
  | i + 1, A, h => by
    set Λ : F[X] := X ^ Fintype.card F - X
    rw [baseLambdaCoeff_succ]
    by_cases hA_lt : A.natDegree < Fintype.card F
    · have hdiv0 : A /ₘ Λ = 0 := by
        refine (divByMonic_eq_zero_iff (monic_X_pow_card_sub_X F)).mpr ?_
        rw [degree_eq_natDegree (monic_X_pow_card_sub_X F).ne_zero, natDegree_X_pow_card_sub_X]
        by_cases hA0 : A = 0
        · rw [hA0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hA0, Nat.cast_lt]; exact hA_lt
      rw [hdiv0, baseLambdaCoeff_zero_poly]
    · have hdiv_deg : (A /ₘ Λ).natDegree = A.natDegree - Fintype.card F := by
        rw [natDegree_divByMonic A (monic_X_pow_card_sub_X F), natDegree_X_pow_card_sub_X]
      refine baseLambdaCoeff_eq_zero_of_natDegree_lt F i (A /ₘ Λ) ?_
      rw [hdiv_deg, Nat.add_mul, one_mul] at *
      omega

/-- Base-`Λ` expansion: if `A.natDegree < t * Fintype.card F`, then
`A = ∑ i ∈ Finset.range t, baseLambdaCoeff F i A * (X ^ Fintype.card F - X) ^ i`. -/
theorem eq_sum_baseLambdaCoeff (F : Type*) [Field F] [Fintype F] :
    ∀ (t : ℕ) (A : F[X]), A.natDegree < t * Fintype.card F →
      A = ∑ i ∈ Finset.range t, baseLambdaCoeff F i A * (X ^ Fintype.card F - X) ^ i
  | 0, _, h => by simp at h
  | t + 1, A, h => by
    set Λ : F[X] := X ^ Fintype.card F - X
    have hdiv := modByMonic_add_div A Λ
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, baseLambdaCoeff_zero]
      have hdiv0 : A /ₘ Λ = 0 := by
        refine (divByMonic_eq_zero_iff (monic_X_pow_card_sub_X F)).mpr ?_
        rw [degree_eq_natDegree (monic_X_pow_card_sub_X F).ne_zero, natDegree_X_pow_card_sub_X]
        by_cases hA0 : A = 0
        · rw [hA0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hA0, Nat.cast_lt]; simpa using h
      rw [hdiv0, mul_zero, add_zero] at hdiv
      exact hdiv.symm
    · have hdeg_lt : (A /ₘ Λ).natDegree < t * Fintype.card F := by
        rw [natDegree_divByMonic A (monic_X_pow_card_sub_X F), natDegree_X_pow_card_sub_X]
        rw [Nat.add_mul, one_mul] at h
        have hmul_pos : 0 < t * Fintype.card F := Nat.mul_pos ht Fintype.card_pos
        omega
      have ih := eq_sum_baseLambdaCoeff F t (A /ₘ Λ) hdeg_lt
      rw [Finset.sum_range_succ', pow_zero, mul_one, baseLambdaCoeff_zero]
      simp_rw [baseLambdaCoeff_succ, pow_succ, ← mul_assoc]
      have hmul : ∑ i ∈ Finset.range t, baseLambdaCoeff F i (A /ₘ Λ) * Λ ^ i * Λ =
          (∑ i ∈ Finset.range t, baseLambdaCoeff F i (A /ₘ Λ) * Λ ^ i) * Λ :=
        (Finset.sum_mul _ _ _).symm
      rw [hmul, ← ih, mul_comm (A /ₘ Λ) Λ, add_comm, hdiv]

/-- Linear independence of `1, Λ, ..., Λ^(t - 1)` for coefficients of degree `< Fintype.card F`:
if `∑ i ∈ range t, A_i * Λ^i = 0` and `(A_i).natDegree < q` for all `i < t`, then `A_i = 0` for
all `i < t`. -/
theorem eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero {F : Type*} [Field F] [Fintype F] :
    ∀ (t : ℕ) (A : ℕ → F[X]),
      (∀ i ∈ Finset.range t, (A i).natDegree < Fintype.card F) →
      (∑ i ∈ Finset.range t, A i * (X ^ Fintype.card F - X) ^ i = 0) →
      ∀ i ∈ Finset.range t, A i = 0
  | 0, _, _, _, i, hi => by simp at hi
  | t + 1, A, hdeg, hsum, i, hi => by
    set Λ : F[X] := X ^ Fintype.card F - X
    have hΛ := monic_X_pow_card_sub_X F
    rw [Finset.sum_range_succ', pow_zero, mul_one] at hsum
    simp_rw [pow_succ, ← mul_assoc] at hsum
    have htail : ∑ j ∈ Finset.range t, A (j + 1) * Λ ^ j * Λ =
        (∑ j ∈ Finset.range t, A (j + 1) * Λ ^ j) * Λ :=
      (Finset.sum_mul _ _ _).symm
    rw [htail] at hsum
    have hA0_dvd : Λ ∣ A 0 := ⟨-(∑ j ∈ Finset.range t, A (j + 1) * Λ ^ j), by
      linear_combination hsum⟩
    have hA0_mod : A 0 %ₘ Λ = 0 := (modByMonic_eq_zero_iff_dvd hΛ).2 hA0_dvd
    have hA0_deg : (A 0).degree < Λ.degree := by
      by_cases h0 : A 0 = 0
      · rw [h0, degree_zero, degree_eq_natDegree hΛ.ne_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0, degree_eq_natDegree hΛ.ne_zero, natDegree_X_pow_card_sub_X,
          Nat.cast_lt]
        exact hdeg 0 (Finset.mem_range.mpr (Nat.zero_lt_succ t))
    have hA0_eq : A 0 = 0 := by
      rwa [(modByMonic_eq_self_iff hΛ).mpr hA0_deg] at hA0_mod
    have hmul0 : (∑ j ∈ Finset.range t, A (j + 1) * Λ ^ j) * Λ = 0 := by
      simpa [hA0_eq] using hsum
    have htail0 : ∑ j ∈ Finset.range t, A (j + 1) * Λ ^ j = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hΛ.ne_zero
    have ih := eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero t (fun j ↦ A (j + 1))
      (fun j hj ↦ hdeg (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))))
      htail0
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hA0_eq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      exact ih j (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hi)))

/-- Uniqueness of base-`Λ` digits: if `A = ∑ i ∈ range t, B i * Λ^i` with
`∀ i < t, (B i).natDegree < q`, then `baseLambdaCoeff F i A = if i < t then B i else 0`. -/
theorem baseLambdaCoeff_sum_mul_pow_eq {F : Type*} [Field F] [Fintype F]
    (t : ℕ) (B : ℕ → F[X]) (hdeg : ∀ i ∈ Finset.range t, (B i).natDegree < Fintype.card F) :
    ∀ i : ℕ,
      baseLambdaCoeff F i (∑ j ∈ Finset.range t, B j * (X ^ Fintype.card F - X) ^ j) =
        if i < t then B i else 0 := by
  set Λ : F[X] := X ^ Fintype.card F - X
  set A : F[X] := ∑ j ∈ Finset.range t, B j * Λ ^ j
  have hA_deg : A.natDegree < max t 1 * Fintype.card F := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [A, Fintype.card_pos]
    · have hmax : max t 1 = t := Nat.max_eq_left ht
      rw [hmax]
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.mul_pos ht Fintype.card_pos, fun j hj ↦ ?_⟩
      rw [Finset.mem_range] at hj
      have hj1 : (B j * Λ ^ j).natDegree ≤ (B j).natDegree + j * Fintype.card F := by
        refine (natDegree_mul_le).trans (add_le_add le_rfl ?_)
        rw [natDegree_pow, natDegree_X_pow_card_sub_X]
      have hBj := hdeg j (Finset.mem_range.mpr hj)
      have hle : j + 1 ≤ t := hj
      calc (B j * Λ ^ j).natDegree
          < Fintype.card F + j * Fintype.card F := by omega
        _ = (j + 1) * Fintype.card F := by ring
        _ ≤ t * Fintype.card F := Nat.mul_le_mul_right _ hle
  set M := max t 1
  have hdiff : ∑ j ∈ Finset.range M,
      ((if j < t then B j else 0) - baseLambdaCoeff F j A) * Λ ^ j = 0 := by
    have hsum1 : ∑ j ∈ Finset.range M, (if j < t then B j else 0) * Λ ^ j = A := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [A]
      · have hM : M = t := Nat.max_eq_left ht
        rw [hM]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h]
    have hsum2 : ∑ j ∈ Finset.range M, baseLambdaCoeff F j A * Λ ^ j = A :=
      (eq_sum_baseLambdaCoeff F M A hA_deg).symm
    simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  have hzero := eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero M _ (fun j _ ↦ by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (natDegree_baseLambdaCoeff_lt F j A))
    split_ifs with hj
    · exact hdeg j (Finset.mem_range.mpr hj)
    · simpa using Fintype.card_pos) hdiff
  intro i
  by_cases hiM : i < M
  · exact (sub_eq_zero.mp (hzero i (Finset.mem_range.mpr hiM))).symm
  · have hit : ¬ i < t := fun h ↦ hiM (h.trans_le (le_max_left t 1))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hit]
    refine baseLambdaCoeff_eq_zero_of_natDegree_lt F i A (hA_deg.trans_le ?_)
    exact Nat.mul_le_mul_right _ (by omega)

private noncomputable def baseLambdaRem (F : Type*) [Field F] [Fintype F] :
    ℕ → ℕ → F[X] → F[X]
  | 0, l, V => hasseDeriv l V
  | i + 1, l, V =>
    (if Fintype.card F ≤ l then baseLambdaRem F i (l - Fintype.card F) V else 0) -
      (if 1 ≤ l then baseLambdaRem F i (l - 1) V else 0)

private lemma natDegree_baseLambdaRem_le (F : Type*) [Field F] [Fintype F] :
    ∀ (i l : ℕ) (V : F[X]), (baseLambdaRem F i l V).natDegree ≤ V.natDegree
  | 0, l, V => (natDegree_hasseDeriv_le V l).trans (Nat.sub_le _ _)
  | i + 1, l, V => by
    dsimp [baseLambdaRem]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · exact natDegree_baseLambdaRem_le F i _ V
      · simp
    · split_ifs
      · exact natDegree_baseLambdaRem_le F i _ V
      · simp

private lemma baseLambdaRem_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] :
    ∀ (i l : ℕ) (V : F[X]), l < i → baseLambdaRem F i l V = 0
  | 0, _, _, h => by omega
  | i + 1, l, V, h => by
    dsimp [baseLambdaRem]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have h1 : (if Fintype.card F ≤ l then baseLambdaRem F i (l - Fintype.card F) V else 0) = 0 := by
      split_ifs with hl
      · exact baseLambdaRem_eq_zero_of_lt F i (l - Fintype.card F) V (by omega)
      · rfl
    have h2 : (if 1 ≤ l then baseLambdaRem F i (l - 1) V else 0) = 0 := by
      split_ifs with hl
      · exact baseLambdaRem_eq_zero_of_lt F i (l - 1) V (by omega)
      · rfl
    rw [h1, h2, sub_zero]

private lemma baseLambdaRem_self (F : Type*) [Field F] [Fintype F] :
    ∀ (i : ℕ) (V : F[X]), baseLambdaRem F i i V = (-1 : F[X]) ^ i * V
  | 0, V => by simp [baseLambdaRem]
  | i + 1, V => by
    dsimp [baseLambdaRem]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have h1 : (if Fintype.card F ≤ i + 1 then
        baseLambdaRem F i (i + 1 - Fintype.card F) V else 0) = 0 := by
      split_ifs with hl
      · exact baseLambdaRem_eq_zero_of_lt F i _ V (by omega)
      · rfl
    rw [h1, baseLambdaRem_self F i V, zero_sub, pow_succ]
    ring

private lemma X_pow_card_sub_X_dvd_hasseDeriv_mul_self (F : Type*) [Field F] [Fintype F]
    (f : F[X]) (l : ℕ) :
    (X ^ Fintype.card F - X : F[X]) ∣
      hasseDeriv l (f * (X ^ Fintype.card F - X)) -
        ((if Fintype.card F ≤ l then hasseDeriv (l - Fintype.card F) f else 0) -
          (if 1 ≤ l then hasseDeriv (l - 1) f else 0)) := by
  set Λ : F[X] := X ^ Fintype.card F - X
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [hasseDeriv_mul]
  have hterm : ∀ ij ∈ Finset.antidiagonal l,
      Λ ∣ (hasseDeriv ij.1 f * hasseDeriv ij.2 Λ -
        ((if ij.2 = 1 then -hasseDeriv (l - 1) f else 0) +
          (if ij.2 = q then hasseDeriv (l - q) f else 0))) := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rw [hasseDeriv_X_pow_card_sub_X]
    by_cases h0 : ij.2 = 0
    · have h0q : (0 : ℕ) ≠ q := by dsimp only [q]; omega
      simp only [h0, ↓reduceIte, zero_ne_one, add_zero, sub_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0q]
      exact dvd_mul_left Λ _
    · by_cases h1 : ij.2 = 1
      · have h1q : (1 : ℕ) ≠ q := by dsimp only [q]; omega
        have hfst : ij.1 = l - 1 := by omega
        simp [h1, h1q, hfst]
      · by_cases hqt : ij.2 = Fintype.card F
        · have h0' : Fintype.card F ≠ 0 := (Fintype.card_pos (α := F)).ne'
          have h1' : Fintype.card F ≠ 1 := (Fintype.one_lt_card (α := F)).ne'
          have hfst : ij.1 = l - Fintype.card F := by omega
          dsimp only [q]
          simp [hqt, h0', h1', hfst]
        · dsimp only [q]
          simp [h0, h1, hqt]
  have hsum_dvd : Λ ∣ (∑ ij ∈ Finset.antidiagonal l, hasseDeriv ij.1 f * hasseDeriv ij.2 Λ -
      ∑ ij ∈ Finset.antidiagonal l,
        ((if ij.2 = 1 then -hasseDeriv (l - 1) f else 0) +
          (if ij.2 = q then hasseDeriv (l - q) f else 0))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hterm
  have hsum_rhs : ∑ ij ∈ Finset.antidiagonal l,
      ((if ij.2 = 1 then -hasseDeriv (l - 1) f else 0) +
        (if ij.2 = q then hasseDeriv (l - q) f else 0)) =
      (if q ≤ l then hasseDeriv (l - q) f else 0) -
        (if 1 ≤ l then hasseDeriv (l - 1) f else 0) := by
    rw [Finset.sum_add_distrib]
    have s1 : ∑ ij ∈ Finset.antidiagonal l, (if ij.2 = 1 then -hasseDeriv (l - 1) f else 0) =
        if 1 ≤ l then -hasseDeriv (l - 1) f else 0 := by
      by_cases hl1 : 1 ≤ l
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl1 h, Finset.sum_eq_single (l - 1, 1)]
        · simp
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          exact ite_eq_right_iff.mpr fun h2 ↦
            absurd (by ext <;> omega : ab = (l - 1, 1)) hne
        · intro hm
          exfalso; apply hm
          rw [Finset.mem_antidiagonal]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl1]
        exact Finset.sum_eq_zero fun ab hab ↦ by
          rw [Finset.mem_antidiagonal] at hab
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hl1
    have s2 : ∑ ij ∈ Finset.antidiagonal l, (if ij.2 = q then hasseDeriv (l - q) f else 0) =
        if q ≤ l then hasseDeriv (l - q) f else 0 := by
      by_cases hlq : q ≤ l
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlq h, Finset.sum_eq_single (l - q, q)]
        · simp
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          exact ite_eq_right_iff.mpr fun h2 ↦
            absurd (by ext <;> (dsimp only [q] at *; omega)) hne
        · intro hm
          exfalso; apply hm
          rw [Finset.mem_antidiagonal]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlq]
        exact Finset.sum_eq_zero fun ab hab ↦ by
          rw [Finset.mem_antidiagonal] at hab
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hlq
    rw [s1, s2]
    split_ifs <;> ring
  rwa [hsum_rhs] at hsum_dvd

private lemma X_pow_card_sub_X_dvd_hasseDeriv_mul_pow_sub_rem (F : Type*) [Field F] [Fintype F]
    (V : F[X]) :
    ∀ (i l : ℕ),
      (X ^ Fintype.card F - X : F[X]) ∣
        hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i) - baseLambdaRem F i l V
  | 0, l => by simp [baseLambdaRem]
  | i + 1, l => by
    set Λ : F[X] := X ^ Fintype.card F - X
    have hmul : V * Λ ^ (i + 1) = (V * Λ ^ i) * Λ := by ring
    rw [hmul]
    have h1 := X_pow_card_sub_X_dvd_hasseDeriv_mul_self F (V * Λ ^ i) l
    have hq_dvd : Λ ∣ (if Fintype.card F ≤ l then
        hasseDeriv (l - Fintype.card F) (V * Λ ^ i) -
          baseLambdaRem F i (l - Fintype.card F) V else 0) := by
      split_ifs
      · exact X_pow_card_sub_X_dvd_hasseDeriv_mul_pow_sub_rem F V i (l - Fintype.card F)
      · exact dvd_zero Λ
    have h1_dvd : Λ ∣ (if 1 ≤ l then
        hasseDeriv (l - 1) (V * Λ ^ i) - baseLambdaRem F i (l - 1) V else 0) := by
      split_ifs
      · exact X_pow_card_sub_X_dvd_hasseDeriv_mul_pow_sub_rem F V i (l - 1)
      · exact dvd_zero Λ
    have hcomb := dvd_add h1 (dvd_sub hq_dvd h1_dvd)
    have h_eq :
        (hasseDeriv l (V * Λ ^ i * Λ) -
          ((if Fintype.card F ≤ l then hasseDeriv (l - Fintype.card F) (V * Λ ^ i) else 0) -
            (if 1 ≤ l then hasseDeriv (l - 1) (V * Λ ^ i) else 0))) +
        ((if Fintype.card F ≤ l then
            hasseDeriv (l - Fintype.card F) (V * Λ ^ i) -
              baseLambdaRem F i (l - Fintype.card F) V else 0) -
          (if 1 ≤ l then hasseDeriv (l - 1) (V * Λ ^ i) - baseLambdaRem F i (l - 1) V else 0)) =
        hasseDeriv l (V * Λ ^ i * Λ) - baseLambdaRem F (i + 1) l V := by
      dsimp [baseLambdaRem]
      split_ifs <;> ring
    rwa [h_eq] at hcomb

private lemma pseudoDeriv_sum_mul_pow_eq_sum_rem {F : Type*} [Field F] [Fintype F]
    (t l : ℕ) (A : ℕ → F[X]) (hdeg : ∀ i ∈ Finset.range t, (A i).natDegree < Fintype.card F) :
    pseudoDeriv F l (∑ i ∈ Finset.range t, A i * (X ^ Fintype.card F - X) ^ i) =
      ∑ i ∈ Finset.range t, baseLambdaRem F i l (A i) := by
  refine pseudoDeriv_eq_of_dvd_sub ?_ ?_
  · refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨Fintype.card_pos, fun i hi ↦ ?_⟩
    exact (natDegree_baseLambdaRem_le F i l (A i)).trans_lt (hdeg i hi)
  · rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ ↦ X_pow_card_sub_X_dvd_hasseDeriv_mul_pow_sub_rem F (A i) i l

/-- **Base-`Λ` pseudodegree characterization (`lem:pdeg-baselambda`)**: if
`A = ∑ i ∈ range t, A_i * (X ^ q - X) ^ i` with `(A_i).natDegree < q` for all `i < t`, then
`pdeg F A = (Finset.range t).sup (fun i ↦ (A_i).natDegree)`. -/
theorem pdeg_sum_mul_pow_eq_sup {F : Type*} [Field F] [Fintype F] (t : ℕ) (A : ℕ → F[X])
    (hdeg : ∀ i ∈ Finset.range t, (A i).natDegree < Fintype.card F) :
    pdeg F (∑ i ∈ Finset.range t, A i * (X ^ Fintype.card F - X) ^ i) =
      (Finset.range t).sup fun i ↦ (A i).natDegree := by
  set P := ∑ i ∈ Finset.range t, A i * (X ^ Fintype.card F - X) ^ i
  apply le_antisymm
  · refine pdeg_le_iff.mpr fun l ↦ ?_
    rw [pseudoDeriv_sum_mul_pow_eq_sum_rem t l A hdeg]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    exact (natDegree_baseLambdaRem_le F i l (A i)).trans
      (Finset.le_sup (f := fun i ↦ (A i).natDegree) hi)
  · refine Finset.sup_le fun l hl ↦ ?_
    have hstrong : ∀ m < t,
        (A m).natDegree ≤ (Finset.range (m + 1)).sup fun j ↦ (pseudoDeriv F j P).natDegree := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        have hpd := pseudoDeriv_sum_mul_pow_eq_sum_rem t m A hdeg
        have hsplit : ∑ i ∈ Finset.range t, baseLambdaRem F i m (A i) =
            (-1 : F[X]) ^ m * A m + ∑ i ∈ Finset.range m, baseLambdaRem F i m (A i) := by
          have hm1 : m + 1 ≤ t := hm
          rw [← Finset.sum_range_add_sum_Ico _ hm1, Finset.sum_range_succ, baseLambdaRem_self,
            add_comm (∑ i ∈ Finset.range m, _)]
          have htail0 : ∑ i ∈ Finset.Ico (m + 1) t, baseLambdaRem F i m (A i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              baseLambdaRem_eq_zero_of_lt F i m (A i) (Finset.mem_Ico.mp hi).1
          rw [htail0, add_zero]
        have hAm_eq : (-1 : F[X]) ^ m * A m =
            pseudoDeriv F m P - ∑ i ∈ Finset.range m, baseLambdaRem F i m (A i) := by
          rw [show P = ∑ i ∈ Finset.range t, A i * (X ^ Fintype.card F - X) ^ i from rfl, hpd,
            hsplit]
          ring
        have hAm_deg : (A m).natDegree = ((-1 : F[X]) ^ m * A m).natDegree := by
          have hneg : ((-1 : F[X]) ^ m * A m) = if Even m then A m else -A m := by
            rcases Nat.even_or_odd m with hm_ev | hm_od
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_ev h), hm_ev.neg_one_pow, one_mul]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hm_od)),
                hm_od.neg_one_pow, neg_one_mul]
          rw [hneg]
          split_ifs <;> simp
        rw [hAm_deg, hAm_eq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Finset.le_sup (f := fun j ↦ (pseudoDeriv F j P).natDegree)
            (Finset.mem_range.mpr (Nat.lt_succ_self m))
        · refine (natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
          rw [Finset.mem_range] at hi
          refine (natDegree_baseLambdaRem_le F i m (A i)).trans ((ih i hi (by omega)).trans ?_)
          exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hi.le))
    exact (hstrong l (Finset.mem_range.mp hl)).trans (Finset.sup_le fun j _ ↦
      natDegree_pseudoDeriv_le_pdeg F j P)

/-- **Algebraic characterization of pseudodegree (`lem:pdeg-baselambda`)**:
`pdeg F A = (Finset.range (A.natDegree / Fintype.card F + 1)).sup
  (fun i ↦ (baseLambdaCoeff F i A).natDegree)`. -/
theorem pdeg_eq_sup_baseLambdaCoeff (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    pdeg F A = (Finset.range (A.natDegree / Fintype.card F + 1)).sup
      fun i ↦ (baseLambdaCoeff F i A).natDegree := by
  have hlt : A.natDegree < (A.natDegree / Fintype.card F + 1) * Fintype.card F := by
    have hmod := Nat.div_add_mod A.natDegree (Fintype.card F)
    have hrem := Nat.mod_lt A.natDegree (Fintype.card_pos (α := F))
    nlinarith
  conv_lhs => rw [eq_sum_baseLambdaCoeff F (A.natDegree / Fintype.card F + 1) A hlt]
  exact pdeg_sum_mul_pow_eq_sup _ _ fun i _ ↦ natDegree_baseLambdaCoeff_lt F i A

/-- **Truncated pseudodegree criterion (`Section 5.1`)**: if `A.natDegree < M * Fintype.card F` and
`(pseudoDeriv F l A).natDegree ≤ k` for all `l < M`, then `pdeg F A ≤ k`. -/
theorem pdeg_le_of_natDegree_lt_of_forall_natDegree_pseudoDeriv_le {F : Type*} [Field F]
    [Fintype F] {A : F[X]} {M k : ℕ} (hdeg : A.natDegree < M * Fintype.card F)
    (hpd : ∀ l < M, (pseudoDeriv F l A).natDegree ≤ k) :
    pdeg F A ≤ k := by
  have hlt : A.natDegree < (A.natDegree / Fintype.card F + 1) * Fintype.card F := by
    have hmod := Nat.div_add_mod A.natDegree (Fintype.card F)
    have hrem := Nat.mod_lt A.natDegree (Fintype.card_pos (α := F))
    nlinarith
  set t := A.natDegree / Fintype.card F + 1
  have htM : t ≤ M := by
    by_contra h
    have hMt : M * Fintype.card F ≤ (A.natDegree / Fintype.card F) * Fintype.card F :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv_le : (A.natDegree / Fintype.card F) * Fintype.card F ≤ A.natDegree := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    omega
  rw [pdeg_eq_sup_baseLambdaCoeff]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hmM : m < M := hm.trans_le htM
  have hstrong : ∀ r ≤ m, (baseLambdaCoeff F r A).natDegree ≤ k := by
    intro r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      have hA_eq := eq_sum_baseLambdaCoeff F t A hlt
      have hr_t : r < t := by omega
      have hpd_eq : pseudoDeriv F r A =
          (-1 : F[X]) ^ r * baseLambdaCoeff F r A +
            ∑ i ∈ Finset.range r, baseLambdaRem F i r (baseLambdaCoeff F i A) := by
        conv_lhs => rw [hA_eq]
        rw [pseudoDeriv_sum_mul_pow_eq_sum_rem t r _ (fun i _ ↦ natDegree_baseLambdaCoeff_lt F i A)]
        rw [← Finset.sum_range_add_sum_Ico _ hr_t, Finset.sum_range_succ, baseLambdaRem_self,
          add_comm (∑ i ∈ Finset.range r, _)]
        have htail0 : ∑ i ∈ Finset.Ico (r + 1) t, baseLambdaRem F i r (baseLambdaCoeff F i A) = 0 :=
          Finset.sum_eq_zero fun i hi ↦
            baseLambdaRem_eq_zero_of_lt F i r _ (Finset.mem_Ico.mp hi).1
        rw [htail0, add_zero]
      have hAr_eq : (-1 : F[X]) ^ r * baseLambdaCoeff F r A =
          pseudoDeriv F r A -
            ∑ i ∈ Finset.range r, baseLambdaRem F i r (baseLambdaCoeff F i A) := by
        linear_combination -hpd_eq
      have hAr_deg : (baseLambdaCoeff F r A).natDegree =
          ((-1 : F[X]) ^ r * baseLambdaCoeff F r A).natDegree := by
        have hneg : ((-1 : F[X]) ^ r * baseLambdaCoeff F r A) =
            if Even r then baseLambdaCoeff F r A else -baseLambdaCoeff F r A := by
          rcases Nat.even_or_odd r with hr_ev | hr_od
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_ev h), hr_ev.neg_one_pow, one_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hr_od)),
              hr_od.neg_one_pow, neg_one_mul]
        rw [hneg]
        split_ifs <;> simp
      rw [hAr_deg, hAr_eq]
      refine (natDegree_sub_le _ _).trans (max_le (hpd r (by omega)) ?_)
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      exact (natDegree_baseLambdaRem_le F i r _).trans (ih i hi (by omega))
  exact hstrong m le_rfl

/-- **Monomial equivalence (forward, `Section 5.1`)**: any `A : F[X]` with `pdeg F A ≤ k`
expands as `∑ j ∈ range (t + 1), A_hat j * X ^ (j * q)` (`t = A.natDegree / q`) with each
`(A_hat j).natDegree ≤ k + t`. -/
theorem exists_sum_mul_X_pow_mul_card_of_pdeg_le {F : Type*} [Field F] [Fintype F]
    {A : F[X]} {k : ℕ} (hpdeg : pdeg F A ≤ k) :
    ∃ A_hat : ℕ → F[X],
      (∀ j ≤ A.natDegree / Fintype.card F,
        (A_hat j).natDegree ≤ k + A.natDegree / Fintype.card F) ∧
      A = ∑ j ∈ Finset.range (A.natDegree / Fintype.card F + 1),
        A_hat j * X ^ (j * Fintype.card F) := by
  classical
  set q := Fintype.card F
  set t := A.natDegree / q
  have hlt : A.natDegree < (t + 1) * q := by
    have hmod := Nat.div_add_mod A.natDegree q
    have hrem := Nat.mod_lt A.natDegree (Fintype.card_pos (α := F))
    dsimp only [t, q]
    nlinarith
  have hA := eq_sum_baseLambdaCoeff F (t + 1) A hlt
  have hdeg_coeff : ∀ i ∈ Finset.range (t + 1), (baseLambdaCoeff F i A).natDegree ≤ k := by
    intro i hi
    rw [pdeg_eq_sup_baseLambdaCoeff] at hpdeg
    exact (Finset.le_sup hi).trans hpdeg
  let A_hat : ℕ → F[X] := fun j ↦ ∑ i ∈ Finset.range (t + 1),
    if j ≤ i then
      baseLambdaCoeff F i A * C ((i.choose j : F) * (-1 : F) ^ (i - j)) * X ^ (i - j)
    else 0
  refine ⟨A_hat, fun j _ ↦ ?_, ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    dsimp only [Function.comp_def]
    split_ifs with hij
    · refine ((natDegree_mul_le).trans (add_le_add
        ((natDegree_mul_le).trans (add_le_add (hdeg_coeff i (Finset.mem_range.mpr hi))
          (natDegree_C _).le))
        (natDegree_X_pow_le _))).trans ?_
      omega
    · simp
  · conv_lhs => rw [hA]
    have hexp : ∀ i ∈ Finset.range (t + 1),
        baseLambdaCoeff F i A * (X ^ q - X : F[X]) ^ i =
          ∑ j ∈ Finset.range (t + 1),
            (if j ≤ i then
              baseLambdaCoeff F i A * C ((i.choose j : F) * (-1 : F) ^ (i - j)) * X ^ (i - j)
            else 0) * X ^ (j * q) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [sub_eq_add_neg, add_pow]
      have hsub : Finset.range (i + 1) ⊆ Finset.range (t + 1) := by
        dsimp only [t] at hi
        exact Finset.range_mono (by omega)
      have hpad : ∑ j ∈ Finset.range (i + 1),
            (X ^ q : F[X]) ^ j * (-X) ^ (i - j) * ((i.choose j : ℕ) : F[X]) =
          ∑ j ∈ Finset.range (t + 1),
            if j ≤ i then
              (X ^ q : F[X]) ^ j * (-X) ^ (i - j) * ((i.choose j : ℕ) : F[X])
            else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hle h).symm
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hnot
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul X q j, mul_comm q j, ← C_eq_natCast]
        simp only [map_mul, map_pow, map_neg, map_one, C_eq_natCast]
        ring
      · simp
    calc ∑ i ∈ Finset.range (t + 1), baseLambdaCoeff F i A * (X ^ q - X : F[X]) ^ i
        = ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (t + 1),
            (if j ≤ i then
              baseLambdaCoeff F i A * C ((i.choose j : F) * (-1 : F) ^ (i - j)) * X ^ (i - j)
            else 0) * X ^ (j * q) := Finset.sum_congr rfl hexp
      _ = ∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1),
            (if j ≤ i then
              baseLambdaCoeff F i A * C ((i.choose j : F) * (-1 : F) ^ (i - j)) * X ^ (i - j)
            else 0) * X ^ (j * q) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (t + 1), A_hat j * X ^ (j * q) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]

/-- **Monomial equivalence (converse, `Section 5.1`)**: if
`A = ∑ i ∈ range (t + 1), A_hat i * X ^ (i * q)` with `(A_hat i).natDegree ≤ k`, then
`A.natDegree ≤ t * q + k` and `pdeg F A ≤ k + t`. -/
theorem pdeg_sum_mul_X_pow_mul_card_le {F : Type*} [Field F] [Fintype F] (t k : ℕ)
    (A_hat : ℕ → F[X]) (hdeg : ∀ i ≤ t, (A_hat i).natDegree ≤ k) :
    (∑ i ∈ Finset.range (t + 1), A_hat i * X ^ (i * Fintype.card F)).natDegree ≤
        t * Fintype.card F + k ∧
      pdeg F (∑ i ∈ Finset.range (t + 1), A_hat i * X ^ (i * Fintype.card F)) ≤ k + t := by
  set q := Fintype.card F
  refine ⟨?_, ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    dsimp only [Function.comp_def]
    refine ((natDegree_mul_le).trans
      (add_le_add (hdeg i (by omega)) (natDegree_X_pow_le _))).trans ?_
    have him : i * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
    omega
  · have hpx : pdeg F (X : F[X]) ≤ 1 := (pdeg_le_natDegree F X).trans (by simp)
    have hpxq : pdeg F (X ^ q : F[X]) ≤ 1 := by
      have hsplit : (X ^ q : F[X]) = (X ^ q - X) + X := by ring
      rw [hsplit]
      exact (pdeg_add_le F _ _).trans (max_le (by
        rw [pdeg_X_pow_card_sub_X]; exact Nat.zero_le 1) hpx)
    refine (pdeg_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    have hipow : (X ^ (i * q) : F[X]) = (X ^ q) ^ i := by rw [← pow_mul, mul_comm q i]
    rw [hipow]
    refine (pdeg_mul_le F _ _).trans
      (add_le_add ((pdeg_le_natDegree F _).trans (hdeg i (by omega))) ?_)
    exact (pdeg_pow_le F (X ^ q) i).trans (by nlinarith)

end BaseLambda

/-! ### Multiplicities and high-multiplicity error locators (`Section 3`, `5.2`, `5.3`) -/

section MultiplicityAndLocators

/-- For any `A : F[X]`, `A.natDegree % Fintype.card F ≤ pdeg F A`. -/
theorem natDegree_mod_card_le_pdeg (F : Type*) [Field F] [Fintype F] (A : F[X]) :
    A.natDegree % Fintype.card F ≤ pdeg F A := by
  by_cases hA0 : A = 0
  · simp [hA0]
  · set q := Fintype.card F
    by_cases hAq : A.natDegree < q
    · rw [Nat.mod_eq_of_lt hAq, pdeg_eq_natDegree_of_natDegree_lt F hAq]
    · have hdiv_pos : 0 < A.natDegree / q := Nat.div_pos (by omega) Fintype.card_pos
      have hlt : A.natDegree < (A.natDegree / q + 1) * q := by
        have hmod := Nat.div_add_mod A.natDegree q
        have hrem := Nat.mod_lt A.natDegree (Fintype.card_pos (α := F))
        nlinarith
      have hA_eq := eq_sum_baseLambdaCoeff F (A.natDegree / q + 1) A hlt
      have hlead0 : baseLambdaCoeff F (A.natDegree / q) A ≠ 0 := by
        intro h0
        have hA_deg_lt : A.natDegree < (A.natDegree / q) * q := by
          conv_lhs => rw [hA_eq, Finset.sum_range_succ, h0, zero_mul, add_zero]
          refine (natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.mul_pos hdiv_pos Fintype.card_pos, fun i hi ↦ ?_⟩
          rw [Finset.mem_range] at hi
          dsimp only [Function.comp_def]
          have h1 : (baseLambdaCoeff F i A * (X ^ q - X) ^ i).natDegree ≤
              (baseLambdaCoeff F i A).natDegree + i * q := by
            refine (natDegree_mul_le).trans (add_le_add le_rfl ?_)
            rw [natDegree_pow, natDegree_X_pow_card_sub_X]
          have h2 := natDegree_baseLambdaCoeff_lt F i A
          have h3 : (i + 1) * q ≤ (A.natDegree / q) * q := Nat.mul_le_mul_right q hi
          rw [Nat.add_mul, one_mul] at h3
          dsimp only [q] at h1 h2 h3 ⊢
          omega
        have hdvd_le : (A.natDegree / q) * q ≤ A.natDegree := by
          rw [mul_comm]; exact Nat.mul_div_le _ _
        omega
      have htop_deg : (baseLambdaCoeff F (A.natDegree / q) A).natDegree = A.natDegree % q := by
        set Λ : F[X] := X ^ q - X
        have hrem_lt : (∑ i ∈ Finset.range (A.natDegree / q),
            baseLambdaCoeff F i A * Λ ^ i).degree <
            (baseLambdaCoeff F (A.natDegree / q) A * Λ ^ (A.natDegree / q)).degree := by
          have h_top_deg :
              (baseLambdaCoeff F (A.natDegree / q) A * Λ ^ (A.natDegree / q)).natDegree =
                (baseLambdaCoeff F (A.natDegree / q) A).natDegree + (A.natDegree / q) * q := by
            rw [natDegree_mul hlead0 (pow_ne_zero _ (monic_X_pow_card_sub_X F).ne_zero),
              natDegree_pow, natDegree_X_pow_card_sub_X]
          have htop_ne :
              baseLambdaCoeff F (A.natDegree / q) A * Λ ^ (A.natDegree / q) ≠ 0 :=
            mul_ne_zero hlead0 (pow_ne_zero _ (monic_X_pow_card_sub_X F).ne_zero)
          rw [degree_eq_natDegree htop_ne, h_top_deg]
          refine (degree_sum_le _ _).trans_lt ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hi0 : baseLambdaCoeff F i A = 0
          · rw [hi0, zero_mul, degree_zero]
            exact WithBot.bot_lt_coe _
          · have hi_ne : baseLambdaCoeff F i A * Λ ^ i ≠ 0 :=
              mul_ne_zero hi0 (pow_ne_zero _ (monic_X_pow_card_sub_X F).ne_zero)
            rw [degree_eq_natDegree hi_ne, Nat.cast_lt,
              natDegree_mul hi0 (pow_ne_zero _ (monic_X_pow_card_sub_X F).ne_zero),
              natDegree_pow, natDegree_X_pow_card_sub_X]
            have h2 := natDegree_baseLambdaCoeff_lt F i A
            have h3 : (i + 1) * q ≤ (A.natDegree / q) * q := Nat.mul_le_mul_right q hi
            rw [Nat.add_mul, one_mul] at h3
            dsimp only [q] at h2 h3 ⊢
            omega
        have h_nat : A.natDegree =
            (baseLambdaCoeff F (A.natDegree / q) A).natDegree + (A.natDegree / q) * q := by
          conv_lhs => rw [hA_eq, Finset.sum_range_succ]
          rw [natDegree_add_eq_right_of_degree_lt hrem_lt,
            natDegree_mul hlead0 (pow_ne_zero _ (monic_X_pow_card_sub_X F).ne_zero),
            natDegree_pow, natDegree_X_pow_card_sub_X]
        have hmod := Nat.div_add_mod A.natDegree q
        nlinarith
      rw [← htop_deg, pdeg_eq_sup_baseLambdaCoeff]
      exact Finset.le_sup (f := fun i ↦ (baseLambdaCoeff F i A).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))

private lemma hasseDeriv_mul_pow_card_sub_X_eq_zero_of_lt_mod (F : Type*) [Field F] [Fintype F]
    {V : F[X]} {k : ℕ} (hV : V.natDegree ≤ k) (hkq : k < Fintype.card F) :
    ∀ (i l : ℕ), k + i < l % Fintype.card F →
      hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i) = 0
  | 0, l, hl => by
    simp only [pow_zero, mul_one, add_zero] at hl ⊢
    have hlt : V.natDegree < l := hV.trans_lt (hl.trans_le (Nat.mod_le l _))
    exact hasseDeriv_eq_zero_of_lt_natDegree V l hlt
  | i + 1, l, hl => by
    set Λ : F[X] := X ^ Fintype.card F - X
    have hmul : V * Λ ^ (i + 1) = (V * Λ ^ i) * Λ := by ring
    rw [hmul, hasseDeriv_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [hasseDeriv_X_pow_card_sub_X]
    split_ifs with h0 h1 hq_eq
    · have hih : k + i < ab.1 % Fintype.card F := by
        have : ab.1 = l := by omega
        rw [this]; omega
      rw [hasseDeriv_mul_pow_card_sub_X_eq_zero_of_lt_mod F hV hkq i ab.1 hih, zero_mul]
    · have hl_mod_pos : 1 ≤ l % Fintype.card F := by omega
      have hsub_mod : (l - 1) % Fintype.card F = l % Fintype.card F - 1 := by
        have hq0 := Nat.div_add_mod l (Fintype.card F)
        have hmod_lt := Nat.mod_lt l (Fintype.card_pos (α := F))
        have hl1 : 1 ≤ l := hl_mod_pos.trans (Nat.mod_le l _)
        have hsplit : l - 1 = Fintype.card F * (l / Fintype.card F) +
            (l % Fintype.card F - 1) := by omega
        rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hih : k + i < ab.1 % Fintype.card F := by
        have : ab.1 = l - 1 := by omega
        rw [this, hsub_mod]
        omega
      rw [hasseDeriv_mul_pow_card_sub_X_eq_zero_of_lt_mod F hV hkq i ab.1 hih, zero_mul]
    · have hsub_mod : (l - Fintype.card F) % Fintype.card F = l % Fintype.card F := by
        have hlq : Fintype.card F ≤ l := by omega
        conv_rhs => rw [← Nat.sub_add_cancel hlq, Nat.add_mod_right]
      have hih : k + i < ab.1 % Fintype.card F := by
        have : ab.1 = l - Fintype.card F := by omega
        rw [this, hsub_mod]
        omega
      rw [hasseDeriv_mul_pow_card_sub_X_eq_zero_of_lt_mod F hV hkq i ab.1 hih, zero_mul]
    · simp

/-- **Lemma (`lem:factormult`, Section 3 & Section 5.2)**: if `k < q`, `C ≠ 0` has the form
`∑ i ∈ range t, C_i * (X ^ q - X) ^ i` with `(C_i).natDegree ≤ k`, `H` is irreducible, and
`H ^ μ ∣ C` with `¬ H ^ (μ + 1) ∣ C`, then `μ % q ≤ k + t - 1`. -/
theorem mod_card_le_of_dvd_sum_mul_pow {F : Type*} [Field F] [Fintype F]
    {k t μ : ℕ} (hk : k < Fintype.card F) {C_coeff : ℕ → F[X]}
    (hdeg : ∀ i ∈ Finset.range t, (C_coeff i).natDegree ≤ k)
    (hC0 : (∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i) ≠ 0)
    {H : F[X]} (hHirr : Irreducible H) (hdvd : H ^ μ ∣ ∑ i ∈ Finset.range t,
      C_coeff i * (X ^ Fintype.card F - X) ^ i)
    (hndvd : ¬ H ^ (μ + 1) ∣ ∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i) :
    μ % Fintype.card F ≤ k + t - 1 := by
  set C_poly := ∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    simp [C_poly, this] at hC0
  by_contra hlt
  have hge : k + t ≤ μ % Fintype.card F := by omega
  have hderiv0 : hasseDeriv μ C_poly = 0 := by
    rw [show C_poly = ∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i from rfl,
      map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact hasseDeriv_mul_pow_card_sub_X_eq_zero_of_lt_mod F (hdeg i (Finset.mem_range.mpr hi)) hk
      i μ (by omega)
  have : Fact (Irreducible H) := ⟨hHirr⟩
  let K := AdjoinRoot H
  let ι : F →+* K := AdjoinRoot.of H
  let α : K := AdjoinRoot.root H
  have hHsep : H.Separable := PerfectField.separable_iff_squarefree.mpr hHirr.squarefree
  have hHmap_sep : (H.map ι).Separable := hHsep.map
  have hHmap_ne0 : H.map ι ≠ 0 := Polynomial.map_ne_zero hHirr.ne_zero
  have hH_root : (H.map ι).IsRoot α := AdjoinRoot.isRoot_root H
  have hH_mult : (H.map ι).rootMultiplicity α = 1 := by
    refine le_antisymm (rootMultiplicity_le_one_of_separable hHmap_sep α) ?_
    exact (le_rootMultiplicity_iff hHmap_ne0).mpr (by simpa using dvd_iff_isRoot.mpr hH_root)
  obtain ⟨H', hH_eq, hH'_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (H.map ι)
    hHmap_ne0 α
  rw [hH_mult, pow_one] at hH_eq
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ndvd : ¬ H ∣ Q := fun ⟨R, hR⟩ ↦ hndvd ⟨R, by rw [hQ, hR]; ring⟩
  have hQ_eval_ne : (Q.map ι).eval α ≠ 0 := by
    intro h0
    have hae : Polynomial.aeval α Q = 0 := by
      rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, ← eval_map]
      exact h0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hae
    exact hQ_ndvd hae
  have hQ_ndvd_X : ¬ (X - C α) ∣ Q.map ι := by
    intro h
    exact hQ_eval_ne (dvd_iff_isRoot.mp h)
  have hCmap_ne0 : C_poly.map ι ≠ 0 := Polynomial.map_ne_zero hC0
  have hCmap_eq : C_poly.map ι = (X - C α) ^ μ * (H' ^ μ * Q.map ι) := by
    rw [hQ, Polynomial.map_mul, Polynomial.map_pow, hH_eq, mul_pow]
    ring
  have hnot_dvd_tail : ¬ (X - C α) ∣ H' ^ μ * Q.map ι := by
    intro hd
    have hprime : Prime (X - C α) := prime_X_sub_C α
    rcases hprime.dvd_or_dvd hd with h1 | h2
    · exact hH'_ndvd (hprime.dvd_of_dvd_pow h1)
    · exact hQ_ndvd_X h2
  have hC_mult : (C_poly.map ι).rootMultiplicity α = μ := by
    refine le_antisymm ((rootMultiplicity_le_iff hCmap_ne0 α μ).mpr ?_)
      ((le_rootMultiplicity_iff hCmap_ne0).mpr ⟨H' ^ μ * Q.map ι, hCmap_eq⟩)
    intro ⟨R, hR⟩
    rw [hCmap_eq, pow_succ, mul_assoc] at hR
    have hcancel := mul_left_cancel₀ (pow_ne_zero μ (X_sub_C_ne_zero α)) hR
    exact hnot_dvd_tail ⟨R, hcancel⟩
  have hne := eval_hasseDeriv_rootMultiplicity_ne_zero hCmap_ne0 α
  rw [hC_mult, hasseDeriv_map, hderiv0, Polynomial.map_zero, eval_zero] at hne
  exact hne rfl

/-- Pseudodegree form of `lem:factormult` (`Section 5.2`, lines 1622–1626): if `C ≠ 0` has
`pdeg F C ≤ k` and `C.natDegree ≤ D`, `H` is irreducible, `H ^ μ ∣ C`, and `¬ H ^ (μ + 1) ∣ C`,
then `μ % q ≤ k + D / q`. -/
theorem mod_card_le_of_dvd_of_pdeg_le {F : Type*} [Field F] [Fintype F]
    {k D μ : ℕ} {C_poly : F[X]} (hC0 : C_poly ≠ 0) (hpdeg : pdeg F C_poly ≤ k)
    (hdeg : C_poly.natDegree ≤ D) {H : F[X]} (hHirr : Irreducible H) (hdvd : H ^ μ ∣ C_poly)
    (hndvd : ¬ H ^ (μ + 1) ∣ C_poly) :
    μ % Fintype.card F ≤ k + D / Fintype.card F := by
  by_cases hkq : k < Fintype.card F
  · have hlt : C_poly.natDegree < (D / Fintype.card F + 1) * Fintype.card F := by
      have hmod := Nat.div_add_mod D (Fintype.card F)
      have hrem := Nat.mod_lt D (Fintype.card_pos (α := F))
      nlinarith
    have hC_eq := eq_sum_baseLambdaCoeff F (D / Fintype.card F + 1) C_poly hlt
    have hcoeff_deg : ∀ i ∈ Finset.range (D / Fintype.card F + 1),
        (baseLambdaCoeff F i C_poly).natDegree ≤ k := by
      intro i _
      by_cases hi : i < C_poly.natDegree / Fintype.card F + 1
      · rw [pdeg_eq_sup_baseLambdaCoeff] at hpdeg
        exact (Finset.le_sup (Finset.mem_range.mpr hi)).trans hpdeg
      · have hC_lt : C_poly.natDegree < i * Fintype.card F := by
          have h1 : (C_poly.natDegree / Fintype.card F + 1) * Fintype.card F ≤
              i * Fintype.card F := Nat.mul_le_mul_right _ (by omega)
          have hmod := Nat.div_add_mod C_poly.natDegree (Fintype.card F)
          have hrem := Nat.mod_lt C_poly.natDegree (Fintype.card_pos (α := F))
          nlinarith
        rw [baseLambdaCoeff_eq_zero_of_natDegree_lt F i C_poly hC_lt, natDegree_zero]
        exact Nat.zero_le _
    rw [hC_eq] at hC0 hdvd hndvd
    have hres := mod_card_le_of_dvd_sum_mul_pow hkq hcoeff_deg hC0 hHirr hdvd hndvd
    have hsub : k + (D / Fintype.card F + 1) - 1 = k + D / Fintype.card F := by
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
    exact hres.trans (le_of_eq hsub)
  · exact (Nat.mod_lt μ Fintype.card_pos).le.trans
      ((Nat.le_of_not_lt hkq).trans (Nat.le_add_right _ _))

/-- Existence of a nonzero base-`Λ` tuple `E_coeff : ℕ → F[X]` with `(E_coeff i).natDegree ≤ h`
whose associated pseudopolynomial `E = ∑ i, E_coeff i * Λ ^ i` vanishes with multiplicity at least
`M` on `S : Finset F`, provided `S.card * M < c * (h + 1)`. -/
theorem exists_sum_mul_pow_vanishing_hasseDeriv {F : Type*} [Field F] [Fintype F]
    {S : Finset F} {c h M : ℕ} (hhq : h < Fintype.card F) (hcount : S.card * M < c * (h + 1)) :
    ∃ (E_coeff : ℕ → F[X]),
      (∀ i < c, (E_coeff i).natDegree ≤ h) ∧
      (∑ i ∈ Finset.range c, E_coeff i * (X ^ Fintype.card F - X) ^ i) ≠ 0 ∧
      (∀ α ∈ S, ∀ l < M,
        (hasseDeriv l (∑ i ∈ Finset.range c, E_coeff i * (X ^ Fintype.card F - X) ^ i)).eval α =
          0) := by
  classical
  set Λ : F[X] := X ^ Fintype.card F - X
  let polyOf : (Fin c → Fin (h + 1) → F) →ₗ[F] F[X] :=
    { toFun := fun v ↦ ∑ i : Fin c,
        (∑ j : Fin (h + 1), C (v i j) * X ^ (j : ℕ)) * Λ ^ (i : ℕ)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
          smul_eq_C_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  let T : (Fin c → Fin (h + 1) → F) →ₗ[F] ({α : F // α ∈ S} × Fin M → F) :=
    { toFun := fun v p ↦ (hasseDeriv (p.2 : ℕ) (polyOf v)).eval p.1.1
      map_add' := fun u v ↦ by
        ext p; simp [map_add]
      map_smul' := fun a v ↦ by
        ext p; simp [map_smul, eval_smul, smul_eq_mul] }
  have hdimV : Module.finrank F (Fin c → Fin (h + 1) → F) = c * (h + 1) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  have hdimW : Module.finrank F ({α : F // α ∈ S} × Fin M → F) = S.card * M := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨v, hv0, hTv0⟩ := exists_ne_zero_ker_of_finrank_lt T (by omega)
  let E_coeff : ℕ → F[X] := fun i ↦
    if hi : i < c then ∑ j : Fin (h + 1), C (v ⟨i, hi⟩ j) * X ^ (j : ℕ) else 0
  have hcoeff_deg : ∀ i < c, (E_coeff i).natDegree ≤ h := by
    intro i hi
    dsimp only [E_coeff]
    split_ifs
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
    exact ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans
      (Nat.lt_succ_iff.mp j.isLt)
  have hsum_eq : ∑ i ∈ Finset.range c, E_coeff i * Λ ^ i = polyOf v := by
    dsimp [polyOf]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ E_coeff i * Λ ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [E_coeff]
    split_ifs
    · rfl
    · exact absurd i.isLt ‹_›
  have hpoly_ne0 : polyOf v ≠ 0 := by
    intro h0
    apply hv0
    rw [← hsum_eq] at h0
    have hcoeff_zero := eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero c E_coeff
      (fun i hi ↦ (hcoeff_deg i (Finset.mem_range.mp hi)).trans_lt hhq) h0
    ext i j
    have hi0 := hcoeff_zero i.1 (Finset.mem_range.mpr i.isLt)
    dsimp only [E_coeff] at hi0
    split_ifs at hi0
    · have hc := congrArg (fun p : F[X] ↦ p.coeff j.1) hi0
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simp only [↓reduceIte] at hc
        exact hc
      · intro k _ hkj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hkj
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · exact absurd i.isLt ‹_›
  refine ⟨E_coeff, hcoeff_deg, by rwa [hsum_eq], fun α hα l hl ↦ ?_⟩
  rw [hsum_eq]
  exact congrFun hTv0 (⟨α, hα⟩, ⟨l, hl⟩)

/-- **High-multiplicity error-locator existence (`Section 5.3`, lines 1643–1646, repaired)**:
for `S : Finset F`, `k ≤ Fintype.card F`, and `S.card * M < c * k`, there exists a nonzero
`A : F[X]` with `A.natDegree < c * Fintype.card F`, `pdeg F A < k`, and
`∀ α ∈ S, ∀ l < M, (hasseDeriv l A).eval α = 0`. Adding `hkq : k ≤ Fintype.card F` repairs
the source statement (see `error_locator_counterexample` in `Errata.lean`). -/
theorem exists_pseudopoly_vanishing_hasseDeriv {F : Type*} [Field F] [Fintype F]
    {S : Finset F} {c k M : ℕ} (hkq : k ≤ Fintype.card F) (hcount : S.card * M < c * k) :
    ∃ A : F[X], A ≠ 0 ∧ A.natDegree < c * Fintype.card F ∧ pdeg F A < k ∧
      ∀ α ∈ S, ∀ l < M, (hasseDeriv l A).eval α = 0 := by
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    simp [this] at hcount
  have hcpos : 1 ≤ c := by
    by_contra hc0
    have : c = 0 := by omega
    simp [this] at hcount
  obtain ⟨E_coeff, hdeg, hE0, hvan⟩ :=
    exists_sum_mul_pow_vanishing_hasseDeriv (S := S) (c := c) (h := k - 1) (M := M)
      (by omega) (by rwa [Nat.sub_add_cancel hkpos])
  set Λ : F[X] := X ^ Fintype.card F - X
  set E := ∑ i ∈ Finset.range c, E_coeff i * Λ ^ i
  refine ⟨E, hE0, ?_, ?_, hvan⟩
  · refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.mul_pos hcpos Fintype.card_pos, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    dsimp only [Function.comp_def]
    have h1 : (E_coeff i * Λ ^ i).natDegree ≤ (E_coeff i).natDegree + i * Fintype.card F := by
      refine (natDegree_mul_le).trans (add_le_add le_rfl ?_)
      rw [natDegree_pow, natDegree_X_pow_card_sub_X]
    have h2 : (E_coeff i).natDegree < Fintype.card F := (hdeg i hi).trans_lt (by omega)
    have h3 : (i + 1) * Fintype.card F ≤ c * Fintype.card F := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h3
    omega
  · rw [pdeg_sum_mul_pow_eq_sup c E_coeff (fun i hi ↦
      (hdeg i (Finset.mem_range.mp hi)).trans_lt (by omega))]
    refine (Finset.sup_lt_iff hkpos).2 fun i hi ↦ ?_
    exact (hdeg i (Finset.mem_range.mp hi)).trans_lt (by omega)

end MultiplicityAndLocators

end Papers.arxiv_2601_07137
