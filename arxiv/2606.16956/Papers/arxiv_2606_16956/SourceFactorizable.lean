module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import PaperLib.Order.MobiusInversion.Radical
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Source-Factorizable DAG Assignments and Matrix Enumerators

Formalizes Sections 2.2 and 3 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`), under
standard Lean axioms.

## Main declarations

- `toStrictIncidence`, `pow_card_eq_zero_of_strictUpper`, `inv_one_sub_eq_sum_pow_of_strictUpper`,
  `inv_one_sub_apply_eq_rec_of_strictUpper`, `pow_apply_eq_sum_chainProd_of_strictUpper`,
  `inv_one_sub_apply_eq_sum_chainProd_of_strictUpper`, `inv_one_sub_submatrix_Icc_eq`:
  nilpotency, finite geometric inverse, entry recursion, strict-chain formulation, and interval
  compression for strictly upper-triangular matrices over any finite locally finite partial order.
- `dagSubgraphs`, `DAGAssignment`, `nonSinkSourceSet`, `attachingSetAt`,
  `IsSourceFactorizable`, `attachingSet`, `attachingWeight`, `attachingWeightMatrix`, `sinkSet`,
  `sinkNonSinkSourceSet`: DAG assignments, source-factorizability axioms, attaching sets, and the
  attaching weight matrix.
- `attachingSplitEquiv`, `setWeight_sinkNonSinkSourceSet`, `setWeight_sinkSet_eq_inv_one_sub`,
  `setWeight_sinkSet_rec`, `setWeight_sinkSet_eq_sum_chainProd`,
  `setWeight_sinkSet_eq_sum_neg_one_pow_chainProd`: decomposition of $\mathcal{B}_S(T, U)$, the
  matrix enumerator $w(\mathcal{D}_S(U)) = (I - M)^{-1}_{S, U}$, the recursion formula, and both
  chain formulations.
- `CompleteVertex`, `inForestAssignment`, `isSourceFactorizable_inForestAssignment`,
  `inForest_attachingWeight`, `targetSpec_inForest_attachingWeight`, `walkLenTwoAssignment`,
  `not_isSourceFactorizable_walkLenTwoAssignment`: the in-forest source-factorizable example and
  the walk-length-2 counterexample on `CompleteVertex (Fin 10)`.

## Source correspondence

- `main.tex`: Section 2.2
  (`\label{subsection_stability_source_factor}`, Figures `\label{fig_00016}` and
  `\label{fig_00019}`, Example `\label{ex:DAG_assignment_setup_1}`) and Section 3
  (`\label{sec:weighted_enumeration_source_factorizable_DAGs}`, Lemma
  `\label{Expressing w(DUS) by w(BSTU)-Prop}`, Theorem
  `\label{thm_source_factorizable_matrix_enumerator}`, Remark
  `\label{subsec:matrix_enumerators_chains}`, Corollary
  `\label{Hyperforest enumerator chain formulation-Prop}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Papers.arxiv_2606_16956

/-! ### Strictly Upper-Triangular Matrices on Finite Posets and Chain Sums -/

section StrictlyUpperPosetMatrices

/-- Interpret a strictly upper-triangular matrix `X : Matrix P P R` on a poset `P` as an element
of `IncidenceAlgebra R P`. -/
def toStrictIncidence {P R : Type*} [PartialOrder P] [Zero R] (X : Matrix P P R)
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : IncidenceAlgebra R P where
  toFun b c := X b c
  eq_zero_of_not_le' b c hbc := by by_contra hne; exact hbc (hX b c hne).le

theorem toStrictIncidence_def {P R : Type*} [PartialOrder P] [Zero R] (X : Matrix P P R)
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : ⇑(toStrictIncidence X hX) = fun b c ↦ X b c := rfl

@[simp, grind =]
theorem toStrictIncidence_apply {P R : Type*} [PartialOrder P] [Zero R] (X : Matrix P P R)
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) (b c : P) : toStrictIncidence X hX b c = X b c := rfl

theorem toStrictIncidence_mem_strictIdeal {P R : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] [Semiring R] {X : Matrix P P R} (hX : ∀ b c : P, X b c ≠ 0 → b < c) :
    toStrictIncidence X hX ∈ IncidenceAlgebra.strictIdeal R P := by
  rw [IncidenceAlgebra.mem_strictIdeal_iff]
  intro a; by_contra hne; exact (hX a a hne).false

@[simp]
theorem toMatrixAlgHom_toStrictIncidence {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) :
    IncidenceAlgebra.toMatrixAlgHom (toStrictIncidence X hX) = X := by ext b c; rfl

/-- Any strictly upper-triangular matrix on a finite poset `P` satisfies `X ^ |P| = 0`. -/
theorem pow_card_eq_zero_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : X ^ Fintype.card P = 0 := by
  rw [← toMatrixAlgHom_toStrictIncidence hX, ← map_pow,
    IncidenceAlgebra.pow_card_eq_zero_of_mem_strictIdeal (toStrictIncidence_mem_strictIdeal hX),
    map_zero]

/-- Any strictly upper-triangular matrix on a finite poset `P` is nilpotent. -/
theorem isNilpotent_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : IsNilpotent X :=
  ⟨Fintype.card P, pow_card_eq_zero_of_strictUpper hX⟩

/-- `1 - X` is a unit whenever `X` is strictly upper-triangular on a finite poset `P`. -/
theorem isUnit_one_sub_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : IsUnit (1 - X) :=
  (isNilpotent_of_strictUpper hX).isUnit_one_sub

theorem isUnit_det_one_sub_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) : IsUnit (1 - X).det :=
  (1 - X).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_strictUpper hX)

private lemma inv_one_sub_of_pow_eq_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {k : ℕ} (hk : A ^ k = 0) :
    (1 - A)⁻¹ = ∑ d ∈ Finset.range k, A ^ d := by
  have hdet : IsUnit (1 - A).det :=
    (1 - A).isUnit_iff_isUnit_det.mp (IsNilpotent.isUnit_one_sub ⟨k, hk⟩)
  calc
    (1 - A)⁻¹ = 1 * (1 - A)⁻¹ := (one_mul _).symm
    _ = ((∑ d ∈ Finset.range k, A ^ d) * (1 - A)) * (1 - A)⁻¹ := by
          rw [geom_sum_mul_neg, hk, sub_zero]
    _ = ∑ d ∈ Finset.range k, A ^ d := by
          rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- Finite geometric series expansion `(1 - X)⁻¹ = ∑_{d < |P|} X^d`. -/
theorem inv_one_sub_eq_sum_pow_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) :
    (1 - X)⁻¹ = ∑ d ∈ Finset.range (Fintype.card P), X ^ d :=
  inv_one_sub_of_pow_eq_zero (pow_card_eq_zero_of_strictUpper hX)

theorem pow_apply_eq_zero_of_not_le_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) (d : ℕ) {b c : P} (hbc : ¬ b ≤ c) :
    (X ^ d) b c = 0 := by
  rw [← toMatrixAlgHom_toStrictIncidence hX, ← map_pow, IncidenceAlgebra.toMatrixAlgHom_apply]
  exact ((toStrictIncidence X hX) ^ d).apply_eq_zero_of_not_le hbc

theorem inv_one_sub_apply_eq_zero_of_not_le_of_strictUpper {P R : Type*} [PartialOrder P]
    [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) {b c : P} (hbc : ¬ b ≤ c) :
    (1 - X)⁻¹ b c = 0 := by
  rw [inv_one_sub_eq_sum_pow_of_strictUpper hX, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun d _ ↦ pow_apply_eq_zero_of_not_le_of_strictUpper hX d hbc

/-- Entrywise recursion for `(1 - X)⁻¹`:
`(1 - X)⁻¹ b c = δ_{b, c} + ∑_{t ∈ [b, c)} (1 - X)⁻¹ b t * X t c`. -/
theorem inv_one_sub_apply_eq_rec_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) (b c : P) :
    (1 - X)⁻¹ b c = (if b = c then 1 else 0) +
      ∑ t ∈ Finset.Ico b c, (1 - X)⁻¹ b t * X t c := by
  have hmul : (1 - X)⁻¹ = 1 + (1 - X)⁻¹ * X := by
    have h1 := Matrix.nonsing_inv_mul (1 - X) (isUnit_det_one_sub_of_strictUpper hX)
    rw [Matrix.mul_sub, Matrix.mul_one] at h1; exact eq_add_of_sub_eq h1
  have hval := congr_fun (congr_fun hmul b) c
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply] at hval; rw [hval]; congr 1; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
  rw [Finset.mem_Ico, not_and_or] at ht
  rcases ht with hbt | htc
  · rw [inv_one_sub_apply_eq_zero_of_not_le_of_strictUpper hX hbt, zero_mul]
  · have h0 : X t c = 0 := by by_contra hne; exact htc (hX t c hne)
    rw [h0, mul_zero]

section ChainProducts

theorem chainProd_congr {α R : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    [CommMonoid R] {f g : α → α → R} {C : Finset α}
    (hfg : ∀ x ∈ C, ∀ y ∈ C, x < y → f x y = g x y) : chainProd f C = chainProd g C := by
  by_cases hc : IsChain (· < ·) (C : Set α)
  · rw [chainProd_of_isChain f hc, chainProd_of_isChain g hc]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let e := chainOrderIsoFin C hc
    exact hfg _ (e ⟨i.1, by omega⟩).2 _ (e ⟨i.1 + 1, by omega⟩).2
      (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1)))
  · rw [chainProd_of_not_isChain f hc, chainProd_of_not_isChain g hc]

theorem chainProd_mul {α R : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    [CommMonoid R] (f g : α → α → R) (C : Finset α) :
    chainProd (fun x y ↦ f x y * g x y) C = chainProd f C * chainProd g C := by
  by_cases hc : IsChain (· < ·) (C : Set α)
  · rw [chainProd_of_isChain _ hc, chainProd_of_isChain f hc, chainProd_of_isChain g hc,
      Finset.prod_mul_distrib]
  · rw [chainProd_of_not_isChain _ hc, chainProd_of_not_isChain f hc,
      chainProd_of_not_isChain g hc, mul_one]

/-- Entry `(X ^ d) b c` equals the sum of `chainProd X C` over all endpoint-inclusive strict
chains `C ∈ strictChainFinsetsIcc b c` of length `d`. -/
theorem pow_apply_eq_sum_chainProd_of_strictUpper {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) (d : ℕ) (b c : P) :
    (X ^ d) b c = ∑ C ∈ (PosetChain.strictChainFinsetsIcc b c).filter (fun C ↦ chainLen C = d),
      chainProd (fun x y ↦ X x y) C := by
  induction d generalizing c with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hbc : b = c
    · subst hbc
      have hfil :
          (PosetChain.strictChainFinsetsIcc b b).filter (fun C ↦ chainLen C = 0) = {{b}} := by
        ext C; rw [PosetChain.strictChainFinsetsIcc_self, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, by simp [h, chainLen_def]⟩⟩
      rw [ite_eq_left rfl, hfil, Finset.sum_singleton, chainProd_singleton]
    · have hfil : (PosetChain.strictChainFinsetsIcc b c).filter (fun C ↦ chainLen C = 0) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun C hC ↦ by
          obtain ⟨hCm, hl⟩ := Finset.mem_filter.1 hC
          have h2 := Finset.card_le_card (Finset.insert_subset_iff.2
            ⟨(PosetChain.mem_strictChainFinsetsIcc.1 hCm).2.2.1,
              Finset.singleton_subset_iff.2 (PosetChain.mem_strictChainFinsetsIcc.1 hCm).2.2.2⟩)
          rw [Finset.card_pair hbc] at h2
          rw [chainLen_def] at hl
          omega
      rw [ite_eq_right hbc, hfil, Finset.sum_empty]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum_ico : ∑ t : P, (X ^ d) b t * X t c = ∑ t ∈ Finset.Ico b c, (X ^ d) b t * X t c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
      rw [Finset.mem_Ico, not_and_or] at ht
      rcases ht with hbt | htc
      · rw [pow_apply_eq_zero_of_not_le_of_strictUpper hX d hbt, zero_mul]
      · have h0 : X t c = 0 := by by_contra hne; exact htc (hX t c hne)
        rw [h0, mul_zero]
    rw [hsum_ico]
    by_cases hbc : b < c
    · simp_rw [ih, Finset.sum_mul]
      rw [← Finset.sum_sigma (s := Finset.Ico b c)
        (t := fun t ↦ (PosetChain.strictChainFinsetsIcc b t).filter (fun C ↦ chainLen C = d))
        (f := fun p ↦ chainProd (fun x y ↦ X x y) p.2 * X p.1 c)]
      refine Finset.sum_bij (fun p _ ↦ insert c p.2) ?_ ?_ ?_ ?_
      · rintro ⟨t, C'⟩ hp
        obtain ⟨ht, hC'f⟩ := Finset.mem_sigma.1 hp; obtain ⟨hC', hl'⟩ := Finset.mem_filter.1 hC'f
        have htop := chainProd_insert_top (fun x y ↦ X x y)
          (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2 hC'
        have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC'
        refine Finset.mem_filter.2 ⟨htop.1, ?_⟩
        rw [chainLen_def, htop.2.1, Nat.add_sub_cancel, ← hl', chainLen_def,
          Nat.sub_add_cancel hpos]
      · rintro ⟨t₁, C₁⟩ hp₁ ⟨t₂, C₂⟩ hp₂ heq
        obtain ⟨ht₁, hC₁f⟩ := Finset.mem_sigma.1 hp₁
        obtain ⟨ht₂, hC₂f⟩ := Finset.mem_sigma.1 hp₂
        have hC₁ := (Finset.mem_filter.1 hC₁f).1; have hC₂ := (Finset.mem_filter.1 hC₂f).1
        have hsub₁ := (PosetChain.mem_strictChainFinsetsIcc.1 hC₁).1
        have hsub₂ := (PosetChain.mem_strictChainFinsetsIcc.1 hC₂).1
        have hc₁ : c ∉ C₁ :=
          fun hc ↦ (Finset.mem_Ico.1 ht₁).2.not_ge (Finset.mem_Icc.1 (hsub₁ hc)).2
        have hc₂ : c ∉ C₂ :=
          fun hc ↦ (Finset.mem_Ico.1 ht₂).2.not_ge (Finset.mem_Icc.1 (hsub₂ hc)).2
        have hCeq : C₁ = C₂ := by
          have h := congrArg (fun S ↦ S.erase c) heq
          rwa [Finset.erase_insert hc₁, Finset.erase_insert hc₂] at h
        have hteq : t₁ = t₂ := le_antisymm
          (Finset.mem_Icc.1 (hsub₂ (hCeq ▸ (PosetChain.mem_strictChainFinsetsIcc.1 hC₁).2.2.2))).2
          (Finset.mem_Icc.1
            (hsub₁ (hCeq.symm ▸ (PosetChain.mem_strictChainFinsetsIcc.1 hC₂).2.2.2))).2
        subst hteq; subst hCeq; rfl
      · intro C hC
        obtain ⟨hCm, hl⟩ := Finset.mem_filter.1 hC
        obtain ⟨hsub, hc, hbC, hcC⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hCm
        have hge := card_ge_two_of_mem_strictChainFinsetsIcc hbc hCm
        let e := chainOrderIsoFin C hc
        let t := (e ⟨#C - 2, by omega⟩).1
        have ht_mem : t ∈ C := (e ⟨#C - 2, by omega⟩).2
        have htc : t < c := by
          rw [← chainOrderIsoFin_last hCm hc]; exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hC'_mem : C.erase c ∈ PosetChain.strictChainFinsetsIcc b t := by
          refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨fun y hy ↦ ?_,
            hc.mono (Finset.coe_subset.2 (Finset.erase_subset c C)),
            Finset.mem_erase.2 ⟨hbc.ne, hbC⟩, Finset.mem_erase.2 ⟨htc.ne, ht_mem⟩⟩
          obtain ⟨hne, hyC⟩ := Finset.mem_erase.1 hy
          have hlt1 : (e.symm ⟨y, hyC⟩).1 < #C - 1 := Nat.lt_of_le_of_ne
            (Nat.le_pred_of_lt (e.symm ⟨y, hyC⟩).2) fun heq ↦ hne <| by
              have hfin : e.symm ⟨y, hyC⟩ = ⟨#C - 1, by omega⟩ := Fin.ext heq
              simpa [e, chainOrderIsoFin_last hCm hc] using congrArg (fun k ↦ (e k).1) hfin
          have hle2 : e.symm ⟨y, hyC⟩ ≤ ⟨#C - 2, by omega⟩ :=
            Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hlt1)
          have hyx : y ≤ t := by simpa [e, t] using Subtype.coe_le_coe.2 (e.monotone hle2)
          exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hsub hyC)).1, hyx⟩
        have hC'_len : chainLen (C.erase c) = d := by
          rw [chainLen_def, Finset.card_erase_of_mem hcC]; rw [chainLen_def] at hl; omega
        exact ⟨⟨t, C.erase c⟩, Finset.mem_sigma.2 ⟨Finset.mem_Ico.2
          ⟨(Finset.mem_Icc.1 (hsub ht_mem)).1, htc⟩, Finset.mem_filter.2 ⟨hC'_mem, hC'_len⟩⟩,
          Finset.insert_erase hcC⟩
      · rintro ⟨t, C'⟩ hp
        have ht_ico := Finset.mem_Ico.1 (Finset.mem_sigma.1 hp).1
        exact (chainProd_insert_top (fun x y ↦ X x y) ht_ico.1 ht_ico.2
          (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).1).2.2.symm
    · rw [Finset.Ico_eq_empty hbc, Finset.sum_empty]
      refine (Finset.sum_eq_zero fun C hC ↦ ?_).symm
      obtain ⟨hCm, hl⟩ := Finset.mem_filter.1 hC
      by_cases hle : b ≤ c
      · have hbc_eq : b = c := hle.eq_of_not_lt hbc; subst hbc_eq
        rw [PosetChain.strictChainFinsetsIcc_self, Finset.mem_singleton] at hCm; subst hCm
        simp [chainLen_def] at hl
      · rw [PosetChain.strictChainFinsetsIcc_eq_empty_of_not_le hle] at hCm
        exact False.elim (Finset.notMem_empty _ hCm)

/-- Chain-product expansion `(1 - X)⁻¹ b c = ∑_{C ∈ strictChainFinsetsIcc b c} chainProd X C`. -/
theorem inv_one_sub_apply_eq_sum_chainProd_of_strictUpper {P R : Type*} [PartialOrder P]
    [Fintype P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] [CommRing R]
    {X : Matrix P P R} (hX : ∀ b c : P, X b c ≠ 0 → b < c) (b c : P) :
    (1 - X)⁻¹ b c =
      ∑ C ∈ PosetChain.strictChainFinsetsIcc b c, chainProd (fun x y ↦ X x y) C := by
  rw [inv_one_sub_eq_sum_pow_of_strictUpper hX, Matrix.sum_apply]
  simp_rw [pow_apply_eq_sum_chainProd_of_strictUpper hX]
  refine Finset.sum_fiberwise_of_maps_to (g := chainLen)
    (fun C hC ↦ ?_) (fun C ↦ chainProd (fun x y ↦ X x y) C)
  have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC
  have hle : #C ≤ Fintype.card P := Finset.card_le_univ C
  rw [Finset.mem_range, chainLen_def]; omega

private lemma submatrix_Icc_pow_apply {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommSemiring R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) {b c : P} (d : ℕ) (x y : ↥(Finset.Icc b c)) :
    ((X.submatrix (Subtype.val : ↥(Finset.Icc b c) → P) Subtype.val) ^ d) x y =
      (X ^ d) x.1 y.1 := by
  induction d generalizing x y with
  | zero => simp [Matrix.one_apply, Subtype.val_injective.eq_iff]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    simp_rw [ih, Matrix.submatrix_apply]
    have hsub : ∑ w : P, (X ^ d) x.1 w * X w y.1 =
        ∑ w ∈ Finset.Icc b c, (X ^ d) x.1 w * X w y.1 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
      by_cases h1 : (X ^ d) x.1 w = 0
      · rw [h1, zero_mul]
      · by_cases h2 : X w y.1 = 0
        · rw [h2, mul_zero]
        · have hxle : x.1 ≤ w := by
            by_contra hnot; exact h1 (pow_apply_eq_zero_of_not_le_of_strictUpper hX d hnot)
          exact False.elim (hw (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 x.2).1.trans hxle,
            (hX w y.1 h2).le.trans (Finset.mem_Icc.1 y.2).2⟩))
    rw [hsub]; exact Finset.sum_coe_sort (Finset.Icc b c) fun w ↦ (X ^ d) x.1 w * X w y.1

/-- Compression to the interval `[b, c]`: `((1 - X[b, c])⁻¹) b c = (1 - X)⁻¹ b c`. -/
theorem inv_one_sub_submatrix_Icc_eq {P R : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [CommRing R] {X : Matrix P P R}
    (hX : ∀ b c : P, X b c ≠ 0 → b < c) {b c : P} (hbc : b ≤ c) :
    (1 - X.submatrix (Subtype.val : ↥(Finset.Icc b c) → P) Subtype.val)⁻¹
        ⟨b, Finset.left_mem_Icc.2 hbc⟩ ⟨c, Finset.right_mem_Icc.2 hbc⟩ =
      (1 - X)⁻¹ b c := by
  let Xsub : Matrix ↥(Finset.Icc b c) ↥(Finset.Icc b c) R := X.submatrix Subtype.val Subtype.val
  have hpow : Xsub ^ Fintype.card P = 0 := by
    ext x y; rw [submatrix_Icc_pow_apply hX, pow_card_eq_zero_of_strictUpper hX]; rfl
  rw [inv_one_sub_of_pow_eq_zero hpow, inv_one_sub_eq_sum_pow_of_strictUpper hX,
    Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦ submatrix_Icc_pow_apply hX d _ _

end ChainProducts

end StrictlyUpperPosetMatrices

/-! ### DAG Assignments, Source-Factorizability, and Attaching Weights -/

section SourceFactorizableDefs

variable {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
  [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- The finite set $\mathrm{DAG}(U)$ of directed acyclic subgraphs on vertex set `U`. -/
noncomputable def dagSubgraphs (U : Finset V) : Finset (Subgraph V) :=
  @Finset.filter (Subgraph V) (fun H ↦ H.IsAcyclic ∧ H.OnSet U)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem dagSubgraphs_def (U : Finset V) :
    dagSubgraphs U = @Finset.filter (Subgraph V) (fun H ↦ H.IsAcyclic ∧ H.OnSet U)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
theorem mem_dagSubgraphs {U : Finset V} {H : Subgraph V} :
    H ∈ dagSubgraphs U ↔ H.IsAcyclic ∧ H.OnSet U := by
  rw [dagSubgraphs_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  exact and_iff_right (Finset.mem_univ _)

theorem edgeless_mem_dagSubgraphs (U : Finset V) : Subgraph.edgeless U ∈ dagSubgraphs U :=
  mem_dagSubgraphs.2 ⟨Subgraph.isAcyclic_edgeless U, rfl⟩

variable (V) in
/-- A DAG assignment `D` maps each vertex subset `U` to a subset
`D.assign U ⊆ dagSubgraphs U`. -/
@[ext]
structure DAGAssignment where
  /-- The assigned collection $\mathcal{D}(U) \subseteq \mathrm{DAG}(U)$. -/
  assign : Finset V → Finset (Subgraph V)
  /-- Every graph in $\mathcal{D}(U)$ is an acyclic subgraph on `U`. -/
  mem_dag : ∀ U H, H ∈ assign U → H ∈ dagSubgraphs U

theorem DAGAssignment.isAcyclic_of_mem {D : DAGAssignment V} {U : Finset V} {H : Subgraph V}
    (hH : H ∈ D.assign U) : H.IsAcyclic := (mem_dagSubgraphs.1 (D.mem_dag U H hH)).1

theorem DAGAssignment.onSet_of_mem {D : DAGAssignment V} {U : Finset V} {H : Subgraph V}
    (hH : H ∈ D.assign U) : H.OnSet U := (mem_dagSubgraphs.1 (D.mem_dag U H hH)).2

theorem DAGAssignment.verts_of_mem {D : DAGAssignment V} {U : Finset V} {H : Subgraph V}
    (hH : H ∈ D.assign U) : H.verts = U := Subgraph.onSet_iff.1 (D.onSet_of_mem hH)

/-- $\mathcal{B}(T, U) := \{H \in \mathcal{D}(U) : T \subseteq \mathrm{Nss}(H)\}$. -/
def nonSinkSourceSet (D : DAGAssignment V) (T U : Finset V) : Finset (Subgraph V) :=
  (D.assign U).filter fun H ↦ T ⊆ H.nonSinkSources

theorem nonSinkSourceSet_def (D : DAGAssignment V) (T U : Finset V) :
    nonSinkSourceSet D T U = (D.assign U).filter fun H ↦ T ⊆ H.nonSinkSources := rfl

@[simp, grind =]
theorem mem_nonSinkSourceSet {D : DAGAssignment V} {T U : Finset V} {H : Subgraph V} :
    H ∈ nonSinkSourceSet D T U ↔ H ∈ D.assign U ∧ T ⊆ H.nonSinkSources := Finset.mem_filter

theorem nonSinkSourceSet_eq_empty_of_not_subset {D : DAGAssignment V} {T U : Finset V}
    (hTU : ¬ T ⊆ U) : nonSinkSourceSet D T U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro H hH
  obtain ⟨hHU, hT⟩ := mem_nonSinkSourceSet.1 hH
  exact hTU (hT.trans ((Subgraph.nonSinkSources_subset H).trans_eq (D.verts_of_mem hHU)))

/-- The attaching set $\mathcal{A}_H(T, U) \subseteq \mathrm{DAG}(U)$ relative to `H`. -/
noncomputable def attachingSetAt (D : DAGAssignment V) (H : Subgraph V) (T U : Finset V) :
    Finset (Subgraph V) :=
  (dagSubgraphs U).filter fun H' ↦
    (∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) ∧ H'.disjointUnion H ∈ nonSinkSourceSet D T U

theorem attachingSetAt_def (D : DAGAssignment V) (H : Subgraph V) (T U : Finset V) :
    attachingSetAt D H T U = (dagSubgraphs U).filter fun H' ↦
      (∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) ∧
        H'.disjointUnion H ∈ nonSinkSourceSet D T U := rfl

@[simp, grind =]
theorem mem_attachingSetAt {D : DAGAssignment V} {H : Subgraph V} {T U : Finset V}
    {H' : Subgraph V} :
    H' ∈ attachingSetAt D H T U ↔
      H' ∈ dagSubgraphs U ∧ (∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) ∧
        H'.disjointUnion H ∈ nonSinkSourceSet D T U := by
  rw [attachingSetAt_def, Finset.mem_filter]

theorem disjoint_edges_of_mem_attachingSetAt {D : DAGAssignment V} {H : Subgraph V}
    {T U : Finset V} {H' : Subgraph V} (hH' : H' ∈ attachingSetAt D H T U)
    (hHv : H.verts ⊆ U \ T) : Disjoint H'.edges H.edges :=
  Finset.disjoint_left.2 fun e he' he ↦
    (Finset.mem_sdiff.1 (hHv (H.src_mem e he))).2 ((mem_attachingSetAt.1 hH').2.1 e he').1

theorem attachingSetAt_eq_empty_of_not_subset {D : DAGAssignment V} {H : Subgraph V}
    {T U : Finset V} (hHv : H.verts ⊆ U) (hTU : ¬ T ⊆ U) :
    attachingSetAt D H T U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro H' hH'
  obtain ⟨hH'dag, _, hB⟩ := mem_attachingSetAt.1 hH'
  have hverts : (H'.disjointUnion H).verts = U := by
    rw [Subgraph.disjointUnion_verts, (mem_dagSubgraphs.1 hH'dag).2]
    exact Finset.union_eq_left.2 hHv
  exact hTU
    ((mem_nonSinkSourceSet.1 hB).2.trans ((Subgraph.nonSinkSources_subset _).trans_eq hverts))

/-- Source-factorizability of a DAG assignment `D`:
(i) leaf deletion, (ii) DAG independence of attaching sets, and (iii) nontriviality. -/
structure IsSourceFactorizable (D : DAGAssignment V) : Prop where
  /-- Removal of non-sink source vertices preserves membership in the DAG assignment. -/
  leaf_deletion : ∀ {T U : Finset V}, T ⊆ U →
    ∀ H ∈ nonSinkSourceSet D T U, H.restrict (U \ T) ∈ D.assign (U \ T)
  /-- All DAGs in $\mathcal{D}(U \setminus T)$ induce the same attaching set. -/
  dag_independence : ∀ {T U : Finset V}, T ⊆ U →
    ∀ H₁ ∈ D.assign (U \ T), ∀ H₂ ∈ D.assign (U \ T),
      attachingSetAt D H₁ T U = attachingSetAt D H₂ T U
  /-- Each collection $\mathcal{D}(U)$ contains the edgeless graph on `U`. -/
  nontriviality : ∀ U : Finset V, Subgraph.edgeless U ∈ D.assign U

theorem isSourceFactorizable_iff {D : DAGAssignment V} :
    IsSourceFactorizable D ↔
      (∀ {T U : Finset V}, T ⊆ U →
        ∀ H ∈ nonSinkSourceSet D T U, H.restrict (U \ T) ∈ D.assign (U \ T)) ∧
      (∀ {T U : Finset V}, T ⊆ U →
        ∀ H₁ ∈ D.assign (U \ T), ∀ H₂ ∈ D.assign (U \ T),
          attachingSetAt D H₁ T U = attachingSetAt D H₂ T U) ∧
      (∀ U : Finset V, Subgraph.edgeless U ∈ D.assign U) :=
  ⟨fun h ↦ ⟨h.leaf_deletion, h.dag_independence, h.nontriviality⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Canonical attaching set $\mathcal{A}(T, U)$, defined via `Subgraph.edgeless (U \ T)`. -/
noncomputable def attachingSet (D : DAGAssignment V) (T U : Finset V) : Finset (Subgraph V) :=
  attachingSetAt D (Subgraph.edgeless (U \ T)) T U

theorem attachingSet_def (D : DAGAssignment V) (T U : Finset V) :
    attachingSet D T U = attachingSetAt D (Subgraph.edgeless (U \ T)) T U := rfl

@[simp, grind =]
theorem mem_attachingSet {D : DAGAssignment V} {T U : Finset V} {H' : Subgraph V} :
    H' ∈ attachingSet D T U ↔
      H' ∈ dagSubgraphs U ∧ (∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) ∧
        H' ∈ nonSinkSourceSet D T U := by
  rw [attachingSet_def, mem_attachingSetAt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [Subgraph.disjointUnion_edgeless _ _ (Finset.sdiff_subset.trans_eq
      (mem_dagSubgraphs.1 h1).2.symm)] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [← Subgraph.disjointUnion_edgeless H' (U \ T) (Finset.sdiff_subset.trans_eq
      (mem_dagSubgraphs.1 h1).2.symm)] at h3
    exact ⟨h1, h2, h3⟩

theorem attachingSetAt_eq_attachingSet {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    {T U : Finset V} (hTU : T ⊆ U) {H : Subgraph V} (hH : H ∈ D.assign (U \ T)) :
    attachingSetAt D H T U = attachingSet D T U :=
  hD.dag_independence hTU H hH (Subgraph.edgeless (U \ T)) (hD.nontriviality (U \ T))

theorem attachingSet_eq_empty_of_not_subset {D : DAGAssignment V} {T U : Finset V}
    (hTU : ¬ T ⊆ U) : attachingSet D T U = ∅ :=
  attachingSetAt_eq_empty_of_not_subset Finset.sdiff_subset hTU

@[simp]
theorem attachingSet_empty {D : DAGAssignment V} (hD : IsSourceFactorizable D) (U : Finset V) :
    attachingSet D ∅ U = {Subgraph.edgeless U} := by
  ext H'; simp only [mem_attachingSet, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ Subgraph.ext (mem_dagSubgraphs.1 h1).2
    (Finset.eq_empty_iff_forall_notMem.2 fun e he ↦ Finset.notMem_empty _ (h2 e he).1),
    fun h ↦ h ▸ ⟨edgeless_mem_dagSubgraphs U, fun _ h0 ↦ False.elim (Finset.notMem_empty _ h0),
      mem_nonSinkSourceSet.2 ⟨hD.nontriviality U, Finset.empty_subset _⟩⟩⟩

/-- The attaching weight $A(T, U) := w(\mathcal{A}(T, U)) \in R_{G_E}$. -/
noncomputable def attachingWeight (D : DAGAssignment V) (T U : Finset V) : EdgePoly V :=
  setWeight (attachingSet D T U)

theorem attachingWeight_def (D : DAGAssignment V) (T U : Finset V) :
    attachingWeight D T U = setWeight (attachingSet D T U) := rfl

@[simp]
theorem attachingWeight_empty {D : DAGAssignment V} (hD : IsSourceFactorizable D) (U : Finset V) :
    attachingWeight D ∅ U = 1 := by
  rw [attachingWeight_def, attachingSet_empty hD U, setWeight_singleton, graphWeight_edgeless]

theorem attachingWeight_eq_zero_of_not_subset {D : DAGAssignment V} {T U : Finset V}
    (hTU : ¬ T ⊆ U) : attachingWeight D T U = 0 := by
  rw [attachingWeight_def, attachingSet_eq_empty_of_not_subset hTU, setWeight_empty]

/-- The attaching weight matrix $M$ indexed by $\mathcal{P}(G_V)$ with entries
`M_{T, U} = (-1)^{|U \ T| - 1} A(U \ T, U)` for `T ⊂ U` and `0` otherwise. -/
noncomputable def attachingWeightMatrix (D : DAGAssignment V) :
    Matrix (Finset V) (Finset V) (EdgePoly V) :=
  Matrix.of fun T U ↦
    if T ⊂ U then (-1 : EdgePoly V) ^ (#(U \ T) - 1) * attachingWeight D (U \ T) U else 0

theorem attachingWeightMatrix_def (D : DAGAssignment V) :
    attachingWeightMatrix D = Matrix.of fun T U ↦
      if T ⊂ U then (-1 : EdgePoly V) ^ (#(U \ T) - 1) * attachingWeight D (U \ T) U else 0 := rfl

@[simp, grind =]
theorem attachingWeightMatrix_apply (D : DAGAssignment V) (T U : Finset V) :
    attachingWeightMatrix D T U =
      if T ⊂ U then (-1 : EdgePoly V) ^ (#(U \ T) - 1) * attachingWeight D (U \ T) U else 0 := rfl

theorem attachingWeightMatrix_strictUpper (D : DAGAssignment V) (T U : Finset V)
    (hne : attachingWeightMatrix D T U ≠ 0) : T < U := by
  rw [attachingWeightMatrix_apply] at hne; by_contra hnot
  have hnot_ss : ¬ T ⊂ U := hnot; simp [hnot_ss] at hne

/-- $\mathcal{D}_S(U) := \{H \in \mathcal{D}(U) : \mathrm{Snk}(H) = S\}$. -/
def sinkSet (D : DAGAssignment V) (S U : Finset V) : Finset (Subgraph V) :=
  (D.assign U).filter fun H ↦ H.sinks = S

theorem sinkSet_def (D : DAGAssignment V) (S U : Finset V) :
    sinkSet D S U = (D.assign U).filter fun H ↦ H.sinks = S := rfl

@[simp, grind =]
theorem mem_sinkSet {D : DAGAssignment V} {S U : Finset V} {H : Subgraph V} :
    H ∈ sinkSet D S U ↔ H ∈ D.assign U ∧ H.sinks = S := Finset.mem_filter

theorem sinkSet_eq_empty_of_not_subset {D : DAGAssignment V} {S U : Finset V}
    (hSU : ¬ S ⊆ U) : sinkSet D S U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro H hH
  obtain ⟨hHU, hs⟩ := mem_sinkSet.1 hH
  exact hSU (hs ▸ (Subgraph.sinks_subset H).trans_eq (D.verts_of_mem hHU))

theorem sinkSet_self {D : DAGAssignment V} (hD : IsSourceFactorizable D) (S : Finset V) :
    sinkSet D S S = {Subgraph.edgeless S} := by
  ext H; simp only [mem_sinkSet, Finset.mem_singleton]
  refine ⟨fun ⟨hHS, hsnk⟩ ↦ Subgraph.ext (D.verts_of_mem hHS)
    (Finset.eq_empty_iff_forall_notMem.2 fun e he ↦ ?_), fun h ↦ ?_⟩
  · have hsrc : e.left ∈ H.sinks := by rw [hsnk, ← D.verts_of_mem hHS]; exact H.src_mem e he
    exact (Subgraph.mem_sinks.1 hsrc).2 e he rfl
  · subst h; exact ⟨hD.nontriviality S, Subgraph.sinks_edgeless S⟩

theorem setWeight_sinkSet_self {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S : Finset V) : setWeight (sinkSet D S S) = 1 := by
  rw [sinkSet_self hD S, setWeight_singleton, graphWeight_edgeless]

/-- $\mathcal{B}_S(T, U) := \{H \in \mathcal{B}(T, U) : \mathrm{Snk}(H) = S\}$. -/
def sinkNonSinkSourceSet (D : DAGAssignment V) (S T U : Finset V) : Finset (Subgraph V) :=
  (nonSinkSourceSet D T U).filter fun H ↦ H.sinks = S

theorem sinkNonSinkSourceSet_def (D : DAGAssignment V) (S T U : Finset V) :
    sinkNonSinkSourceSet D S T U = (nonSinkSourceSet D T U).filter fun H ↦ H.sinks = S := rfl

@[simp, grind =]
theorem mem_sinkNonSinkSourceSet {D : DAGAssignment V} {S T U : Finset V} {H : Subgraph V} :
    H ∈ sinkNonSinkSourceSet D S T U ↔
      H ∈ D.assign U ∧ T ⊆ H.nonSinkSources ∧ H.sinks = S := by
  rw [sinkNonSinkSourceSet_def, Finset.mem_filter, mem_nonSinkSourceSet, and_assoc]

theorem sinkNonSinkSourceSet_eq_empty_of_not_subset {D : DAGAssignment V} {S T U : Finset V}
    (hS : ¬ S ⊆ U \ T) : sinkNonSinkSourceSet D S T U = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro H hH
  obtain ⟨hHU, hT, hsnk⟩ := mem_sinkNonSinkSourceSet.1 hH
  refine hS fun v hv ↦ Finset.mem_sdiff.2 ⟨?_, fun hvT ↦ ?_⟩
  · rw [← hsnk] at hv; exact (D.verts_of_mem hHU) ▸ Subgraph.sinks_subset H hv
  · have h1 := hT hvT; rw [Subgraph.nonSinkSources_def, Finset.mem_sdiff, hsnk] at h1
    exact h1.2 hv

end SourceFactorizableDefs

/-! ### Weighted Enumeration of Source-Factorizable DAGs -/

section WeightedEnumeration

theorem disjointUnion_sinks_of_attaching {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {D : DAGAssignment V} {T U : Finset V} {H' H : Subgraph V}
    (hH' : H' ∈ attachingSet D T U) (hH : H ∈ D.assign (U \ T))
    (hdisjUnion : H'.disjointUnion H ∈ nonSinkSourceSet D T U) :
    (H'.disjointUnion H).sinks = H.sinks := by
  have hH'm := mem_attachingSet.1 hH'
  have hU_eq : (H'.disjointUnion H).verts = U := by
    rw [Subgraph.disjointUnion_verts, (mem_dagSubgraphs.1 hH'm.1).2, D.verts_of_mem hH]
    exact Finset.union_eq_left.2 Finset.sdiff_subset
  ext v
  simp only [Subgraph.mem_sinks, Subgraph.disjointUnion_edges, Finset.mem_union,
    hU_eq, D.verts_of_mem hH]
  constructor
  · rintro ⟨hvU, hno⟩
    have hvT : v ∉ T := fun hvT ↦ by
      obtain ⟨_, _, e, he, hleft⟩ :=
        Subgraph.mem_nonSinkSources.1 ((mem_nonSinkSourceSet.1 hdisjUnion).2 hvT)
      rw [Subgraph.disjointUnion_edges, Finset.mem_union] at he; exact hno e he hleft
    exact ⟨Finset.mem_sdiff.2 ⟨hvU, hvT⟩, fun e he ↦ hno e (Or.inr he)⟩
  · rintro ⟨hvs, hno⟩
    refine ⟨(Finset.mem_sdiff.1 hvs).1, fun e he hleft ↦ ?_⟩
    rcases he with he' | he
    · exact (Finset.mem_sdiff.1 hvs).2 (hleft ▸ (hH'm.2.1 e he').1)
    · exact hno e he hleft

theorem outSubgraph_restrict_of_nonSinkSource {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {D : DAGAssignment V} {T U : Finset V} {B : Subgraph V}
    (hB : B ∈ nonSinkSourceSet D T U) :
    B = (B.outSubgraph T).disjointUnion (B.restrict (U \ T)) ∧
      (B.restrict (U \ T)).sinks = B.sinks := by
  obtain ⟨hBU, hT⟩ := mem_nonSinkSourceSet.1 hB
  have hBv : B.verts = U := D.verts_of_mem hBU
  have hTU : T ⊆ U := hT.trans ((Subgraph.nonSinkSources_subset B).trans_eq hBv)
  have hno_tgt : ∀ e ∈ B.edges, e.right ∉ T := fun e he hmem ↦
    (Subgraph.mem_sources.1 (Finset.sdiff_subset (hT hmem))).2 e he rfl
  have hdecomp : B = (B.outSubgraph T).disjointUnion (B.restrict (U \ T)) := by
    ext x
    · simp only [Subgraph.disjointUnion_verts, Subgraph.outSubgraph_verts,
        Subgraph.restrict_verts, hBv, Finset.union_eq_left.2 Finset.sdiff_subset]
    · simp only [Subgraph.disjointUnion_edges, Subgraph.mem_outSubgraph_edges,
        Subgraph.mem_restrict_edges, Finset.mem_union, Finset.mem_sdiff]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
      by_cases hleft : x.left ∈ T
      · exact Or.inl ⟨hx, hleft⟩
      · exact Or.inr ⟨hx, ⟨hBv ▸ B.src_mem x hx, hleft⟩, ⟨hBv ▸ B.tgt_mem x hx, hno_tgt x hx⟩⟩
  have hsinks : (B.restrict (U \ T)).sinks = B.sinks := by
    ext v
    simp only [Subgraph.mem_sinks, Subgraph.restrict_verts, Subgraph.mem_restrict_edges, hBv]
    constructor
    · rintro ⟨hv, hno⟩
      exact ⟨(Finset.mem_sdiff.1 hv).1, fun e he hleft ↦
        hno e ⟨he, hleft ▸ hv, Finset.mem_sdiff.2 ⟨hBv ▸ B.tgt_mem e he, hno_tgt e he⟩⟩ hleft⟩
    · rintro ⟨hvU, hno⟩
      have hvT : v ∉ T := fun hvT ↦
        (Finset.mem_sdiff.1 (hT hvT)).2 (Subgraph.mem_sinks.2 ⟨hBv ▸ hvU, hno⟩)
      exact ⟨Finset.mem_sdiff.2 ⟨hvU, hvT⟩, fun e he hleft ↦ hno e he.1 hleft⟩
  exact ⟨hdecomp, hsinks⟩

variable {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
  [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- Explicit bijection `A(T, U) × D_S(U \ T) ≃ B_S(T, U)` from
`\eqref{Uniform attaching bijection}`. -/
noncomputable def attachingSplitEquiv {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S T U : Finset V) :
    ↥(attachingSet D T U) × ↥(sinkSet D S (U \ T)) ≃ ↥(sinkNonSinkSourceSet D S T U) where
  toFun p :=
    let H' := p.1.1; let H := p.2.1
    have hH'm := mem_attachingSet.1 p.1.2; have hH := mem_sinkSet.1 p.2.2
    have hTU : T ⊆ U := (mem_nonSinkSourceSet.1 hH'm.2.2).2.trans
      ((Subgraph.nonSinkSources_subset H').trans_eq (mem_dagSubgraphs.1 hH'm.1).2)
    have hH'at : H' ∈ attachingSetAt D H T U :=
      (attachingSetAt_eq_attachingSet hD hTU hH.1).symm ▸ p.1.2
    have hdisj : H'.disjointUnion H ∈ nonSinkSourceSet D T U := (mem_attachingSetAt.1 hH'at).2.2
    ⟨H'.disjointUnion H, mem_sinkNonSinkSourceSet.2 ⟨(mem_nonSinkSourceSet.1 hdisj).1,
      (mem_nonSinkSourceSet.1 hdisj).2,
      (disjointUnion_sinks_of_attaching p.1.2 hH.1 hdisj).trans hH.2⟩⟩
  invFun B :=
    have hB := mem_sinkNonSinkSourceSet.1 B.2
    have hB_nss : B.1 ∈ nonSinkSourceSet D T U := mem_nonSinkSourceSet.2 ⟨hB.1, hB.2.1⟩
    have hTU : T ⊆ U :=
      hB.2.1.trans ((Subgraph.nonSinkSources_subset B.1).trans_eq (D.verts_of_mem hB.1))
    have hprop := outSubgraph_restrict_of_nonSinkSource hB_nss
    have hres_assign : B.1.restrict (U \ T) ∈ D.assign (U \ T) := hD.leaf_deletion hTU B.1 hB_nss
    have hout_edges : ∀ e ∈ (B.1.outSubgraph T).edges, e.left ∈ T ∧ e.right ∈ U \ T := by
      intro e he; obtain ⟨heB, heleft⟩ := Subgraph.mem_outSubgraph_edges.1 he
      refine ⟨heleft, Finset.mem_sdiff.2 ⟨D.verts_of_mem hB.1 ▸ B.1.tgt_mem e heB, fun hm ↦ ?_⟩⟩
      exact (Subgraph.mem_sources.1 (Finset.sdiff_subset (hB.2.1 hm))).2 e heB rfl
    have hout_att : B.1.outSubgraph T ∈ attachingSet D T U := by
      rw [← attachingSetAt_eq_attachingSet hD hTU hres_assign]
      refine mem_attachingSetAt.2 ⟨mem_dagSubgraphs.2
        ⟨(D.isAcyclic_of_mem hB.1).anti (Finset.filter_subset _ _), ?_⟩, hout_edges, ?_⟩
      · rw [Subgraph.onSet_iff, Subgraph.outSubgraph_verts, D.verts_of_mem hB.1]
      · rwa [← hprop.1]
    (⟨B.1.outSubgraph T, hout_att⟩,
      ⟨B.1.restrict (U \ T), mem_sinkSet.2 ⟨hres_assign, hprop.2.trans hB.2.2⟩⟩)
  left_inv p := by
    rcases p with ⟨⟨H', hH'⟩, ⟨H, hH⟩⟩
    have hH'm := mem_attachingSet.1 hH'
    have hU' : H'.verts = U := (mem_dagSubgraphs.1 hH'm.1).2
    have hU : H.verts = U \ T := D.verts_of_mem (mem_sinkSet.1 hH).1
    have hout : (H'.disjointUnion H).outSubgraph T = H' := by
      ext x
      · simp [Subgraph.outSubgraph_verts, hU', hU]
      · simp only [Subgraph.mem_outSubgraph_edges, Subgraph.disjointUnion_edges, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun he ↦
          False.elim ((Finset.mem_sdiff.1 (hU ▸ H.src_mem x he)).2 h2)),
          fun hx ↦ ⟨Or.inl hx, (hH'm.2.1 x hx).1⟩⟩
    have hres : (H'.disjointUnion H).restrict (U \ T) = H := by
      ext x
      · simp [hU]
      · simp only [Subgraph.mem_restrict_edges, Subgraph.disjointUnion_edges, Finset.mem_union]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ h1.elim (fun he ↦
          False.elim ((Finset.mem_sdiff.1 h2).2 (hH'm.2.1 x he).1)) id,
          fun hx ↦ ⟨Or.inr hx, hU ▸ H.src_mem x hx, hU ▸ H.tgt_mem x hx⟩⟩
    ext <;> simp [hout, hres]
  right_inv B := by
    have hB := mem_sinkNonSinkSourceSet.1 B.2
    exact Subtype.ext (outSubgraph_restrict_of_nonSinkSource
      (mem_nonSinkSourceSet.2 ⟨hB.1, hB.2.1⟩)).1.symm

@[simp]
theorem attachingSplitEquiv_apply {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S T U : Finset V) (p : ↥(attachingSet D T U) × ↥(sinkSet D S (U \ T))) :
    (attachingSplitEquiv hD S T U p).1 = p.1.1.disjointUnion p.2.1 := rfl

@[simp]
theorem attachingSplitEquiv_symm_apply {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S T U : Finset V) (B : ↥(sinkNonSinkSourceSet D S T U)) :
    (((attachingSplitEquiv hD S T U).symm B).1.1, ((attachingSplitEquiv hD S T U).symm B).2.1) =
      (B.1.outSubgraph T, B.1.restrict (U \ T)) := rfl

/-- **Lemma**:
$w(\mathcal{B}_S(T, U)) = A(T, U) \cdot w(\mathcal{D}_S(U \setminus T))$. -/
theorem setWeight_sinkNonSinkSourceSet {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S T U : Finset V) :
    setWeight (sinkNonSinkSourceSet D S T U) =
      attachingWeight D T U * setWeight (sinkSet D S (U \ T)) := by
  rw [setWeight_def, attachingWeight_def, setWeight_def, setWeight_def, Finset.sum_mul_sum,
    ← Finset.sum_coe_sort (sinkNonSinkSourceSet D S T U),
    ← Finset.sum_coe_sort (attachingSet D T U)]
  simp_rw [← Finset.sum_coe_sort (sinkSet D S (U \ T))]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (attachingSplitEquiv hD S T U) _ _ fun p ↦ ?_).symm
  rw [attachingSplitEquiv_apply]
  have hdisj : Disjoint p.1.1.edges p.2.1.edges := Finset.disjoint_left.2 fun e he1 he2 ↦
    (Finset.mem_sdiff.1 (D.verts_of_mem (mem_sinkSet.1 p.2.2).1 ▸ p.2.1.src_mem e he2)).2
      ((mem_attachingSet.1 p.1.2).2.1 e he1).1
  exact (graphWeight_disjointUnion hdisj).symm

end WeightedEnumeration

section EnumerationTheorems

private lemma path_exists_first_edge {V : Type*} [Quiver V] {H : Subgraph V}
    {a b : Subgraph.Node H} (p : Quiver.Path a b) (hp : 0 < p.length) :
    ∃ e ∈ H.edges, e.left = a.val := by
  induction p with
  | nil => simp at hp
  | @cons c d p e ih =>
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · exact ⟨e.1, e.2.1, e.2.2.1.trans
        (congrArg Subgraph.Node.val (Quiver.Path.eq_of_length_zero p h0)).symm⟩
    · exact ih hpos

private lemma exists_nonSinkSource_of_nonempty_edges {V : Type*} [Quiver V] [DecidableEq V]
    {H : Subgraph V} (hacyc : H.IsAcyclic) (he : H.edges.Nonempty) :
    H.nonSinkSources.Nonempty := by
  classical
  let L : Finset ℕ := (Finset.range H.verts.card).filter fun n ↦
    ∃ u v : V, ∃ p : H.Walk u v, p.length = n
  obtain ⟨e₀, he₀⟩ := he
  have hlen1 : 1 < H.verts.card := by
    simpa using hacyc.walk_length_lt_verts_card (Subgraph.Walk.ofEdge he₀) (by simp)
  have hL_ne : L.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlen1,
    ⟨e₀.left, e₀.right, Subgraph.Walk.ofEdge he₀, by simp⟩⟩⟩
  let m := L.max' hL_ne
  obtain ⟨_, u, v, p, hp⟩ := Finset.mem_filter.1 (Finset.max'_mem L hL_ne)
  have hm_ge1 : 1 ≤ m := Finset.le_max' L 1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlen1,
    ⟨e₀.left, e₀.right, Subgraph.Walk.ofEdge he₀, by simp⟩⟩)
  obtain ⟨e₁, he₁, he₁_left⟩ := path_exists_first_edge p (by omega)
  dsimp only at he₁_left
  have hu_src : ∀ e ∈ H.edges, e.right ≠ u := fun e he hright ↦ by
    let q : H.Walk e.left v := Quiver.Path.comp (Subgraph.Walk.ofEdge he) (hright.symm ▸ p)
    have hp' : (hright.symm ▸ p).length = m := by subst hright; exact hp
    have hq_len : q.length = m + 1 := by
      change (Quiver.Path.comp (Subgraph.Walk.ofEdge he) (hright.symm ▸ p)).length = m + 1
      rw [Quiver.Path.length_comp, Subgraph.Walk.length_ofEdge, hp', add_comm]
    have hm1_le : m + 1 ≤ m := Finset.le_max' L (m + 1) (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (hq_len ▸ hacyc.walk_length_lt_verts_card q (by omega)),
        ⟨e.left, v, q, hq_len⟩⟩)
    omega
  exact ⟨u, Subgraph.mem_nonSinkSources.2
    ⟨he₁_left ▸ H.src_mem e₁ he₁, hu_src, e₁, he₁, he₁_left⟩⟩

private lemma sum_powerset_nonempty_neg_one_pow {α R : Type*} [Ring R] {A : Finset α}
    (hA : A.Nonempty) :
    ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : R) ^ (#T - 1) = 1 := by
  classical
  have hzero := Finset.sum_powerset_neg_one_pow_card_of_nonempty hA
  have hcons : A.powerset = insert ∅ (A.powerset.filter Finset.Nonempty) := by
    ext T; simp only [Finset.mem_insert, Finset.mem_powerset, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty]
    exact ⟨fun h ↦ by by_cases he : T = ∅ <;> [exact Or.inl he; exact Or.inr ⟨h, he⟩],
      fun h ↦ h.elim (fun he ↦ he ▸ Finset.empty_subset A) And.left⟩
  rw [hcons, Finset.sum_insert (by simp), Finset.card_empty, pow_zero] at hzero
  have hint : ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (#T - 1) = 1 := by
    have hneg : ∑ T ∈ A.powerset.filter Finset.Nonempty, -((-1 : ℤ) ^ #T) = 1 := by
      rw [Finset.sum_neg_distrib]; omega
    refine Eq.trans (Finset.sum_congr rfl fun T hT ↦ ?_) hneg
    have hpos : 0 < #T := Finset.card_pos.2 (Finset.mem_filter.1 hT).2
    have h1 : #T = (#T - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ, mul_neg_one, neg_neg]
  simpa only [map_sum, map_pow, map_neg, map_one] using congrArg (Int.castRingHom R) hint

variable {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
  [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- Inclusion-exclusion identity `\eqref{Summing by leaf-inclusion}`. -/
theorem setWeight_sinkSet_inclusion_exclusion {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S U : Finset V) :
    setWeight (sinkSet D S U) = (if U = S then 1 else 0) +
      ∑ T ∈ U.powerset.filter Finset.Nonempty,
        (-1 : EdgePoly V) ^ (#T - 1) * setWeight (sinkNonSinkSourceSet D S T U) := by
  by_cases hSU : S ⊂ U
  · rw [ite_eq_right hSU.ne', zero_add]
    have hnss : ∀ H ∈ sinkSet D S U, H.nonSinkSources.Nonempty := fun H hH ↦ by
      obtain ⟨hHU, hsnk⟩ := mem_sinkSet.1 hH
      obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.2 hSU.not_subset
      obtain ⟨huU, huS⟩ := Finset.mem_sdiff.1 hu
      have hu_nsnk : u ∉ H.sinks := hsnk ▸ huS
      rw [Subgraph.mem_sinks, D.verts_of_mem hHU] at hu_nsnk
      push Not at hu_nsnk
      obtain ⟨e, he, _⟩ := hu_nsnk huU
      exact exists_nonSinkSource_of_nonempty_edges (D.isAcyclic_of_mem hHU) ⟨e, he⟩
    have hstep1 : setWeight (sinkSet D S U) =
        ∑ H ∈ sinkSet D S U, ∑ T ∈ H.nonSinkSources.powerset.filter Finset.Nonempty,
          graphWeight H * (-1 : EdgePoly V) ^ (#T - 1) := by
      rw [setWeight_def]
      exact Finset.sum_congr rfl fun H hH ↦ by
        rw [← Finset.mul_sum, sum_powerset_nonempty_neg_one_pow (hnss H hH), mul_one]
    rw [hstep1, Finset.sum_comm' (t' := U.powerset.filter Finset.Nonempty)
      (s' := fun T ↦ sinkNonSinkSourceSet D S T U) fun H T ↦ ?_]
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [setWeight_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun H _ ↦ mul_comm _ _
    · simp only [mem_sinkSet, Finset.mem_filter, Finset.mem_powerset, mem_sinkNonSinkSourceSet]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, h3, h2⟩, h3.trans ((Subgraph.nonSinkSources_subset
        H).trans_eq (D.verts_of_mem h1)), h4⟩, fun ⟨⟨h1, h3, h2⟩, _, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩⟩
  · have hzero_sum : ∑ T ∈ U.powerset.filter Finset.Nonempty,
        (-1 : EdgePoly V) ^ (#T - 1) * setWeight (sinkNonSinkSourceSet D S T U) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      obtain ⟨hTU, ⟨x, hx⟩⟩ := Finset.mem_filter.1 hT
      have hnot : ¬ S ⊆ U \ T := fun hsub ↦ hSU ⟨hsub.trans Finset.sdiff_subset,
        fun hUsub ↦ (Finset.mem_sdiff.1 (hsub (hUsub (Finset.mem_powerset.1 hTU hx)))).2 hx⟩
      rw [sinkNonSinkSourceSet_eq_empty_of_not_subset hnot, setWeight_empty, mul_zero]
    rw [hzero_sum, add_zero]
    by_cases hUeq : U = S
    · subst hUeq; rw [ite_eq_left rfl, setWeight_sinkSet_self hD U]
    · rw [ite_eq_right hUeq, sinkSet_eq_empty_of_not_subset
        fun h ↦ hSU (lt_of_le_of_ne h (Ne.symm hUeq)), setWeight_empty]

/-- **Theorem**:
$w(\mathcal{D}_S(U)) = (I - M)^{-1}_{S, U}$. -/
theorem setWeight_sinkSet_eq_inv_one_sub {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S U : Finset V) :
    setWeight (sinkSet D S U) = (1 - attachingWeightMatrix D)⁻¹ S U := by
  let α : Finset V → EdgePoly V := fun W ↦ setWeight (sinkSet D S W)
  let β : Finset V → EdgePoly V := fun W ↦ if W = S then 1 else 0
  have hrow_eq : ∀ W : Finset V,
      α W = β W + ∑ T : Finset V, α T * attachingWeightMatrix D T W := fun W ↦ by
    have hie : α W = β W + ∑ T ∈ W.powerset.filter Finset.Nonempty,
        (-1 : EdgePoly V) ^ (#T - 1) * (attachingWeight D T W * α (W \ T)) := by
      simpa [α, β, setWeight_sinkNonSinkSourceSet hD] using
        setWeight_sinkSet_inclusion_exclusion hD S W
    have hreidx : ∑ T ∈ W.powerset.filter Finset.Nonempty,
          (-1 : EdgePoly V) ^ (#T - 1) * (attachingWeight D T W * α (W \ T)) =
          ∑ T ∈ W.ssubsets, α T * attachingWeightMatrix D T W := by
      refine Finset.sum_nbij' (fun T ↦ W \ T) (fun T' ↦ W \ T') ?_ ?_ ?_ ?_ ?_
      · intro T hT; obtain ⟨hTW, x, hx⟩ := Finset.mem_filter.1 hT
        exact Finset.mem_ssubsets.2 ⟨Finset.sdiff_subset, fun hsub ↦
          (Finset.mem_sdiff.1 (hsub (Finset.mem_powerset.1 hTW hx))).2 hx⟩
      · intro T' hT'; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.sdiff_subset,
          Finset.sdiff_nonempty.2 (Finset.mem_ssubsets.1 hT').not_subset⟩
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)
      · intro T' hT'; exact Finset.sdiff_sdiff_eq_self (Finset.mem_ssubsets.1 hT').1
      · intro T hT; obtain ⟨hTW, x, hx⟩ := Finset.mem_filter.1 hT
        have hss : W \ T ⊂ W := ⟨Finset.sdiff_subset, fun hsub ↦
          (Finset.mem_sdiff.1 (hsub (Finset.mem_powerset.1 hTW hx))).2 hx⟩
        rw [attachingWeightMatrix_apply, ite_eq_left hss,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hTW)]; ring
    have hfull : ∑ T ∈ W.ssubsets, α T * attachingWeightMatrix D T W =
        ∑ T : Finset V, α T * attachingWeightMatrix D T W :=
      Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ by
        have hnot : ¬ T ⊂ W := fun hss ↦ hT (Finset.mem_ssubsets.2 hss)
        rw [attachingWeightMatrix_apply, ite_eq_right hnot, mul_zero]
    rw [hie, hreidx, hfull]
  let Rα : Matrix Unit (Finset V) (EdgePoly V) := Matrix.of fun _ W ↦ α W
  let Rβ : Matrix Unit (Finset V) (EdgePoly V) := Matrix.of fun _ W ↦ β W
  have hmat : Rα * (1 - attachingWeightMatrix D) = Rβ := by
    refine Matrix.ext fun u W ↦ ?_
    cases u
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    have hmul : (Rα * attachingWeightMatrix D) () W =
        ∑ T : Finset V, α T * attachingWeightMatrix D T W := by simp [Rα, Matrix.mul_apply]
    have heq : Rα () W = Rβ () W + (Rα * attachingWeightMatrix D) () W := by
      simpa [Rα, Rβ, hmul] using hrow_eq W
    exact sub_eq_of_eq_add heq
  have hdet := isUnit_det_one_sub_of_strictUpper (attachingWeightMatrix_strictUpper D)
  have hsol : Rα = Rβ * (1 - attachingWeightMatrix D)⁻¹ := calc
    Rα = Rα * ((1 - attachingWeightMatrix D) * (1 - attachingWeightMatrix D)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (Rα * (1 - attachingWeightMatrix D)) * (1 - attachingWeightMatrix D)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = Rβ * (1 - attachingWeightMatrix D)⁻¹ := by rw [hmat]
  have hentry := congr_fun (congr_fun hsol ()) U
  simp only [Rα, Rβ, Matrix.of_apply, Matrix.mul_apply] at hentry
  rw [show setWeight (sinkSet D S U) = α U from rfl, hentry,
    Finset.sum_eq_single S (fun T _ hTS ↦ by simp [β, hTS])
      (fun hS ↦ False.elim (hS (Finset.mem_univ S)))]
  simp [β]

/-- Recursive formula `\eqref{general_recursion_formula}`:
$w(\mathcal{D}_S(U)) = \delta_{S, U} + \sum_{S \subseteq T \subsetneq U} w(\mathcal{D}_S(T))
M_{T, U}$. -/
theorem setWeight_sinkSet_rec {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S U : Finset V) :
    setWeight (sinkSet D S U) = (if U = S then 1 else 0) +
      ∑ T ∈ (Finset.Ico S U).erase U,
        setWeight (sinkSet D S T) * attachingWeightMatrix D T U := by
  have hrec := inv_one_sub_apply_eq_rec_of_strictUpper (attachingWeightMatrix_strictUpper D) S U
  rw [← setWeight_sinkSet_eq_inv_one_sub hD S U] at hrec
  rw [Finset.erase_eq_self.2 fun h ↦ (Finset.mem_Ico.1 h).2.false, hrec]
  have hdelta : (if S = U then (1 : EdgePoly V) else 0) = if U = S then 1 else 0 := by
    by_cases h : S = U <;> simp [h, eq_comm]
  rw [hdelta]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by rw [setWeight_sinkSet_eq_inv_one_sub hD S T]

end EnumerationTheorems

section ChainCorollaries

private lemma chainLen_le_and_sum_sdiff_eq {V : Type*} [DecidableEq V] {S U : Finset V}
    (hSU : S ⊆ U) {Γ : Finset (Finset V)}
    (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    chainLen Γ ≤ #(U \ S) ∧
      ∀ hc : IsChain (· < ·) (Γ : Set (Finset V)),
        ∑ i : Fin (#Γ - 1),
          (#((chainOrderIsoFin Γ hc ⟨i.1 + 1, by omega⟩).1 \
            (chainOrderIsoFin Γ hc ⟨i.1, by omega⟩).1) - 1) = #(U \ S) - chainLen Γ := by
  have hc0 : IsChain (· < ·) (Γ : Set (Finset V)) :=
    (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1
  let e := chainOrderIsoFin Γ hc0
  have hpos : 0 < #Γ := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓ
  let L := #Γ - 1
  have hstep : ∀ i : Fin L,
      (1 : ℤ) + ((#((e ⟨i.1 + 1, by omega⟩).1 \ (e ⟨i.1, by omega⟩).1) - 1 : ℕ) : ℤ) =
        (#((e ⟨i.1 + 1, by omega⟩).1) : ℤ) - #((e ⟨i.1, by omega⟩).1) := fun i ↦ by
    have hss : (e ⟨i.1, by omega⟩).1 ⊂ (e ⟨i.1 + 1, by omega⟩).1 :=
      e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1))
    have hcard_lt := Finset.card_lt_card hss
    have hsdiff := Finset.card_sdiff_of_subset hss.subset
    have h1 : 1 ≤ #((e ⟨i.1 + 1, by omega⟩).1 \ (e ⟨i.1, by omega⟩).1) := by omega
    rw [Int.ofNat_sub h1]; omega
  have htele :
      (∑ i : Fin L, ((#((e ⟨i.1 + 1, by omega⟩).1) : ℤ) - #((e ⟨i.1, by omega⟩).1))) =
        (#U : ℤ) - #S := by
    have haux : ∀ k : ℕ, (hk : k ≤ L) →
        (∑ i : Fin k, ((#((e ⟨i.1 + 1, by omega⟩).1) : ℤ) - #((e ⟨i.1, by omega⟩).1))) =
          (#((e ⟨k, by omega⟩).1) : ℤ) - #((e ⟨0, hpos⟩).1) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; ring
    rw [haux L le_rfl, chainOrderIsoFin_zero hΓ hc0, chainOrderIsoFin_last hΓ hc0]
  have hsum_step := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
    htele, ← Int.ofNat_sub (Finset.card_le_card hSU),
    ← Finset.card_sdiff_of_subset hSU] at hsum_step
  have hsum_nat :
      L + ∑ i : Fin L, (#((e ⟨i.1 + 1, by omega⟩).1 \ (e ⟨i.1, by omega⟩).1) - 1) = #(U \ S) := by
    exact_mod_cast hsum_step
  refine ⟨by rw [chainLen_def]; omega, fun hc ↦ ?_⟩
  change ∑ i : Fin L, (#((e ⟨i.1 + 1, by omega⟩).1 \ (e ⟨i.1, by omega⟩).1) - 1) =
    #(U \ S) - chainLen Γ
  rw [chainLen_def]; omega

theorem chainLen_le_card_sdiff {V : Type*} [DecidableEq V] {S U : Finset V} (hSU : S ⊆ U)
    {Γ : Finset (Finset V)} (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    chainLen Γ ≤ #(U \ S) :=
  (chainLen_le_and_sum_sdiff_eq hSU hΓ).1

variable {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
  [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]

/-- **Corollary (`\label{Hyperforest enumerator chain formulation-Prop}`, first form)**:
$w(\mathcal{D}_S(U)) = \sum_{\Gamma \in \mathcal{C}(S, U)} \prod_{\ell=1}^{L(\Gamma)}
(-1)^{|\Gamma_\ell \setminus \Gamma_{\ell-1}| - 1}
A(\Gamma_\ell \setminus \Gamma_{\ell-1}, \Gamma_\ell)$. -/
theorem setWeight_sinkSet_eq_sum_chainProd {D : DAGAssignment V} (hD : IsSourceFactorizable D)
    (S U : Finset V) :
    setWeight (sinkSet D S U) =
      ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
        chainProd (fun T₁ T₂ ↦
          (-1 : EdgePoly V) ^ (#(T₂ \ T₁) - 1) * attachingWeight D (T₂ \ T₁) T₂) Γ := by
  rw [setWeight_sinkSet_eq_inv_one_sub hD S U,
    inv_one_sub_apply_eq_sum_chainProd_of_strictUpper (attachingWeightMatrix_strictUpper D)]
  refine Finset.sum_congr rfl fun Γ _ ↦ chainProd_congr fun T₁ _ T₂ _ hlt ↦ ?_
  rw [attachingWeightMatrix_apply, ite_eq_left hlt]

/-- **Corollary (`\label{Hyperforest enumerator chain formulation-Prop}`, second form)**:
$w(\mathcal{D}_S(U)) = \sum_{\Gamma \in \mathcal{C}(S, U)} (-1)^{|U \setminus S| - L(\Gamma)}
\prod_{\ell=1}^{L(\Gamma)} A(\Gamma_\ell \setminus \Gamma_{\ell-1}, \Gamma_\ell)$. -/
theorem setWeight_sinkSet_eq_sum_neg_one_pow_chainProd {D : DAGAssignment V}
    (hD : IsSourceFactorizable D) {S U : Finset V} (hSU : S ⊆ U) :
    setWeight (sinkSet D S U) =
      ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
        (-1 : EdgePoly V) ^ (#(U \ S) - chainLen Γ) *
          chainProd (fun T₁ T₂ ↦ attachingWeight D (T₂ \ T₁) T₂) Γ := by
  rw [setWeight_sinkSet_eq_sum_chainProd hD S U]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [chainProd_mul]; congr 1
  have hc : IsChain (· < ·) (Γ : Set (Finset V)) :=
    (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1
  rw [chainProd_of_isChain _ hc, Finset.prod_pow_eq_pow_sum]
  rw [(chainLen_le_and_sum_sdiff_eq hSU hΓ).2 hc]

end ChainCorollaries

/-! ### Examples: In-Forests and Walk-Length-Bounded DAGs -/

section Examples

/-- Vertex wrapper equipping `α` with the complete directed graph (`a ⟶ b := Unit`). -/
@[ext]
structure CompleteVertex (α : Type*) where
  /-- The underlying element in `α`. -/
  val : α

instance instDecidableEqCompleteVertex {α : Type*} [DecidableEq α] :
    DecidableEq (CompleteVertex α) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ CompleteVertex.ext h, fun h ↦ congrArg CompleteVertex.val h⟩

instance instFintypeCompleteVertex {α : Type*} [Fintype α] : Fintype (CompleteVertex α) :=
  Fintype.ofEquiv α ⟨CompleteVertex.mk, CompleteVertex.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instQuiverCompleteVertex (α : Type*) : Quiver (CompleteVertex α) where
  Hom _ _ := Unit

instance instFintypeCompleteVertexHom {α : Type*} (a b : CompleteVertex α) :
    Fintype (a ⟶ b) := inferInstanceAs (Fintype Unit)

instance instDecidableEqCompleteVertexHom {α : Type*} (a b : CompleteVertex α) :
    DecidableEq (a ⟶ b) := inferInstanceAs (DecidableEq Unit)

/-- The canonical directed edge from `⟨a⟩` to `⟨b⟩` in `CompleteVertex α`. -/
def completeEdge {α : Type*} (a b : α) : Quiver.Total (CompleteVertex α) := ⟨⟨a⟩, ⟨b⟩, ()⟩

@[simp]
theorem completeEdge_left {α : Type*} (a b : α) : (completeEdge a b).left = ⟨a⟩ := rfl

@[simp]
theorem completeEdge_right {α : Type*} (a b : α) : (completeEdge a b).right = ⟨b⟩ := rfl

section InForestExample

private lemma disjointUnion_isAcyclic_of_edges_to_sdiff {V : Type*} [DecidableEq V] [Quiver V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {T U : Finset V} {H' H : Subgraph V}
    (hH'e : ∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) (hHv : H.verts = U \ T)
    (hHa : H.IsAcyclic) : (H'.disjointUnion H).IsAcyclic := by
  have hwalk_stay : ∀ {na nb : Subgraph.Node (H'.disjointUnion H)} (q : Quiver.Path na nb),
      na.val ∈ U \ T → 0 < q.length →
        nb.val ∈ U \ T ∧ ∃ qH : H.Walk na.val nb.val, qH.length = q.length := by
    intro na nb q
    induction q with
    | nil => intro _ hq; simp at hq
    | @cons x y q e ih =>
      intro ha _
      have hx_sdiff : x.val ∈ U \ T := by
        rcases Nat.eq_zero_or_pos q.length with h0 | hpos
        · exact (congrArg Subgraph.Node.val (Quiver.Path.eq_of_length_zero q h0)) ▸ ha
        · exact (ih ha hpos).1
      have he_mem : e.1 ∈ H.edges := by
        have he_un : e.1 ∈ H'.edges ∪ H.edges := by
          simpa [Subgraph.disjointUnion_edges] using e.2.1
        rcases Finset.mem_union.1 he_un with he' | he
        · exact False.elim ((Finset.mem_sdiff.1 hx_sdiff).2 (e.2.2.1 ▸ (hH'e e.1 he').1))
        · exact he
      refine ⟨e.2.2.2 ▸ hHv ▸ H.tgt_mem e.1 he_mem, ?_⟩
      rcases Nat.eq_zero_or_pos q.length with h0 | hpos
      · have hxa := congrArg Subgraph.Node.val (Quiver.Path.eq_of_length_zero q h0)
        exact ⟨Quiver.Hom.toPath ⟨e.1, he_mem, e.2.2.1.trans hxa.symm, e.2.2.2⟩, by simp [h0]⟩
      · obtain ⟨qH, hqH⟩ := (ih ha hpos).2
        exact ⟨Quiver.Path.cons qH ⟨e.1, he_mem, e.2.2⟩, by simp [hqH]⟩
  intro v p
  cases p with
  | nil => rfl
  | @cons w _ q_init e_last =>
    exfalso
    have he_un : e_last.1 ∈ H'.edges ∪ H.edges := by
      simpa [Subgraph.disjointUnion_edges] using e_last.2.1
    have hv_sdiff : v ∈ U \ T := by
      have hv_eq : v = e_last.1.right := e_last.2.2.2.symm
      rw [hv_eq]
      rcases Finset.mem_union.1 he_un with he' | he
      · exact (hH'e e_last.1 he').2
      · exact hHv ▸ H.tgt_mem e_last.1 he
    obtain ⟨_, qH, hqH⟩ := hwalk_stay (q_init.cons e_last) hv_sdiff (by simp)
    simp only [Quiver.Path.length_cons] at hqH
    have h0 := hHa v qH
    omega

/-- The in-forest DAG assignment $\mathcal{D}^{(1)}$ of acyclic subgraphs with out-degree at most
`1` at every vertex. -/
noncomputable def inForestAssignment (V : Type*) [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] : DAGAssignment V where
  assign U := (dagSubgraphs U).filter fun H ↦ ∀ u ∈ U, H.outDeg u ≤ 1
  mem_dag _ _ h := (Finset.mem_filter.1 h).1

theorem inForestAssignment_def (V : Type*) [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] :
    (inForestAssignment V).assign = fun U ↦ (dagSubgraphs U).filter fun H ↦
      ∀ u ∈ U, H.outDeg u ≤ 1 := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
  [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]

@[simp, grind =]
theorem mem_inForestAssignment {U : Finset V} {H : Subgraph V} :
    H ∈ (inForestAssignment V).assign U ↔ H ∈ dagSubgraphs U ∧ ∀ u ∈ U, H.outDeg u ≤ 1 :=
  Finset.mem_filter

theorem mem_attachingSetAt_inForestAssignment_iff {T U : Finset V} (hTU : T ⊆ U)
    {H H' : Subgraph V} (hH : H ∈ (inForestAssignment V).assign (U \ T)) :
    H' ∈ attachingSetAt (inForestAssignment V) H T U ↔
      H' ∈ dagSubgraphs U ∧ (∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T) ∧
        ∀ u ∈ T, H'.outDeg u = 1 := by
  have hHm := mem_inForestAssignment.1 hH
  have hHv : H.verts = U \ T := (mem_dagSubgraphs.1 hHm.1).2
  constructor
  · intro hH'
    obtain ⟨hH'dag, hH'e, hB⟩ := mem_attachingSetAt.1 hH'
    obtain ⟨hB_in, hB_nss⟩ := mem_nonSinkSourceSet.1 hB
    refine ⟨hH'dag, hH'e, fun u hu ↦ ?_⟩
    have hdisj := disjoint_edges_of_mem_attachingSetAt hH' hHv.subset
    have hB_le : (H'.disjointUnion H).outDeg u ≤ 1 :=
      (mem_inForestAssignment.1 hB_in).2 u (hTU hu)
    have hB_ge : 1 ≤ (H'.disjointUnion H).outDeg u := by
      obtain ⟨_, _, e, he, hleft⟩ := Subgraph.mem_nonSinkSources.1 (hB_nss hu)
      rw [Subgraph.outDeg_def]; exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hleft⟩⟩
    have hH_zero : H.outDeg u = 0 := Subgraph.outDeg_eq_zero_iff.2 fun e he hleft ↦
      (Finset.mem_sdiff.1 (hHv ▸ H.src_mem e he)).2 (hleft ▸ hu)
    rw [Subgraph.outDeg_disjointUnion hdisj, hH_zero, add_zero] at hB_le hB_ge; omega
  · rintro ⟨hH'dag, hH'e, hH'deg⟩
    have hdisj : Disjoint H'.edges H.edges := Finset.disjoint_left.2 fun e he' he ↦
      (Finset.mem_sdiff.1 (hHv ▸ H.src_mem e he)).2 (hH'e e he').1
    refine mem_attachingSetAt.2 ⟨hH'dag, hH'e, mem_nonSinkSourceSet.2 ⟨?_, ?_⟩⟩
    · refine mem_inForestAssignment.2 ⟨mem_dagSubgraphs.2
        ⟨disjointUnion_isAcyclic_of_edges_to_sdiff hH'e hHv (mem_dagSubgraphs.1 hHm.1).1, ?_⟩, ?_⟩
      · rw [Subgraph.onSet_iff, Subgraph.disjointUnion_verts, (mem_dagSubgraphs.1 hH'dag).2, hHv]
        exact Finset.union_eq_left.2 Finset.sdiff_subset
      · intro u huU; rw [Subgraph.outDeg_disjointUnion hdisj]
        by_cases huT : u ∈ T
        · have hH0 : H.outDeg u = 0 := Subgraph.outDeg_eq_zero_iff.2 fun e he hl ↦
            (Finset.mem_sdiff.1 (hHv ▸ H.src_mem e he)).2 (hl ▸ huT)
          rw [hH'deg u huT, hH0]
        · have hH'0 : H'.outDeg u = 0 :=
            Subgraph.outDeg_eq_zero_iff.2 fun e he hl ↦ huT (hl ▸ (hH'e e he).1)
          rw [hH'0, zero_add]; exact hHm.2 u (Finset.mem_sdiff.2 ⟨huU, huT⟩)
    · intro u huT
      refine Subgraph.mem_nonSinkSources.2 ⟨?_, fun e he ↦ ?_, ?_⟩
      · rw [Subgraph.disjointUnion_verts, (mem_dagSubgraphs.1 hH'dag).2]
        exact Finset.mem_union_left _ (hTU huT)
      · rw [Subgraph.disjointUnion_edges, Finset.mem_union] at he
        rcases he with he' | he
        · exact fun hr ↦ (Finset.mem_sdiff.1 (hH'e e he').2).2 (hr ▸ huT)
        · exact fun hr ↦ (Finset.mem_sdiff.1 (hHv ▸ H.tgt_mem e he)).2 (hr ▸ huT)
      · have hcard : 0 < (H'.edges.filter (·.left = u)).card := by
          rw [← Subgraph.outDeg_def, hH'deg u huT]; exact Nat.one_pos
        obtain ⟨e, he⟩ := Finset.card_pos.1 hcard; obtain ⟨he', hleft⟩ := Finset.mem_filter.1 he
        exact ⟨e, Finset.mem_union_left _ he', hleft⟩

/-- The in-forest DAG assignment $\mathcal{D}^{(1)}$ is source-factorizable on any finite
directed multigraph `V`. -/
theorem isSourceFactorizable_inForestAssignment :
    IsSourceFactorizable (inForestAssignment V) where
  leaf_deletion {T U} _ H hH := by
    have hHm := mem_inForestAssignment.1 (mem_nonSinkSourceSet.1 hH).1
    refine mem_inForestAssignment.2 ⟨mem_dagSubgraphs.2
      ⟨(mem_dagSubgraphs.1 hHm.1).1.anti (Finset.filter_subset _ _), rfl⟩, fun u hu ↦ ?_⟩
    have hle : (H.restrict (U \ T)).outDeg u ≤ H.outDeg u := by
      simp only [Subgraph.outDeg_def]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    exact hle.trans (hHm.2 u (Finset.sdiff_subset hu))
  dag_independence {T U} hTU H₁ hH₁ H₂ hH₂ := by
    ext H'; rw [mem_attachingSetAt_inForestAssignment_iff hTU hH₁,
      mem_attachingSetAt_inForestAssignment_iff hTU hH₂]
  nontriviality U := mem_inForestAssignment.2
    ⟨edgeless_mem_dagSubgraphs U, fun u _ ↦ by simp [Subgraph.outDeg_def]⟩

/-- General multigraph attaching weight for in-forests:
$A^{(1)}(T, U) = \prod_{u \in T} \sum_{e \in E(u, U \setminus T)} x_e$. -/
theorem inForest_attachingWeight_multigraph {T U : Finset V} (hTU : T ⊆ U) :
    attachingWeight (inForestAssignment V) T U =
      ∏ u ∈ T, ∑ e ∈ Finset.univ.filter (fun e : Quiver.Total V ↦
        e.left = u ∧ e.right ∈ U \ T), MvPolynomial.X e := by
  rw [attachingWeight_def, setWeight_def, Finset.prod_sum]; symm
  refine Finset.sum_bij
    (fun p hp ↦
      { verts := U
        edges := T.attach.image fun u ↦ p u.1 u.2
        src_mem := fun e he ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
          exact hTU ((Finset.mem_filter.1 (Finset.mem_pi.1 hp u.1 u.2)).2.1.symm ▸ u.2)
        tgt_mem := fun e he ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
          exact Finset.sdiff_subset (Finset.mem_filter.1 (Finset.mem_pi.1 hp u.1 u.2)).2.2 })
    ?_ ?_ ?_ ?_
  · intro p hp
    have hedg := (isSourceFactorizable_inForestAssignment (V := V)).nontriviality (U \ T)
    rw [attachingSet_def, mem_attachingSetAt_inForestAssignment_iff hTU hedg]
    have hE : ∀ e ∈ T.attach.image (fun u : ↥T ↦ p u.1 u.2), e.left ∈ T ∧ e.right ∈ U \ T := by
      intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
      have hpf := Finset.mem_filter.1 (Finset.mem_pi.1 hp u.1 u.2)
      exact ⟨hpf.2.1.symm ▸ u.2, hpf.2.2⟩
    refine ⟨mem_dagSubgraphs.2 ⟨fun v q ↦ ?_, rfl⟩, hE, fun u hu ↦ ?_⟩
    · cases q with
      | nil => rfl
      | @cons b _ q' e =>
        exfalso
        have hv_eq : v = e.1.right := e.2.2.2.symm
        have hvr : v ∈ U \ T := hv_eq ▸ (hE e.1 e.2.1).2
        have hvl : v ∈ T := by
          rcases Nat.eq_zero_or_pos q'.length with h0 | hpos
          · have hva := congrArg Subgraph.Node.val (Quiver.Path.eq_of_length_zero q' h0)
            have hvl_eq : v = e.1.left := hva.trans e.2.2.1.symm
            exact hvl_eq ▸ (hE e.1 e.2.1).1
          · obtain ⟨e₁, he₁, he₁_left⟩ := path_exists_first_edge q' hpos
            have hvl_eq : v = e₁.left := he₁_left.symm
            exact hvl_eq ▸ (hE e₁ he₁).1
        exact (Finset.mem_sdiff.1 hvr).2 hvl
    · have hfil : (T.attach.image (fun w : ↥T ↦ p w.1 w.2)).filter (·.left = u) = {p u hu} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨⟨w, hw⟩, hweq⟩, hl⟩ ↦ ?_, fun h ↦ ⟨⟨⟨u, hu⟩, h.symm⟩, ?_⟩⟩
        · have hwu : w = u := (Finset.mem_filter.1 (Finset.mem_pi.1 hp w hw)).2.1.symm.trans
            (hweq.symm ▸ hl)
          subst hwu; exact hweq.symm
        · rw [h]; exact (Finset.mem_filter.1 (Finset.mem_pi.1 hp u hu)).2.1
      rw [Subgraph.outDeg_def, hfil, Finset.card_singleton]
  · intro p₁ hp₁ p₂ hp₂ heq
    have hedges := congrArg Subgraph.edges heq
    dsimp only at hedges
    funext u hu
    have hmem : p₁ u hu ∈ T.attach.image (fun w : ↥T ↦ p₂ w.1 w.2) := by
      rw [← hedges]; exact Finset.mem_image_of_mem _ (Finset.mem_attach T ⟨u, hu⟩)
    obtain ⟨⟨w, hw⟩, _, hpw⟩ := Finset.mem_image.1 hmem
    have hwu : w = u := (Finset.mem_filter.1 (Finset.mem_pi.1 hp₂ w hw)).2.1.symm.trans
      ((congrArg Quiver.Total.left hpw).trans
        (Finset.mem_filter.1 (Finset.mem_pi.1 hp₁ u hu)).2.1)
    subst hwu; exact hpw.symm
  · intro H' hH'
    have hedg := (isSourceFactorizable_inForestAssignment (V := V)).nontriviality (U \ T)
    rw [attachingSet_def, mem_attachingSetAt_inForestAssignment_iff hTU hedg] at hH'
    obtain ⟨hH'dag, hH'e, hH'deg⟩ := hH'
    choose p hp using fun u (hu : u ∈ T) ↦ Finset.card_eq_one.1 (hH'deg u hu)
    refine ⟨p, Finset.mem_pi.2 fun u hu ↦ by
      have hf : p u hu ∈ H'.edges.filter (·.left = u) := by rw [hp u hu]; simp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2,
        (hH'e _ (Finset.mem_filter.1 hf).1).2⟩,
      Subgraph.ext ((mem_dagSubgraphs.1 hH'dag).2 : H'.verts = U).symm ?_⟩
    ext e; simp only [Finset.mem_image, Finset.mem_attach, true_and]
    refine ⟨fun ⟨⟨u, hu⟩, hpe⟩ ↦ hpe ▸ (Finset.mem_filter.1 (by rw [hp u hu]; simp :
      p u hu ∈ H'.edges.filter (·.left = u))).1, fun he ↦ ?_⟩
    have hu : e.left ∈ T := (hH'e e he).1
    have hf : e ∈ H'.edges.filter (·.left = e.left) := Finset.mem_filter.2 ⟨he, rfl⟩
    rw [hp e.left hu, Finset.mem_singleton] at hf; exact ⟨⟨e.left, hu⟩, hf.symm⟩
  · intro p hp; rw [graphWeight_def]
    refine (Finset.prod_image fun x _ y _ hxy ↦ Subtype.ext ?_).symm
    exact (Finset.mem_filter.1 (Finset.mem_pi.1 hp x.1 x.2)).2.1.symm.trans
      ((congrArg Quiver.Total.left hxy).trans
        (Finset.mem_filter.1 (Finset.mem_pi.1 hp y.1 y.2)).2.1)

/-- Attaching weight formula for in-forests on the complete directed graph:
$A^{(1)}(T, U) = \prod_{u \in T} \sum_{v \in U \setminus T} x_{u, v}$. -/
theorem inForest_attachingWeight {α : Type*} [Fintype α] [DecidableEq α]
    {T U : Finset (CompleteVertex α)} (hTU : T ⊆ U) :
    attachingWeight (inForestAssignment (CompleteVertex α)) T U =
      ∏ u ∈ T, ∑ v ∈ U \ T, MvPolynomial.X (completeEdge u.val v.val) := by
  rw [inForest_attachingWeight_multigraph hTU]
  refine Finset.prod_congr rfl fun u _ ↦ ?_; symm
  refine Finset.sum_bij (fun v _ ↦ completeEdge u.val v.val)
    (fun v hv ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hv⟩)
    (fun _ _ _ _ heq ↦ CompleteVertex.ext (congrArg (fun e ↦ e.right.val) heq))
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨_, hleft, hright⟩ := Finset.mem_filter.1 he
  rcases e with ⟨l, r, ⟨⟩⟩; exact ⟨r, hright, by rw [← hleft]; rfl⟩

/-- Target specialization of the in-forest attaching weight:
$\mathrm{targetSpec}(A^{(1)}(T, U)) = e_1(U \setminus T)^{|T|}$. -/
theorem targetSpec_inForest_attachingWeight {α : Type*} [Fintype α] [DecidableEq α]
    {T U : Finset (CompleteVertex α)} (hTU : T ⊆ U) :
    targetSpec (CompleteVertex α)
        (attachingWeight (inForestAssignment (CompleteVertex α)) T U) =
      (∑ v ∈ U \ T, MvPolynomial.X v) ^ #T := by
  rw [inForest_attachingWeight hTU, map_prod]
  simp_rw [map_sum, targetSpec_X, completeEdge_right, Finset.prod_const]

/-- Target specialization of the in-forest attaching weight matrix:
`M_{T, U} ↦ (-1)^{|U \ T| - 1} e_1(T)^{|U \ T|}` for `T ⊂ U`. -/
theorem targetSpec_inForest_attachingWeightMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (T U : Finset (CompleteVertex α)) :
    (attachingWeightMatrix (inForestAssignment (CompleteVertex α))).map
        (targetSpec (CompleteVertex α)) T U =
      if T ⊂ U then
        (-1 : VertexPoly (CompleteVertex α)) ^ (#(U \ T) - 1) *
          (∑ v ∈ T, MvPolynomial.X v) ^ #(U \ T)
      else 0 := by
  rw [Matrix.map_apply, attachingWeightMatrix_apply]
  split_ifs with hTU
  · rw [map_mul, map_pow, map_neg, map_one,
      targetSpec_inForest_attachingWeight Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hTU.subset]
  · simp

end InForestExample

section WalkLenTwoExample

/-- The walk-length-2 DAG assignment $\mathcal{D}^{(2)}$ of acyclic subgraphs whose walks all have
length at most `2`. -/
noncomputable def walkLenTwoAssignment (V : Type*) [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] : DAGAssignment V where
  assign U := @Finset.filter (Subgraph V)
    (fun H ↦ ∀ (u v : V) (p : H.Walk u v), p.length ≤ 2)
    (fun _ ↦ Classical.propDecidable _) (dagSubgraphs U)
  mem_dag _ _ h := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ |>.1 h).1

theorem walkLenTwoAssignment_def (V : Type*) [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] :
    (walkLenTwoAssignment V).assign = fun U ↦ @Finset.filter (Subgraph V)
      (fun H ↦ ∀ (u v : V) (p : H.Walk u v), p.length ≤ 2)
      (fun _ ↦ Classical.propDecidable _) (dagSubgraphs U) := rfl

@[simp, grind =]
theorem mem_walkLenTwoAssignment {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {U : Finset V} {H : Subgraph V} :
    H ∈ (walkLenTwoAssignment V).assign U ↔
      H ∈ dagSubgraphs U ∧ ∀ (u v : V) (p : H.Walk u v), p.length ≤ 2 := by
  rw [walkLenTwoAssignment_def]
  exact @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

private lemma not_isSourceFactorizable_walkLenTwo_of_witness {V : Type*} [Fintype V]
    [DecidableEq V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {T U : Finset V} (hTU : T ⊆ U) {v₀ v₄ v₅ v₆ : V}
    (hv₄ : v₄ ∈ U \ T) (hv₅ : v₅ ∈ U \ T) (hv₆ : v₆ ∈ U \ T)
    (hv₄₅ : v₄ ≠ v₅) (hv₅₆ : v₅ ≠ v₆) (hv₄₆ : v₄ ≠ v₆)
    {e₀₄ e₄₅ e₅₆ : Quiver.Total V}
    (he₀₄ : e₀₄.left = v₀ ∧ e₀₄.right = v₄) (he₄₅ : e₄₅.left = v₄ ∧ e₄₅.right = v₅)
    (he₅₆ : e₅₆.left = v₅ ∧ e₅₆.right = v₆) {H' : Subgraph V} (hH'v : H'.verts = U)
    (hH'e : ∀ e ∈ H'.edges, e.left ∈ T ∧ e.right ∈ U \ T)
    (hH'cov : ∀ u ∈ T, ∃ e ∈ H'.edges, e.left = u) (he₀₄_mem : e₀₄ ∈ H'.edges) :
    ¬ IsSourceFactorizable (walkLenTwoAssignment V) := by
  intro hD
  let H₁ : Subgraph V :=
    { verts := U \ T, edges := {e₄₅, e₅₆}
      src_mem := fun e he ↦ by
        rcases Finset.mem_insert.1 he with rfl | he
        · exact he₄₅.1 ▸ hv₄
        · rw [Finset.mem_singleton.1 he, he₅₆.1]; exact hv₅
      tgt_mem := fun e he ↦ by
        rcases Finset.mem_insert.1 he with rfl | he
        · exact he₄₅.2 ▸ hv₅
        · rw [Finset.mem_singleton.1 he, he₅₆.2]; exact hv₆ }
  have hH₁_edge : ∀ e ∈ H₁.edges,
      (e.left = v₄ ∧ e.right = v₅) ∨ (e.left = v₅ ∧ e.right = v₆) := fun e he ↦ by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Or.inl he₄₅
    · rw [Finset.mem_singleton.1 he]; exact Or.inr he₅₆
  have hH₁_walks : ∀ (u v : V) (p : H₁.Walk u v), p.length ≤ 2 := fun u v p ↦ match p with
    | .nil | .cons .nil _ | .cons (.cons .nil _) _ => by simp
    | .cons (.cons (.cons _ e₃) e₂) e₁ => by
      have h1 := hH₁_edge e₁.1 e₁.2.1; have h2 := hH₁_edge e₂.1 e₂.2.1
      have h3 := hH₁_edge e₃.1 e₃.2.1
      have h21 : e₂.1.right = e₁.1.left := e₂.2.2.2.trans e₁.2.2.1.symm
      have h32 : e₃.1.right = e₂.1.left := e₃.2.2.2.trans e₂.2.2.1.symm
      rcases h3 with ⟨_, hr3⟩ | ⟨_, hr3⟩ <;> rcases h2 with ⟨hl2, hr2⟩ | ⟨hl2, hr2⟩ <;>
        rcases h1 with ⟨hl1, _⟩ | ⟨hl1, _⟩ <;> simp_all
  have hH₁_mem : H₁ ∈ (walkLenTwoAssignment V).assign (U \ T) := by
    rw [mem_walkLenTwoAssignment, mem_dagSubgraphs]
    exact ⟨⟨Subgraph.isAcyclic_iff_bounded_walks.2 ⟨2, hH₁_walks⟩, rfl⟩, hH₁_walks⟩
  have hH'_walks : ∀ (u v : V) (p : H'.Walk u v), p.length ≤ 1 := fun u v p ↦ match p with
    | .nil | .cons .nil _ => by simp
    | .cons (.cons _ e₂) e₁ => by
      have hr := (hH'e e₂.1 e₂.2.1).2; rw [e₂.2.2.2.trans e₁.2.2.1.symm] at hr
      exact False.elim ((Finset.mem_sdiff.1 hr).2 (hH'e e₁.1 e₁.2.1).1)
  have hH'_acyc : H'.IsAcyclic := Subgraph.isAcyclic_iff_bounded_walks.2 ⟨1, hH'_walks⟩
  have hH'_mem_H₂ : H' ∈ attachingSetAt (walkLenTwoAssignment V) (Subgraph.edgeless (U \ T))
      T U := by
    rw [mem_attachingSetAt, mem_dagSubgraphs, mem_nonSinkSourceSet,
      Subgraph.disjointUnion_edgeless H' (U \ T) (hH'v ▸ Finset.sdiff_subset),
      mem_walkLenTwoAssignment, mem_dagSubgraphs]
    refine ⟨⟨hH'_acyc, hH'v⟩, hH'e, ⟨⟨hH'_acyc, hH'v⟩,
      fun u v p ↦ (hH'_walks u v p).trans (by decide)⟩, fun u hu ↦
        Subgraph.mem_nonSinkSources.2 ⟨hH'v ▸ hTU hu,
          fun e he hr ↦ (Finset.mem_sdiff.1 (hH'e e he).2).2 (hr ▸ hu), hH'cov u hu⟩⟩
  have hH'_not_H₁ : H' ∉ attachingSetAt (walkLenTwoAssignment V) H₁ T U := by
    intro hmem
    rw [mem_attachingSetAt, mem_nonSinkSourceSet, mem_walkLenTwoAssignment] at hmem
    obtain ⟨_, _, ⟨_, hwalks⟩, _⟩ := hmem
    let a04 : ({ val := v₀ } : (H'.disjointUnion H₁).Node) ⟶ { val := v₄ } :=
      ⟨e₀₄, Finset.mem_union_left _ he₀₄_mem, he₀₄⟩
    let a45 : ({ val := v₄ } : (H'.disjointUnion H₁).Node) ⟶ { val := v₅ } :=
      ⟨e₄₅, Finset.mem_union_right _ (Finset.mem_insert_self _ _), he₄₅⟩
    let a56 : ({ val := v₅ } : (H'.disjointUnion H₁).Node) ⟶ { val := v₆ } :=
      ⟨e₅₆, Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), he₅₆⟩
    have hlen := hwalks v₀ v₆
      (Quiver.Path.cons (Quiver.Path.cons (Quiver.Hom.toPath a04) a45) a56)
    simp at hlen
  rw [← hD.dag_independence hTU H₁ hH₁_mem _ (hD.nontriviality (U \ T))] at hH'_mem_H₂
  exact hH'_not_H₁ hH'_mem_H₂

/-- Counterexample from Example/Figure `fig_00019` on `[10]` with `T = [4]`:
$\mathcal{D}^{(2)}$ fails DAG independence and hence is not source-factorizable. -/
theorem not_isSourceFactorizable_walkLenTwoAssignment :
    ¬ IsSourceFactorizable (walkLenTwoAssignment (CompleteVertex (Fin 10))) := by
  let U : Finset (CompleteVertex (Fin 10)) := Finset.univ
  let T : Finset (CompleteVertex (Fin 10)) := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
  let H' : Subgraph (CompleteVertex (Fin 10)) :=
    { verts := U
      edges := {completeEdge (0 : Fin 10) 4, completeEdge (1 : Fin 10) 4,
        completeEdge (2 : Fin 10) 4, completeEdge (3 : Fin 10) 4}
      src_mem := fun _ _ ↦ Finset.mem_univ _, tgt_mem := fun _ _ ↦ Finset.mem_univ _ }
  refine not_isSourceFactorizable_walkLenTwo_of_witness (T := T) (U := U) (Finset.subset_univ T)
    (v₀ := ⟨0⟩) (v₄ := ⟨4⟩) (v₅ := ⟨5⟩) (v₆ := ⟨6⟩) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (e₀₄ := completeEdge (0 : Fin 10) 4) (e₄₅ := completeEdge (4 : Fin 10) 5)
    (e₅₆ := completeEdge (5 : Fin 10) 6) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (H' := H') rfl ?_ ?_ (Finset.mem_insert_self _ _)
  · intro e he; simp only [H', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro u hu; refine ⟨completeEdge u.val 4, ?_, rfl⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [H']

end WalkLenTwoExample

end Examples

end Papers.arxiv_2606_16956
