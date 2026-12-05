/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07611.ComputationalModel
public import Papers.arxiv_2608_07611.Defs
public import Papers.arxiv_2608_07611.Prelims
public import Papers.arxiv_2608_07611.TransferAndCompleteness
public import Papers.arxiv_2608_07611.ZariskiClosed

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A Border-Stable Lifting Separation

This module formalizes Section 5 of *Two-Cut Coherence of Quintic Forms: Lifting Separations and
Second-Derivative Completeness* (`arXiv:2608.07611`):

1. **Theorem 5.1 (`thm:lifting`, `eq:local-values`, `eq:lifting-main`)**: For nonzero coprime
   cubics `A, B ∈ F[v]_3`, the quintic lift `L(A, B) = a b A(v) + c d B(v)` satisfies
   `C_1(L) = \underline{C}_1(L) = C_3(L) = \underline{C}_3(L) = 2` and
   `⌈max(C_1(A), C_1(B)) / 3⌉ ≤ \underline{C}_{1,3}(L) ≤ C_{1,3}(L) ≤ C_1(A) + C_1(B)`.
2. **Proposition 5.2 (`prop:Fermat-slice`, `eq:Fermat-slice`)**: The Fermat cubic
   `A_n = ∑_{i=1}^n v_i^3` has polynomial slice rank `C_1(A_n) = ⌈n / 2⌉ = (n + 1) / 2`.
3. **Corollary 5.3 (`cor:Fermat-lift`, `eq:Fermat-lift-lb`)**: For `n ≥ 2`, the lifted quintic
   `F_n = a b ∑_{i=1}^n v_i^3 + c d v_1^3` has all four local widths equal to `2`, while
   `\underline{C}_{1,3}(F_n) ≥ ⌈⌈n / 2⌉ / 3⌉`. Thus the ratio between common two-cut width and
   maximum local width tends to infinity, `\underline{C}_{1,3}(F_n) > C_1(F_n) + C_3(F_n)` for all
   `n ≥ 25`, and every homogeneous ABP for `F_n` has width at least `⌈⌈n / 2⌉ / 3⌉`.

## Main definitions

* `Papers.arxiv_2608_07611.cubicLift`: the quintic lift `L(A, B) = a b A(v) + c d B(v)`.
* `Papers.arxiv_2608_07611.fermatCubic`: the Fermat cubic `A_n = ∑_{i : Fin n} X i ^ 3`.
* `Papers.arxiv_2608_07611.fermatLift`: the explicit separation family
  `F_n = L(A_n, v_1^3)`.

## Main results

* `Papers.arxiv_2608_07611.irreducible_cubicLift`: irreducibility of `L(A, B)` when `A, B` are
  nonzero coprime cubics.
* `Papers.arxiv_2608_07611.cubic_lifting_local_values` &
  `Papers.arxiv_2608_07611.cubic_lifting_theorem` (Theorem 5.1).
* `Papers.arxiv_2608_07611.sliceRank_fermatCubic` (Proposition 5.2).
* `Papers.arxiv_2608_07611.fermat_lift_separation`,
  `Papers.arxiv_2608_07611.fermat_lift_ratio_tendsto_atTop`,
  `Papers.arxiv_2608_07611.fermat_lift_gt_sum_local_of_ge_25`, and
  `Papers.arxiv_2608_07611.fermat_lift_abp_lower` (Corollary 5.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial Filter
open scoped BigOperators

/-! ### Section 5.1: The cubic lifting theorem -/

section CubicLifting

/-- The quintic lift `L(A, B) = a b A(v) + c d B(v)` in variables `Fin 4 ⊕ σ`, where
`.inl 0 = a`, `.inl 1 = b`, `.inl 2 = c`, `.inl 3 = d` (`main.tex:434`). -/
def cubicLift {σ F : Type*} [CommSemiring F] (A B : MvPolynomial σ F) :
    MvPolynomial (Fin 4 ⊕ σ) F :=
  X (.inl 0) * X (.inl 1) * rename Sum.inr A + X (.inl 2) * X (.inl 3) * rename Sum.inr B

/-- `cubicLift A B` is homogeneous of degree `5` whenever `A` and `B` are cubics. -/
theorem isHomogeneous_cubicLift {σ F : Type*} [CommSemiring F] {A B : MvPolynomial σ F}
    (hA : A.IsHomogeneous 3) (hB : B.IsHomogeneous 3) :
    (cubicLift A B).IsHomogeneous 5 := by
  unfold cubicLift
  have h1 : (X (.inl 0) * X (.inl 1) * rename Sum.inr A : MvPolynomial (Fin 4 ⊕ σ) F).IsHomogeneous
      5 := by
    have h01 := ((isHomogeneous_X F (.inl 0 : Fin 4 ⊕ σ)).mul
      (isHomogeneous_X F (.inl 1 : Fin 4 ⊕ σ))).mul (isHomogeneous_rename Sum.inr hA)
    simpa using h01
  have h2 : (X (.inl 2) * X (.inl 3) * rename Sum.inr B : MvPolynomial (Fin 4 ⊕ σ) F).IsHomogeneous
      5 := by
    have h23 := ((isHomogeneous_X F (.inl 2 : Fin 4 ⊕ σ)).mul
      (isHomogeneous_X F (.inl 3 : Fin 4 ⊕ σ))).mul (isHomogeneous_rename Sum.inr hB)
    simpa using h23
  exact h1.add h2

/-- A polynomial in `rename Sum.inr` has degree `0` in every left variable `.inl i`. -/
private lemma degreeOf_rename_inr_inl {α σ F : Type*} [CommSemiring F] (i : α)
    (g : MvPolynomial σ F) :
    (rename (Sum.inr : σ → α ⊕ σ) g).degreeOf (.inl i) = 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  by_contra hne
  have hpos : m (.inl i) ≠ 0 := by omega
  have h0 : ∀ f : MvPolynomial σ F, (rename (Sum.inr : σ → α ⊕ σ) f).coeff m = 0 := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [rename_monomial, coeff_monomial]
      have hne_d : Finsupp.mapDomain (Sum.inr : σ → α ⊕ σ) d ≠ m := by
        intro heq
        apply hpos
        have h1 := congrArg (fun k : (α ⊕ σ) →₀ ℕ ↦ k (.inl i)) heq
        have hnot : (Sum.inl i : α ⊕ σ) ∉ Set.range (Sum.inr : σ → α ⊕ σ) := by
          rintro ⟨y, hy⟩; exact Sum.inr_ne_inl hy
        rw [Finsupp.mapDomain_of_notMem_range] at h1
        · exact h1.symm
        · exact hnot
      simp [hne_d]
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
  exact Finsupp.mem_support_iff.mp hm (h0 g)

/-- A polynomial `s ∈ F[α ⊕ σ]` with `degreeOf (.inl i) = 0` for all `i : α` is in the image of
`rename Sum.inr`. -/
private lemma eq_rename_inr_of_forall_degreeOf_inl_zero {α σ F : Type*} [CommSemiring F]
    {s : MvPolynomial (α ⊕ σ) F} (hdeg : ∀ i : α, s.degreeOf (.inl i) = 0) :
    ∃ s₀ : MvPolynomial σ F, s = rename Sum.inr s₀ := by
  classical
  let proj : MvPolynomial (α ⊕ σ) F →ₐ[F] MvPolynomial σ F :=
    aeval (Sum.elim (fun _ ↦ 0) X)
  refine ⟨proj s, ?_⟩
  rw [s.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hminl : ∀ i : α, m (.inl i) = 0 := by
    intro i
    have hle : m (.inl i) ≤ s.degreeOf (.inl i) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun f : (α ⊕ σ) →₀ ℕ ↦ f (.inl i)) hm
    have := hdeg i
    omega
  rw [aeval_monomial, map_mul, map_finsuppProd]
  have hC : rename (Sum.inr : σ → α ⊕ σ) (algebraMap F (MvPolynomial σ F) (s.coeff m)) =
      C (s.coeff m) := by
    simp [algebraMap_eq]
  rw [hC, monomial_eq]
  congr 1
  refine Finsupp.prod_congr fun x hx ↦ ?_
  cases x with
  | inl i => exact absurd (hminl i) (Finsupp.mem_support_iff.mp hx)
  | inr y => simp

private lemma optionEquivLeft_X_none {τ F : Type*} [CommSemiring F] :
    optionEquivLeft F τ (X none) = Polynomial.X := by
  rw [optionEquivLeft_apply, aeval_X]
  rfl

private lemma optionEquivLeft_X_some {τ F : Type*} [CommSemiring F] (y : τ) :
    optionEquivLeft F τ (X (some y)) = Polynomial.C (X y) := by
  rw [optionEquivLeft_apply, aeval_X]
  rfl

private lemma optionEquivLeft_C {τ F : Type*} [CommSemiring F] (a : F) :
    optionEquivLeft F τ (C a) = Polynomial.C (C a) := by
  rw [optionEquivLeft_apply, aeval_C]
  rfl

/-- Coordinate bijection isolating a single variable `x : τ` as `Polynomial.X`. -/
private def isolateVarEquiv {τ : Type*} [DecidableEq τ] (x : τ) :
    τ ≃ Option {y : τ // y ≠ x} where
  toFun y := if h : y = x then none else some ⟨y, h⟩
  invFun o := o.elim x Subtype.val
  left_inv y := by by_cases h : y = x <;> simp [h]
  right_inv o := by cases o with | none => simp | some y => simp [y.2]

private lemma isolateVar_coeff {τ F : Type*} [DecidableEq τ] [CommSemiring F] (x : τ)
    (f : MvPolynomial τ F) (n : ℕ) (m : {y : τ // y ≠ x} →₀ ℕ) :
    (((renameEquiv F (isolateVarEquiv x)).trans (optionEquivLeft F {y : τ // y ≠ x}) f).coeff
      n).coeff m = f.coeff (Finsupp.single x n + m.mapDomain Subtype.val) := by
  classical
  let e := isolateVarEquiv x
  let Φ : MvPolynomial τ F ≃ₐ[F] Polynomial (MvPolynomial {y : τ // y ≠ x} F) :=
    (renameEquiv F e).trans (optionEquivLeft F {y : τ // y ≠ x})
  change ((Φ f).coeff n).coeff m = _
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial, optionEquivLeft_apply]
    rw [aeval_monomial]
    have halg : algebraMap F (Polynomial (MvPolynomial {y : τ // y ≠ x} F)) a =
        Polynomial.C (C a) := rfl
    rw [halg]
    let d' : {y : τ // y ≠ x} →₀ ℕ :=
      d.comapDomain Subtype.val Subtype.val_injective.injOn
    have hd_split : Finsupp.mapDomain e d =
        Finsupp.single none (d x) + d'.mapDomain some := by
      ext o
      cases o with
      | none =>
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        have h1 : Finsupp.mapDomain e d none = d x := by
          have := Finsupp.mapDomain_apply_of_injective e.injective d x
          simpa [e, isolateVarEquiv] using this
        have h2 : (d'.mapDomain some) none = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; simp
        rw [h1, h2, add_zero]
      | some y =>
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add]
        have h1 : Finsupp.mapDomain e d (some y) = d y.1 := by
          have := Finsupp.mapDomain_apply_of_injective e.injective d y.1
          simpa [e, isolateVarEquiv, y.2] using this
        have h2 : (d'.mapDomain some) (some y) = d y.1 := by
          rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective _),
            Finsupp.comapDomain_apply]
        rw [h1, h2]
    rw [hd_split, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    rw [Finsupp.prod_single_index (by simp)]
    have hprod_some :
        (d'.mapDomain some).prod
            (fun i k ↦ (Option.elim i Polynomial.X (fun s ↦ Polynomial.C (X s)) :
              Polynomial (MvPolynomial {y : τ // y ≠ x} F)) ^ k) =
          Polynomial.C (monomial d' (1 : F)) := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Option.elim_some, ← map_pow]
      rw [← map_finsuppProd]
      congr 1
      rw [monomial_eq, map_one, one_mul]
    rw [hprod_some, Option.elim_none]
    have hmul : Polynomial.C (C a) * (Polynomial.X ^ d x * Polynomial.C (monomial d' (1 : F))) =
        Polynomial.C (monomial d' a) * Polynomial.X ^ d x := by
      rw [mul_comm (Polynomial.X ^ d x), ← mul_assoc, ← Polynomial.C_mul, C_mul_monomial, mul_one]
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    have hiff : d x = n ∧ d' = m ↔
        d = Finsupp.single x n + m.mapDomain Subtype.val := by
      constructor
      · rintro ⟨hdx, hdm⟩
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hdx]
          have hm0 : m.mapDomain Subtype.val y = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨⟨z, hz⟩, hzy⟩; exact hz hzy
          omega
        · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, zero_add]
          have hm1 : m.mapDomain Subtype.val y = m ⟨y, hyx⟩ :=
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective m ⟨y, hyx⟩
          rw [hm1, ← hdm, Finsupp.comapDomain_apply]
      · intro hdeq
        subst hdeq
        refine ⟨?_, ?_⟩
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          have hm0 : m.mapDomain Subtype.val x = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨⟨z, hz⟩, hzx⟩; exact hz hzx
          omega
        · ext ⟨y, hy⟩
          simp only [d', Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hy, zero_add]
          exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective m ⟨y, hy⟩
    by_cases hn_eq : n = d x
    · subst hn_eq
      simp only [↓reduceIte, coeff_monomial]
      by_cases hm_eq : d' = m
      · have hdeq : d = Finsupp.single x (d x) + m.mapDomain Subtype.val :=
          hiff.mp ⟨rfl, hm_eq⟩
        simp only [hm_eq, ↓reduceIte]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hdeq h).symm
      · have hdne : d ≠ Finsupp.single x (d x) + m.mapDomain Subtype.val := fun h ↦
          hm_eq (hiff.mpr h).2
        simp only [hm_eq, hdne, ↓reduceIte]
    · simp only [hn_eq, ↓reduceIte, coeff_monomial]
      have hdne : d ≠ Finsupp.single x n + m.mapDomain Subtype.val := fun h ↦
        hn_eq (hiff.mpr h).1.symm
      simp only [hdne, ↓reduceIte]
      rfl
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]

private lemma isolateVar_natDegree_eq_zero_iff {τ F : Type*} [DecidableEq τ] [CommSemiring F]
    (x : τ) (f : MvPolynomial τ F) :
    ((renameEquiv F (isolateVarEquiv x)).trans (optionEquivLeft F {y : τ // y ≠ x}) f).natDegree =
      0 ↔ f.degreeOf x = 0 := by
  classical
  let Φ : MvPolynomial τ F ≃ₐ[F] Polynomial (MvPolynomial {y : τ // y ≠ x} F) :=
    (renameEquiv F (isolateVarEquiv x)).trans (optionEquivLeft F {y : τ // y ≠ x})
  change (Φ f).natDegree = 0 ↔ f.degreeOf x = 0
  constructor
  · intro hdeg
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    by_contra hne
    have hpos : 1 ≤ d x := by omega
    have hcoeff0 : (Φ f).coeff (d x) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let m : {y : τ // y ≠ x} →₀ ℕ := d.comapDomain Subtype.val Subtype.val_injective.injOn
    have hsplit : Finsupp.single x (d x) + m.mapDomain Subtype.val = d := by
      ext y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        have hm0 : m.mapDomain Subtype.val y = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨⟨z, hz⟩, hzy⟩; exact hz hzy
        omega
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy, zero_add]
        have hm1 : m.mapDomain Subtype.val y = m ⟨y, hy⟩ :=
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective m ⟨y, hy⟩
        rw [hm1, Finsupp.comapDomain_apply]
    have hc := isolateVar_coeff x f (d x) m
    rw [hsplit, show ((Φ f).coeff (d x)).coeff m = 0 from by rw [hcoeff0]; rfl] at hc
    exact Finsupp.mem_support_iff.mp hd hc.symm
  · intro hdeg
    refine Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    apply MvPolynomial.ext
    intro m
    rw [isolateVar_coeff x f n m]
    change f.coeff _ = 0
    by_contra hne
    have hmem : Finsupp.single x n + m.mapDomain Subtype.val ∈ f.support :=
      Finsupp.mem_support_iff.mpr hne
    have hle : (Finsupp.single x n + m.mapDomain Subtype.val) x ≤ f.degreeOf x := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : τ →₀ ℕ ↦ d x) hmem
    have hval : (Finsupp.single x n + m.mapDomain Subtype.val) x = n := by
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      have hm0 : m.mapDomain Subtype.val x = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨⟨z, hz⟩, hzx⟩; exact hz hzx
      omega
    omega

/-- If `s * u = X x * p` in `MvPolynomial τ F` where `s` has degree `0` in `x`, then `s ∣ p`. -/
private lemma dvd_of_dvd_X_mul_of_degreeOf_zero {τ F : Type*} [CommRing F]
    {x : τ} {s p : MvPolynomial τ F} (hsx : s.degreeOf x = 0) (hdvd : s ∣ X x * p) :
    s ∣ p := by
  classical
  rcases hdvd with ⟨u, hu⟩
  let Φ : MvPolynomial τ F ≃ₐ[F] Polynomial (MvPolynomial {y : τ // y ≠ x} F) :=
    (renameEquiv F (isolateVarEquiv x)).trans (optionEquivLeft F {y : τ // y ≠ x})
  have hX : Φ (X x) = Polynomial.X := by
    simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, isolateVarEquiv,
      Equiv.coe_fn_mk, dite_true]
    exact optionEquivLeft_X_none
  have hs_deg : (Φ s).natDegree = 0 := (isolateVar_natDegree_eq_zero_iff x s).mpr hsx
  have hs_eq : Φ s = Polynomial.C ((Φ s).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
  have hΦu : Φ (X x * p) = Φ s * Φ u := by rw [hu, map_mul]
  rw [map_mul, hX, hs_eq] at hΦu
  have hdiv : ∀ k : ℕ, (Φ p).coeff k = (Φ s).coeff 0 * (Φ u).coeff (k + 1) := by
    intro k
    have hc := congrArg (fun q : Polynomial _ ↦ q.coeff (k + 1)) hΦu
    simpa [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] using hc
  let q_poly : Polynomial (MvPolynomial {y : τ // y ≠ x} F) := Polynomial.divX (Φ u)
  have hp_eq : Φ p = Φ s * q_poly := by
    rw [hs_eq]
    ext k
    simp [Polynomial.coeff_C_mul, q_poly, Polynomial.coeff_divX, hdiv k]
  refine ⟨Φ.symm q_poly, ?_⟩
  apply Φ.injective
  simpa [map_mul] using hp_eq

private lemma degreeOf_eq_zero_of_dvd_of_degreeOf_zero {τ F : Type*} [CommRing F] [IsDomain F]
    {x : τ} {s q : MvPolynomial τ F} (hq : q ≠ 0) (hqx : q.degreeOf x = 0) (hdvd : s ∣ q) :
    s.degreeOf x = 0 := by
  classical
  rcases hdvd with ⟨u, rfl⟩
  let Φ : MvPolynomial τ F ≃ₐ[F] Polynomial (MvPolynomial {y : τ // y ≠ x} F) :=
    (renameEquiv F (isolateVarEquiv x)).trans (optionEquivLeft F {y : τ // y ≠ x})
  have hs0 : Φ s ≠ 0 := by
    intro h0; exact left_ne_zero_of_mul hq (Φ.injective (by simpa using h0))
  have hu0 : Φ u ≠ 0 := by
    intro h0; exact right_ne_zero_of_mul hq (Φ.injective (by simpa using h0))
  have hqdeg : (Φ (s * u)).natDegree = 0 := (isolateVar_natDegree_eq_zero_iff x (s * u)).mpr hqx
  rw [map_mul, Polynomial.natDegree_mul hs0 hu0] at hqdeg
  have hsdeg : (Φ s).natDegree = 0 := by omega
  exact (isolateVar_natDegree_eq_zero_iff x s).mp hsdeg

/-- **Irreducibility of `cubicLift A B`** (`main.tex:456-465`): if `A, B` are nonzero and coprime
(`IsRelPrime A B`), then `L(A, B) = a b A + c d B` is irreducible in `F[a, b, c, d, v]`. -/
theorem irreducible_cubicLift {σ F : Type*} [Field F] {A B : MvPolynomial σ F}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop : IsRelPrime A B) :
    Irreducible (cubicLift A B) := by
  classical
  let e : (Fin 4 ⊕ σ) ≃ Option (Fin 3 ⊕ σ) :=
    { toFun := fun x ↦ match x with
        | .inl ⟨0, _⟩ => none
        | .inl ⟨1, _⟩ => some (.inl 0)
        | .inl ⟨2, _⟩ => some (.inl 1)
        | .inl ⟨3, _⟩ => some (.inl 2)
        | .inr y => some (.inr y)
      invFun := fun o ↦ match o with
        | none => .inl 0
        | some (.inl ⟨0, _⟩) => .inl 1
        | some (.inl ⟨1, _⟩) => .inl 2
        | some (.inl ⟨2, _⟩) => .inl 3
        | some (.inr y) => .inr y
      left_inv := by
        rintro (⟨i, hi⟩ | y)
        · interval_cases i <;> rfl
        · rfl
      right_inv := by
        rintro (_ | ⟨⟨i, hi⟩ | y⟩)
        · rfl
        · interval_cases i <;> rfl
        · rfl }
  let S := MvPolynomial (Fin 3 ⊕ σ) F
  let Φ : MvPolynomial (Fin 4 ⊕ σ) F ≃ₐ[F] Polynomial S :=
    (renameEquiv F e).trans (optionEquivLeft F (Fin 3 ⊕ σ))
  let pS : S := X (.inl 0) * rename Sum.inr A
  let qS : S := X (.inl 1) * X (.inl 2) * rename Sum.inr B
  have hΦ_L : Φ (cubicLift A B) = Polynomial.C pS * Polynomial.X + Polynomial.C qS := by
    have hren : ∀ f : MvPolynomial σ F,
        Φ (rename Sum.inr f) = Polynomial.C (rename Sum.inr f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a =>
        simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_C]
        exact optionEquivLeft_C a
      | add x y hx hy => simp [map_add, hx, hy]
      | mul_X x y hx =>
        simp only [map_mul, rename_X, hx, Φ, AlgEquiv.trans_apply, renameEquiv_apply, e,
          Equiv.coe_fn_mk]
        rw [optionEquivLeft_X_some]
    simp only [cubicLift, map_add, map_mul, hren]
    have h0 : Φ (X (.inl 0)) = Polynomial.X := by
      simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, e, Equiv.coe_fn_mk]
      exact optionEquivLeft_X_none
    have h1 : Φ (X (.inl 1)) = Polynomial.C (X (.inl 0)) := by
      simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, e, Equiv.coe_fn_mk]
      exact optionEquivLeft_X_some _
    have h2 : Φ (X (.inl 2)) = Polynomial.C (X (.inl 1)) := by
      simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, e, Equiv.coe_fn_mk]
      exact optionEquivLeft_X_some _
    have h3 : Φ (X (.inl 3)) = Polynomial.C (X (.inl 2)) := by
      simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, e, Equiv.coe_fn_mk]
      exact optionEquivLeft_X_some _
    rw [h0, h1, h2, h3]
    simp only [pS, qS, map_mul]
    ring
  have hpS0 : pS ≠ 0 := by
    refine mul_ne_zero (X_ne_zero _) ?_
    intro h0
    exact hA0 (MvPolynomial.rename_injective Sum.inr Sum.inr_injective (by simpa using h0))
  have hqS0 : qS ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) ?_
    intro h0
    exact hB0 (MvPolynomial.rename_injective Sum.inr Sum.inr_injective (by simpa using h0))
  have hdegX : ∀ (i j : Fin 3), i ≠ j →
      (X (.inl j) : S).degreeOf (.inl i) = 0 := by
    intro i j hij
    rw [MvPolynomial.degreeOf_X]
    simp [hij]
  have hcopS : IsRelPrime pS qS := by
    intro s hsp hsq
    have hq_deg0 : qS.degreeOf (.inl 0 : Fin 3 ⊕ σ) = 0 := by
      have h1 : (X (.inl 1) * X (.inl 2) : S).degreeOf (.inl 0) = 0 := by
        have hle := MvPolynomial.degreeOf_mul_le (.inl 0) (X (.inl 1) : S) (X (.inl 2))
        rw [hdegX 0 1 (by decide), hdegX 0 2 (by decide)] at hle
        omega
      have hle := MvPolynomial.degreeOf_mul_le (.inl 0) (X (.inl 1) * X (.inl 2) : S)
        (rename Sum.inr B)
      rw [h1, degreeOf_rename_inr_inl] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hp_deg1 : pS.degreeOf (.inl 1 : Fin 3 ⊕ σ) = 0 := by
      have hle := MvPolynomial.degreeOf_mul_le (.inl 1) (X (.inl 0) : S) (rename Sum.inr A)
      rw [hdegX 1 0 (by decide), degreeOf_rename_inr_inl] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hp_deg2 : pS.degreeOf (.inl 2 : Fin 3 ⊕ σ) = 0 := by
      have hle := MvPolynomial.degreeOf_mul_le (.inl 2) (X (.inl 0) : S) (rename Sum.inr A)
      rw [hdegX 2 0 (by decide), degreeOf_rename_inr_inl] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hs0 : s.degreeOf (.inl 0 : Fin 3 ⊕ σ) = 0 :=
      degreeOf_eq_zero_of_dvd_of_degreeOf_zero hqS0 hq_deg0 hsq
    have hs1 : s.degreeOf (.inl 1 : Fin 3 ⊕ σ) = 0 :=
      degreeOf_eq_zero_of_dvd_of_degreeOf_zero hpS0 hp_deg1 hsp
    have hs2 : s.degreeOf (.inl 2 : Fin 3 ⊕ σ) = 0 :=
      degreeOf_eq_zero_of_dvd_of_degreeOf_zero hpS0 hp_deg2 hsp
    have hsA : s ∣ rename Sum.inr A := dvd_of_dvd_X_mul_of_degreeOf_zero hs0 hsp
    have hsB1 : s ∣ X (.inl 2) * rename Sum.inr B := by
      have hsq' : s ∣ X (.inl 1) * (X (.inl 2) * rename Sum.inr B) := by
        simpa [qS, mul_assoc] using hsq
      exact dvd_of_dvd_X_mul_of_degreeOf_zero hs1 hsq'
    have hsB : s ∣ rename Sum.inr B := dvd_of_dvd_X_mul_of_degreeOf_zero hs2 hsB1
    have hs_all : ∀ i : Fin 3, s.degreeOf (.inl i) = 0 := by
      intro ⟨i, hi⟩
      interval_cases i
      · exact hs0
      · exact hs1
      · exact hs2
    obtain ⟨s₀, rfl⟩ := eq_rename_inr_of_forall_degreeOf_inl_zero hs_all
    let proj : S →ₐ[F] MvPolynomial σ F := aeval (Sum.elim (fun _ ↦ 0) X)
    have hproj_ren : ∀ f : MvPolynomial σ F, proj (rename Sum.inr f) = f := by
      intro f
      dsimp only [proj]
      rw [MvPolynomial.aeval_rename]
      have hcomp : Sum.elim (fun _ : Fin 3 ↦ (0 : MvPolynomial σ F)) X ∘ Sum.inr = X := rfl
      rw [hcomp, aeval_X_left]
      rfl
    have hs₀A : s₀ ∣ A := by
      rcases hsA with ⟨u, hu⟩
      refine ⟨proj u, ?_⟩
      have := congrArg proj hu
      simpa [map_mul, hproj_ren] using this
    have hs₀B : s₀ ∣ B := by
      rcases hsB with ⟨u, hu⟩
      refine ⟨proj u, ?_⟩
      have := congrArg proj hu
      simpa [map_mul, hproj_ren] using this
    exact (hcop hs₀A hs₀B).map (rename Sum.inr)
  have hirr_poly : Irreducible (Polynomial.C pS * Polynomial.X + Polynomial.C qS) := by
    have hdeg1 : (Polynomial.C pS * Polynomial.X + Polynomial.C qS).natDegree = 1 := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      · simpa [Polynomial.coeff_C_mul] using hpS0
    constructor
    · intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro f g hfg
      have hf0 : f ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfg; rw [hfg] at hdeg1; simp at hdeg1
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfg; rw [hfg] at hdeg1; simp at hdeg1
      have hadd := Polynomial.natDegree_mul hf0 hg0
      rw [← hfg, hdeg1] at hadd
      have hcase : f.natDegree = 0 ∨ g.natDegree = 0 := by omega
      rcases hcase with hfdeg | hgdeg
      · left
        have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
        rw [hfC] at hfg
        have h1 : pS = f.coeff 0 * g.coeff 1 := by
          have := congrArg (fun P : Polynomial S ↦ P.coeff 1) hfg
          simpa [Polynomial.coeff_C_mul] using this
        have h0 : qS = f.coeff 0 * g.coeff 0 := by
          have := congrArg (fun P : Polynomial S ↦ P.coeff 0) hfg
          simpa [Polynomial.coeff_C_mul] using this
        have hu : IsUnit (f.coeff 0) := hcopS ⟨g.coeff 1, h1⟩ ⟨g.coeff 0, h0⟩
        rw [hfC]
        exact hu.map Polynomial.C
      · right
        have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
        rw [hgC] at hfg
        have h1 : pS = g.coeff 0 * f.coeff 1 := by
          have h := congrArg (fun P : Polynomial S ↦ P.coeff 1) hfg
          have h' : pS = f.coeff 1 * g.coeff 0 := by simpa [Polynomial.coeff_mul_C] using h
          exact h'.trans (mul_comm _ _)
        have h0 : qS = g.coeff 0 * f.coeff 0 := by
          have h := congrArg (fun P : Polynomial S ↦ P.coeff 0) hfg
          have h' : qS = f.coeff 0 * g.coeff 0 := by simpa using h
          exact h'.trans (mul_comm _ _)
        have hu : IsUnit (g.coeff 0) := hcopS ⟨f.coeff 1, h1⟩ ⟨f.coeff 0, h0⟩
        rw [hgC]
        exact hu.map Polynomial.C
  rw [← hΦ_L] at hirr_poly
  exact (MulEquiv.irreducible_iff Φ.toMulEquiv).mp hirr_poly

private lemma isHomogeneous_zero_of_isUnit {τ F : Type*} [Field F] {p : MvPolynomial τ F}
    (hu : IsUnit p) : p.IsHomogeneous 0 := by
  classical
  have hdeg0 : ∀ x : τ, p.degreeOf x = 0 := fun x ↦
    degreeOf_eq_zero_of_dvd_of_degreeOf_zero one_ne_zero (by simp) hu.dvd
  intro m hm
  have hm_supp : m ∈ p.support := Finsupp.mem_support_iff.mpr hm
  have hm0 : m = 0 := by
    ext x
    have hle : m x ≤ p.degreeOf x := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : τ →₀ ℕ ↦ d x) hm_supp
    have := hdeg0 x
    change m x = 0
    omega
  simp [hm0]

/-- An irreducible homogeneous polynomial of degree `d` has `C_k(f) ≥ 2` for every `0 < k < d`. -/
private lemma two_le_oneCutComplexity_of_irreducible {τ F : Type*} [Field F] {k d : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {f : MvPolynomial τ F} (hf : f.IsHomogeneous d)
    (hirr : Irreducible f) :
    2 ≤ oneCutComplexity k d f := by
  by_contra hlt
  have hle1 : oneCutComplexity k d f ≤ 1 := by omega
  have hw : HasOneCutWidth k d f 1 := (hasOneCutWidth_oneCutComplexity hf hkd.le).mono hle1
  rw [hasOneCutWidth_iff] at hw
  rcases hw with ⟨p, q, hp, hq, hfeq⟩
  simp only [Fin.sum_univ_one] at hfeq
  have hp0 : p 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfeq; exact hirr.ne_zero hfeq
  have hq0 : q 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfeq; exact hirr.ne_zero hfeq
  rcases hirr.isUnit_or_isUnit hfeq with hup | huq
  · have h0 := (hp 0).inj_right (isHomogeneous_zero_of_isUnit hup) hp0
    omega
  · have h0 := (hq 0).inj_right (isHomogeneous_zero_of_isUnit huq) hq0
    omega

/-- Direction `e_a + e_b` in `Fin 4 ⊕ σ → F` (`∂_a + ∂_b`, `main.tex:486`). -/
def dirAB {σ F : Type*} [Zero F] [One F] : Fin 4 ⊕ σ → F :=
  Sum.elim ![1, 1, 0, 0] 0

/-- Direction `e_c + e_d` in `Fin 4 ⊕ σ → F` (`∂_c + ∂_d`, `main.tex:488`). -/
def dirCD {σ F : Type*} [Zero F] [One F] : Fin 4 ⊕ σ → F :=
  Sum.elim ![0, 0, 1, 1] 0

private lemma dirDeriv_rename_inr_of_eq_zero {σ F : Type*} [CommSemiring F]
    {u : Fin 4 ⊕ σ → F} (hu : ∀ x : σ, u (.inr x) = 0) (A : MvPolynomial σ F) :
    dirDeriv u (rename Sum.inr A) = 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f x hf =>
    rw [map_mul, rename_X, Derivation.leibniz, hf, dirDeriv_X, hu x, map_zero, smul_zero,
      smul_zero, add_zero]

/-- **Extraction identity 1 (`main.tex:486`)**: `(∂_a + ∂_b)^2 L(A, B) = 2 A`. -/
theorem dirDerivSq_cubicLift_ab {σ F : Type*} [CommRing F]
    (A B : MvPolynomial σ F) :
    dirDerivSq (dirAB (σ := σ) (F := F)) (cubicLift A B) = C (2 : F) * rename Sum.inr A := by
  unfold cubicLift
  have hA : dirDeriv (dirAB (σ := σ) (F := F)) (rename Sum.inr A) = 0 :=
    dirDeriv_rename_inr_of_eq_zero (fun _ ↦ rfl) A
  have hB : dirDeriv (dirAB (σ := σ) (F := F)) (rename Sum.inr B) = 0 :=
    dirDeriv_rename_inr_of_eq_zero (fun _ ↦ rfl) B
  have hA2 : dirDerivSq (dirAB (σ := σ) (F := F)) (rename Sum.inr A) = 0 := by
    rw [dirDerivSq_apply, hA, map_zero]
  have hB2 : dirDerivSq (dirAB (σ := σ) (F := F)) (rename Sum.inr B) = 0 := by
    rw [dirDerivSq_apply, hB, map_zero]
  have hx0 : dirDeriv (dirAB (σ := σ) (F := F)) (X (.inl 0)) = 1 := by simp [dirAB]
  have hx1 : dirDeriv (dirAB (σ := σ) (F := F)) (X (.inl 1)) = 1 := by simp [dirAB]
  have hx2 : dirDeriv (dirAB (σ := σ) (F := F)) (X (.inl 2)) = 0 := by simp [dirAB]
  have hx3 : dirDeriv (dirAB (σ := σ) (F := F)) (X (.inl 3)) = 0 := by simp [dirAB]
  have hx0sq : dirDerivSq (dirAB (σ := σ) (F := F)) (X (.inl 0)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx1sq : dirDerivSq (dirAB (σ := σ) (F := F)) (X (.inl 1)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx2sq : dirDerivSq (dirAB (σ := σ) (F := F)) (X (.inl 2)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx3sq : dirDerivSq (dirAB (σ := σ) (F := F)) (X (.inl 3)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  rw [dirDerivSq_add, dirDerivSq_mul, dirDerivSq_mul, dirDerivSq_mul, dirDerivSq_mul,
    hA, hB, hA2, hB2, hx0, hx1, hx2, hx3, hx0sq, hx1sq, hx2sq, hx3sq]
  simp only [map_ofNat]
  ring

/-- **Extraction identity 2 (`main.tex:488`)**: `(∂_c + ∂_d)^2 L(A, B) = 2 B`. -/
theorem dirDerivSq_cubicLift_cd {σ F : Type*} [CommRing F]
    (A B : MvPolynomial σ F) :
    dirDerivSq (dirCD (σ := σ) (F := F)) (cubicLift A B) = C (2 : F) * rename Sum.inr B := by
  unfold cubicLift
  have hA : dirDeriv (dirCD (σ := σ) (F := F)) (rename Sum.inr A) = 0 :=
    dirDeriv_rename_inr_of_eq_zero (fun _ ↦ rfl) A
  have hB : dirDeriv (dirCD (σ := σ) (F := F)) (rename Sum.inr B) = 0 :=
    dirDeriv_rename_inr_of_eq_zero (fun _ ↦ rfl) B
  have hA2 : dirDerivSq (dirCD (σ := σ) (F := F)) (rename Sum.inr A) = 0 := by
    rw [dirDerivSq_apply, hA, map_zero]
  have hB2 : dirDerivSq (dirCD (σ := σ) (F := F)) (rename Sum.inr B) = 0 := by
    rw [dirDerivSq_apply, hB, map_zero]
  have hx0 : dirDeriv (dirCD (σ := σ) (F := F)) (X (.inl 0)) = 0 := by simp [dirCD]
  have hx1 : dirDeriv (dirCD (σ := σ) (F := F)) (X (.inl 1)) = 0 := by simp [dirCD]
  have hx2 : dirDeriv (dirCD (σ := σ) (F := F)) (X (.inl 2)) = 1 := by simp [dirCD]
  have hx3 : dirDeriv (dirCD (σ := σ) (F := F)) (X (.inl 3)) = 1 := by simp [dirCD]
  have hx0sq : dirDerivSq (dirCD (σ := σ) (F := F)) (X (.inl 0)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx1sq : dirDerivSq (dirCD (σ := σ) (F := F)) (X (.inl 1)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx2sq : dirDerivSq (dirCD (σ := σ) (F := F)) (X (.inl 2)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hx3sq : dirDerivSq (dirCD (σ := σ) (F := F)) (X (.inl 3)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  rw [dirDerivSq_add, dirDerivSq_mul, dirDerivSq_mul, dirDerivSq_mul, dirDerivSq_mul,
    hA, hB, hA2, hB2, hx0, hx1, hx2, hx3, hx0sq, hx1sq, hx2sq, hx3sq]
  simp only [map_ofNat]
  ring

/-- **Theorem 5.1, local values (`thm:lifting`, `eq:local-values`)**: For nonzero coprime cubics
`A, B` over an algebraically closed field,
`C_1(L) = \underline{C}_1(L) = C_3(L) = \underline{C}_3(L) = 2` (`main.tex:437-439`). -/
theorem cubic_lifting_local_values {σ F : Type*} [Fintype σ] [Field F] [IsAlgClosed F]
    {A B : MvPolynomial σ F} (hA : A.IsHomogeneous 3) (hB : B.IsHomogeneous 3)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop : IsRelPrime A B) :
    oneCutComplexity 1 5 (cubicLift A B) = 2 ∧
      borderOneCutComplexity 1 5 (cubicLift A B) = 2 ∧
      oneCutComplexity 3 5 (cubicLift A B) = 2 ∧
      borderOneCutComplexity 3 5 (cubicLift A B) = 2 := by
  have hL : (cubicLift A B).IsHomogeneous 5 := isHomogeneous_cubicLift hA hB
  have hirr : Irreducible (cubicLift A B) := irreducible_cubicLift hA0 hB0 hcop
  have hC1_le : oneCutComplexity 1 5 (cubicLift A B) ≤ 2 := by
    refine oneCutComplexity_le (hasOneCutWidth_iff.mpr
      ⟨![X (.inl 0), X (.inl 2)],
       ![X (.inl 1) * rename Sum.inr A, X (.inl 3) * rename Sum.inr B], ?_, ?_, ?_⟩)
    · intro i; fin_cases i <;> exact isHomogeneous_X F _
    · intro i
      fin_cases i
      · simpa using (isHomogeneous_X F (.inl 1 : Fin 4 ⊕ σ)).mul (isHomogeneous_rename Sum.inr hA)
      · simpa using (isHomogeneous_X F (.inl 3 : Fin 4 ⊕ σ)).mul (isHomogeneous_rename Sum.inr hB)
    · simp [cubicLift, Fin.sum_univ_two, mul_assoc]
  have hC3_le : oneCutComplexity 3 5 (cubicLift A B) ≤ 2 := by
    refine oneCutComplexity_le (hasOneCutWidth_iff.mpr
      ⟨![rename Sum.inr A, rename Sum.inr B],
       ![X (.inl 0) * X (.inl 1), X (.inl 2) * X (.inl 3)], ?_, ?_, ?_⟩)
    · intro i
      fin_cases i
      · exact isHomogeneous_rename Sum.inr hA
      · exact isHomogeneous_rename Sum.inr hB
    · intro i
      fin_cases i
      · simpa using (isHomogeneous_X F (.inl 0 : Fin 4 ⊕ σ)).mul (isHomogeneous_X F (.inl 1))
      · simpa using (isHomogeneous_X F (.inl 2 : Fin 4 ⊕ σ)).mul (isHomogeneous_X F (.inl 3))
    · simp only [cubicLift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hC1_ge : 2 ≤ oneCutComplexity 1 5 (cubicLift A B) :=
    two_le_oneCutComplexity_of_irreducible (by omega) (by omega) hL hirr
  have hC3_ge : 2 ≤ oneCutComplexity 3 5 (cubicLift A B) :=
    two_le_oneCutComplexity_of_irreducible (by omega) (by omega) hL hirr
  have hC1 : oneCutComplexity 1 5 (cubicLift A B) = 2 := le_antisymm hC1_le hC1_ge
  have hC3 : oneCutComplexity 3 5 (cubicLift A B) = 2 := le_antisymm hC3_le hC3_ge
  have hbC1 : borderOneCutComplexity 1 5 (cubicLift A B) = 2 := le_antisymm
    ((borderOneCutComplexity_le_oneCutComplexity hL (by omega)).trans_eq hC1)
    (two_le_borderOneCutComplexity_of_two_le (by omega) hL hC1_ge)
  have hbC3 : borderOneCutComplexity 3 5 (cubicLift A B) = 2 := le_antisymm
    ((borderOneCutComplexity_le_oneCutComplexity hL (by omega)).trans_eq hC3)
    (two_le_borderOneCutComplexity_of_two_le (by omega) hL hC3_ge)
  exact ⟨hC1, hbC1, hC3, hbC3⟩

/-- **Theorem 5.1 (`thm:lifting`, `eq:lifting-main`)**: For nonzero coprime cubics `A, B` over an
algebraically closed field of characteristic zero,
`⌈max(C_1(A), C_1(B)) / 3⌉ ≤ \underline{C}_{1,3}(L) ≤ C_{1,3}(L) ≤ C_1(A) + C_1(B)`
(`main.tex:431-491`). -/
theorem cubic_lifting_theorem {σ F : Type*} [Fintype σ] [Field F] [IsAlgClosed F] [CharZero F]
    {A B : MvPolynomial σ F} (hA : A.IsHomogeneous 3) (hB : B.IsHomogeneous 3)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop : IsRelPrime A B) :
    (oneCutComplexity 1 5 (cubicLift A B) = 2 ∧
      borderOneCutComplexity 1 5 (cubicLift A B) = 2 ∧
      oneCutComplexity 3 5 (cubicLift A B) = 2 ∧
      borderOneCutComplexity 3 5 (cubicLift A B) = 2) ∧
    Nat.ceil ((max (oneCutComplexity 1 3 A) (oneCutComplexity 1 3 B) : ℚ) / 3) ≤
      borderTwoCutComplexity 1 3 5 (cubicLift A B) ∧
    borderTwoCutComplexity 1 3 5 (cubicLift A B) ≤ twoCutComplexity 1 3 5 (cubicLift A B) ∧
    twoCutComplexity 1 3 5 (cubicLift A B) ≤ oneCutComplexity 1 3 A + oneCutComplexity 1 3 B := by
  classical
  have hL : (cubicLift A B).IsHomogeneous 5 := isHomogeneous_cubicLift hA hB
  refine ⟨cubic_lifting_local_values hA hB hA0 hB0 hcop, ?_,
    borderTwoCutComplexity_le_twoCutComplexity hL (by omega) (by omega), ?_⟩
  · -- Lower bound via `(∂_a + ∂_b)^2 L = 2 A`, `(∂_c + ∂_d)^2 L = 2 B`, and Corollary 4.2.
    have h2ne : (2 : F) ≠ 0 := by norm_num
    have hA_le : oneCutComplexity 1 3 A ≤ secondDerivSliceMax (cubicLift A B) := by
      have h1 := oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hL (dirAB (σ := σ) (F := F))
      rw [dirDerivSq_cubicLift_ab, ← smul_eq_C_mul, oneCutComplexity_smul h2ne,
        oneCutComplexity_rename_inr] at h1
      exact h1
    have hB_le : oneCutComplexity 1 3 B ≤ secondDerivSliceMax (cubicLift A B) := by
      have h1 := oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hL (dirCD (σ := σ) (F := F))
      rw [dirDerivSq_cubicLift_cd, ← smul_eq_C_mul, oneCutComplexity_smul h2ne,
        oneCutComplexity_rename_inr] at h1
      exact h1
    have hmax : max (oneCutComplexity 1 3 A) (oneCutComplexity 1 3 B) ≤
        secondDerivSliceMax (cubicLift A B) := max_le hA_le hB_le
    have hceil_mono :
        Nat.ceil ((max (oneCutComplexity 1 3 A) (oneCutComplexity 1 3 B) : ℚ) / 3) ≤
          Nat.ceil ((secondDerivSliceMax (cubicLift A B) : ℚ) / 3) := by
      refine Nat.ceil_mono ?_
      have hq : (max (oneCutComplexity 1 3 A) (oneCutComplexity 1 3 B) : ℚ) ≤
          (secondDerivSliceMax (cubicLift A B) : ℚ) := by
        exact_mod_cast hmax
      linarith
    exact hceil_mono.trans (ceil_div_three_secondDerivSliceMax_le_borderTwoCutComplexity hL)
  · -- Upper bound via diagonal `(r_A + r_B) × (r_A + r_B)` transfer matrix.
    set rA := oneCutComplexity 1 3 A
    set rB := oneCutComplexity 1 3 B
    have hwA : HasOneCutWidth 1 3 A rA := hasOneCutWidth_oneCutComplexity hA (by omega)
    have hwB : HasOneCutWidth 1 3 B rB := hasOneCutWidth_oneCutComplexity hB (by omega)
    rw [hasOneCutWidth_iff] at hwA hwB
    obtain ⟨lam, Q, hlam, hQ, hAeq⟩ := hwA
    obtain ⟨mu, S, hmu, hS, hBeq⟩ := hwB
    let p : Fin (rA + rB) → MvPolynomial (Fin 4 ⊕ σ) F :=
      Fin.append (fun _ ↦ X (.inl 0)) (fun _ ↦ X (.inl 2))
    let m : Fin (rA + rB) → Fin (rA + rB) → MvPolynomial (Fin 4 ⊕ σ) F := fun i j ↦
      if i = j then
        Fin.append (fun a ↦ rename Sum.inr (Q a)) (fun b ↦ rename Sum.inr (S b)) i
      else 0
    let q : Fin (rA + rB) → MvPolynomial (Fin 4 ⊕ σ) F :=
      Fin.append (fun a ↦ X (.inl 1) * rename Sum.inr (lam a))
        (fun b ↦ X (.inl 3) * rename Sum.inr (mu b))
    refine twoCutComplexity_le (hasTwoCutWidth_iff.mpr ⟨p, m, q, ?_, ?_, ?_, ?_⟩)
    · intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [p, isHomogeneous_X]
      · simp [p, isHomogeneous_X]
    · intro i j
      dsimp only [m]
      split_ifs
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simpa using isHomogeneous_rename Sum.inr (hQ a)
        · simpa using isHomogeneous_rename Sum.inr (hS b)
      · exact isHomogeneous_zero _ _ 2
    · intro j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · simpa [q] using (isHomogeneous_X F (.inl 1 : Fin 4 ⊕ σ)).mul
          (isHomogeneous_rename Sum.inr (hlam a))
      · simpa [q] using (isHomogeneous_X F (.inl 3 : Fin 4 ⊕ σ)).mul
          (isHomogeneous_rename Sum.inr (hmu b))
    · have hdiag : ∀ i : Fin (rA + rB),
          ∑ j : Fin (rA + rB), p i * m i j * q j = p i * m i i * q i := by
        intro i
        rw [Finset.sum_eq_single i]
        · intro j _ hji; simp [m, Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hdiag]
      rw [Fin.sum_univ_add]
      unfold cubicLift
      rw [hAeq, hBeq, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [p, m, q, ↓reduceIte, Fin.append_left, map_mul]
        ring
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [p, m, q, ↓reduceIte, Fin.append_right, map_mul]
        ring

end CubicLifting

/-! ### Section 5.2: The Fermat cubic and Corollary 5.3 -/

section FermatCubic

/-- The `n`-variable Fermat cubic `A_n(v) = ∑_{i=1}^n v_i^3` (`main.tex:500`). -/
def fermatCubic (F : Type*) [CommSemiring F] (n : ℕ) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, X i ^ 3

/-- `fermatCubic F n` is homogeneous of degree `3`. -/
theorem isHomogeneous_fermatCubic (F : Type*) [CommSemiring F] (n : ℕ) :
    (fermatCubic F n).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ 3 fun i _ ↦ by simpa using (isHomogeneous_X F i).pow 3

/-- Upper bound `C_1(A_n) ≤ (n + 1) / 2` via pairing `v_{2j}^3 + v_{2j+1}^3`. -/
private lemma oneCutComplexity_fermatCubic_le (F : Type*) [CommRing F] (n : ℕ) :
    oneCutComplexity 1 3 (fermatCubic F n) ≤ (n + 1) / 2 := by
  let m := (n + 1) / 2
  let p : Fin m → MvPolynomial (Fin n) F := fun j ↦
    if h2 : 2 * j.1 + 1 < n then X ⟨2 * j.1, by omega⟩ + X ⟨2 * j.1 + 1, h2⟩
    else X ⟨2 * j.1, by omega⟩
  let q : Fin m → MvPolynomial (Fin n) F := fun j ↦
    if h2 : 2 * j.1 + 1 < n then
      X ⟨2 * j.1, by omega⟩ ^ 2 - X ⟨2 * j.1, by omega⟩ * X ⟨2 * j.1 + 1, h2⟩ +
        X ⟨2 * j.1 + 1, h2⟩ ^ 2
    else X ⟨2 * j.1, by omega⟩ ^ 2
  refine oneCutComplexity_le (hasOneCutWidth_iff.mpr ⟨p, q, ?_, ?_, ?_⟩)
  · intro j
    dsimp only [p]
    split_ifs
    · exact (isHomogeneous_X F _).add (isHomogeneous_X F _)
    · exact isHomogeneous_X F _
  · intro j
    dsimp only [q]
    split_ifs
    · have h1 : (X ⟨2 * j.1, by omega⟩ ^ 2 : MvPolynomial (Fin n) F).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X F _).pow 2
      have h2 : (X ⟨2 * j.1, by omega⟩ * X ⟨2 * j.1 + 1, by assumption⟩ :
          MvPolynomial (Fin n) F).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
      have h3 : (X ⟨2 * j.1 + 1, by assumption⟩ ^ 2 : MvPolynomial (Fin n) F).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X F _).pow 2
      exact (h1.sub h2).add h3
    · simpa using (isHomogeneous_X F _).pow 2
  · have hterm : ∀ j : Fin m,
        p j * q j = if h2 : 2 * j.1 + 1 < n then
            X ⟨2 * j.1, by omega⟩ ^ 3 + X ⟨2 * j.1 + 1, h2⟩ ^ 3
          else X ⟨2 * j.1, by omega⟩ ^ 3 := by
      intro j
      dsimp only [p, q]
      split_ifs <;> ring
    simp_rw [hterm]
    unfold fermatCubic
    -- Match by induction on `n` (even vs odd) or fiberwise sum over `i.1 / 2`.
    let φ : Fin n → Fin m := fun i ↦ ⟨i.1 / 2, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h2 : 2 * j.1 + 1 < n
    · simp only [h2, ↓reduceDIte]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ φ i = j) =
          {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, h2⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, φ]
        omega
      rw [hfilt, Finset.sum_pair]
      intro heq
      simp only [Fin.ext_iff] at heq
      omega
    · simp only [h2, ↓reduceDIte]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ φ i = j) = {⟨2 * j.1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, φ]
        omega
      rw [hfilt, Finset.sum_singleton]

/-- **Proposition 5.2 (`prop:Fermat-slice`, `eq:Fermat-slice`)**: Over a field of characteristic
zero, `C_1(∑_{i=1}^n v_i^3) = (n + 1) / 2 = ⌈n / 2⌉` (`main.tex:497-525`). -/
theorem sliceRank_fermatCubic (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    oneCutComplexity 1 3 (fermatCubic F n) = (n + 1) / 2 := by
  classical
  apply le_antisymm (oneCutComplexity_fermatCubic_le F n)
  have hf := isHomogeneous_fermatCubic F n
  have hw := hasOneCutWidth_oneCutComplexity hf (by omega : 1 ≤ 3)
  obtain ⟨W, hcodim, hWvan⟩ := (hasOneCutWidth_one_iff_exists_vanishingSubspace hf (by omega)).mp hw
  -- Pick `w ∈ W` of maximal coordinate support `S`.
  let supp (v : Fin n → F) : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hne_cards : (Set.range fun v : W ↦ (supp v.1).card).Nonempty := ⟨0, ⟨0, by simp [supp]⟩⟩
  have hbdd : BddAbove (Set.range fun v : W ↦ (supp v.1).card) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hmem_max : sSup (Set.range fun v : W ↦ (supp v.1).card) ∈
      Set.range fun v : W ↦ (supp v.1).card :=
    Nat.sSup_mem hne_cards hbdd
  obtain ⟨⟨w, hwW⟩, hw_max⟩ := hmem_max
  set S : Finset (Fin n) := supp w
  have hS_max : ∀ u ∈ W, (supp u).card ≤ S.card := by
    intro u hu
    rw [show S.card = (fun v : W ↦ (supp v.1).card) ⟨w, hwW⟩ from rfl, hw_max]
    exact le_csSup hbdd ⟨⟨u, hu⟩, rfl⟩
  -- Every `u ∈ W` is supported inside `S`.
  have hW_supp : ∀ u ∈ W, ∀ i : Fin n, i ∉ S → u i = 0 := by
    intro u hu i hi
    by_contra hui
    have hwi0 : w i = 0 := by
      by_contra hwi
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩)
    -- Choose `t ≠ 0` avoiding `-w j / u j` for all `j ∈ S` with `u j ≠ 0`.
    let bad : Finset F := insert 0 (S.image fun j ↦ -(w j) / u j)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [bad, h0])
    have hwt_mem : w + t • u ∈ W := W.add_mem hwW (W.smul_mem t hu)
    have hsub : S ⊆ supp (w + t • u) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases huj : u j = 0
      · rw [huj, mul_zero, add_zero]
        exact (Finset.mem_filter.mp hj).2
      · intro hsum
        apply ht
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, ?_⟩)
        have h1 : t * u j = -(w j) := eq_neg_of_add_eq_zero_right hsum
        exact eq_div_of_mul_eq huj h1 |>.symm
    have hi_mem : i ∈ supp (w + t • u) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      simp [hwi0, mul_ne_zero ht0 hui]
    have hlt : S.card < (supp (w + t • u)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hi (h ▸ hi_mem)⟩)
    exact (not_le_of_gt hlt) (hS_max _ hwt_mem)
  -- Cubic polarization identity: `24 ∑_{i ∈ S} w i * u i * v i = 0` for all `u, v ∈ W`.
  have hpol : ∀ u ∈ W, ∀ v ∈ W, ∑ i ∈ S, w i * u i * v i = 0 := by
    intro u hu v hv
    have hev : ∀ z ∈ W, ∑ i : Fin n, z i ^ 3 = 0 := by
      intro z hz
      simpa [fermatCubic, map_sum, map_pow, eval_X] using hWvan z hz
    have h1 := hev (w + u + v) (W.add_mem (W.add_mem hwW hu) hv)
    have h2 := hev (w + u - v) (W.sub_mem (W.add_mem hwW hu) hv)
    have h3 := hev (w - u + v) (W.add_mem (W.sub_mem hwW hu) hv)
    have h4 := hev (w - u - v) (W.sub_mem (W.sub_mem hwW hu) hv)
    have h24 : (24 : F) * ∑ i : Fin n, w i * u i * v i = 0 := by
      calc
        (24 : F) * ∑ i : Fin n, w i * u i * v i
          = ∑ i : Fin n, ((w + u + v) i ^ 3 - (w + u - v) i ^ 3 -
              (w - u + v) i ^ 3 + (w - u - v) i ^ 3) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Pi.add_apply, Pi.sub_apply]
              ring
        _ = (∑ i : Fin n, (w + u + v) i ^ 3) - (∑ i : Fin n, (w + u - v) i ^ 3) -
            (∑ i : Fin n, (w - u + v) i ^ 3) + (∑ i : Fin n, (w - u - v) i ^ 3) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 0 := by rw [h1, h2, h3, h4]; ring
    have h24ne : (24 : F) ≠ 0 := by norm_num
    have hall : ∑ i : Fin n, w i * u i * v i = 0 := (mul_eq_zero.mp h24).resolve_left h24ne
    rw [← hall]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    rw [hW_supp u hu i hi]
    ring
  -- Nondegenerate diagonal bilinear form `B_w` on `F^S`: `W ⊆ W^⊥` implies `2 dim W ≤ |S| ≤ n`.
  let T : (S → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun z ↦
        { toFun := fun u ↦ ∑ i : S, w i.1 * z i * u.1 i.1
          map_add' := fun u₁ u₂ ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun z₁ z₂ ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun c z ↦ by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  let ιS : W →ₗ[F] (S → F) :=
    { toFun := fun u i ↦ u.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hιS_inj : Function.Injective ιS := by
    intro u₁ u₂ heq
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ S
    · exact congrFun heq ⟨i, hi⟩
    · rw [hW_supp u₁.1 u₁.2 i hi, hW_supp u₂.1 u₂.2 i hi]
  have hle_ker : LinearMap.range ιS ≤ LinearMap.ker T := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro v
    change ∑ i : S, w i.1 * u.1 i.1 * v.1 i.1 = 0
    rw [Finset.sum_coe_sort S (fun i ↦ w i * u.1 i * v.1 i)]
    exact hpol u.1 u.2 v.1 v.2
  have hT_surj : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨Φ, hΦ_ne, hΦ_ker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let y : W := (Module.evalEquiv F W).symm Φ
    have hy_ne : y ≠ 0 := by
      intro h0
      apply hΦ_ne
      simpa [y] using congrArg (Module.evalEquiv F W) h0
    have hy0 : ∀ i : Fin n, y.1 i = 0 := by
      intro i
      by_cases hi : i ∈ S
      · have hmem : T (Pi.single ⟨i, hi⟩ (1 : F)) ∈ LinearMap.range T := ⟨_, rfl⟩
        have h0 : Φ (T (Pi.single ⟨i, hi⟩ (1 : F))) = 0 := by
          have hm : Φ (T (Pi.single ⟨i, hi⟩ (1 : F))) ∈ Submodule.map Φ (LinearMap.range T) :=
            Submodule.mem_map_of_mem hmem
          rw [hΦ_ker] at hm
          exact hm
        have hev : (Module.evalEquiv F W y) (T (Pi.single ⟨i, hi⟩ (1 : F))) =
            T (Pi.single ⟨i, hi⟩ (1 : F)) y := rfl
        rw [show Module.evalEquiv F W y = Φ from (Module.evalEquiv F W).apply_symm_apply Φ] at hev
        have hsum : T (Pi.single ⟨i, hi⟩ (1 : F)) y = w i * y.1 i := by
          change ∑ j : S, w j.1 * Pi.single (M := fun _ : S ↦ F) ⟨i, hi⟩ (1 : F) j * y.1 j.1 =
            w i * y.1 i
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmul0 : w i * y.1 i = 0 := by rw [← hsum, ← hev, h0]
        have hwi_ne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact (mul_eq_zero.mp hmul0).resolve_left hwi_ne
      · exact hW_supp y.1 y.2 i hi
    exact hy_ne (Subtype.ext (funext hy0))
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hT_surj, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe] at hrn
  have hker_ge : Module.finrank F W ≤ Module.finrank F (LinearMap.ker T) := by
    calc
      Module.finrank F W = Module.finrank F (LinearMap.range ιS) :=
        (LinearEquiv.ofInjective ιS hιS_inj).finrank_eq
      _ ≤ Module.finrank F (LinearMap.ker T) := Submodule.finrank_mono hle_ker
  have hS_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  rw [subspaceCodim_eq_card_sub, Fintype.card_fin] at hcodim
  omega

/-- Ceiling form of Proposition 5.2: `C_1(A_n) = ⌈n / 2⌉` (`eq:Fermat-slice`, `main.tex:504`). -/
theorem sliceRank_fermatCubic_eq_ceil (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    oneCutComplexity 1 3 (fermatCubic F n) = Nat.ceil ((n : ℚ) / 2) := by
  rw [sliceRank_fermatCubic]
  cases n with
  | zero => simp
  | succ k =>
    symm
    have hpos : (k + 1 + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hpos]
    have h1 : ((k + 1 : ℕ) : ℚ) ≤ 2 * (((k + 1 + 1) / 2 : ℕ) : ℚ) := by
      have : k + 1 ≤ 2 * ((k + 1 + 1) / 2) := by omega
      exact_mod_cast this
    have h2 : 2 * (((k + 1 + 1) / 2 - 1 : ℕ) : ℚ) < ((k + 1 : ℕ) : ℚ) := by
      have : 2 * ((k + 1 + 1) / 2 - 1) < k + 1 := by omega
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩

/-- The explicit lifted Fermat separation family `F_n = a b ∑_{i=1}^n v_i^3 + c d v_1^3`
(`main.tex:530`). -/
def fermatLift (F : Type*) [CommSemiring F] (n : ℕ) [NeZero n] :
    MvPolynomial (Fin 4 ⊕ Fin n) F :=
  cubicLift (fermatCubic F n) (X (0 : Fin n) ^ 3)

/-- `fermatLift F n` is homogeneous of degree `5`. -/
theorem isHomogeneous_fermatLift (F : Type*) [CommSemiring F] (n : ℕ) [NeZero n] :
    (fermatLift F n).IsHomogeneous 5 :=
  isHomogeneous_cubicLift (isHomogeneous_fermatCubic F n)
    (by simpa using (isHomogeneous_X F 0).pow 3)

/-- For `n ≥ 2`, the cubics `A_n = ∑_{i=1}^n v_i^3` and `v_1^3` are coprime (`main.tex:546`). -/
theorem isRelPrime_fermatCubic_X_cube {F : Type*} [Field F] {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsRelPrime (fermatCubic F n) (X (0 : Fin n) ^ 3) := by
  classical
  let e : Fin n ≃ Option {i : Fin n // i ≠ 0} := isolateVarEquiv (0 : Fin n)
  let S := MvPolynomial {i : Fin n // i ≠ 0} F
  let Φ : MvPolynomial (Fin n) F ≃ₐ[F] Polynomial S :=
    (renameEquiv F e).trans (optionEquivLeft F {i : Fin n // i ≠ 0})
  have hX0 : Φ (X 0) = Polynomial.X := by
    simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, e, isolateVarEquiv,
      Equiv.coe_fn_mk, dite_true]
    exact optionEquivLeft_X_none
  intro d hdA hdX
  have hd_poly : Φ d ∣ Polynomial.X ^ 3 := by
    rw [← hX0, ← map_pow]
    exact map_dvd Φ hdX
  rcases hd_poly with ⟨u, hu⟩
  have hd0 : Φ d ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu; exact pow_ne_zero 3 Polynomial.X_ne_zero hu
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact pow_ne_zero 3 Polynomial.X_ne_zero hu
  have hconst_ne : (Φ d).coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ Φ d := Polynomial.X_dvd_iff.mpr h0
    have hX0_dvd : X (0 : Fin n) ∣ d := by
      rcases hX_dvd with ⟨v, hv⟩
      refine ⟨Φ.symm v, ?_⟩
      apply Φ.injective
      rw [map_mul, hX0, Φ.apply_symm_apply, hv]
    have hX0_dvdA : X (0 : Fin n) ∣ fermatCubic F n := hX0_dvd.trans hdA
    rcases hX0_dvdA with ⟨q, hq⟩
    let pt : Fin n → F := fun i ↦ if i.1 = 1 then 1 else 0
    have hev := congrArg (MvPolynomial.eval pt) hq
    have hlhs : MvPolynomial.eval pt (fermatCubic F n) = 1 := by
      simp only [fermatCubic, map_sum, map_pow, eval_X]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
      · simp [pt]
      · intro i _ hi
        have hne1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
        simp [pt, hne1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : MvPolynomial.eval pt (X (0 : Fin n) * q) = 0 := by
      simp [pt]
    rw [hlhs, hrhs] at hev
    exact one_ne_zero hev
  have hu_div_all : ∀ k < 3, u.coeff k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hc := congrArg (fun P : Polynomial S ↦ P.coeff k) hu
      have hX3 : (Polynomial.X ^ 3 : Polynomial S).coeff k = 0 := by
        rw [Polynomial.coeff_X_pow]
        simp [Nat.ne_of_lt hk]
      rw [hX3, Polynomial.coeff_mul] at hc
      have hsum : ∑ x ∈ Finset.antidiagonal k, (Φ d).coeff x.1 * u.coeff x.2 =
          (Φ d).coeff 0 * u.coeff k := by
        rw [Finset.sum_eq_single (0, k)]
        · intro x hx hne
          have hmem := Finset.mem_antidiagonal.mp hx
          have hlt : x.2 < k := by
            by_contra hge
            have hx2 : x.2 = k := by omega
            have hx1 : x.1 = 0 := by omega
            exact hne (Prod.ext hx1 hx2)
          rw [ih x.2 hlt (hlt.trans hk), mul_zero]
        · intro h
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h
      rw [hsum] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left hconst_ne
  have hu_deg_ge : 3 ≤ u.natDegree := by
    by_contra hlt
    have h0 : u = 0 := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      change u.coeff k = (0 : Polynomial _).coeff k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < 3
      · exact hu_div_all k hk
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact hu0 h0
  have hdeg_sum : (Φ d).natDegree + u.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hd0 hu0, ← hu, Polynomial.natDegree_X_pow]
  have hd_deg0 : (Φ d).natDegree = 0 := by omega
  have hlc : (Φ d).leadingCoeff * u.leadingCoeff = 1 := by
    have := Polynomial.leadingCoeff_mul (p := Φ d) (q := u)
    rw [← hu, Polynomial.leadingCoeff_X_pow] at this
    exact this.symm
  have hu_lc : IsUnit (Φ d).leadingCoeff := IsUnit.of_mul_eq_one _ hlc
  have hd_eq : Φ d = Polynomial.C (Φ d).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hd_deg0]
    exact Polynomial.eq_C_of_natDegree_eq_zero hd_deg0
  have hunit_Φ : IsUnit (Φ d) := by
    rw [hd_eq]
    exact hu_lc.map Polynomial.C
  have hunit_d : IsUnit (Φ.symm (Φ d)) := hunit_Φ.map Φ.symm
  simpa using hunit_d

/-- **Corollary 5.3 (`cor:Fermat-lift`, `eq:Fermat-lift-lb`)**: For every `n ≥ 2` over an
algebraically closed field of characteristic zero, the lifted Fermat quintic `F_n` satisfies
`C_1(F_n) = \underline{C}_1(F_n) = C_3(F_n) = \underline{C}_3(F_n) = 2` and
`\underline{C}_{1,3}(F_n) ≥ ⌈⌈n / 2⌉ / 3⌉` (`main.tex:527-547`). -/
theorem fermat_lift_separation {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (oneCutComplexity 1 5 (fermatLift F n) = 2 ∧
      borderOneCutComplexity 1 5 (fermatLift F n) = 2 ∧
      oneCutComplexity 3 5 (fermatLift F n) = 2 ∧
      borderOneCutComplexity 3 5 (fermatLift F n) = 2) ∧
    Nat.ceil ((Nat.ceil ((n : ℚ) / 2) : ℚ) / 3) ≤
      borderTwoCutComplexity 1 3 5 (fermatLift F n) := by
  have hA : (fermatCubic F n).IsHomogeneous 3 := isHomogeneous_fermatCubic F n
  have hB : (X (0 : Fin n) ^ 3 : MvPolynomial (Fin n) F).IsHomogeneous 3 := by
    simpa using (isHomogeneous_X F (0 : Fin n)).pow 3
  have hA0 : fermatCubic F n ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin n ↦ if i = 0 then (1 : F) else 0)) h0
    simp only [fermatCubic, map_sum, map_pow, eval_X, map_zero] at hev
    rw [Finset.sum_eq_single (0 : Fin n)] at hev
    · simp at hev
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB0 : (X (0 : Fin n) ^ 3 : MvPolynomial (Fin n) F) ≠ 0 := pow_ne_zero 3 (X_ne_zero _)
  have hcop := isRelPrime_fermatCubic_X_cube (F := F) hn
  have hthm := cubic_lifting_theorem hA hB hA0 hB0 hcop
  refine ⟨hthm.1, ?_⟩
  have hceil_le :
      Nat.ceil ((Nat.ceil ((n : ℚ) / 2) : ℚ) / 3) ≤
        Nat.ceil ((max (oneCutComplexity 1 3 (fermatCubic F n))
          (oneCutComplexity 1 3 (X (0 : Fin n) ^ 3 : MvPolynomial (Fin n) F)) : ℚ) / 3) := by
    refine Nat.ceil_mono ?_
    rw [← sliceRank_fermatCubic_eq_ceil F n]
    have hle : (oneCutComplexity 1 3 (fermatCubic F n) : ℚ) ≤
        (max (oneCutComplexity 1 3 (fermatCubic F n))
          (oneCutComplexity 1 3 (X (0 : Fin n) ^ 3 : MvPolynomial (Fin n) F)) : ℚ) := by
      exact_mod_cast le_max_left _ _
    linarith
  exact hceil_le.trans hthm.2.1

/-- **Corollary 5.3 (unbounded ratio)**: The ratio
`\underline{C}_{1,3}(F_n) / max(C_1(F_n), C_3(F_n))` tends to infinity as `n → ∞`
(`main.tex:542`). -/
theorem fermat_lift_ratio_tendsto_atTop (F : Type*) [Field F] [IsAlgClosed F] [CharZero F] :
    Tendsto
      (fun n : ℕ ↦
        ((borderTwoCutComplexity 1 3 5 (fermatLift F (n + 2)) : ℝ) /
          (max (oneCutComplexity 1 5 (fermatLift F (n + 2)))
            (oneCutComplexity 3 5 (fermatLift F (n + 2))) : ℝ)))
      atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (12 * max B 0)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hsep := fermat_lift_separation (F := F) (n := n + 2) (by omega)
  have hmax_cast : (max (oneCutComplexity 1 5 (fermatLift F (n + 2)))
      (oneCutComplexity 3 5 (fermatLift F (n + 2))) : ℝ) = 2 := by
    rw [hsep.1.1, hsep.1.2.2.1]; norm_num
  rw [hmax_cast]
  have hnat_lb : n + 2 ≤ 6 * borderTwoCutComplexity 1 3 5 (fermatLift F (n + 2)) := by
    have hq1 : ((n + 2 : ℕ) : ℚ) / 6 ≤ (Nat.ceil (((n + 2 : ℕ) : ℚ) / 2) : ℚ) / 3 := by
      have hc := Nat.le_ceil (((n + 2 : ℕ) : ℚ) / 2)
      linarith
    have hq2 : (Nat.ceil (((n + 2 : ℕ) : ℚ) / 2) : ℚ) / 3 ≤
        (Nat.ceil ((Nat.ceil (((n + 2 : ℕ) : ℚ) / 2) : ℚ) / 3) : ℚ) := Nat.le_ceil _
    have hq3 : (Nat.ceil ((Nat.ceil (((n + 2 : ℕ) : ℚ) / 2) : ℚ) / 3) : ℚ) ≤
        (borderTwoCutComplexity 1 3 5 (fermatLift F (n + 2)) : ℚ) := by
      exact_mod_cast hsep.2
    have hq : ((n + 2 : ℕ) : ℚ) ≤
        6 * (borderTwoCutComplexity 1 3 5 (fermatLift F (n + 2)) : ℚ) := by
      linarith
    exact_mod_cast hq
  have hreal_lb : (n + 2 : ℝ) ≤ 6 * (borderTwoCutComplexity 1 3 5 (fermatLift F (n + 2)) : ℝ) := by
    exact_mod_cast hnat_lb
  have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB : B ≤ max B 0 := le_max_left _ _
  linarith

/-- **Corollary 5.3 (strictly exceeding sum of local widths for `n ≥ 25`)**:
`\underline{C}_{1,3}(F_n) > C_1(F_n) + C_3(F_n)` for all `n ≥ 25` (`main.tex:542`). -/
theorem fermat_lift_gt_sum_local_of_ge_25 {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    {n : ℕ} [NeZero n] (hn : 25 ≤ n) :
    oneCutComplexity 1 5 (fermatLift F n) + oneCutComplexity 3 5 (fermatLift F n) <
      borderTwoCutComplexity 1 3 5 (fermatLift F n) := by
  have hsep := fermat_lift_separation (F := F) (n := n) (by omega)
  rw [hsep.1.1, hsep.1.2.2.1]
  have h13 : 13 ≤ Nat.ceil ((n : ℚ) / 2) := by
    by_contra hlt
    have hle : Nat.ceil ((n : ℚ) / 2) ≤ 12 := by omega
    rw [Nat.ceil_le] at hle
    have hq : (25 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h5 : 5 ≤ Nat.ceil ((Nat.ceil ((n : ℚ) / 2) : ℚ) / 3) := by
    by_contra hlt
    have hle : Nat.ceil ((Nat.ceil ((n : ℚ) / 2) : ℚ) / 3) ≤ 4 := by omega
    rw [Nat.ceil_le] at hle
    have hq13 : (13 : ℚ) ≤ (Nat.ceil ((n : ℚ) / 2) : ℚ) := by exact_mod_cast h13
    linarith
  omega

/-- **Homogeneous ABP width lower bound for `F_n`** (`main.tex:549`): every homogeneous ABP for
`F_n` (`n ≥ 2`) has width at least `⌈⌈n / 2⌉ / 3⌉`. -/
theorem fermat_lift_abp_lower {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Nat.ceil ((Nat.ceil ((n : ℚ) / 2) : ℚ) / 3) ≤ minABPWidth 5 (fermatLift F n) := by
  have hsep := fermat_lift_separation (F := F) hn
  have hf := isHomogeneous_fermatLift F n
  have h1 := hsep.2.trans (borderTwoCutComplexity_le_twoCutComplexity hf (by omega) (by omega))
  exact h1.trans (quintic_abp_compilation hf).1

end FermatCubic

end Papers.arxiv_2608_07611
