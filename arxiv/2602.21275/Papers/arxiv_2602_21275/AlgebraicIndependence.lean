module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Algebraically Independent Real Sequences

This module constructs an infinite sequence of algebraically independent real numbers following the
greedy inductive argument in Footnote 1 of Putterman, Sawhney, and Valiant, *On infinite sets with
no $3$ on a line* (`main_single_clean3.tex`), together with
nonvanishing and injectivity helpers for multivariate polynomial evaluations.

## Main declarations

- `Papers.«arxiv-2602.21275».algebraicIndependent_int_iff_rat`: equivalence between `ℤ`- and
  `ℚ`-algebraic independence for families in characteristic-zero fields.
- `Papers.«arxiv-2602.21275».countable_mvPolynomial_snoc_zero`: countability of the set of
  extensions satisfying a nonzero polynomial relation with a given finite algebraically
  independent tuple.
- `Papers.«arxiv-2602.21275».countable_isAlgebraic_adjoin`: `Transcendental` /
  algebraic-extension formulation of the same countability bound.
- `Papers.«arxiv-2602.21275».exists_snoc_int_of_finite`,
  `Papers.«arxiv-2602.21275».exists_snoc_rat_of_finite`: greedy one-step extension of a finite
  algebraically independent tuple in `ℝ` over `ℤ` and `ℚ`.
- `Papers.«arxiv-2602.21275».exists_nat_real`,
  `Papers.«arxiv-2602.21275».exists_int_nat_real`: existence of an infinite sequence `t : ℕ → ℝ`
  algebraically independent over `ℚ` and over `ℤ`.
- `Papers.«arxiv-2602.21275».aeval_ne_zero_of_rat_witness`: nonvanishing of a multivariate
  polynomial evaluation at an algebraically independent real family from a rational witness.
- `Papers.«arxiv-2602.21275».add_eq_add_iff`,
  `Papers.«arxiv-2602.21275».add_eq_add_iff_sym2`: uniqueness of unordered pairs realizing a sum
  `t a + t b` for an algebraically independent sequence `t : ℕ → ℝ`.

## Source correspondence

- `main_single_clean3.tex`:
  - Section 2, line 259 and Footnote 1:
    `Papers.«arxiv-2602.21275».algebraicIndependent_int_iff_rat`,
    `Papers.«arxiv-2602.21275».countable_mvPolynomial_snoc_zero`,
    `Papers.«arxiv-2602.21275».countable_isAlgebraic_adjoin`,
    `Papers.«arxiv-2602.21275».exists_snoc_int_of_finite`,
    `Papers.«arxiv-2602.21275».exists_snoc_rat_of_finite`,
    `Papers.«arxiv-2602.21275».exists_nat_real`,
    `Papers.«arxiv-2602.21275».exists_int_nat_real`.
  - Section 2, Claim (`\label{claim:colinear}`):
    `Papers.«arxiv-2602.21275».aeval_ne_zero_of_rat_witness`,
    `Papers.«arxiv-2602.21275».add_eq_add_iff`,
    `Papers.«arxiv-2602.21275».add_eq_add_iff_sym2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_21275

private def optionFinEquiv (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun o := o.elim (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv o := by cases o <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma snoc_comp_optionFinEquiv {α : Type*} {k : ℕ} (t : Fin k → α) (x : α) :
    Fin.snoc t x ∘ optionFinEquiv k = fun o : Option (Fin k) ↦ o.elim x t := by
  ext o
  cases o <;> simp [optionFinEquiv]

private lemma countable_mvPolynomial {σ : Type*} {R : Type*} [CommSemiring R]
    [Countable R] [Countable σ] : Countable (MvPolynomial σ R) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
  refine sup_le (sup_le ?_ ?_) le_rfl
  · simp
  · simp

/-- In a field of characteristic zero, a family is algebraically independent over `ℤ` if and only
if it is algebraically independent over `ℚ`. -/
theorem algebraicIndependent_int_iff_rat {ι L : Type*} [Field L] [CharZero L] {f : ι → L} :
    AlgebraicIndependent ℤ f ↔ AlgebraicIndependent ℚ f := by
  have hAlg : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact Algebra.IsAlgebraic.algebraicIndependent_iff ℤ ℚ

/-- Given a finite algebraically independent tuple `t : Fin k → L` over a countable commutative ring
`R` in a domain `L`, only countably many extensions `x : L` satisfy a nonzero polynomial equation
over `R` together with `t`. -/
theorem countable_mvPolynomial_snoc_zero {R L : Type*} [CommRing R] [Countable R]
    [CommRing L] [IsDomain L] [Algebra R L] {k : ℕ} {t : Fin k → L}
    (ht : AlgebraicIndependent R t) :
    Set.Countable {x : L | ∃ P : MvPolynomial (Fin (k + 1)) R,
      P ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc t x) P = 0} := by
  have hCount : Countable {P : MvPolynomial (Fin (k + 1)) R // P ≠ 0} :=
    let _ := countable_mvPolynomial (σ := Fin (k + 1)) (R := R)
    Subtype.countable
  have hEq : {x : L | ∃ P : MvPolynomial (Fin (k + 1)) R,
      P ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc t x) P = 0} =
      ⋃ P : {P : MvPolynomial (Fin (k + 1)) R // P ≠ 0},
        {x : L | MvPolynomial.aeval (Fin.snoc t x) P.1 = 0} := by
    ext x
    simp [Set.mem_iUnion]
  rw [hEq]
  refine Set.countable_iUnion fun ⟨P, hP⟩ ↦ ?_
  let Q : Polynomial (Algebra.adjoin R (Set.range t)) :=
    ht.mvPolynomialOptionEquivPolynomialAdjoin
      (MvPolynomial.rename (optionFinEquiv k).symm P)
  have hQ : Q ≠ 0 := by
    intro hQ0
    apply hP
    have hRen : MvPolynomial.rename (optionFinEquiv k).symm P = 0 :=
      ht.mvPolynomialOptionEquivPolynomialAdjoin.injective (by simpa [Q] using hQ0)
    exact MvPolynomial.rename_injective _ (optionFinEquiv k).symm.injective
      (by simpa using hRen)
  let Q' : Polynomial L := Polynomial.map (Algebra.adjoin R (Set.range t)).val Q
  have hQ' : Q' ≠ 0 :=
    (Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hQ
  have hSub : {x : L | MvPolynomial.aeval (Fin.snoc t x) P = 0} ⊆
      {x : L | x ∈ Q'.roots} := by
    intro x hx
    have hAe : ((Polynomial.aeval x).restrictScalars R) Q =
        MvPolynomial.aeval (Fin.snoc t x) P := by
      calc
        ((Polynomial.aeval x).restrictScalars R)
            (ht.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom
              (MvPolynomial.rename (optionFinEquiv k).symm P))
            = (((Polynomial.aeval x).restrictScalars R).comp
                ht.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom)
                (MvPolynomial.rename (optionFinEquiv k).symm P) := rfl
        _ = MvPolynomial.aeval (fun o : Option (Fin k) ↦ o.elim x t)
              (MvPolynomial.rename (optionFinEquiv k).symm P) := by
            rw [ht.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin x]
        _ = MvPolynomial.aeval (Fin.snoc t x) P := by
            rw [MvPolynomial.aeval_rename, ← snoc_comp_optionFinEquiv t x]
            have hComp : (Fin.snoc t x ∘ optionFinEquiv k) ∘ (optionFinEquiv k).symm =
                Fin.snoc t x := by
              ext i
              simp
            rw [hComp]
    have hEval : Polynomial.eval x Q' = 0 := by
      change MvPolynomial.aeval (Fin.snoc t x) P = 0 at hx
      rw [← hx, ← hAe, Polynomial.eval_map]
      rfl
    exact (Polynomial.mem_roots hQ').mpr hEval
  exact (Q'.roots.finite_toSet.countable).mono hSub

/-- Given a finite algebraically independent tuple `t : Fin k → L` over a countable commutative ring
`R` in a domain `L`, the set of elements `x : L` that fail to be transcendental over `R[t]` is
countable. -/
theorem countable_isAlgebraic_adjoin {R L : Type*} [CommRing R] [Countable R]
    [CommRing L] [IsDomain L] [Algebra R L] {k : ℕ} {t : Fin k → L}
    (ht : AlgebraicIndependent R t) :
    Set.Countable {x : L | ¬ Transcendental (Algebra.adjoin R (Set.range t)) x} := by
  have hEq : {x : L | ¬ Transcendental (Algebra.adjoin R (Set.range t)) x} =
      {x : L | ∃ P : MvPolynomial (Fin (k + 1)) R,
        P ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc t x) P = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← ht.option_iff_transcendental x, ← snoc_comp_optionFinEquiv t x,
      algebraicIndependent_equiv (optionFinEquiv k), algebraicIndependent_iff]
    push Not
    simp [and_comm]
  rw [hEq]
  exact countable_mvPolynomial_snoc_zero ht

/-- Given a finite `ℤ`-algebraically independent tuple `t : Fin k → ℝ`, there exists `x : ℝ` such
that `Fin.snoc t x` remains algebraically independent over `ℤ`. -/
theorem exists_snoc_int_of_finite {k : ℕ} {t : Fin k → ℝ} (ht : AlgebraicIndependent ℤ t) :
    ∃ x : ℝ, AlgebraicIndependent ℤ (Fin.snoc t x) := by
  let bad : Set ℝ := {x : ℝ | ∃ P : MvPolynomial (Fin (k + 1)) ℤ,
    P ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc t x) P = 0}
  have hCount : bad.Countable := countable_mvPolynomial_snoc_zero ht
  have hNotAll : ¬ ∀ x : ℝ, x ∈ bad := by
    intro hAll
    exact Set.not_countable_univ (Set.eq_univ_of_forall hAll ▸ hCount)
  push Not at hNotAll
  obtain ⟨x, hx⟩ := hNotAll
  refine ⟨x, algebraicIndependent_iff.mpr fun P hP ↦ ?_⟩
  by_contra hP0
  exact hx ⟨P, hP0, hP⟩

/-- Given a finite `ℚ`-algebraically independent tuple `t : Fin k → ℝ`, there exists `x : ℝ` such
that `Fin.snoc t x` remains algebraically independent over `ℚ`. -/
theorem exists_snoc_rat_of_finite {k : ℕ} {t : Fin k → ℝ} (ht : AlgebraicIndependent ℚ t) :
    ∃ x : ℝ, AlgebraicIndependent ℚ (Fin.snoc t x) := by
  obtain ⟨x, hx⟩ := exists_snoc_int_of_finite (algebraicIndependent_int_iff_rat.mpr ht)
  exact ⟨x, algebraicIndependent_int_iff_rat.mp hx⟩

private noncomputable def greedyPrefix : ∀ n : ℕ, {t : Fin n → ℝ // AlgebraicIndependent ℚ t}
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | n + 1 =>
    let prev := greedyPrefix n
    let h := exists_snoc_rat_of_finite prev.2
    ⟨Fin.snoc prev.1 h.choose, h.choose_spec⟩

private lemma greedyPrefix_castSucc (n : ℕ) (i : Fin n) :
    (greedyPrefix (n + 1)).1 i.castSucc = (greedyPrefix n).1 i := by
  dsimp [greedyPrefix]
  exact Fin.snoc_castSucc _ _ _

private noncomputable def greedySeq (k : ℕ) : ℝ :=
  (greedyPrefix (k + 1)).1 (Fin.last k)

private lemma greedyPrefix_eq_greedySeq (n : ℕ) (i : Fin n) :
    (greedyPrefix n).1 i = greedySeq i.1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rfl
    · rw [greedyPrefix_castSucc, ih j, Fin.val_castSucc]

/-- There exists an infinite sequence `t : ℕ → ℝ` of real numbers that are algebraically
independent over `ℚ`. -/
theorem exists_nat_real : ∃ t : ℕ → ℝ, AlgebraicIndependent ℚ t := by
  refine ⟨greedySeq, algebraicIndependent_of_finite_type fun s hs ↦ ?_⟩
  let N : ℕ := hs.toFinset.sup id + 1
  let f : s → Fin N := fun k ↦
    ⟨k.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) (hs.mem_toFinset.mpr k.2))⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)
  have hcomp : (greedyPrefix N).1 ∘ f = fun k : s ↦ greedySeq k.1 := by
    ext k
    exact greedyPrefix_eq_greedySeq N (f k)
  rw [← hcomp]
  exact (greedyPrefix N).2.comp f hf

/-- There exists an infinite sequence `t : ℕ → ℝ` of real numbers that are algebraically
independent over `ℤ`. -/
theorem exists_int_nat_real : ∃ t : ℕ → ℝ, AlgebraicIndependent ℤ t :=
  let ⟨t, ht⟩ := exists_nat_real
  ⟨t, algebraicIndependent_int_iff_rat.mpr ht⟩

/-- If a multivariate polynomial `P` over `ℚ` evaluates to a nonzero rational at some witness
`w : ι → ℚ`, then its evaluation at any `ℚ`-algebraically independent family `f : ι → ℝ` is
nonzero. -/
theorem aeval_ne_zero_of_rat_witness {ι : Type*} {f : ι → ℝ}
    (hf : AlgebraicIndependent ℚ f) {P : MvPolynomial ι ℚ}
    (w : ι → ℚ) (hw : MvPolynomial.aeval w P ≠ 0) :
    MvPolynomial.aeval f P ≠ 0 := by
  intro h0
  exact hw (by rw [hf.eq_zero_of_aeval_eq_zero P h0, map_zero])

/-- For a `ℚ`-algebraically independent sequence `t : ℕ → ℝ` and distinct indices `a ≠ b` and
`c ≠ d`, one has `t a + t b = t c + t d` if and only if `{a, b} = {c, d}` as ordered pairs up to
swapping. -/
theorem add_eq_add_iff {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) :
    t a + t b = t c + t d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hP : (MvPolynomial.X a + MvPolynomial.X b -
        MvPolynomial.X c - MvPolynomial.X d : MvPolynomial ℕ ℚ) = 0 :=
      ht.eq_zero_of_aeval_eq_zero _ (by simp [h])
    have hcoeff := congrArg (fun P : MvPolynomial ℕ ℚ ↦ P.coeff (Finsupp.single a 1)) hP
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_zero] at hcoeff
    have hac : a = c ∨ a = d := by
      by_contra hne
      rw [not_or] at hne
      simp [hab.symm, Ne.symm hne.1, Ne.symm hne.2] at hcoeff
    rcases hac with rfl | rfl
    · refine Or.inl ⟨rfl, ht.injective ?_⟩
      exact add_left_cancel h
    · refine Or.inr ⟨rfl, ht.injective ?_⟩
      exact add_left_cancel (h.trans (add_comm (t c) (t a)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma two_mul_ne_add_of_ne {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {a c d : ℕ} (hcd : c ≠ d) : t a + t a ≠ t c + t d := by
  intro h
  have hP : (2 * MvPolynomial.X a - MvPolynomial.X c - MvPolynomial.X d : MvPolynomial ℕ ℚ) = 0 :=
    ht.eq_zero_of_aeval_eq_zero _ (by simp [two_mul, h])
  have hcoeff := congrArg (fun P : MvPolynomial ℕ ℚ ↦ P.coeff (Finsupp.single c 1)) hP
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero] at hcoeff
  change (2 * (MvPolynomial.X a : MvPolynomial ℕ ℚ)).coeff (Finsupp.single c 1) -
      (MvPolynomial.X c : MvPolynomial ℕ ℚ).coeff (Finsupp.single c 1) -
      (MvPolynomial.X d : MvPolynomial ℕ ℚ).coeff (Finsupp.single c 1) = 0 at hcoeff
  rw [show (2 : MvPolynomial ℕ ℚ) = MvPolynomial.C 2 from rfl, MvPolynomial.coeff_C_mul] at hcoeff
  by_cases hac : a = c
  · subst hac
    simp [hcd.symm] at hcoeff
    norm_num at hcoeff
  · simp [hac, hcd.symm] at hcoeff

/-- `Sym2` equality criterion for sums `t a + t b` of elements from a `ℚ`-algebraically
independent sequence `t : ℕ → ℝ`. -/
theorem add_eq_add_iff_sym2 {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) {a b c d : ℕ} :
    t a + t b = t c + t d ↔ s(a, b) = s(c, d) := by
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst hab hcd
    simp only [Sym2.eq_iff, and_self, or_self]
    refine ⟨fun h ↦ ht.injective ?_, fun h ↦ by rw [h]⟩
    linarith
  · subst hab
    refine ⟨fun h ↦ (two_mul_ne_add_of_ne ht hcd h).elim, fun hs ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hcd
  · subst hcd
    refine ⟨fun h ↦ (two_mul_ne_add_of_ne ht hab h.symm).elim, fun hs ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hab
  · rw [add_eq_add_iff ht hab hcd, Sym2.eq_iff]

end Papers.arxiv_2602_21275
