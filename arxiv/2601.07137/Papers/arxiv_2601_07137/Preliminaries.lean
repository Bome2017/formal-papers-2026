module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Polynomial.HasseDeriv
public import TauCeti.Algebra.Polynomial.Taylor
public import TauCeti.InformationTheory.Hamming
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Section 2.1: Hamming Distance, Hasse Derivatives, and Multiplicity Counting

Formalizes Section 2 (, lines 390–495) and the polynomial-power
derivative lemma from Section 3 (lines 705–713) of Swastik Kopparty, *Recovering polynomials over
finite fields from noisy character values* (`arXiv:2601.07137v1`), together with finite-dimensional
kernel dimension-counting and polynomial multiplicity counting helpers.

## Main declarations

* **Hamming distance helpers**:
  - `Papers.arxiv_2601_07137.hammingDist_eq_card_filter_ne`
  - `Papers.arxiv_2601_07137.hammingDist_add_left`
  - `Papers.arxiv_2601_07137.hammingDist_add_right`
  - `Papers.arxiv_2601_07137.hammingDist_sub_left`
  - `Papers.arxiv_2601_07137.hammingDist_sub_right`
  - `Papers.arxiv_2601_07137.hammingDist_smul_left`
* **Hasse derivatives and `Λ = X ^ q - X` (`Section 2.1` & `Section 3`)**:
  - `Papers.arxiv_2601_07137.coeff_taylor_map_C`
  - `Papers.arxiv_2601_07137.taylor_map_C_eq_sum`
  - `Papers.arxiv_2601_07137.rootMultiplicity_eq_iff_forall_eval_hasseDeriv_eq_zero`
  - `Papers.arxiv_2601_07137.monic_X_pow_card_sub_X`
  - `Papers.arxiv_2601_07137.natDegree_X_pow_card_sub_X`
  - `Papers.arxiv_2601_07137.eval_X_pow_card_sub_X`
  - `Papers.arxiv_2601_07137.hasseDeriv_X_pow_card_sub_X_zero`
  - `Papers.arxiv_2601_07137.hasseDeriv_X_pow_card_sub_X_one`
  - `Papers.arxiv_2601_07137.hasseDeriv_X_pow_card_sub_X_card`
  - `Papers.arxiv_2601_07137.hasseDeriv_X_pow_card_sub_X_of_ne`
  - `Papers.arxiv_2601_07137.hasseDeriv_X_pow_card_sub_X`
  - `Papers.arxiv_2601_07137.X_pow_card_sub_X_dvd_hasseDeriv_mul_pow`
  - `Papers.arxiv_2601_07137.hasseDeriv_mul_X_pow_card_sub_X_pow_modByMonic`
  - `Papers.arxiv_2601_07137.eval_hasseDeriv_mul_X_pow_card_sub_X_pow`
  - `Papers.arxiv_2601_07137.exists_hasseDeriv_pow_eq_mul_sub`
* **Linear algebra & multiplicity counting helpers**:
  - `Papers.arxiv_2601_07137.exists_ne_zero_ker_of_finrank_lt`
  - `Papers.arxiv_2601_07137.eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt`
  - `Papers.arxiv_2601_07137.prod_X_sub_C_pow_dvd_of_forall_eval_hasseDeriv_eq_zero`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 2 (lines 395–398): Hamming distance $\Delta(r_1, r_2)$.
* Section 2.1 (lines 412–459): Hasse derivatives, multiplicity characterization, and
  `hasseDeriv_X_pow_card_sub_X`.
* Section 2.1,  (lines 461–494):
  `X_pow_card_sub_X_dvd_hasseDeriv_mul_pow`, `hasseDeriv_mul_X_pow_card_sub_X_pow_modByMonic`,
  `eval_hasseDeriv_mul_X_pow_card_sub_X_pow`.
* Section 3 (lines 705–713): `exists_hasseDeriv_pow_eq_mul_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Hamming distance helpers -/

section Hamming

/-- The Hamming distance between two functions `r₁, r₂ : F → α` is the cardinality of the
finset of elements `a : F` where `r₁ a ≠ r₂ a`. -/
theorem hammingDist_eq_card_filter_ne {F α : Type*} [Fintype F] [DecidableEq α]
    (r₁ r₂ : F → α) :
    hammingDist r₁ r₂ = (Finset.univ.filter fun a ↦ r₁ a ≠ r₂ a).card :=
  rfl

/-- Adding a function on the left preserves Hamming distance. -/
theorem hammingDist_add_left {F α : Type*} [Fintype F] [AddCancelMonoid α] [DecidableEq α]
    (f r₁ r₂ : F → α) : hammingDist (f + r₁) (f + r₂) = hammingDist r₁ r₂ :=
  hammingDist_comp (fun a x ↦ f a + x) fun a ↦ add_right_injective (f a)

/-- Adding a function on the right preserves Hamming distance. -/
theorem hammingDist_add_right {F α : Type*} [Fintype F] [AddCancelMonoid α] [DecidableEq α]
    (r₁ r₂ f : F → α) : hammingDist (r₁ + f) (r₂ + f) = hammingDist r₁ r₂ :=
  hammingDist_comp (fun a x ↦ x + f a) fun a ↦ add_left_injective (f a)

/-- Subtracting from a function on the left preserves Hamming distance. -/
theorem hammingDist_sub_left {F α : Type*} [Fintype F] [AddGroup α] [DecidableEq α]
    (f r₁ r₂ : F → α) : hammingDist (f - r₁) (f - r₂) = hammingDist r₁ r₂ :=
  hammingDist_comp (fun a x ↦ f a - x) fun _ ↦ sub_right_injective

/-- Subtracting a function on the right preserves Hamming distance. -/
theorem hammingDist_sub_right {F α : Type*} [Fintype F] [AddGroup α] [DecidableEq α]
    (r₁ r₂ f : F → α) : hammingDist (r₁ - f) (r₂ - f) = hammingDist r₁ r₂ :=
  hammingDist_comp (fun a x ↦ x - f a) fun _ ↦ sub_left_injective

/-- Left scalar multiplication by a nonzero element of a `GroupWithZero` preserves Hamming
distance. -/
theorem hammingDist_smul_left {F R α : Type*} [Fintype F] [GroupWithZero R] [MulAction R α]
    [DecidableEq α] {c : R} (hc : c ≠ 0) (r₁ r₂ : F → α) :
    hammingDist (c • r₁) (c • r₂) = hammingDist r₁ r₂ :=
  hammingDist_smul fun _ x y h ↦ by simpa [← mul_smul, hc] using congrArg (c⁻¹ • ·) h

end Hamming

/-! ### Hasse derivatives, multiplicities, and reduction modulo `X ^ q - X` -/

section HasseDeriv

/-- The `l`-th coefficient of the bivariate Taylor expansion `A(X + Z)` is `hasseDeriv l A`. -/
theorem coeff_taylor_map_C {R : Type*} [Semiring R] (A : R[X]) (l : ℕ) :
    (taylor (X : R[X]) (A.map C)).coeff l = hasseDeriv l A := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]

/-- Bivariate Taylor expansion `A(X + Z) = ∑ l, A^[l](X) Z^l`. -/
theorem taylor_map_C_eq_sum {R : Type*} [Semiring R] (A : R[X]) :
    taylor (X : R[X]) (A.map C) =
      ∑ l ∈ Finset.range (A.natDegree + 1), C (hasseDeriv l A) * X ^ l := by
  rw [as_sum_range' (taylor (X : R[X]) (A.map C)) (A.natDegree + 1)]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coeff_taylor_map_C, C_mul_X_pow_eq_monomial]
  · rw [natDegree_taylor]
    exact (natDegree_map_le).trans_lt (Nat.lt_succ_self _)

/-- For a nonzero polynomial `p` over a commutative ring, `r` has multiplicity `n` if and only if
all Hasse derivatives of `p` of order `< n` vanish at `r` and the `n`-th Hasse derivative does not
vanish at `r`. -/
theorem rootMultiplicity_eq_iff_forall_eval_hasseDeriv_eq_zero {R : Type*} [CommRing R]
    {p : R[X]} (hp : p ≠ 0) (r : R) (n : ℕ) :
    p.rootMultiplicity r = n ↔
      (∀ i < n, (hasseDeriv i p).eval r = 0) ∧ (hasseDeriv n p).eval r ≠ 0 := by
  refine ⟨?_, fun ⟨h0, hn⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨(le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hp).mp le_rfl,
      eval_hasseDeriv_rootMultiplicity_ne_zero hp r⟩
  · have hle : n ≤ p.rootMultiplicity r :=
      (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hp).mpr h0
    by_contra hne
    have hlt : n < p.rootMultiplicity r := lt_of_le_of_ne hle (Ne.symm hne)
    exact hn ((le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hp).mp le_rfl n hlt)

private lemma cast_fintypeCard_eq_zero (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F : F) = 0 := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨s, -, hscard⟩ := FiniteField.card F p
  rw [hscard, Nat.cast_pow, CharP.cast_eq_zero, zero_pow s.ne_zero]

/-- Over a finite field `F`, `X ^ Fintype.card F - X` is monic. -/
theorem monic_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : F[X]).Monic := by
  refine Monic.sub_of_left (monic_X_pow (Fintype.card F)) ?_
  rw [degree_X_pow, degree_X]
  exact_mod_cast Fintype.one_lt_card

/-- Over a finite field `F`, `(X ^ Fintype.card F - X).natDegree = Fintype.card F`. -/
theorem natDegree_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F :=
  natDegree_X_pow_sub_X Fintype.one_lt_card

/-- Over a finite field `F`, `(X ^ Fintype.card F - X).eval α = 0` for all `α : F`. -/
theorem eval_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] (α : F) :
    (X ^ Fintype.card F - X : F[X]).eval α = 0 := by
  simp [FiniteField.pow_card]

/-- The `0`-th Hasse derivative of `X ^ q - X` is `X ^ q - X`. -/
theorem hasseDeriv_X_pow_card_sub_X_zero (F : Type*) [Field F] [Fintype F] :
    hasseDeriv 0 (X ^ Fintype.card F - X : F[X]) = X ^ Fintype.card F - X :=
  hasseDeriv_zero' _

/-- Over a finite field `F` with `q = Fintype.card F`, the first Hasse derivative of `X ^ q - X`
is `-1`. -/
theorem hasseDeriv_X_pow_card_sub_X_one (F : Type*) [Field F] [Fintype F] :
    hasseDeriv 1 (X ^ Fintype.card F - X : F[X]) = -1 := by
  rw [map_sub, hasseDeriv_X_pow, Nat.choose_one_right, cast_fintypeCard_eq_zero, C_0, zero_mul,
    zero_sub, hasseDeriv_one', derivative_X]

/-- Over a finite field `F` with `q = Fintype.card F`, the `q`-th Hasse derivative of `X ^ q - X`
is `1`. -/
theorem hasseDeriv_X_pow_card_sub_X_card (F : Type*) [Field F] [Fintype F] :
    hasseDeriv (Fintype.card F) (X ^ Fintype.card F - X : F[X]) = 1 := by
  rw [map_sub, hasseDeriv_X_pow, Nat.choose_self, Nat.cast_one, C_1, one_mul, Nat.sub_self,
    pow_zero, hasseDeriv_X (k := Fintype.card F) Fintype.one_lt_card, sub_zero]

/-- Over a finite field `F` with `q = Fintype.card F`, for `l ∉ {0, 1, q}`, the `l`-th Hasse
derivative of `X ^ q - X` is `0`. -/
theorem hasseDeriv_X_pow_card_sub_X_of_ne {F : Type*} [Field F] [Fintype F] {l : ℕ}
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hlq : l ≠ Fintype.card F) :
    hasseDeriv l (X ^ Fintype.card F - X : F[X]) = 0 := by
  rcases lt_trichotomy l (Fintype.card F) with hlt | rfl | hgt
  · set p := ringChar F
    have hp : p.Prime := CharP.char_is_prime F p
    obtain ⟨s, -, hcard⟩ := FiniteField.card F p
    have hdvd : p ∣ (p ^ (s : ℕ)).choose l := hp.dvd_choose_pow hl0 (by omega)
    have hcast : (((Fintype.card F).choose l : ℕ) : F) = 0 := by
      rw [hcard]
      exact (CharP.cast_eq_zero_iff F p _).mpr hdvd
    rw [map_sub, hasseDeriv_X_pow, hcast, C_0, zero_mul, hasseDeriv_X (k := l) (by omega),
      sub_zero]
  · exact (hlq rfl).elim
  · have hdeg := natDegree_X_pow_card_sub_X F
    exact hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)

/-- Piecewise formula for the `l`-th Hasse derivative of `X ^ q - X` over a finite field `F` with
`q = Fintype.card F`. -/
theorem hasseDeriv_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] (l : ℕ) :
    hasseDeriv l (X ^ Fintype.card F - X : F[X]) =
      if l = 0 then X ^ Fintype.card F - X
      else if l = 1 then -1
      else if l = Fintype.card F then 1
      else 0 := by
  split_ifs with hl0 hl1 hlq
  · subst hl0; exact hasseDeriv_X_pow_card_sub_X_zero F
  · subst hl1; exact hasseDeriv_X_pow_card_sub_X_one F
  · subst hlq; exact hasseDeriv_X_pow_card_sub_X_card F
  · exact hasseDeriv_X_pow_card_sub_X_of_ne hl0 hl1 hlq

private lemma hasseDeriv_mul_X_pow_card_sub_X_of_pos {F : Type*} [Field F] [Fintype F]
    (f : F[X]) {l : ℕ} (hl1 : 1 ≤ l) (hlq : l < Fintype.card F) :
    hasseDeriv l (f * (X ^ Fintype.card F - X)) =
      hasseDeriv l f * (X ^ Fintype.card F - X) - hasseDeriv (l - 1) f := by
  set Λ : F[X] := X ^ Fintype.card F - X
  rw [hasseDeriv_mul]
  have hne : (l, 0) ≠ (l - 1, 1) := by simp
  have ha : (l, 0) ∈ Finset.antidiagonal l := by simp
  have hb : (l - 1, 1) ∈ Finset.antidiagonal l := by simp [Nat.sub_add_cancel hl1]
  rw [Finset.sum_eq_add_of_mem (l, 0) (l - 1, 1) ha hb hne]
  · rw [hasseDeriv_X_pow_card_sub_X_zero, hasseDeriv_X_pow_card_sub_X_one]
    ring
  · intro ij hij ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hij
    have hij0 : ij.2 ≠ 0 := fun h ↦ h1 (by ext <;> omega)
    have hij1 : ij.2 ≠ 1 := fun h ↦ h2 (by ext <;> omega)
    have hijq : ij.2 ≠ Fintype.card F := by omega
    rw [hasseDeriv_X_pow_card_sub_X_of_ne hij0 hij1 hijq, mul_zero]

/-- For any `V : F[X]` over a finite field `F` with `q = Fintype.card F`, any `i : ℕ`, and any
`l < q`, the polynomial `Λ = X ^ q - X` divides
`hasseDeriv l (V * Λ ^ i) - if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0`. -/
theorem X_pow_card_sub_X_dvd_hasseDeriv_mul_pow {F : Type*} [Field F] [Fintype F]
    (V : F[X]) :
    ∀ (i l : ℕ), l < Fintype.card F →
      (X ^ Fintype.card F - X : F[X]) ∣
        (hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i) -
          if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0)
  | 0, l, _ => by simp
  | i + 1, 0, _ => by
    have hmul : V * (X ^ Fintype.card F - X) ^ (i + 1) =
        (V * (X ^ Fintype.card F - X) ^ i) * (X ^ Fintype.card F - X) := by ring
    rw [hmul, hasseDeriv_zero']
    simp
  | i + 1, l + 1, hl => by
    set Λ : F[X] := X ^ Fintype.card F - X
    have hmul : V * Λ ^ (i + 1) = (V * Λ ^ i) * Λ := by ring
    rw [hmul, hasseDeriv_mul_X_pow_card_sub_X_of_pos _ (Nat.succ_pos l) hl,
      Nat.succ_sub_one]
    have ih := X_pow_card_sub_X_dvd_hasseDeriv_mul_pow V i l (Nat.lt_of_succ_lt hl)
    have h_eq :
        hasseDeriv (l + 1) (V * Λ ^ i) * Λ - hasseDeriv l (V * Λ ^ i) -
          (if i + 1 ≤ l + 1 then (-1 : F[X]) ^ (i + 1) * hasseDeriv (l + 1 - (i + 1)) V else 0) =
        hasseDeriv (l + 1) (V * Λ ^ i) * Λ -
          (hasseDeriv l (V * Λ ^ i) -
            if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0) := by
      by_cases hil : i ≤ l
      · have hil' : i + 1 ≤ l + 1 := Nat.succ_le_succ hil
        simp only [hil, hil', ↓reduceIte, Nat.succ_sub_succ, pow_succ]
        ring
      · have hil' : ¬ (i + 1 ≤ l + 1) := fun h ↦ hil (Nat.succ_le_succ_iff.mp h)
        simp only [hil, hil', ↓reduceIte]
        ring
    rw [h_eq]
    exact dvd_sub (dvd_mul_left Λ _) ih

/-- Remainder form of the Hasse derivative reduction modulo `Λ = X ^ q - X`: if `V.natDegree < q`
and `l < q`, then `(hasseDeriv l (V * Λ ^ i)) %ₘ Λ = (-1)^i * hasseDeriv (l - i) V` (or `0` if
`l < i`). -/
theorem hasseDeriv_mul_X_pow_card_sub_X_pow_modByMonic {F : Type*} [Field F] [Fintype F]
    {V : F[X]} (hV : V.natDegree < Fintype.card F) (i : ℕ) {l : ℕ} (hl : l < Fintype.card F) :
    hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i) %ₘ (X ^ Fintype.card F - X) =
      if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0 := by
  set Λ : F[X] := X ^ Fintype.card F - X
  set R : F[X] := if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0
  obtain ⟨Q, hQ⟩ := X_pow_card_sub_X_dvd_hasseDeriv_mul_pow V i l hl
  have hU : hasseDeriv l (V * Λ ^ i) = Λ * Q + R := by linear_combination hQ
  have hΛ_monic := monic_X_pow_card_sub_X F
  have hR_deg : R.degree < Λ.degree := by
    rw [degree_eq_natDegree hΛ_monic.ne_zero, natDegree_X_pow_card_sub_X]
    by_cases hR0 : R = 0
    · rw [hR0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      by_cases hil : i ≤ l
      · simp only [R, hil, ↓reduceIte]
        have h1 : ((-1 : F[X]) ^ i * hasseDeriv (l - i) V).natDegree ≤
            (hasseDeriv (l - i) V).natDegree :=
          (natDegree_mul_le).trans (by simp)
        exact h1.trans_lt ((natDegree_hasseDeriv_le V (l - i)).trans_lt
          ((Nat.sub_le _ _).trans_lt hV))
      · simp [R, hil] at hR0
  rw [hU, add_modByMonic, (modByMonic_eq_zero_iff_dvd hΛ_monic).mpr (dvd_mul_right Λ Q), zero_add,
    (modByMonic_eq_self_iff hΛ_monic).mpr hR_deg]

/-- Pointwise evaluation on `F` of `hasseDeriv l (V * (X ^ q - X) ^ i)` for `l < q`. -/
theorem eval_hasseDeriv_mul_X_pow_card_sub_X_pow {F : Type*} [Field F] [Fintype F]
    (V : F[X]) (i : ℕ) {l : ℕ} (hl : l < Fintype.card F) (α : F) :
    (hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i)).eval α =
      if i ≤ l then (-1 : F) ^ i * (hasseDeriv (l - i) V).eval α else 0 := by
  obtain ⟨Q, hQ⟩ := X_pow_card_sub_X_dvd_hasseDeriv_mul_pow V i l hl
  have hU : hasseDeriv l (V * (X ^ Fintype.card F - X) ^ i) =
      (X ^ Fintype.card F - X) * Q +
        if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) V else 0 := by
    linear_combination hQ
  rw [hU, eval_add, eval_mul, eval_X_pow_card_sub_X, zero_mul, zero_add]
  split_ifs <;> simp

/-- For any `g : F[X]` over a commutative semiring `F` and `l ≤ j`, there exists `H : F[X]` with
`H.natDegree ≤ l * g.natDegree - l` such that `hasseDeriv l (g ^ j) = H * g ^ (j - l)`. -/
theorem exists_hasseDeriv_pow_eq_mul_sub {F : Type*} [CommSemiring F] (g : F[X]) :
    ∀ {j l : ℕ}, l ≤ j →
      ∃ H : F[X], H.natDegree ≤ l * g.natDegree - l ∧ hasseDeriv l (g ^ j) = H * g ^ (j - l)
  | 0, l, hlj => by
    obtain rfl : l = 0 := Nat.le_zero.mp hlj
    exact ⟨1, by simp, by simp⟩
  | j + 1, l, hlj => by
    rcases eq_or_lt_of_le hlj with rfl | hlt
    · exact ⟨hasseDeriv (j + 1) (g ^ (j + 1)),
        (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le_sub_right natDegree_pow_le _), by simp⟩
    · have hlj' : l ≤ j := Nat.lt_succ_iff.mp hlt
      have hterm : ∀ ab : ℕ × ℕ, ∃ H_ab : F[X], ab ∈ Finset.antidiagonal l →
          H_ab.natDegree ≤ l * g.natDegree - l ∧
            hasseDeriv ab.1 (g ^ j) * hasseDeriv ab.2 g = H_ab * g ^ (j + 1 - l) := fun ab ↦ by
        by_cases hab : ab ∈ Finset.antidiagonal l
        · have hab_eq : ab.1 + ab.2 = l := Finset.mem_antidiagonal.mp hab
          obtain ⟨H₁, hH₁deg, hH₁eq⟩ := exists_hasseDeriv_pow_eq_mul_sub g (j := j) (l := ab.1)
            (by omega)
          rcases eq_or_ne ab.2 0 with h2 | h2
          · obtain rfl : ab.1 = l := by omega
            refine ⟨H₁, fun _ ↦ ⟨hH₁deg, ?_⟩⟩
            rw [h2, hasseDeriv_zero', hH₁eq]
            have hexp : j + 1 - ab.1 = (j - ab.1) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · by_cases hg_lt : g.natDegree < ab.2
            · refine ⟨0, fun _ ↦ ⟨by simp, ?_⟩⟩
              rw [hasseDeriv_eq_zero_of_lt_natDegree g ab.2 hg_lt, mul_zero, zero_mul]
            · have hab_le : ab.2 ≤ g.natDegree := Nat.le_of_not_lt hg_lt
              refine ⟨H₁ * g ^ (ab.2 - 1) * hasseDeriv ab.2 g, fun _ ↦ ⟨?_, ?_⟩⟩
              · have h_deg_le :
                    (H₁ * g ^ (ab.2 - 1) * hasseDeriv ab.2 g).natDegree ≤
                      (ab.1 * g.natDegree - ab.1) + (ab.2 - 1) * g.natDegree +
                        (g.natDegree - ab.2) :=
                  (natDegree_mul_le).trans ((add_le_add (natDegree_mul_le)
                    (natDegree_hasseDeriv_le g ab.2)).trans
                    (add_le_add (add_le_add hH₁deg natDegree_pow_le) le_rfl))
                refine h_deg_le.trans ?_
                have hd : 0 < g.natDegree := by omega
                have h1 : ab.1 ≤ ab.1 * g.natDegree := Nat.le_mul_of_pos_right ab.1 hd
                have h3 : (ab.2 - 1) * g.natDegree + g.natDegree = ab.2 * g.natDegree := by
                  have hsub : ab.2 - 1 + 1 = ab.2 := Nat.sub_add_cancel (by omega)
                  calc (ab.2 - 1) * g.natDegree + g.natDegree
                      = (ab.2 - 1 + 1) * g.natDegree := by ring
                    _ = ab.2 * g.natDegree := by rw [hsub]
                have h4 : l * g.natDegree = ab.1 * g.natDegree + ab.2 * g.natDegree := by
                  rw [← hab_eq, Nat.add_mul]
                have h5 : g.natDegree ≤ ab.2 * g.natDegree :=
                  Nat.le_mul_of_pos_left g.natDegree (by omega)
                have h6 : l ≤ l * g.natDegree := Nat.le_mul_of_pos_right l hd
                omega
              · rw [hH₁eq]
                have hexp : j - ab.1 = (j + 1 - l) + (ab.2 - 1) := by omega
                rw [hexp, pow_add]
                ring
        · exact ⟨0, fun h ↦ (hab h).elim⟩
      choose H_fn hH using hterm
      refine ⟨∑ ab ∈ Finset.antidiagonal l, H_fn ab, (natDegree_sum_le _ _).trans ?_, ?_⟩
      · rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun ab hab ↦ (hH ab hab).1⟩
      · rw [pow_succ, hasseDeriv_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ab hab ↦ (hH ab hab).2

end HasseDeriv

/-! ### Linear-algebra kernel existence and multiplicity counting -/

section LinearAndMultiplicity

/-- If `T : V →ₗ[F] W` is a linear map between finite-dimensional vector spaces over a division
ring `F` with `finrank F W < finrank F V`, then `T` has a nonzero kernel element. -/
theorem exists_ne_zero_ker_of_finrank_lt {F V W : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F V]
    [FiniteDimensional F W] (T : V →ₗ[F] W)
    (hdim : Module.finrank F W < Module.finrank F V) :
    ∃ x : V, x ≠ 0 ∧ T x = 0 := by
  have hrank : Module.finrank F (LinearMap.range T) ≤ Module.finrank F W :=
    Submodule.finrank_le _
  have hker_add := LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank F (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  rw [Submodule.ne_bot_iff] at hker_ne
  obtain ⟨x, hx_mem, hx0⟩ := hker_ne
  exact ⟨x, hx0, hx_mem⟩

/-- A polynomial `P : R[X]` over an integral domain `R` whose Hasse derivatives of order `< M`
all vanish on `S : Finset R` with `P.natDegree < S.card * M` must be `0`. -/
theorem eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt {R : Type*} [CommRing R]
    [IsDomain R] {P : R[X]} {S : Finset R} {M : ℕ}
    (hvan : ∀ a ∈ S, ∀ l < M, (hasseDeriv l P).eval a = 0)
    (hdeg : P.natDegree < S.card * M) :
    P = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at hdeg
  · by_contra hP0
    have hdeg' : P.natDegree < S.card * ((M - 1) + 1) := by
      rwa [Nat.sub_add_cancel hM]
    obtain ⟨a, haS, i, hi, hne⟩ :=
      Polynomial.exists_eval_hasseDeriv_ne_zero_of_natDegree_lt hP0 hdeg'
    exact hne (hvan a haS i (by omega))

/-- If `∀ a ∈ S, ∀ l < M, (hasseDeriv l P).eval a = 0`, then `(∏ a ∈ S, (X - C a)) ^ M`
divides `P`. -/
theorem prod_X_sub_C_pow_dvd_of_forall_eval_hasseDeriv_eq_zero {R : Type*} [Field R]
    {P : R[X]} {S : Finset R} {M : ℕ}
    (hvan : ∀ a ∈ S, ∀ l < M, (hasseDeriv l P).eval a = 0) :
    (∏ a ∈ S, (X - C a)) ^ M ∣ P := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ fun a ha ↦ ?_
    · intro a _ b _ hab
      exact (IsCoprime.pow_iff hM hM).2
        (pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab)
    · exact (X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero).2 (hvan a ha)

end LinearAndMultiplicity

end Papers.arxiv_2601_07137
