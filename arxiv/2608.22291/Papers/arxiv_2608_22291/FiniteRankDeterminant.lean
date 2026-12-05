module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2608_22291.JointPairing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.RingTheory.HabiroRing.QAnalogue
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Finite Toeplitz Determinant Identity for the Pairing Rank

This module formalizes the bivariate generating function, complete homogeneous symmetric function
factorization, rank convolution, infinite-alphabet even/odd Schur specializations, and finite
Toeplitz determinant identity for the partition pairing rank `ρ(λ) = r(λ) - s(λ)`.

## Main declarations

- `pairingRankCount`, `pairingRankSeries`, `rankBivariateGF`: partition count and generating series
  `R_m(q) = ∑_{ρ(λ) = m} q^{|λ|}`, order bounds `X ^ m.natAbs ∣ pairingRankSeries R m` and
  `X ^ (2 * m.toNat) ∣ pairingRankSeries R m`, and bivariate Laurent generating function
  `R(z; q) = pairingKernel (T 1) (T (-1))` (`rankBivariateGF_mul_qPochhammerInf`).
- `evenAlphabet`, `oddAlphabet`, `hEvenSeries`, `hOddSeries`, `rankHEvenGF`, `rankHOddInvGF`:
  even/odd alphabets `(q^2, q^4, …)` and `(q, q^3, …)`, complete homogeneous specializations with
  `X`-adic approximation from `TauCeti.hsymmInt`, factorization
  `rankBivariateGF_eq_rankHEvenGF_mul_rankHOddInvGF`, and rank convolution.
- `schurEvenInf`, `schurOddInf`: stabilized formal power series `s_μ(q^2, q^4, …)` and
  `s_μ(q, q^3, …)` in `R⟦X⟧`, finite-alphabet stability with `TauCeti.diagramSchurPoly` and
  `TauCeti.schurPoly`, exact Jacobi--Trudi formulas, divisibility
  `X ^ (3 * μ.card) ∣ schurEvenInf * schurOddInf`, `ℤ`-nonnegativity, and map naturality.
- `finite_rank_determinant_coeff`, `finite_rank_determinant_hasSum`,
  `finite_rank_determinant_tsum`: finite Toeplitz determinant identity equating
  `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` with `∑_{ℓ(λ) ≤ k} s_λ(q^2, q^4, …) s_λ(q, q^3, …)`.

## Source correspondence

Formalizes the first half of "A Toeplitz determinant for the pairing rank" (lines 1550--1652 of
`main.tex`, `arXiv:2608.22291`) under standard Lean axioms:
- : `pairingRankSeries`, `rankBivariateGF`, `hasSum_rankBivariateGF`,
  `rankBivariateGF_mul_qPochhammerInf`.
- : `hEvenSeries`, `hOddSeries`, `rankHEvenGF`, `rankHOddInvGF`,
  `rankBivariateGF_eq_rankHEvenGF_mul_rankHOddInvGF`.
- : `X_pow_dvd_pairingRankSeries_sub_sum_Icc`,
  `coeff_pairingRankSeries_eq_sum_Icc`, `hasSum_hEvenSeries_mul_hOddSeries`,
  `pairingRankSeries_sub_eq_tsum`.
- : `X_pow_dvd_det_toeplitz_sub_sum_boxDiagram`,
  `coeff_det_toeplitz_eq_sum_boxDiagram`, `finite_rank_determinant_coeff`,
  `finite_rank_determinant_hasSum`, `finite_rank_determinant_tsum`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Private Algebraic, Determinant, and Power-Series Helpers -/

private theorem coeff_eq_of_X_pow_dvd_sub' {R : Type*} [CommRing R] {m n : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ (m + 1) ∣ f - g) (hn : n ≤ m) : f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_of_le hn)
  rwa [map_sub, sub_eq_zero] at hc

private theorem laurent_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (g : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).coeff m + ·) ih

private theorem dvd_prod_sub_prod {C : Type*} [CommRing C] {ι : Type*} (s : Finset ι)
    {f g : ι → C} {d : C} (h : ∀ i ∈ s, d ∣ f i - g i) :
    d ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) _)

private theorem dvd_det_sub_det {C : Type*} [CommRing C] {k : ℕ}
    {A B : Matrix (Fin k) (Fin k) C} {d : C} (h : ∀ i j, d ∣ A i j - B i j) :
    d ∣ A.det - B.det := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  have hp := dvd_prod_sub_prod Finset.univ fun i _ ↦ h (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
      show -(∏ i, A (σ i) i) - -(∏ i, B (σ i) i) = -(∏ i, A (σ i) i - ∏ i, B (σ i) i) by abel]
    exact hp.neg_right

private theorem invQPochSeries_two_sub_prev' {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.X ^ (2 * (k + 1)) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ) -
        PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat k := by
  have hk1 := PowerSeries.qPochhammer_mul_invQPochSeries R 2 Nat.one_le_ofNat
    (Int.natCast_nonneg (k + 1))
  have hk := PowerSeries.qPochhammer_mul_invQPochSeries R 2 Nat.one_le_ofNat (Int.natCast_nonneg k)
  simp only [Int.toNat_natCast] at hk1 hk
  have hsucc : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        (1 - PowerSeries.X ^ (2 * (k + 1))) := by
    rw [TauCeti.qPochhammer_succ, show (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ k =
      PowerSeries.X ^ (2 * (k + 1)) by ring]
  have hmul : (1 - PowerSeries.X ^ (2 * (k + 1))) *
      PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat k := by
    calc (1 - PowerSeries.X ^ (2 * (k + 1))) *
          PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ)
        = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
            PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat k) *
            (1 - PowerSeries.X ^ (2 * (k + 1))) *
            PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ) := by rw [hk, one_mul]
      _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) *
            PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (k + 1 : ℕ)) *
            PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat k := by rw [hsucc]; ring
      _ = PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat k := by rw [hk1, one_mul]
  rw [sub_mul, one_mul] at hmul; rw [← hmul]; ring

private theorem map_invQPochSeries_two {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℤ) : PowerSeries.map φ (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m) =
      PowerSeries.invQPochSeries S 2 Nat.one_le_ofNat m := by
  by_cases hm : 0 ≤ m
  · have hR := congrArg (PowerSeries.map φ)
      (PowerSeries.qPochhammer_mul_invQPochSeries R 2 Nat.one_le_ofNat hm)
    have hS := PowerSeries.qPochhammer_mul_invQPochSeries S 2 Nat.one_le_ofNat hm
    rw [map_mul, map_one, TauCeti.map_qPochhammer, map_pow, PowerSeries.map_X] at hR
    calc PowerSeries.map φ (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m)
        = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : S⟦X⟧) (PowerSeries.X ^ 2) m.toNat *
            PowerSeries.invQPochSeries S 2 Nat.one_le_ofNat m) *
            PowerSeries.map φ (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m) := by
          rw [hS, one_mul]
      _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : S⟦X⟧) (PowerSeries.X ^ 2) m.toNat *
            PowerSeries.map φ (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m)) *
            PowerSeries.invQPochSeries S 2 Nat.one_le_ofNat m := by ring
      _ = PowerSeries.invQPochSeries S 2 Nat.one_le_ofNat m := by rw [hR, one_mul]
  · rw [PowerSeries.invQPochSeries_of_neg R 2 Nat.one_le_ofNat (not_le.mp hm),
      PowerSeries.invQPochSeries_of_neg S 2 Nat.one_le_ofNat (not_le.mp hm), map_zero]

private theorem dvd_aeval_snoc_sub_aeval_snoc_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} (x : Fin n → A) (t : A) (P : MvPolynomial (Fin (n + 1)) R) :
    t ∣ MvPolynomial.aeval (Fin.snoc x t) P - MvPolynomial.aeval (Fin.snoc x 0) P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X _ i ih =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last, mul_zero, sub_zero]; exact dvd_mul_left t _
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← sub_mul]; exact dvd_mul_of_dvd_left ih (x j)

private theorem aeval_snoc_zero_eq_aeval_comp {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} (x : Fin n → A) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.aeval (Fin.snoc x 0) P = MvPolynomial.aeval x
      (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) 0) P) := by
  have hcomp : (MvPolynomial.aeval x).comp
      (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) 0)) =
      MvPolynomial.aeval (Fin.snoc x 0) := by
    apply MvPolynomial.algHom_ext; intro i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  exact (AlgHom.congr_fun hcomp P).symm

/-! ### 1. Pairing-Rank Counts, Generating Series `R_m(q)`, and Bivariate Laurent GF -/

/-- The number of partitions `p` of `n` having pairing rank `ρ(p) = m`. -/
def pairingRankCount (n : ℕ) (m : ℤ) : ℕ := #{p : Nat.Partition n | pairingRank p = m}

/-- Definitional unfolding of `pairingRankCount`. -/
theorem pairingRankCount_def (n : ℕ) (m : ℤ) :
    pairingRankCount n m = #{p : Nat.Partition n | pairingRank p = m} := by rfl

@[simp] theorem pairingRankCount_zero_left (m : ℤ) :
    pairingRankCount 0 m = if m = 0 then 1 else 0 := by
  rw [pairingRankCount_def]; split_ifs with hm
  · subst hm
    have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ pairingRank p = 0) = Finset.univ := by
      ext p; simp
    rw [h, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; rw [pairingRank_zero] at hp; exact hm hp.symm

/-- For every `p : Nat.Partition n` with `pairingRank p = m`, `2 * m.toNat ≤ n`. -/
theorem two_mul_toNat_le_of_pairingRank_eq {n : ℕ} {p : Nat.Partition n} {m : ℤ}
    (hp : pairingRank p = m) : 2 * m.toNat ≤ n := by
  have hr : (pairingR p : ℤ) - (pairingS p : ℤ) = m := hp
  have := two_mul_pairingR_le p; omega

/-- For every `p : Nat.Partition n` with `pairingRank p = m`, `m.natAbs ≤ n`. -/
theorem natAbs_le_of_pairingRank_eq {n : ℕ} {p : Nat.Partition n} {m : ℤ}
    (hp : pairingRank p = m) : m.natAbs ≤ n := by
  have hr : (pairingR p : ℤ) - (pairingS p : ℤ) = m := hp
  have := pairingR_le p; have := pairingS_le p; omega

/-- `pairingRankCount n m = 0` whenever `n < m.natAbs`. -/
theorem pairingRankCount_eq_zero_of_lt_natAbs {n : ℕ} {m : ℤ} (h : n < m.natAbs) :
    pairingRankCount n m = 0 := by
  rw [pairingRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hp ↦ (not_le_of_gt h) (natAbs_le_of_pairingRank_eq hp)

/-- `pairingRankCount n m = 0` whenever `n < 2 * m.toNat`. -/
theorem pairingRankCount_eq_zero_of_lt_two_mul {n : ℕ} {m : ℤ} (h : n < 2 * m.toNat) :
    pairingRankCount n m = 0 := by
  rw [pairingRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hp ↦ (not_le_of_gt h) (two_mul_toNat_le_of_pairingRank_eq hp)

/-- `pairingRankCount n m` is bounded above by `Fintype.card (Nat.Partition n)`. -/
theorem pairingRankCount_le_card (n : ℕ) (m : ℤ) :
    pairingRankCount n m ≤ Fintype.card (Nat.Partition n) := by
  rw [pairingRankCount_def, ← Finset.card_univ]; exact Finset.card_filter_le _ _

/-- Summing `pairingRankCount n m` over `m ∈ [-n, n]` recovers `Fintype.card (Nat.Partition n)`. -/
theorem sum_pairingRankCount_Icc (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), pairingRankCount n m = Fintype.card (Nat.Partition n) := by
  simp_rw [pairingRankCount_def]; rw [← Finset.card_biUnion]
  · have hu : (Finset.Icc (-(n : ℤ)) (n : ℤ)).biUnion
        (fun m ↦ Finset.univ.filter fun p : Nat.Partition n ↦ pairingRank p = m) = Finset.univ := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := natAbs_le_of_pairingRank_eq (p := p) rfl
      exact ⟨pairingRank p, ⟨by omega, by omega⟩, rfl⟩
    rw [hu, Finset.card_univ]
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Generating series `R_m(q) = ∑_{ρ(λ) = m} q^{|λ|}` in `R⟦X⟧` for pairing rank `m`. -/
noncomputable def pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pairingRankCount n m : R)

/-- Definitional unfolding of `pairingRankSeries`. -/
theorem pairingRankSeries_def (R : Type*) [CommRing R] (m : ℤ) :
    pairingRankSeries R m = PowerSeries.mk fun n ↦ (pairingRankCount n m : R) := by rfl

@[simp, grind =] theorem coeff_pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) (n : ℕ) :
    (pairingRankSeries R m).coeff n = (pairingRankCount n m : R) := by
  rw [pairingRankSeries_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) :
    (pairingRankSeries R m).constantCoeff = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_pairingRankSeries,
    pairingRankCount_zero_left]; split_ifs <;> simp

@[simp] theorem map_pairingRankSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℤ) : PowerSeries.map φ (pairingRankSeries R m) = pairingRankSeries S m := by ext n; simp

/-- Integer cast of `(pairingRankSeries ℤ m).coeff n` equals `(pairingRankSeries R m).coeff n`. -/
theorem intCast_coeff_pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) (n : ℕ) :
    ((pairingRankSeries ℤ m).coeff n : R) = (pairingRankSeries R m).coeff n := by simp

/-- Every coefficient of `pairingRankSeries ℤ m` is nonnegative. -/
theorem coeff_pairingRankSeries_int_nonneg (m : ℤ) (n : ℕ) :
    0 ≤ (pairingRankSeries ℤ m).coeff n := by
  rw [coeff_pairingRankSeries]; exact Int.natCast_nonneg _

/-- Order bound `X ^ m.natAbs ∣ pairingRankSeries R m` for every `m : ℤ`. -/
theorem X_pow_natAbs_dvd_pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) :
    PowerSeries.X ^ m.natAbs ∣ pairingRankSeries R m := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn
  rw [coeff_pairingRankSeries, pairingRankCount_eq_zero_of_lt_natAbs hn, Nat.cast_zero]

/-- Strengthened order bound `X ^ (2 * m.toNat) ∣ pairingRankSeries R m` for every `m : ℤ`. -/
theorem X_pow_two_mul_dvd_pairingRankSeries (R : Type*) [CommRing R] (m : ℤ) :
    PowerSeries.X ^ (2 * m.toNat) ∣ pairingRankSeries R m := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn
  rw [coeff_pairingRankSeries, pairingRankCount_eq_zero_of_lt_two_mul hn, Nat.cast_zero]

/-- Bivariate Laurent generating function `R(z; q) = pairingKernel (T 1) (T (-1))`. -/
noncomputable def rankBivariateGF (R : Type*) [CommRing R] : (LaurentPolynomial R)⟦X⟧ :=
  pairingKernel (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))

/-- Definitional unfolding of `rankBivariateGF`. -/
theorem rankBivariateGF_def (R : Type*) [CommRing R] :
    rankBivariateGF R = pairingKernel (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) := by rfl

/-- The `n`-th `q`-coefficient of `rankBivariateGF R` decomposes over `m ∈ [-n, n]`. -/
theorem coeff_rankBivariateGF_eq_sum_Icc (R : Type*) [CommRing R] (n : ℕ) :
    (rankBivariateGF R).coeff n = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      LaurentPolynomial.C ((pairingRankSeries R m).coeff n) * LaurentPolynomial.T m := by
  rw [rankBivariateGF_def, coeff_pairingKernel]
  have hterm : ∀ p : Nat.Partition n,
      (LaurentPolynomial.T 1 : LaurentPolynomial R) ^ pairingR p *
        (LaurentPolynomial.T (-1)) ^ pairingS p = LaurentPolynomial.T (pairingRank p) := fun p ↦ by
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
      pairingRank_def]; congr 1; ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat.Partition n ↦ pairingRank p)
    (t := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      coeff_pairingRankSeries, pairingRankCount_def, nsmul_eq_mul,
      ← map_natCast LaurentPolynomial.C]
  · intro p _; have := natAbs_le_of_pairingRank_eq (p := p) rfl; rw [Finset.mem_Icc]; omega

@[simp, grind =] theorem coeff_coeff_rankBivariateGF (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) :
    ((rankBivariateGF R).coeff n).coeff m = (pairingRankSeries R m).coeff n := by
  rw [coeff_rankBivariateGF_eq_sum_Icc, laurent_coeff_sum]
  by_cases hm : m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm]
    · intro hnot; exact False.elim (hnot hm)
  · rw [Finset.sum_eq_zero]
    · have hlt : n < m.natAbs := by rw [Finset.mem_Icc] at hm; omega
      rw [coeff_pairingRankSeries, pairingRankCount_eq_zero_of_lt_natAbs hlt, Nat.cast_zero]
    · intro k hk; have hkm : k ≠ m := fun h ↦ hm (h ▸ hk); simp [hkm]

/-- Formal `HasSum` decomposition `R(z; q) = ∑_{m ∈ ℤ} R_m(q) z^m` in `WithPiTopology`. -/
theorem hasSum_rankBivariateGF (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)] :
    HasSum (fun m : ℤ ↦ PowerSeries.map LaurentPolynomial.C (pairingRankSeries R m) *
      PowerSeries.C (LaurentPolynomial.T m)) (rankBivariateGF R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsupp : ∀ m ∉ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (PowerSeries.map LaurentPolynomial.C (pairingRankSeries R m) *
        PowerSeries.C (LaurentPolynomial.T m)).coeff n = 0 := by
    intro m hm; have hlt : n < m.natAbs := by rw [Finset.mem_Icc] at hm; omega
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, coeff_pairingRankSeries,
      pairingRankCount_eq_zero_of_lt_natAbs hlt, Nat.cast_zero, map_zero, zero_mul]
  have hsum : ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (PowerSeries.map LaurentPolynomial.C (pairingRankSeries R m) *
        PowerSeries.C (LaurentPolynomial.T m)).coeff n = (rankBivariateGF R).coeff n := by
    rw [coeff_rankBivariateGF_eq_sum_Icc]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- `tsum` expansion `R(z; q) = ∑' m : ℤ, R_m(q) z^m` in `PowerSeries.WithPiTopology`. -/
theorem rankBivariateGF_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)]
    [T2Space (LaurentPolynomial R)] :
    rankBivariateGF R = ∑' m : ℤ, PowerSeries.map LaurentPolynomial.C (pairingRankSeries R m) *
      PowerSeries.C (LaurentPolynomial.T m) :=
  (hasSum_rankBivariateGF R).tsum_eq.symm

/-- Reciprocal infinite $q$-Pochhammer product identity for `rankBivariateGF R`. -/
theorem rankBivariateGF_mul_qPochhammerInf (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    rankBivariateGF R *
      ((∏' j : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ,
          (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X ^ (2 * j + 1)))) = 1 := by
  rw [rankBivariateGF_def]
  exact pairingKernel_mul_qPochhammerInf (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))

/-! ### 2. Even/Odd Alphabets, `hEvenSeries`, `hOddSeries`, `H`-Factorization, and Convolution -/

/-- Finite even power-series alphabet `(q^2, q^4, …, q^{2N})` indexed by `Fin N`. -/
noncomputable def evenAlphabet (R : Type*) [CommRing R] (N : ℕ) (r : Fin N) : R⟦X⟧ :=
  PowerSeries.X ^ (2 * (r.1 + 1))

/-- Definitional unfolding of `evenAlphabet`. -/
theorem evenAlphabet_def (R : Type*) [CommRing R] (N : ℕ) :
    evenAlphabet R N = fun r : Fin N ↦ PowerSeries.X ^ (2 * (r.1 + 1)) := by rfl

@[simp, grind =] theorem evenAlphabet_apply (R : Type*) [CommRing R] (N : ℕ) (r : Fin N) :
    evenAlphabet R N r = PowerSeries.X ^ (2 * (r.1 + 1)) := by rfl

/-- Extending `evenAlphabet R N` by `X ^ (2 * (N + 1))` gives `evenAlphabet R (N + 1)`. -/
theorem snoc_evenAlphabet (R : Type*) [CommRing R] (N : ℕ) :
    Fin.snoc (evenAlphabet R N) (PowerSeries.X ^ (2 * (N + 1))) = evenAlphabet R (N + 1) := by
  ext r; refine Fin.lastCases ?_ (fun _ ↦ ?_) r <;> simp

/-- Finite odd power-series alphabet `(q, q^3, …, q^{2N - 1})` indexed by `Fin N`. -/
noncomputable def oddAlphabet (R : Type*) [CommRing R] (N : ℕ) (r : Fin N) : R⟦X⟧ :=
  PowerSeries.X ^ (2 * r.1 + 1)

/-- Definitional unfolding of `oddAlphabet`. -/
theorem oddAlphabet_def (R : Type*) [CommRing R] (N : ℕ) :
    oddAlphabet R N = fun r : Fin N ↦ PowerSeries.X ^ (2 * r.1 + 1) := by rfl

@[simp, grind =] theorem oddAlphabet_apply (R : Type*) [CommRing R] (N : ℕ) (r : Fin N) :
    oddAlphabet R N r = PowerSeries.X ^ (2 * r.1 + 1) := by rfl

/-- Extending `oddAlphabet R N` by `X ^ (2 * N + 1)` gives `oddAlphabet R (N + 1)`. -/
theorem snoc_oddAlphabet (R : Type*) [CommRing R] (N : ℕ) :
    Fin.snoc (oddAlphabet R N) (PowerSeries.X ^ (2 * N + 1)) = oddAlphabet R (N + 1) := by
  ext r; refine Fin.lastCases ?_ (fun _ ↦ ?_) r <;> simp

/-- Complete homogeneous series `h_a(q^2, q^4, …) = q^{2a} / (q^2; q^2)_a` (`0` if `a < 0`). -/
noncomputable def hEvenSeries (R : Type*) [CommRing R] (a : ℤ) : R⟦X⟧ :=
  if 0 ≤ a then
    PowerSeries.X ^ (2 * a.toNat) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a.toNat
  else 0

/-- Definitional unfolding of `hEvenSeries`. -/
theorem hEvenSeries_def (R : Type*) [CommRing R] (a : ℤ) :
    hEvenSeries R a = if 0 ≤ a then
      PowerSeries.X ^ (2 * a.toNat) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a.toNat
    else 0 := by rfl

@[simp, grind =] theorem hEvenSeries_of_neg (R : Type*) [CommRing R] {a : ℤ} (ha : a < 0) :
    hEvenSeries R a = 0 := by
  rw [hEvenSeries_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr ha h)]

/-- Formula for `hEvenSeries R a` when `0 ≤ a`. -/
theorem hEvenSeries_of_nonneg (R : Type*) [CommRing R] {a : ℤ} (ha : 0 ≤ a) :
    hEvenSeries R a =
      PowerSeries.X ^ (2 * a.toNat) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a.toNat := by
  rw [hEvenSeries_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]

@[simp, grind =] theorem hEvenSeries_natCast (R : Type*) [CommRing R] (a : ℕ) :
    hEvenSeries R (a : ℤ) =
      PowerSeries.X ^ (2 * a) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a := by
  rw [hEvenSeries_of_nonneg R (Int.natCast_nonneg a), Int.toNat_natCast]

@[simp, grind =] theorem hEvenSeries_zero (R : Type*) [CommRing R] : hEvenSeries R 0 = 1 := by
  simpa using hEvenSeries_natCast R 0

@[simp] theorem map_hEvenSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℤ) :
    PowerSeries.map φ (hEvenSeries R a) = hEvenSeries S a := by
  rw [hEvenSeries_def, hEvenSeries_def]; split_ifs
  · rw [map_mul, map_pow, PowerSeries.map_X, map_invQPochSeries_two]
  · exact map_zero _

/-- Divisibility `X ^ (2 * a.toNat) ∣ hEvenSeries R a` for all `a : ℤ`. -/
theorem X_pow_dvd_hEvenSeries (R : Type*) [CommRing R] (a : ℤ) :
    PowerSeries.X ^ (2 * a.toNat) ∣ hEvenSeries R a := by
  by_cases ha : 0 ≤ a
  · rw [hEvenSeries_of_nonneg R ha]; exact dvd_mul_right _ _
  · rw [hEvenSeries_of_neg R (not_le.mp ha)]; exact dvd_zero _

/-- Complete homogeneous specialization `h_b(q, q^3, …) = q^b / (q^2; q^2)_b` (`0` if `b < 0`). -/
noncomputable def hOddSeries (R : Type*) [CommRing R] (b : ℤ) : R⟦X⟧ :=
  if 0 ≤ b then PowerSeries.X ^ b.toNat * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat b.toNat
  else 0

/-- Definitional unfolding of `hOddSeries`. -/
theorem hOddSeries_def (R : Type*) [CommRing R] (b : ℤ) :
    hOddSeries R b = if 0 ≤ b then
      PowerSeries.X ^ b.toNat * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat b.toNat
    else 0 := by rfl

@[simp, grind =] theorem hOddSeries_of_neg (R : Type*) [CommRing R] {b : ℤ} (hb : b < 0) :
    hOddSeries R b = 0 := by
  rw [hOddSeries_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hb h)]

/-- Formula for `hOddSeries R b` when `0 ≤ b`. -/
theorem hOddSeries_of_nonneg (R : Type*) [CommRing R] {b : ℤ} (hb : 0 ≤ b) :
    hOddSeries R b =
      PowerSeries.X ^ b.toNat * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat b.toNat := by
  rw [hOddSeries_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hb)]

@[simp, grind =] theorem hOddSeries_natCast (R : Type*) [CommRing R] (b : ℕ) :
    hOddSeries R (b : ℤ) =
      PowerSeries.X ^ b * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat b := by
  rw [hOddSeries_of_nonneg R (Int.natCast_nonneg b), Int.toNat_natCast]

@[simp, grind =] theorem hOddSeries_zero (R : Type*) [CommRing R] : hOddSeries R 0 = 1 := by
  simpa using hOddSeries_natCast R 0

@[simp] theorem map_hOddSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b : ℤ) :
    PowerSeries.map φ (hOddSeries R b) = hOddSeries S b := by
  rw [hOddSeries_def, hOddSeries_def]; split_ifs
  · rw [map_mul, map_pow, PowerSeries.map_X, map_invQPochSeries_two]
  · exact map_zero _

/-- Divisibility `X ^ b.toNat ∣ hOddSeries R b` for all `b : ℤ`. -/
theorem X_pow_dvd_hOddSeries (R : Type*) [CommRing R] (b : ℤ) :
    PowerSeries.X ^ b.toNat ∣ hOddSeries R b := by
  by_cases hb : 0 ≤ b
  · rw [hOddSeries_of_nonneg R hb]; exact dvd_mul_right _ _
  · rw [hOddSeries_of_neg R (not_le.mp hb)]; exact dvd_zero _

private noncomputable def invQPochGen {R : Type*} [CommRing R] (c : R⟦X⟧) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun a ↦ c ^ a * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a

private theorem one_sub_C_mul_X_mul_invQPochGen {R : Type*} [CommRing R] (b : R⟦X⟧) :
    (1 - PowerSeries.C b * PowerSeries.X) * invQPochGen b =
      invQPochGen (b * (PowerSeries.X : R⟦X⟧) ^ 2) := by
  ext a; rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases a with
  | zero => rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]; simp [invQPochGen]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]; simp only [invQPochGen, PowerSeries.coeff_mk]
    have hstep : b ^ (m + 1) * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (m + 1 : ℕ) -
          b * (b ^ m * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m) =
        b ^ (m + 1) * (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (m + 1 : ℕ) -
          PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m) := by rw [pow_succ']; ring
    rw [hstep, ← invQPochSeries_two_sub_prev', mul_pow, ← pow_mul, mul_assoc]

private theorem qPochhammer_mul_invQPochGen {R : Type*} [CommRing R] (c : R⟦X⟧) (N : ℕ) :
    TauCeti.qPochhammer (PowerSeries.C c * PowerSeries.X)
        (PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ 2)) N * invQPochGen c =
      invQPochGen (c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [TauCeti.qPochhammer_succ, mul_right_comm, ih, ← map_pow,
      show PowerSeries.C c * PowerSeries.X * PowerSeries.C (((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) =
        PowerSeries.C (c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) * PowerSeries.X by
          rw [mul_right_comm, ← map_mul],
      mul_comm (invQPochGen _), one_sub_C_mul_X_mul_invQPochGen]
    congr 1; ring

private theorem dvd_invQPochGen_coeff_sub_aeval_hsymm {R : Type*} [CommRing R] (c : R⟦X⟧)
    (N : ℕ) (ψ : Fin N → R⟦X⟧) (hψ : ∀ r : Fin N, ψ r = c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ r.1)
    (a : ℕ) :
    c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N ∣
      c ^ a * PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat a -
        MvPolynomial.aeval ψ (MvPolynomial.hsymm (Fin N) R a) := by
  let H : PowerSeries (R⟦X⟧) :=
    PowerSeries.mk fun n ↦ MvPolynomial.aeval ψ (MvPolynomial.hsymm (Fin N) R n)
  let Q : PowerSeries (R⟦X⟧) := TauCeti.qPochhammer (PowerSeries.C c * PowerSeries.X)
    (PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ 2)) N
  have hQ_eq : Q = ∏ r : Fin N, (1 - PowerSeries.C (ψ r) * PowerSeries.X) := by
    dsimp only [Q]; rw [TauCeti.qPochhammer_def, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; simp only [hψ r, map_mul, map_pow]; ring
  have hHQ : H * Q = 1 := by
    dsimp only [H]; rw [TauCeti.mk_aeval_hsymm_eq_prod_mk_pow, hQ_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ ↦ TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ψ r)
  have hconv : invQPochGen c = H * invQPochGen (c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) := by
    rw [← one_mul (invQPochGen c), ← hHQ, mul_assoc, qPochhammer_mul_invQPochGen]
  have hcoeff := congrArg (PowerSeries.coeff a) hconv
  dsimp only [invQPochGen] at hcoeff
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ H.coeff i *
      (PowerSeries.mk fun m ↦ (c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) ^ m *
        PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m).coeff j),
    Finset.sum_range_succ, Nat.sub_self] at hcoeff
  have h0 : H.coeff a * (PowerSeries.mk fun m ↦ (c * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N) ^ m *
      PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat m).coeff 0 =
      MvPolynomial.aeval ψ (MvPolynomial.hsymm (Fin N) R a) := by
    dsimp only [H]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_zero, Nat.cast_zero,
      PowerSeries.invQPochSeries_zero, mul_one, mul_one]
  rw [h0, add_comm] at hcoeff; rw [hcoeff, add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right ?_ _
  have hpos : 0 < a - i := by rw [Finset.mem_range] at hi; omega
  rw [PowerSeries.coeff_mk]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _

/-- `X ^ (2 * (N + 1))` divides `hEvenSeries R a - aeval (evenAlphabet R N) (hsymmInt _ R a)`. -/
theorem X_pow_dvd_hEvenSeries_sub_aeval_hsymmInt (R : Type*) [CommRing R] (N : ℕ) (a : ℤ) :
    PowerSeries.X ^ (2 * (N + 1)) ∣
      hEvenSeries R a - MvPolynomial.aeval (evenAlphabet R N) (TauCeti.hsymmInt (Fin N) R a) := by
  by_cases ha : 0 ≤ a
  · rw [hEvenSeries_of_nonneg R ha, TauCeti.hsymmInt_of_nonneg ha]
    have h := dvd_invQPochGen_coeff_sub_aeval_hsymm ((PowerSeries.X : R⟦X⟧) ^ 2) N
      (evenAlphabet R N) (fun r ↦ by rw [evenAlphabet_apply]; ring) a.toNat
    rwa [show ((PowerSeries.X : R⟦X⟧) ^ 2) * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N =
      PowerSeries.X ^ (2 * (N + 1)) by ring, ← pow_mul] at h
  · rw [hEvenSeries_of_neg R (not_le.mp ha), TauCeti.hsymmInt_of_neg (not_le.mp ha), map_zero,
      sub_zero]; exact dvd_zero _

/-- For `d < 2 * (N + 1)`, `(hEvenSeries R a).coeff d` agrees with finite-alphabet `hsymmInt`. -/
theorem coeff_hEvenSeries_eq_aeval_hsymmInt (R : Type*) [CommRing R] {N d : ℕ}
    (hd : d < 2 * (N + 1)) (a : ℤ) :
    (hEvenSeries R a).coeff d =
      (MvPolynomial.aeval (evenAlphabet R N) (TauCeti.hsymmInt (Fin N) R a)).coeff d := by
  have hc := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hEvenSeries_sub_aeval_hsymmInt R N a) d hd
  rwa [map_sub, sub_eq_zero] at hc

/-- `X ^ (2 * N + 1)` divides `hOddSeries R b - aeval (oddAlphabet R N) (hsymmInt _ R b)`. -/
theorem X_pow_dvd_hOddSeries_sub_aeval_hsymmInt (R : Type*) [CommRing R] (N : ℕ) (b : ℤ) :
    PowerSeries.X ^ (2 * N + 1) ∣
      hOddSeries R b - MvPolynomial.aeval (oddAlphabet R N) (TauCeti.hsymmInt (Fin N) R b) := by
  by_cases hb : 0 ≤ b
  · rw [hOddSeries_of_nonneg R hb, TauCeti.hsymmInt_of_nonneg hb]
    have h := dvd_invQPochGen_coeff_sub_aeval_hsymm (PowerSeries.X : R⟦X⟧) N
      (oddAlphabet R N) (fun r ↦ by rw [oddAlphabet_apply]; ring) b.toNat
    rwa [show (PowerSeries.X : R⟦X⟧) * ((PowerSeries.X : R⟦X⟧) ^ 2) ^ N =
      PowerSeries.X ^ (2 * N + 1) by ring] at h
  · rw [hOddSeries_of_neg R (not_le.mp hb), TauCeti.hsymmInt_of_neg (not_le.mp hb), map_zero,
      sub_zero]; exact dvd_zero _

/-- For `d < 2 * N + 1`, `(hOddSeries R b).coeff d` agrees with finite-alphabet `hsymmInt`. -/
theorem coeff_hOddSeries_eq_aeval_hsymmInt (R : Type*) [CommRing R] {N d : ℕ}
    (hd : d < 2 * N + 1) (b : ℤ) :
    (hOddSeries R b).coeff d =
      (MvPolynomial.aeval (oddAlphabet R N) (TauCeti.hsymmInt (Fin N) R b)).coeff d := by
  have hc := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hOddSeries_sub_aeval_hsymmInt R N b) d hd
  rwa [map_sub, sub_eq_zero] at hc

/-- Finite-alphabet specializations on `evenAlphabet R N` converge to `hEvenSeries R a`. -/
theorem tendsto_aeval_hsymmInt_evenAlphabet (R : Type*) [CommRing R] [TopologicalSpace R]
    (a : ℤ) : Filter.Tendsto
      (fun N ↦ MvPolynomial.aeval (evenAlphabet R N) (TauCeti.hsymmInt (Fin N) R a))
      Filter.atTop (nhds (hEvenSeries R a)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  exact tendsto_atTop_of_eventually_const fun _ (hN : d ≤ _) ↦
    (coeff_hEvenSeries_eq_aeval_hsymmInt R (by omega) a).symm

/-- Finite-alphabet specializations on `oddAlphabet R N` converge to `hOddSeries R b`. -/
theorem tendsto_aeval_hsymmInt_oddAlphabet (R : Type*) [CommRing R] [TopologicalSpace R]
    (b : ℤ) : Filter.Tendsto
      (fun N ↦ MvPolynomial.aeval (oddAlphabet R N) (TauCeti.hsymmInt (Fin N) R b))
      Filter.atTop (nhds (hOddSeries R b)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  exact tendsto_atTop_of_eventually_const fun _ (hN : d ≤ _) ↦
    (coeff_hOddSeries_eq_aeval_hsymmInt R (by omega) b).symm

/-- Even-alphabet complete homogeneous generating function `H(x; z) = ∑_{a ≥ 0} h_a(x) z^a`. -/
noncomputable def rankHEvenGF (R : Type*) [CommRing R] : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ a ∈ Finset.range (n + 1),
    LaurentPolynomial.C ((hEvenSeries R a).coeff n) * LaurentPolynomial.T a

/-- Definitional unfolding of `rankHEvenGF`. -/
theorem rankHEvenGF_def (R : Type*) [CommRing R] :
    rankHEvenGF R = PowerSeries.mk fun n ↦ ∑ a ∈ Finset.range (n + 1),
      LaurentPolynomial.C ((hEvenSeries R a).coeff n) * LaurentPolynomial.T a := by rfl

@[simp, grind =] theorem coeff_coeff_rankHEvenGF (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) :
    ((rankHEvenGF R).coeff n).coeff m = (hEvenSeries R m).coeff n := by
  rw [rankHEvenGF_def, PowerSeries.coeff_mk, laurent_coeff_sum]
  by_cases hm : 0 ≤ m ∧ m.toNat ≤ n
  · rw [Finset.sum_eq_single m.toNat]
    · rw [Int.toNat_of_nonneg hm.1]; simp
    · intro a _ ha; have hne : (a : ℤ) ≠ m := fun h ↦ ha (by omega); simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2)))
  · rw [Finset.sum_eq_zero]
    · by_cases hm0 : 0 ≤ m
      · exact (PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hEvenSeries R m) n (by omega)).symm
      · rw [hEvenSeries_of_neg R (not_le.mp hm0), map_zero]
    · intro a ha; have hne : (a : ℤ) ≠ m := fun h ↦ hm ⟨by omega, by
        rw [Finset.mem_range] at ha; omega⟩
      simp [hne]

/-- Formal `HasSum` expansion `H(x; z) = ∑_{a ≥ 0} h_a(x) z^a` in `WithPiTopology`. -/
theorem hasSum_rankHEvenGF (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)] :
    HasSum (fun a : ℕ ↦ PowerSeries.map LaurentPolynomial.C (hEvenSeries R a) *
      PowerSeries.C (LaurentPolynomial.T a)) (rankHEvenGF R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsupp : ∀ a ∉ Finset.range (n + 1),
      (PowerSeries.map LaurentPolynomial.C (hEvenSeries R a) *
        PowerSeries.C (LaurentPolynomial.T a)).coeff n = 0 := by
    intro a ha; have hgt : n < 2 * (a : ℤ).toNat := by rw [Finset.mem_range] at ha; omega
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
      PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hEvenSeries R a) n hgt, map_zero, zero_mul]
  have hsum : ∑ a ∈ Finset.range (n + 1),
      (PowerSeries.map LaurentPolynomial.C (hEvenSeries R a) *
        PowerSeries.C (LaurentPolynomial.T a)).coeff n = (rankHEvenGF R).coeff n := by
    rw [rankHEvenGF_def, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- `rankHEvenGF R` coincides with `pairingKernel (LaurentPolynomial.T 1) 0`. -/
theorem rankHEvenGF_eq_pairingKernel (R : Type*) [CommRing R] :
    rankHEvenGF R = pairingKernel (LaurentPolynomial.T 1) 0 := by
  apply PowerSeries.ext; intro n
  rw [← coeff_finitePairingGF_eq_pairingKernel_of_le le_rfl, finite_pairing_gf_formula,
    rankHEvenGF_def, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_range_succ', map_add, Finset.sum_eq_zero (fun _ _ ↦ by simp), map_zero, zero_add,
    pow_zero, mul_one, add_zero, QAnalogue.qBinom_zero_right, mul_one, LaurentPolynomial.T_pow,
    mul_one]
  have hmap : PowerSeries.C (LaurentPolynomial.T (a : ℤ) : LaurentPolynomial R) *
      PowerSeries.X ^ (2 * a) *
      PowerSeries.invQPochSeries (LaurentPolynomial R) 2 Nat.one_le_ofNat a =
      PowerSeries.map LaurentPolynomial.C (hEvenSeries R a) *
        PowerSeries.C (LaurentPolynomial.T (a : ℤ)) := by
    rw [hEvenSeries_natCast, map_mul, map_pow, PowerSeries.map_X, map_invQPochSeries_two]; ring
  rw [hmap, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]

/-- Odd-alphabet complete homogeneous generating function `H(y; z⁻¹) = ∑_{b ≥ 0} h_b(y) z^{-b}`. -/
noncomputable def rankHOddInvGF (R : Type*) [CommRing R] : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ b ∈ Finset.range (n + 1),
    LaurentPolynomial.C ((hOddSeries R b).coeff n) * LaurentPolynomial.T (-(b : ℤ))

/-- Definitional unfolding of `rankHOddInvGF`. -/
theorem rankHOddInvGF_def (R : Type*) [CommRing R] :
    rankHOddInvGF R = PowerSeries.mk fun n ↦ ∑ b ∈ Finset.range (n + 1),
      LaurentPolynomial.C ((hOddSeries R b).coeff n) * LaurentPolynomial.T (-(b : ℤ)) := by rfl

@[simp, grind =] theorem coeff_coeff_rankHOddInvGF (R : Type*) [CommRing R] (n : ℕ) (m : ℤ) :
    ((rankHOddInvGF R).coeff n).coeff m = (hOddSeries R (-m)).coeff n := by
  rw [rankHOddInvGF_def, PowerSeries.coeff_mk, laurent_coeff_sum]
  by_cases hm : 0 ≤ -m ∧ (-m).toNat ≤ n
  · rw [Finset.sum_eq_single (-m).toNat]
    · rw [Int.toNat_of_nonneg hm.1, neg_neg]; simp
    · intro b _ hb; have hne : -(b : ℤ) ≠ m := fun h ↦ hb (by omega); simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2)))
  · rw [Finset.sum_eq_zero]
    · by_cases hm0 : 0 ≤ -m
      · exact (PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hOddSeries R (-m)) n (by omega)).symm
      · rw [hOddSeries_of_neg R (not_le.mp hm0), map_zero]
    · intro b hb; have hne : -(b : ℤ) ≠ m := fun h ↦ hm ⟨by omega, by
        rw [Finset.mem_range] at hb; omega⟩
      simp [hne]

/-- Formal `HasSum` expansion `H(y; z⁻¹) = ∑_{b ≥ 0} h_b(y) z^{-b}` in `WithPiTopology`. -/
theorem hasSum_rankHOddInvGF (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)] :
    HasSum (fun b : ℕ ↦ PowerSeries.map LaurentPolynomial.C (hOddSeries R b) *
      PowerSeries.C (LaurentPolynomial.T (-(b : ℤ)))) (rankHOddInvGF R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hsupp : ∀ b ∉ Finset.range (n + 1),
      (PowerSeries.map LaurentPolynomial.C (hOddSeries R b) *
        PowerSeries.C (LaurentPolynomial.T (-(b : ℤ)))).coeff n = 0 := by
    intro b hb; have hgt : n < (b : ℤ).toNat := by rw [Finset.mem_range] at hb; omega
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
      PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hOddSeries R b) n hgt, map_zero, zero_mul]
  have hsum : ∑ b ∈ Finset.range (n + 1),
      (PowerSeries.map LaurentPolynomial.C (hOddSeries R b) *
        PowerSeries.C (LaurentPolynomial.T (-(b : ℤ)))).coeff n = (rankHOddInvGF R).coeff n := by
    rw [rankHOddInvGF_def, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- `rankHOddInvGF R` coincides with `pairingKernel 0 (LaurentPolynomial.T (-1))`. -/
theorem rankHOddInvGF_eq_pairingKernel (R : Type*) [CommRing R] :
    rankHOddInvGF R = pairingKernel 0 (LaurentPolynomial.T (-1)) := by
  apply PowerSeries.ext; intro n
  rw [rankHOddInvGF_def, PowerSeries.coeff_mk, coeff_pairingKernel,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat.Partition n ↦ pairingS p)
      (t := Finset.range (n + 1))
      (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pairingS_le p)))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hOddSeries_natCast, ← distinctAltSumSeries_eq, coeff_distinctAltSumSeries, map_natCast,
    Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Nat.Partition n ↦ pairingS p = b) (· ∈ Nat.Partition.distincts n)]
  have hzero : ∑ p ∈ (Finset.univ.filter fun p : Nat.Partition n ↦ pairingS p = b).filter
      (· ∉ Nat.Partition.distincts n),
      (0 : LaurentPolynomial R) ^ pairingR p * (LaurentPolynomial.T (-1)) ^ pairingS p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [zero_pow (mt pairingR_eq_zero_iff.mp (Finset.mem_filter.mp hp).2), zero_mul]
  rw [hzero, add_zero, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p ∈ Nat.Partition.distincts n ∧ pairingS p = b
  · rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h),
      ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨h.2, h.1⟩), pairingR_eq_zero_iff.mpr h.1,
      pow_zero, Nat.cast_one, one_mul, one_mul, h.2, LaurentPolynomial.T_pow, mul_neg_one]
  · have h' : ¬ (pairingS p = b ∧ p ∈ Nat.Partition.distincts n) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc),
      ite_eq_right_iff.mpr fun hc ↦ False.elim (h' hc), Nat.cast_zero, zero_mul]

/-- Euler product reciprocal identity `H(x; z) * (z q^2; q^2)_∞ = 1`. -/
theorem rankHEvenGF_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)]
    [T2Space (LaurentPolynomial R)] :
    rankHEvenGF R *
      (∏' j : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X ^ (2 * (j + 1)))) =
      1 := by
  have h := pairingKernel_mul_qPochhammerInf (LaurentPolynomial.T 1 : LaurentPolynomial R) 0
  simp only [map_zero, zero_mul, sub_zero, tprod_one, mul_one] at h
  rwa [rankHEvenGF_eq_pairingKernel]

/-- Euler product reciprocal identity `H(y; z⁻¹) * (z⁻¹ q; q^2)_∞ = 1`. -/
theorem rankHOddInvGF_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)]
    [T2Space (LaurentPolynomial R)] :
    rankHOddInvGF R *
      (∏' j : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X ^ (2 * j + 1))) =
      1 := by
  have h := pairingKernel_mul_qPochhammerInf (0 : LaurentPolynomial R) (LaurentPolynomial.T (-1))
  simp only [map_zero, zero_mul, sub_zero, tprod_one, one_mul] at h
  rwa [rankHOddInvGF_eq_pairingKernel]

/-- Exact complete homogeneous factorization `R(z; q) = H(x; z) * H(y; z⁻¹)`. -/
theorem rankBivariateGF_eq_rankHEvenGF_mul_rankHOddInvGF (R : Type*) [CommRing R] :
    rankBivariateGF R = rankHEvenGF R * rankHOddInvGF R := by
  let _ : TopologicalSpace (LaurentPolynomial R) := ⊥
  have _ : DiscreteTopology (LaurentPolynomial R) := ⟨rfl⟩
  set Py : (LaurentPolynomial R)⟦X⟧ :=
    ∏' j : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X ^ (2 * (j + 1)))
  set Pz : (LaurentPolynomial R)⟦X⟧ :=
    ∏' j : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X ^ (2 * j + 1))
  calc rankBivariateGF R
      = rankBivariateGF R * ((rankHEvenGF R * Py) * (rankHOddInvGF R * Pz)) := by
        rw [rankHEvenGF_mul_tprod R, rankHOddInvGF_mul_tprod R, mul_one, mul_one]
    _ = (rankBivariateGF R * (Py * Pz)) * (rankHEvenGF R * rankHOddInvGF R) := by ring
    _ = rankHEvenGF R * rankHOddInvGF R := by rw [rankBivariateGF_mul_qPochhammerInf R, one_mul]

private theorem coeff_pairingRankSeries_sub_eq_sum_Icc (R : Type*) [CommRing R] (i j : ℤ)
    (d : ℕ) : (pairingRankSeries R (i - j)).coeff d =
      ∑ r ∈ Finset.Icc (-i) ((d : ℤ) - i),
        (hEvenSeries R (r + i) * hOddSeries R (r + j)).coeff d := by
  have h := congrArg (fun f : (LaurentPolynomial R)⟦X⟧ ↦ (f.coeff d).coeff (i - j))
    (rankBivariateGF_eq_rankHEvenGF_mul_rankHOddInvGF R)
  rw [coeff_coeff_rankBivariateGF, PowerSeries.coeff_mul, laurent_coeff_sum] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v ↦ ((rankHEvenGF R).coeff u * (rankHOddInvGF R).coeff v).coeff (i - j))]
  have hswap : ∑ u ∈ Finset.range (d + 1),
      ((rankHEvenGF R).coeff u * (rankHOddInvGF R).coeff (d - u)).coeff (i - j) =
      ∑ u ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (d + 1),
        (hEvenSeries R a).coeff u * (hOddSeries R ((a : ℤ) - (i - j))).coeff (d - u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hud : u + 1 ≤ d + 1 := by rw [Finset.mem_range] at hu; omega
    have hE_sum : (rankHEvenGF R).coeff u = ∑ a ∈ Finset.range (d + 1),
        LaurentPolynomial.C ((hEvenSeries R a).coeff u) * LaurentPolynomial.T a := by
      rw [rankHEvenGF_def, PowerSeries.coeff_mk]
      refine Finset.sum_subset (Finset.range_mono hud) fun a _ hnot ↦ ?_
      have hgt : u < 2 * (a : ℤ).toNat := by rw [Finset.mem_range] at hnot; omega
      rw [PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_hEvenSeries R a) u hgt, map_zero, zero_mul]
    rw [hE_sum, Finset.sum_mul, laurent_coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul,
      coeff_coeff_rankHOddInvGF, show -((i - j) - (a : ℤ)) = (a : ℤ) - (i - j) by ring]
  rw [hswap, Finset.sum_comm]
  have hrange : ∑ a ∈ Finset.range (d + 1), ∑ u ∈ Finset.range (d + 1),
      (hEvenSeries R a).coeff u * (hOddSeries R ((a : ℤ) - (i - j))).coeff (d - u) =
      ∑ a ∈ Finset.range (d + 1), (hEvenSeries R a * hOddSeries R ((a : ℤ) - (i - j))).coeff d :=
    Finset.sum_congr rfl fun a _ ↦ by
      symm
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v ↦ (hEvenSeries R a).coeff u * (hOddSeries R ((a : ℤ) - (i - j))).coeff v)]
  rw [hrange]
  refine Finset.sum_bij (fun (a : ℕ) _ ↦ (a : ℤ) - i) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro r hr; rw [Finset.mem_Icc] at hr
    exact ⟨(r + i).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _
    have h1 : (a : ℤ) - i + i = a := by ring
    have h2 : (a : ℤ) - i + j = (a : ℤ) - (i - j) := by ring
    rw [h1, h2]

/-- Finite-window truncation of the rank convolution `R_{i - j}(q) = ∑_r h_{r+i}(x) h_{r+j}(y)`. -/
theorem X_pow_dvd_pairingRankSeries_sub_sum_Icc (R : Type*) [CommRing R] {i j K L : ℕ}
    (hi : i ≤ K) :
    PowerSeries.X ^ (L + 1) ∣ pairingRankSeries R ((i : ℤ) - j) -
      ∑ r ∈ Finset.Icc (-(K : ℤ)) (L : ℤ), hEvenSeries R (r + i) * hOddSeries R (r + j) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd
  rw [map_sub, sub_eq_zero, map_sum, coeff_pairingRankSeries_sub_eq_sum_Icc]
  refine Finset.sum_subset (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) fun r hr hnot ↦ ?_
  rw [Finset.mem_Icc] at hr hnot
  by_cases hri : r + (i : ℤ) < 0
  · rw [hEvenSeries_of_neg R hri, zero_mul, map_zero]
  · exact PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (X_pow_dvd_hEvenSeries R (r + i)) _) d (by omega)

/-- For `i, j : Fin k` and `d ≤ L`, `(pairingRankSeries R ((i : ℤ) - j)).coeff d` equals the
finite convolution sum over `r ∈ [-k, L]`. -/
theorem coeff_pairingRankSeries_eq_sum_Icc (R : Type*) [CommRing R] {k L d : ℕ}
    (hd : d ≤ L) (i j : Fin k) :
    (pairingRankSeries R ((i : ℤ) - j)).coeff d =
      (∑ r ∈ Finset.Icc (-(k : ℤ)) (L : ℤ),
        hEvenSeries R (r + i) * hOddSeries R (r + j)).coeff d :=
  coeff_eq_of_X_pow_dvd_sub' (X_pow_dvd_pairingRankSeries_sub_sum_Icc R (le_of_lt i.isLt)) hd

/-- Formal `HasSum` rank convolution `R_{i - j}(q) = ∑_{r ∈ ℤ} h_{r + i}(x) h_{r + j}(y)`. -/
theorem hasSum_hEvenSeries_mul_hOddSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (i j : ℤ) :
    HasSum (fun r : ℤ ↦ hEvenSeries R (r + i) * hOddSeries R (r + j))
      (pairingRankSeries R (i - j)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  rw [coeff_pairingRankSeries_sub_eq_sum_Icc]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  by_cases hri : r + i < 0
  · rw [hEvenSeries_of_neg R hri, zero_mul, map_zero]
  · exact PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (X_pow_dvd_hEvenSeries R (r + i)) _) d (by omega)

/-- `tsum` rank convolution `R_{i - j}(q) = ∑' r : ℤ, h_{r + i}(x) h_{r + j}(y)`. -/
theorem pairingRankSeries_sub_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (i j : ℤ) :
    pairingRankSeries R (i - j) = ∑' r : ℤ, hEvenSeries R (r + i) * hOddSeries R (r + j) :=
  (hasSum_hEvenSeries_mul_hOddSeries R i j).tsum_eq.symm

/-! ### 3. Infinite-Alphabet Schur Power Series `schurEvenInf` and `schurOddInf` -/

/-- Infinite-alphabet even Schur power series `s_μ(q^2, q^4, q^6, …)` in `R⟦X⟧`. -/
noncomputable def schurEvenInf (R : Type*) [CommRing R] (μ : YoungDiagram) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (MvPolynomial.aeval (evenAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n

/-- Definitional unfolding of `schurEvenInf`. -/
theorem schurEvenInf_def (R : Type*) [CommRing R] (μ : YoungDiagram) :
    schurEvenInf R μ = PowerSeries.mk fun n ↦
      (MvPolynomial.aeval (evenAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n := by rfl

@[simp, grind =] theorem coeff_schurEvenInf (R : Type*) [CommRing R] (μ : YoungDiagram) (n : ℕ) :
    (schurEvenInf R μ).coeff n =
      (MvPolynomial.aeval (evenAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n := by
  rw [schurEvenInf_def, PowerSeries.coeff_mk]

/-- Infinite-alphabet odd Schur power series `s_μ(q, q^3, q^5, …)` in `R⟦X⟧`. -/
noncomputable def schurOddInf (R : Type*) [CommRing R] (μ : YoungDiagram) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (MvPolynomial.aeval (oddAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n

/-- Definitional unfolding of `schurOddInf`. -/
theorem schurOddInf_def (R : Type*) [CommRing R] (μ : YoungDiagram) :
    schurOddInf R μ = PowerSeries.mk fun n ↦
      (MvPolynomial.aeval (oddAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n := by rfl

@[simp, grind =] theorem coeff_schurOddInf (R : Type*) [CommRing R] (μ : YoungDiagram) (n : ℕ) :
    (schurOddInf R μ).coeff n =
      (MvPolynomial.aeval (oddAlphabet R n) (TauCeti.diagramSchurPoly n R μ)).coeff n := by
  rw [schurOddInf_def, PowerSeries.coeff_mk]

@[simp] theorem schurEvenInf_bot (R : Type*) [CommRing R] : schurEvenInf R ⊥ = 1 := by
  ext n; rw [coeff_schurEvenInf, TauCeti.diagramSchurPoly_bot, map_one]

@[simp] theorem schurOddInf_bot (R : Type*) [CommRing R] : schurOddInf R ⊥ = 1 := by
  ext n; rw [coeff_schurOddInf, TauCeti.diagramSchurPoly_bot, map_one]

/-- On `Fin N`, `TauCeti.schurPoly` agrees with `TauCeti.diagramSchurPoly` on `ofPartition μ`. -/
theorem schurPoly_fin_eq_diagramSchurPoly (N : ℕ) (R : Type*) [CommSemiring R] {m : ℕ}
    (μ : m.Partition) :
    TauCeti.schurPoly (Fin N) R μ = TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

private theorem X_pow_dvd_aeval_alphabet_sub {R : Type*} [CommRing R]
    (α : (N : ℕ) → Fin N → R⟦X⟧) (e : ℕ → ℕ) (he : Monotone e)
    (hsnoc : ∀ k, Fin.snoc (α k) (PowerSeries.X ^ e k) = α (k + 1)) {m N : ℕ} (hm : m ≤ N)
    (μ : YoungDiagram) :
    PowerSeries.X ^ e m ∣ MvPolynomial.aeval (α N) (TauCeti.diagramSchurPoly N R μ) -
      MvPolynomial.aeval (α m) (TauCeti.diagramSchurPoly m R μ) := by
  induction N, hm using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep : PowerSeries.X ^ e k ∣
        MvPolynomial.aeval (α (k + 1)) (TauCeti.diagramSchurPoly (k + 1) R μ) -
          MvPolynomial.aeval (α k) (TauCeti.diagramSchurPoly k R μ) := by
      rw [← hsnoc k]
      have hdvd := dvd_aeval_snoc_sub_aeval_snoc_zero (α k) (PowerSeries.X ^ e k)
        (TauCeti.diagramSchurPoly (k + 1) R μ)
      rwa [aeval_snoc_zero_eq_aeval_comp, TauCeti.aeval_snoc_zero_diagramSchurPoly] at hdvd
    have hsum := dvd_add ((pow_dvd_pow PowerSeries.X (he hmk)).trans hstep) ih
    rwa [sub_add_sub_cancel] at hsum

/-- `X ^ (2 * (N + 1))` divides `schurEvenInf R μ` minus `aeval (evenAlphabet R N) …`. -/
theorem X_pow_dvd_schurEvenInf_sub_aeval (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    PowerSeries.X ^ (2 * (N + 1)) ∣ schurEvenInf R μ -
      MvPolynomial.aeval (evenAlphabet R N) (TauCeti.diagramSchurPoly N R μ) := by
  have mono : Monotone (fun k : ℕ ↦ 2 * (k + 1)) := fun _ _ h ↦ by dsimp only; omega
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [map_sub, coeff_schurEvenInf]
  have h1 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_aeval_alphabet_sub (evenAlphabet R) _ mono
    (snoc_evenAlphabet R) (le_max_right N n) μ) n (by omega)
  have h2 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_aeval_alphabet_sub (evenAlphabet R) _ mono
    (snoc_evenAlphabet R) (le_max_left N n) μ) n hn
  rw [map_sub, sub_eq_zero] at h1 h2; rw [← h1, h2, sub_self]

/-- Stability of `schurEvenInf` coefficients across all `N` with `n < 2 * (N + 1)`. -/
theorem coeff_schurEvenInf_eq_aeval (R : Type*) [CommRing R] {N n : ℕ} (hn : n < 2 * (N + 1))
    (μ : YoungDiagram) :
    (schurEvenInf R μ).coeff n =
      (MvPolynomial.aeval (evenAlphabet R N) (TauCeti.diagramSchurPoly N R μ)).coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_schurEvenInf_sub_aeval R N μ) n hn
  rwa [map_sub, sub_eq_zero] at hc

/-- `X ^ (2 * N + 1)` divides `schurOddInf R μ - aeval (oddAlphabet R N) (diagramSchurPoly …)`. -/
theorem X_pow_dvd_schurOddInf_sub_aeval (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    PowerSeries.X ^ (2 * N + 1) ∣ schurOddInf R μ -
      MvPolynomial.aeval (oddAlphabet R N) (TauCeti.diagramSchurPoly N R μ) := by
  have mono : Monotone (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only; omega
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [map_sub, coeff_schurOddInf]
  have h1 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_aeval_alphabet_sub (oddAlphabet R) _ mono
    (snoc_oddAlphabet R) (le_max_right N n) μ) n (by omega)
  have h2 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_aeval_alphabet_sub (oddAlphabet R) _ mono
    (snoc_oddAlphabet R) (le_max_left N n) μ) n hn
  rw [map_sub, sub_eq_zero] at h1 h2; rw [← h1, h2, sub_self]

/-- Stability of `schurOddInf` coefficients across all `N` with `n < 2 * N + 1`. -/
theorem coeff_schurOddInf_eq_aeval (R : Type*) [CommRing R] {N n : ℕ} (hn : n < 2 * N + 1)
    (μ : YoungDiagram) :
    (schurOddInf R μ).coeff n =
      (MvPolynomial.aeval (oddAlphabet R N) (TauCeti.diagramSchurPoly N R μ)).coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_schurOddInf_sub_aeval R N μ) n hn
  rwa [map_sub, sub_eq_zero] at hc

/-- Modulo `X ^ (2 * N + 1)`, `schurEvenInf * schurOddInf` on `ofPartition μ` agrees with the
product of `TauCeti.schurPoly (Fin N)` evaluations. -/
theorem X_pow_dvd_schurEvenInf_mul_schurOddInf_sub_aeval_schurPoly (R : Type*) [CommRing R]
    (N : ℕ) {m : ℕ} (μ : m.Partition) :
    PowerSeries.X ^ (2 * N + 1) ∣
      schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ) -
        MvPolynomial.aeval (evenAlphabet R N) (TauCeti.schurPoly (Fin N) R μ) *
          MvPolynomial.aeval (oddAlphabet R N) (TauCeti.schurPoly (Fin N) R μ) := by
  rw [schurPoly_fin_eq_diagramSchurPoly]
  set sE := schurEvenInf R (YoungDiagram.ofPartition μ)
  set sO := schurOddInf R (YoungDiagram.ofPartition μ)
  set pE := MvPolynomial.aeval (evenAlphabet R N)
    (TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ))
  set pO := MvPolynomial.aeval (oddAlphabet R N)
    (TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ))
  have hE : PowerSeries.X ^ (2 * N + 1) ∣ sE - pE :=
    (pow_dvd_pow PowerSeries.X (by omega : 2 * N + 1 ≤ 2 * (N + 1))).trans
      (X_pow_dvd_schurEvenInf_sub_aeval R N _)
  rw [show sE * sO - pE * pO = (sE - pE) * sO + pE * (sO - pO) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hE _)
    (dvd_mul_of_dvd_right (X_pow_dvd_schurOddInf_sub_aeval R N _) _)

/-- Exact Jacobi--Trudi determinant formula for `schurEvenInf R μ` whenever `μ.colLen 0 ≤ k`. -/
theorem schurEvenInf_eq_det_hEvenSeries (R : Type*) [CommRing R] (μ : YoungDiagram) {k : ℕ}
    (hμ : μ.colLen 0 ≤ k) :
    schurEvenInf R μ =
      (Matrix.of fun i j : Fin k ↦ hEvenSeries R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  ext n; rw [coeff_schurEvenInf, TauCeti.diagramSchurPoly_eq_det_hsymmInt n μ hμ,
    ← AlgHom.coe_toRingHom, RingHom.map_det]
  refine coeff_eq_of_X_pow_dvd_sub' (dvd_det_sub_det fun i j ↦ ?_) le_rfl
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]; rw [← neg_sub]
  exact dvd_neg.mpr ((pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * (n + 1))).trans
    (X_pow_dvd_hEvenSeries_sub_aeval_hsymmInt R n _))

/-- Exact Jacobi--Trudi determinant formula for `schurOddInf R μ` whenever `μ.colLen 0 ≤ k`. -/
theorem schurOddInf_eq_det_hOddSeries (R : Type*) [CommRing R] (μ : YoungDiagram) {k : ℕ}
    (hμ : μ.colLen 0 ≤ k) :
    schurOddInf R μ =
      (Matrix.of fun i j : Fin k ↦ hOddSeries R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  ext n; rw [coeff_schurOddInf, TauCeti.diagramSchurPoly_eq_det_hsymmInt n μ hμ,
    ← AlgHom.coe_toRingHom, RingHom.map_det]
  refine coeff_eq_of_X_pow_dvd_sub' (dvd_det_sub_det fun i j ↦ ?_) le_rfl
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]; rw [← neg_sub]
  exact dvd_neg.mpr ((pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * n + 1)).trans
    (X_pow_dvd_hOddSeries_sub_aeval_hsymmInt R n _))

private theorem coeff_aeval_pow_diagramSchurPoly {R : Type*} [CommRing R] (n : ℕ)
    (w : Fin n → ℕ) (μ : YoungDiagram) :
    (MvPolynomial.aeval (fun i : Fin n ↦ (PowerSeries.X : R⟦X⟧) ^ w i)
      (TauCeti.diagramSchurPoly n R μ)).coeff n =
      (#{T : TauCeti.BoundedSSYT n μ |
        ∑ i : Fin n, w i * TauCeti.BoundedSSYT.weight T i = n} : R) := by
  rw [TauCeti.diagramSchurPoly_eq_sum, map_sum, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_of_support_subset _
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]; simp [eq_comm]

/-- Semistandard Young tableau enumeration formula for `(schurEvenInf R μ).coeff n`. -/
theorem coeff_schurEvenInf_eq_card_boundedSSYT (R : Type*) [CommRing R] (μ : YoungDiagram)
    (n : ℕ) : (schurEvenInf R μ).coeff n =
      (#{T : TauCeti.BoundedSSYT n μ |
        ∑ i : Fin n, 2 * (i.1 + 1) * TauCeti.BoundedSSYT.weight T i = n} : R) := by
  rw [coeff_schurEvenInf, evenAlphabet_def]; exact coeff_aeval_pow_diagramSchurPoly n _ μ

/-- Semistandard Young tableau enumeration formula for `(schurOddInf R μ).coeff n`. -/
theorem coeff_schurOddInf_eq_card_boundedSSYT (R : Type*) [CommRing R] (μ : YoungDiagram)
    (n : ℕ) : (schurOddInf R μ).coeff n =
      (#{T : TauCeti.BoundedSSYT n μ |
        ∑ i : Fin n, (2 * i.1 + 1) * TauCeti.BoundedSSYT.weight T i = n} : R) := by
  rw [coeff_schurOddInf, oddAlphabet_def]; exact coeff_aeval_pow_diagramSchurPoly n _ μ

@[simp] theorem map_schurEvenInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (μ : YoungDiagram) : PowerSeries.map φ (schurEvenInf R μ) = schurEvenInf S μ := by
  ext n; rw [PowerSeries.coeff_map, coeff_schurEvenInf_eq_card_boundedSSYT,
    coeff_schurEvenInf_eq_card_boundedSSYT, map_natCast]

@[simp] theorem map_schurOddInf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (μ : YoungDiagram) : PowerSeries.map φ (schurOddInf R μ) = schurOddInf S μ := by
  ext n; rw [PowerSeries.coeff_map, coeff_schurOddInf_eq_card_boundedSSYT,
    coeff_schurOddInf_eq_card_boundedSSYT, map_natCast]

/-- Integer cast of `(schurEvenInf ℤ μ).coeff n` equals `(schurEvenInf R μ).coeff n`. -/
theorem intCast_coeff_schurEvenInf (R : Type*) [CommRing R] (μ : YoungDiagram) (n : ℕ) :
    ((schurEvenInf ℤ μ).coeff n : R) = (schurEvenInf R μ).coeff n := by
  rw [coeff_schurEvenInf_eq_card_boundedSSYT, coeff_schurEvenInf_eq_card_boundedSSYT,
    Int.cast_natCast]

/-- Integer cast of `(schurOddInf ℤ μ).coeff n` equals `(schurOddInf R μ).coeff n`. -/
theorem intCast_coeff_schurOddInf (R : Type*) [CommRing R] (μ : YoungDiagram) (n : ℕ) :
    ((schurOddInf ℤ μ).coeff n : R) = (schurOddInf R μ).coeff n := by
  rw [coeff_schurOddInf_eq_card_boundedSSYT, coeff_schurOddInf_eq_card_boundedSSYT,
    Int.cast_natCast]

/-- Every coefficient of `schurEvenInf ℤ μ` is nonnegative. -/
theorem coeff_schurEvenInf_int_nonneg (μ : YoungDiagram) (n : ℕ) :
    0 ≤ (schurEvenInf ℤ μ).coeff n := by
  rw [coeff_schurEvenInf_eq_card_boundedSSYT]; exact Int.natCast_nonneg _

/-- Every coefficient of `schurOddInf ℤ μ` is nonnegative. -/
theorem coeff_schurOddInf_int_nonneg (μ : YoungDiagram) (n : ℕ) :
    0 ≤ (schurOddInf ℤ μ).coeff n := by
  rw [coeff_schurOddInf_eq_card_boundedSSYT]; exact Int.natCast_nonneg _

/-- Every coefficient of `schurEvenInf ℤ μ * schurOddInf ℤ μ` is nonnegative. -/
theorem coeff_schurEvenInf_mul_schurOddInf_int_nonneg (μ : YoungDiagram) (n : ℕ) :
    0 ≤ (schurEvenInf ℤ μ * schurOddInf ℤ μ).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (coeff_schurEvenInf_int_nonneg μ p.1) (coeff_schurOddInf_int_nonneg μ p.2)

private theorem card_boundedSSYT_weight_eq_zero {n c : ℕ} {w : Fin n → ℕ} {μ : YoungDiagram}
    (hw : ∀ i : Fin n, c ≤ w i) (hn : n < c * μ.card) :
    #{T : TauCeti.BoundedSSYT n μ | ∑ i : Fin n, w i * TauCeti.BoundedSSYT.weight T i = n} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro T _ hsum
  have hwT := TauCeti.BoundedSSYT.sum_weight T
  have hge : c * ∑ i : Fin n, TauCeti.BoundedSSYT.weight T i ≤
      ∑ i : Fin n, w i * TauCeti.BoundedSSYT.weight T i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hw i)
  rw [hwT] at hge; omega

/-- Divisibility `X ^ (2 * μ.card) ∣ schurEvenInf R μ`. -/
theorem X_pow_two_mul_card_dvd_schurEvenInf (R : Type*) [CommRing R] (μ : YoungDiagram) :
    PowerSeries.X ^ (2 * μ.card) ∣ schurEvenInf R μ := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [coeff_schurEvenInf_eq_card_boundedSSYT,
    card_boundedSSYT_weight_eq_zero (c := 2) (fun _ ↦ by omega) hn, Nat.cast_zero]

/-- Divisibility `X ^ μ.card ∣ schurOddInf R μ`. -/
theorem X_pow_card_dvd_schurOddInf (R : Type*) [CommRing R] (μ : YoungDiagram) :
    PowerSeries.X ^ μ.card ∣ schurOddInf R μ := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [coeff_schurOddInf_eq_card_boundedSSYT,
    card_boundedSSYT_weight_eq_zero (c := 1) (fun _ ↦ by omega) (by omega), Nat.cast_zero]

/-- Combined divisibility `X ^ (3 * μ.card) ∣ schurEvenInf R μ * schurOddInf R μ`. -/
theorem X_pow_three_mul_card_dvd_schurEvenInf_mul_schurOddInf (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    PowerSeries.X ^ (3 * μ.card) ∣ schurEvenInf R μ * schurOddInf R μ := by
  rw [show 3 * μ.card = 2 * μ.card + μ.card by omega, pow_add]
  exact mul_dvd_mul (X_pow_two_mul_card_dvd_schurEvenInf R μ) (X_pow_card_dvd_schurOddInf R μ)

/-- Vanishing of `(schurEvenInf R μ * schurOddInf R μ).coeff n` whenever `n < 3 * μ.card`. -/
theorem coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt (R : Type*) [CommRing R]
    {μ : YoungDiagram} {n : ℕ} (hn : n < 3 * μ.card) :
    (schurEvenInf R μ * schurOddInf R μ).coeff n = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (X_pow_three_mul_card_dvd_schurEvenInf_mul_schurOddInf R μ) n hn

/-! ### 4. Finite Cauchy--Binet and the Finite Rank Determinant Identity -/

private def finRevPerm (k : ℕ) : Equiv.Perm (Fin k) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private theorem det_mul_eq_sum_fin_orderEmb_rev {C : Type*} [CommRing C] {k M : ℕ}
    (A : Matrix (Fin k) (Fin M) C) (B : Matrix (Fin M) (Fin k) C) :
    (A * B).det = ∑ e : Fin k ↪o Fin M,
      (A.submatrix id (fun j ↦ e (Fin.rev j))).det *
        (B.submatrix (fun i ↦ e (Fin.rev i)) id).det := by
  rw [Matrix.det_mul_eq_sum_fin_orderEmb]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  let ρ := finRevPerm k
  have hA : A.submatrix id (fun j ↦ e (Fin.rev j)) = (A.submatrix id e).submatrix id ρ := rfl
  have hB : B.submatrix (fun i ↦ e (Fin.rev i)) id = (B.submatrix e id).submatrix ρ id := rfl
  have htr : ((A.submatrix id e).submatrix id ρ).transpose =
      (A.submatrix id e).transpose.submatrix ρ id := rfl
  rw [hA, hB, ← Matrix.det_transpose ((A.submatrix id e).submatrix id ρ), htr,
    Matrix.det_permute, Matrix.det_permute, Matrix.det_transpose]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hs | hs <;> simp [hs]

private noncomputable def truncHEvenMat (R : Type*) [CommRing R] (k L : ℕ) :
    Matrix (Fin k) (Fin (k + L + 1)) R⟦X⟧ :=
  Matrix.of fun i x ↦ hEvenSeries R (((x.1 : ℤ) - k) + i.1)

private noncomputable def truncHOddMat (R : Type*) [CommRing R] (k L : ℕ) :
    Matrix (Fin (k + L + 1)) (Fin k) R⟦X⟧ :=
  Matrix.of fun x j ↦ hOddSeries R (((x.1 : ℤ) - k) + j.1)

private def shiftedDecIndex {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1)) (j : Fin k) : ℤ :=
  ((e (Fin.rev j)).1 : ℤ) - k

private theorem strictAnti_shiftedDecIndex {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1)) :
    StrictAnti (shiftedDecIndex e) := fun _ _ hj ↦ by
  have he : (e (Fin.rev _)).1 < (e (Fin.rev _)).1 := e.strictMono (Fin.rev_lt_rev.mpr hj)
  dsimp only [shiftedDecIndex]; omega

private theorem antitone_shiftedDecIndex_add {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1)) :
    Antitone (fun j : Fin k ↦ shiftedDecIndex e j + (j.1 : ℤ)) := by
  have hstep : ∀ {a b : ℕ} (hb : b < k) (hab : a ≤ b),
      shiftedDecIndex e ⟨b, hb⟩ + (b : ℤ) ≤
        shiftedDecIndex e ⟨a, lt_of_le_of_lt hab hb⟩ + (a : ℤ) := by
    intro a b hb hab; induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have hm : m < k := Nat.lt_of_succ_lt hb
      have hdec := strictAnti_shiftedDecIndex e (show (⟨m, hm⟩ : Fin k) < ⟨m + 1, hb⟩ by
        simp [Fin.lt_def])
      have := ih hm; omega
  exact fun _ j₂ hj ↦ hstep j₂.isLt hj

private def boxRowLenFun {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1)) (j : Fin k) : ℕ :=
  (shiftedDecIndex e j + (j.1 : ℤ)).toNat

private theorem antitone_boxRowLenFun {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1))
    (he : ∀ j : Fin k, 0 ≤ shiftedDecIndex e j + (j.1 : ℤ)) :
    Antitone (boxRowLenFun e) := fun j₁ j₂ hj ↦ by
  have hle : shiftedDecIndex e j₂ + (j₂.1 : ℤ) ≤ shiftedDecIndex e j₁ + (j₁.1 : ℤ) :=
    antitone_shiftedDecIndex_add e hj
  have := he j₂; dsimp only [boxRowLenFun]; omega

private def boxDiagramOfEmb {k L : ℕ} (e : Fin k ↪o Fin (k + L + 1))
    (he : ∀ j : Fin k, 0 ≤ shiftedDecIndex e j + (j.1 : ℤ)) : YoungDiagram.BoxDiagram k L :=
  ⟨YoungDiagram.ofRowLensFin (boxRowLenFun e) (antitone_boxRowLenFun e he),
    YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]; exact Nat.zero_le L
      · have hrow := YoungDiagram.rowLen_ofRowLensFin (boxRowLenFun e)
          (antitone_boxRowLenFun e he) ⟨0, hk⟩
        have hhi : (e (Fin.rev ⟨0, hk⟩)).1 < k + L + 1 := (e _).isLt
        change (YoungDiagram.ofRowLensFin _ _).rowLen (⟨0, hk⟩ : Fin k).1 ≤ L
        rw [hrow]; dsimp only [boxRowLenFun, shiftedDecIndex]; omega⟩⟩

private def embBoxFun {k L : ℕ} (μ : YoungDiagram.BoxDiagram k L) (i : Fin k) : Fin (k + L + 1) :=
  ⟨((μ.1.rowLen (Fin.rev i) : ℤ) - ((Fin.rev i).1 : ℤ) + k).toNat, by
    have hle : μ.1.rowLen (Fin.rev i) ≤ L :=
      (μ.1.rowLen_anti 0 _ (Nat.zero_le _)).trans (μ.rowLen_le 0)
    have := (Fin.rev i).isLt; omega⟩

private theorem strictMono_embBoxFun {k L : ℕ} (μ : YoungDiagram.BoxDiagram k L) :
    StrictMono (embBoxFun μ) := fun i₁ i₂ hi ↦ by
  have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hi
  have := μ.1.rowLen_anti _ _ hrev.le
  have := (Fin.rev i₁).isLt; have := (Fin.rev i₂).isLt
  rw [Fin.lt_def]; dsimp only [embBoxFun]; omega

private def embOfBoxDiagram {k L : ℕ} (μ : YoungDiagram.BoxDiagram k L) :
    Fin k ↪o Fin (k + L + 1) :=
  OrderEmbedding.ofStrictMono (embBoxFun μ) (strictMono_embBoxFun μ)

private theorem embOfBoxDiagram_val {k L : ℕ} (μ : YoungDiagram.BoxDiagram k L) (i : Fin k) :
    (embOfBoxDiagram μ i).1 = ((μ.1.rowLen (Fin.rev i) : ℤ) - ((Fin.rev i).1 : ℤ) + k).toNat := rfl

private theorem det_truncHEvenMat_mul_truncHOddMat (R : Type*) [CommRing R] (k L : ℕ) :
    (truncHEvenMat R k L * truncHOddMat R k L).det =
      ∑ μ : YoungDiagram.BoxDiagram k L, schurEvenInf R μ.1 * schurOddInf R μ.1 := by
  classical
  rw [det_mul_eq_sum_fin_orderEmb_rev]
  let P (e : Fin k ↪o Fin (k + L + 1)) : Prop := ∀ j : Fin k, 0 ≤ shiftedDecIndex e j + (j.1 : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ P e),
      ((truncHEvenMat R k L).submatrix id (fun j ↦ e (Fin.rev j))).det *
        ((truncHOddMat R k L).submatrix (fun i ↦ e (Fin.rev i)) id).det = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hnot : ¬ ∀ j : Fin k, 0 ≤ shiftedDecIndex e j + (j.1 : ℤ) := (Finset.mem_filter.mp he).2
    push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    let jLast : Fin k := ⟨k - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) j₀.isLt) Nat.one_pos⟩
    have hjle : j₀ ≤ jLast := by rw [Fin.le_def]; dsimp [jLast]; omega
    have hlast : shiftedDecIndex e jLast + (jLast.1 : ℤ) < 0 :=
      lt_of_le_of_lt (antitone_shiftedDecIndex_add e hjle) hj₀
    have hcol : ((truncHEvenMat R k L).submatrix id (fun j ↦ e (Fin.rev j))).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero jLast fun i ↦ ?_
      change hEvenSeries R (shiftedDecIndex e jLast + (i.1 : ℤ)) = 0
      have : i.1 ≤ jLast.1 := by dsimp [jLast]; omega
      exact hEvenSeries_of_neg R (by omega)
    rw [hcol, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun e he ↦ boxDiagramOfEmb e (Finset.mem_filter.mp he).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro e₁ he₁ e₂ he₂ hEq; ext i
    have hr := congrArg (fun ν : YoungDiagram.BoxDiagram k L ↦ ν.1.rowLen (Fin.rev i)) hEq
    dsimp only [boxDiagramOfEmb] at hr
    rw [YoungDiagram.rowLen_ofRowLensFin, YoungDiagram.rowLen_ofRowLensFin] at hr
    have h1 := (Finset.mem_filter.mp he₁).2 (Fin.rev i)
    have h2 := (Finset.mem_filter.mp he₂).2 (Fin.rev i)
    dsimp only [boxRowLenFun, shiftedDecIndex] at hr h1 h2
    rw [Fin.rev_rev] at hr h1 h2; omega
  · intro μ _
    have hP : P (embOfBoxDiagram μ) := fun j ↦ by
      dsimp only [P, shiftedDecIndex]
      rw [embOfBoxDiagram_val, Fin.rev_rev]; have := j.isLt; omega
    refine ⟨embOfBoxDiagram μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
    apply Subtype.ext; apply YoungDiagram.rowLen_injective; ext i; dsimp only [boxDiagramOfEmb]
    by_cases hi : i < k
    · change (YoungDiagram.ofRowLensFin _ _).rowLen (⟨i, hi⟩ : Fin k).1 = μ.1.rowLen i
      rw [YoungDiagram.rowLen_ofRowLensFin]; dsimp only [boxRowLenFun, shiftedDecIndex]
      rw [embOfBoxDiagram_val, Fin.rev_rev]; dsimp only; omega
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (not_lt.mp hi))]
  · intro e he
    set μ := boxDiagramOfEmb e (Finset.mem_filter.mp he).2
    have hrow : ∀ j : Fin k, ((μ.1.rowLen j : ℤ) - (j : ℕ)) = shiftedDecIndex e j := fun j ↦ by
      dsimp only [μ, boxDiagramOfEmb]; rw [YoungDiagram.rowLen_ofRowLensFin]
      have := (Finset.mem_filter.mp he).2 j; dsimp only [boxRowLenFun]; omega
    have h1 : ((truncHEvenMat R k L).submatrix id (fun j ↦ e (Fin.rev j))).det =
        schurEvenInf R μ.1 := by
      rw [schurEvenInf_eq_det_hEvenSeries R μ.1 μ.colLen_zero_le, ← Matrix.det_transpose]
      congr 1; apply Matrix.ext; intro i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, truncHEvenMat,
        Matrix.of_apply]
      congr 1; have := hrow i; dsimp only [shiftedDecIndex] at this; omega
    have h2 : ((truncHOddMat R k L).submatrix (fun i ↦ e (Fin.rev i)) id).det =
        schurOddInf R μ.1 := by
      rw [schurOddInf_eq_det_hOddSeries R μ.1 μ.colLen_zero_le]
      congr 1; apply Matrix.ext; intro i j
      simp only [Matrix.submatrix_apply, id_eq, truncHOddMat, Matrix.of_apply]
      congr 1; have := hrow i; dsimp only [shiftedDecIndex] at this; omega
    rw [h1, h2]

/-- Modulo `X ^ (L + 1)`, `(Matrix.toeplitz k (pairingRankSeries R)).det` agrees with the sum of
`schurEvenInf R μ * schurOddInf R μ` over `YoungDiagram.BoxDiagram k L`. -/
theorem X_pow_dvd_det_toeplitz_sub_sum_boxDiagram (R : Type*) [CommRing R] (k L : ℕ) :
    PowerSeries.X ^ (L + 1) ∣ (Matrix.toeplitz k (pairingRankSeries R)).det -
      ∑ μ : YoungDiagram.BoxDiagram k L, schurEvenInf R μ.1 * schurOddInf R μ.1 := by
  rw [← det_truncHEvenMat_mul_truncHOddMat]
  refine dvd_det_sub_det (C := R⟦X⟧) fun i j ↦ ?_
  rw [Matrix.toeplitz_apply, Matrix.mul_apply]
  have hsum : ∑ x : Fin (k + L + 1), truncHEvenMat R k L i x * truncHOddMat R k L x j =
      ∑ r ∈ Finset.Icc (-(k : ℤ)) (L : ℤ), hEvenSeries R (r + i) * hOddSeries R (r + j) := by
    refine Finset.sum_bij (fun (x : Fin (k + L + 1)) _ ↦ (x.1 : ℤ) - k) ?_ ?_ ?_ ?_
    · intro x _; rw [Finset.mem_Icc]; have := x.isLt; omega
    · intro _ _ _ _ h; exact Fin.ext (by omega)
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨⟨(r + k).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hsum]; exact X_pow_dvd_pairingRankSeries_sub_sum_Icc R (le_of_lt i.isLt)

/-- Box-diagram formula for `((Matrix.toeplitz k (pairingRankSeries R)).det).coeff n`. -/
theorem coeff_det_toeplitz_eq_sum_boxDiagram (R : Type*) [CommRing R] (k n : ℕ) :
    ((Matrix.toeplitz k (pairingRankSeries R)).det).coeff n =
      ∑ μ : YoungDiagram.BoxDiagram k n, (schurEvenInf R μ.1 * schurOddInf R μ.1).coeff n := by
  rw [coeff_eq_of_X_pow_dvd_sub' (X_pow_dvd_det_toeplitz_sub_sum_boxDiagram R k n) le_rfl, map_sum]

private theorem rowLen_zero_le_card' (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rcases eq_or_ne μ ⊥ with rfl | hne
  · simp
  · rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr
      (Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne)))

/-- **Finite Toeplitz Determinant Identity (coefficient form)**: for every `k n : ℕ` and
commutative ring `R`, `[q^n] det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` equals the sum over partitions `μ`
of `m ≤ n / 3` with at most `k` parts of `[q^n] (s_μ(q^2, q^4, …) s_μ(q, q^3, …))`. -/
theorem finite_rank_determinant_coeff (R : Type*) [CommRing R] (k n : ℕ) :
    ((Matrix.toeplitz k (pairingRankSeries R)).det).coeff n =
      ∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition,
        if μ.parts.card ≤ k then
          (schurEvenInf R (YoungDiagram.ofPartition μ) *
            schurOddInf R (YoungDiagram.ofPartition μ)).coeff n
        else 0 := by
  classical
  rw [coeff_det_toeplitz_eq_sum_boxDiagram, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun μ : YoungDiagram.BoxDiagram k n ↦ μ.1.card ≤ n / 3)]
  have htail : ∑ μ ∈ Finset.univ.filter (fun μ : YoungDiagram.BoxDiagram k n ↦ ¬ μ.1.card ≤ n / 3),
      (schurEvenInf R μ.1 * schurOddInf R μ.1).coeff n = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt R
      (by have := not_le.mp (Finset.mem_filter.mp hμ).2; omega)
  rw [htail, add_zero, ← Finset.sum_fiberwise_of_maps_to
    (g := fun μ : YoungDiagram.BoxDiagram k n ↦ μ.1.card) (t := Finset.range (n / 3 + 1))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (μ : m.Partition) hμ ↦ ⟨YoungDiagram.ofPartition μ,
        YoungDiagram.fitsInBox_iff.mpr ⟨by
          rw [YoungDiagram.colLen_zero_ofPartition]; exact (Finset.mem_filter.mp hμ).2,
          (rowLen_zero_le_card' _).trans (by rw [YoungDiagram.card_ofPartition]; omega)⟩⟩)
      ?_ ?_ ?_ ?_
    · intro μ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.card_ofPartition]
      exact ⟨by omega, trivial⟩
    · intro _ _ _ _ h; exact YoungDiagram.ofPartition_injective (congrArg Subtype.val h)
    · intro ν hν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
      refine ⟨ν.1.toPartition hν.2, ?_, Subtype.ext (YoungDiagram.ofPartition_toPartition hν.2)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
      exact ν.colLen_zero_le
    · intro _ _; rfl
  · intro _ hμ; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hμ).2)

/-- Specialization of `finite_rank_determinant_coeff` when `n / 3 ≤ k`. -/
theorem finite_rank_determinant_coeff_of_div_le (R : Type*) [CommRing R] {k n : ℕ}
    (hk : n / 3 ≤ k) :
    ((Matrix.toeplitz k (pairingRankSeries R)).det).coeff n =
      ∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition,
        (schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ)).coeff n := by
  rw [finite_rank_determinant_coeff]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcard : μ.parts.card ≤ m := by
    have := μ.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ μ.parts_pos hx
    rwa [μ.parts_sum, smul_eq_mul, mul_one] at this
  have hle : μ.parts.card ≤ k := by rw [Finset.mem_range] at hm; omega
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]

@[simp] theorem map_det_toeplitz_pairingRankSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ ((Matrix.toeplitz k (pairingRankSeries R)).det) =
      (Matrix.toeplitz k (pairingRankSeries S)).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp

/-- Every coefficient of `(Matrix.toeplitz k (pairingRankSeries ℤ)).det` is nonnegative. -/
theorem coeff_det_toeplitz_pairingRankSeries_int_nonneg (k n : ℕ) :
    0 ≤ ((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n := by
  rw [finite_rank_determinant_coeff]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs
  · exact coeff_schurEvenInf_mul_schurOddInf_int_nonneg _ n
  · exact le_rfl

/-- Coefficientwise monotonicity of `(Matrix.toeplitz k (pairingRankSeries ℤ)).det` in `k`. -/
theorem coeff_det_toeplitz_pairingRankSeries_int_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    ((Matrix.toeplitz k₁ (pairingRankSeries ℤ)).det).coeff n ≤
      ((Matrix.toeplitz k₂ (pairingRankSeries ℤ)).det).coeff n := by
  rw [finite_rank_determinant_coeff, finite_rank_determinant_coeff]
  refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (h1.trans hk))
  · exact coeff_schurEvenInf_mul_schurOddInf_int_nonneg _ n
  · exact le_rfl

/-- **Finite Toeplitz Determinant Identity (`HasSum` form)**: in `PowerSeries.WithPiTopology`,
`det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` is the formal sum of `s_μ(q^2, q^4, …) s_μ(q, q^3, …)` over all
partitions `μ` with at most `k` parts. -/
theorem finite_rank_determinant_hasSum (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum (fun μ : (Σ m : ℕ, {μ : m.Partition // μ.parts.card ≤ k}) ↦
      schurEvenInf R (YoungDiagram.ofPartition μ.2.1) *
        schurOddInf R (YoungDiagram.ofPartition μ.2.1))
      ((Matrix.toeplitz k (pairingRankSeries R)).det) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  let S : Finset (Σ m : ℕ, {μ : m.Partition // μ.parts.card ≤ k}) :=
    (Finset.range (n / 3 + 1)).sigma fun _ ↦ Finset.univ
  have hsupp : ∀ μ ∉ S, (schurEvenInf R (YoungDiagram.ofPartition μ.2.1) *
      schurOddInf R (YoungDiagram.ofPartition μ.2.1)).coeff n = 0 := by
    rintro ⟨m, μ⟩ hnot
    have hm : ¬ m < n / 3 + 1 := fun h ↦
      hnot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
    apply coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt R
    dsimp only; rw [YoungDiagram.card_ofPartition]; omega
  rw [finite_rank_determinant_coeff]
  have hsum : ∑ x ∈ S, (schurEvenInf R (YoungDiagram.ofPartition x.2.1) *
      schurOddInf R (YoungDiagram.ofPartition x.2.1)).coeff n =
      ∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition,
        if μ.parts.card ≤ k then
          (schurEvenInf R (YoungDiagram.ofPartition μ) *
            schurOddInf R (YoungDiagram.ofPartition μ)).coeff n
        else 0 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun μ hμ ↦ ⟨⟨μ, (Finset.mem_filter.mp hμ).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- **Finite Toeplitz Determinant Identity (`tsum` form)**: in `PowerSeries.WithPiTopology` over
any Hausdorff commutative ring `R`, `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` equals
`∑' μ, s_μ(q^2, q^4, …) s_μ(q, q^3, …)` over partitions with `μ.parts.card ≤ k`. -/
theorem finite_rank_determinant_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) : (Matrix.toeplitz k (pairingRankSeries R)).det =
      ∑' μ : (Σ m : ℕ, {μ : m.Partition // μ.parts.card ≤ k}),
        schurEvenInf R (YoungDiagram.ofPartition μ.2.1) *
          schurOddInf R (YoungDiagram.ofPartition μ.2.1) :=
  (finite_rank_determinant_hasSum R k).tsum_eq.symm

end Papers.arxiv_2608_22291
