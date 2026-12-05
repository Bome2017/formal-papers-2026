module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.DyckStatistics
public import PaperLib.Combinatorics.Enumerative.Narayana
public import PaperLib.Combinatorics.Enumerative.Motzkin
import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Dyck-Path Joint Generating Function and Narayana, Return, and Motzkin Marginals

This module formalizes the generating-function proof of Kirkpatrick–Onyeze Theorem 4.1.4,
Deutsch Eq. (6.20), and all marginal identities for Dyck paths from Section 4 of Jean-Luc Baril,
José L. Ramírez, and Samuel Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path
Bijections* (`arXiv:2609.30097`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2609_30097.card_dyckWord_filter_peaks_returns_pot`: Kirkpatrick–Onyeze
  Theorem 4.1.4 counting Dyck paths of semilength $\ell \ge 1$ by peaks, returns, and potential
  levels (`dyckRefinedR ℓ k j e`).
- `Papers.arxiv_2609_30097.sum_dyckRefinedR_eq_dyckJointR`,
  `Papers.arxiv_2609_30097.card_dyckWord_filter_peaks_returns`: Deutsch Eq. (6.20) joint
  peak–return enumeration (`dyckJointR ℓ k j`).
- `Papers.arxiv_2609_30097.sum_dyckJointR_right_eq_narayana`,
  `Papers.arxiv_2609_30097.card_dyckWord_filter_peaks`: Narayana marginal (`Nat.narayanaNumber`).
- `Papers.arxiv_2609_30097.sum_dyckJointR_left_eq_dyckReturnB`,
  `Papers.arxiv_2609_30097.card_dyckWord_filter_returns`: return-count marginal (`dyckReturnB`).
- `Papers.arxiv_2609_30097.sum_dyckRefinedR_eq_choose_mul_motzkin`,
  `Papers.arxiv_2609_30097.card_dyckWord_filter_pot`: Donaghey–Shapiro Motzkin marginal
  $\binom{\ell - 1}{e} M_{\ell - e - 1}$.

## Source correspondence
- `main-2.tex`:
  - Section 4.1 (`lines 1855–1891`): `card_dyckWord_filter_peaks_returns`,
    `sum_dyckJointR_right_eq_narayana`, `card_dyckWord_filter_peaks`,
    `sum_dyckJointR_left_eq_dyckReturnB`, `card_dyckWord_filter_returns`.
  - Section 4.2 (`lines 2023–2063`): `card_dyckWord_filter_peaks_returns_pot`,
    `sum_dyckRefinedR_eq_dyckJointR`, `sum_dyckRefinedR_eq_choose_mul_motzkin`,
    `card_dyckWord_filter_pot`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30097

open scoped PowerSeries

section JointGeneratingFunction

private abbrev BivPoly := MvPolynomial (Fin 2) ℤ

private noncomputable def dyckWeight (p : DyckWord) : BivPoly :=
  MvPolynomial.X 0 ^ dyckPeaks p * MvPolynomial.X 1 ^ dyckPot p

private lemma dyckWeight_zero : dyckWeight 0 = 1 := by simp [dyckWeight]

private lemma dyckWeight_add (p q : DyckWord) :
    dyckWeight (p + q) = dyckWeight p * dyckWeight q := by
  simp only [dyckWeight, dyckPeaks_add, dyckPot_add, pow_add]; ring

private lemma dyckWeight_nest (q : DyckWord) :
    dyckWeight q.nest =
      (if q = 0 then MvPolynomial.X 0 else if IsPrimitiveDyck q then MvPolynomial.X 1 else 1) *
        dyckWeight q := by
  have hpk : dyckPeaks q.nest = dyckPeaks q + if q = 0 then 1 else 0 := by
    simpa using dyckPeaks_nest_add q 0
  have hpot : dyckPot q.nest = dyckPot q + if IsPrimitiveDyck q then 1 else 0 := by
    simpa using dyckPot_nest_add q 0
  by_cases hq0 : q = 0
  · have hpk0 : dyckPeaks (0 : DyckWord).nest = 1 := by simpa using dyckPeaks_nest_add 0 0
    have hpot0 : dyckPot (0 : DyckWord).nest = 0 := by
      simpa [isPrimitiveDyck_def] using dyckPot_nest_add 0 0
    rw [hq0, ite_eq_left rfl]; simp [dyckWeight, hpk0, hpot0]
  · rw [ite_eq_right hq0]
    by_cases hprim : IsPrimitiveDyck q
    · simp [dyckWeight, hpk, hpot, hq0, hprim, pow_add]; ring
    · simp [dyckWeight, hpk, hpot, hq0, hprim]

private lemma finsupp_fin2_eq_iff (a b c d : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 c + Finsupp.single 1 d ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h

private lemma coeff_X_pow_mul_C_fin2 (i j k e : ℕ) (c : ℤ) :
    (MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.C c).coeff
        (Finsupp.single 0 k + Finsupp.single 1 e) =
      if i = k ∧ j = e then c else 0 := by
  have hmono : MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.C c =
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
    rw [MvPolynomial.monomial_fin_two]; simp; ring
  rw [hmono, MvPolynomial.coeff_monomial]
  by_cases h : i = k ∧ j = e
  · rw [ite_eq_left ((finsupp_fin2_eq_iff i j k e).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h ((finsupp_fin2_eq_iff i j k e).mp h')), ite_eq_right h]

private lemma coeff_dyckWeight (p : DyckWord) (k e : ℕ) :
    (dyckWeight p).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 e) =
      if dyckPeaks p = k ∧ dyckPot p = e then 1 else 0 := by
  simpa [dyckWeight] using coeff_X_pow_mul_C_fin2 (dyckPeaks p) (dyckPot p) k e 1

private noncomputable def dyckCombSeries : BivPoly⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : { p : DyckWord // p.semilength = n }, dyckWeight p.1

private noncomputable def primCombSeries : BivPoly⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ (Finset.univ : Finset { p : DyckWord // p.semilength = n }).filter
      (fun p ↦ IsPrimitiveDyck p.1), dyckWeight p.1

private lemma invOfUnit_one_sub_X {A : Type*} [CommRing A] :
    PowerSeries.invOfUnit (1 - PowerSeries.X : A⟦X⟧) 1 = PowerSeries.mk 1 := by
  have hmk : (1 - PowerSeries.X : A⟦X⟧) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one A
  have hinv : PowerSeries.invOfUnit (1 - PowerSeries.X : A⟦X⟧) 1 * (1 - PowerSeries.X) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  calc PowerSeries.invOfUnit (1 - PowerSeries.X : A⟦X⟧) 1
      = PowerSeries.invOfUnit (1 - PowerSeries.X : A⟦X⟧) 1 *
          ((1 - PowerSeries.X) * PowerSeries.mk 1) := by rw [hmk, mul_one]
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.X : A⟦X⟧) 1 * (1 - PowerSeries.X)) *
          PowerSeries.mk 1 := by ring
    _ = PowerSeries.mk 1 := by rw [hinv, one_mul]

private noncomputable def dyckPhi : BivPoly⟦X⟧ :=
  PowerSeries.C (MvPolynomial.X 0) +
    PowerSeries.X * (PowerSeries.C (MvPolynomial.X 1) +
      PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)

private lemma constantCoeff_primCombSeries :
    PowerSeries.constantCoeff primCombSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, primCombSeries, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact absurd ((dyckWord_semilength_eq_zero_iff p.1).mp p.2) hp.2.1

private def firstReturnSubtypeEquiv (n : ℕ) :
    { p : DyckWord // p.semilength = n + 1 } ≃
      Σ ij : { ij : ℕ × ℕ // ij ∈ Finset.antidiagonal (n + 1) },
        { q : { q : DyckWord // q.semilength = ij.1.1 } // IsPrimitiveDyck q.1 } ×
          { r : DyckWord // r.semilength = ij.1.2 } where
  toFun p :=
    have hp0 : p.1 ≠ 0 := fun h ↦ by have := p.2; simp [h] at this
    have hsemi := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
    ⟨⟨(p.1.insidePart.nest.semilength, p.1.outsidePart.semilength),
        Finset.mem_antidiagonal.mpr (by rw [DyckWord.semilength_nest]; omega)⟩,
      ⟨⟨p.1.insidePart.nest, rfl⟩, (isPrimitiveDyck_iff_exists_nest _).mpr ⟨_, rfl⟩⟩,
      ⟨p.1.outsidePart, rfl⟩⟩
  invFun x :=
    have hij := Finset.mem_antidiagonal.mp x.1.2
    ⟨x.2.1.1.1 + x.2.2.1, by rw [DyckWord.semilength_add, x.2.1.1.2, x.2.2.2, hij]⟩
  left_inv p := Subtype.ext (DyckWord.nest_insidePart_add_outsidePart (fun h ↦ by
    have := p.2; simp [h] at this))
  right_inv x := by
    rcases x with ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨q, hq⟩, hprim⟩, ⟨r, hr⟩⟩
    obtain ⟨σ, rfl⟩ := (isPrimitiveDyck_iff_exists_nest q).mp hprim
    have hsemi1 : (σ.nest + r).insidePart.nest.semilength = i := by
      simp [DyckWord.insidePart_add DyckWord.nest_ne_zero, hq]
    have hsemi2 : (σ.nest + r).outsidePart.semilength = j := by
      simp [DyckWord.outsidePart_add DyckWord.nest_ne_zero, hr]
    refine Sigma.ext (Subtype.ext (Prod.ext hsemi1 hsemi2)) ?_
    refine heq_of_eqRec_eq (by subst hsemi1; subst hsemi2; rfl) ?_
    cases hsemi1; cases hsemi2
    exact Prod.ext
      (Subtype.ext (Subtype.ext (by simp [DyckWord.insidePart_add DyckWord.nest_ne_zero])))
      (Subtype.ext (by simp [DyckWord.outsidePart_add DyckWord.nest_ne_zero]))

private lemma sum_firstReturn_filter (n : ℕ) (P : DyckWord → Prop) [DecidablePred P]
    (PL PR : DyckWord → Prop) [DecidablePred PL] [DecidablePred PR]
    (hP : ∀ q r : DyckWord, IsPrimitiveDyck q → (P (q + r) ↔ PL q ∧ PR r))
    (f : DyckWord → BivPoly) (hf : ∀ q r : DyckWord, f (q + r) = f q * f r) :
    (∑ p ∈ (Finset.univ : Finset { p : DyckWord // p.semilength = n + 1 }).filter
        (fun p ↦ P p.1), f p.1) =
      ∑ ij ∈ Finset.antidiagonal (n + 1),
        (∑ q ∈ (Finset.univ : Finset { q : DyckWord // q.semilength = ij.1 }).filter
          (fun q ↦ IsPrimitiveDyck q.1 ∧ PL q.1), f q.1) *
        (∑ r ∈ (Finset.univ : Finset { r : DyckWord // r.semilength = ij.2 }).filter
          (fun r ↦ PR r.1), f r.1) := by
  classical
  have hinv : ∀ p : { p : DyckWord // p.semilength = n + 1 },
      (firstReturnSubtypeEquiv n p).2.1.1.1 + (firstReturnSubtypeEquiv n p).2.2.1 = p.1 :=
    fun p ↦ DyckWord.nest_insidePart_add_outsidePart (fun h ↦ by have := p.2; simp [h] at this)
  rw [Finset.sum_filter, Fintype.sum_equiv (firstReturnSubtypeEquiv n)
      (fun p ↦ if P p.1 then f p.1 else 0)
      (fun x ↦ if P (x.2.1.1.1 + x.2.2.1) then f (x.2.1.1.1 + x.2.2.1) else 0)
      (fun p ↦ by rw [hinv p]),
    Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (Finset.antidiagonal (n + 1))]
  refine Fintype.sum_congr _ _ fun ij ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : (∑ q : { q : { q : DyckWord // q.semilength = ij.1.1 } // IsPrimitiveDyck q.1 },
        ∑ r : { r : DyckWord // r.semilength = ij.1.2 },
          if P (q.1.1 + r.1) then f (q.1.1 + r.1) else 0) =
      (∑ q : { q : { q : DyckWord // q.semilength = ij.1.1 } // IsPrimitiveDyck q.1 },
        if PL q.1.1 then f q.1.1 else 0) *
      (∑ r : { r : DyckWord // r.semilength = ij.1.2 }, if PR r.1 then f r.1 else 0) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff := hP q.1.1 r.1 q.2; rw [hf q.1.1 r.1]
    by_cases hPL : PL q.1.1 <;> by_cases hPR : PR r.1
    · rw [ite_eq_left (hiff.mpr ⟨hPL, hPR⟩), ite_eq_left hPL, ite_eq_left hPR]
    · rw [ite_eq_right (fun hp ↦ hPR (hiff.mp hp).2), ite_eq_right hPR, mul_zero]
    · rw [ite_eq_right (fun hp ↦ hPL (hiff.mp hp).1), ite_eq_right hPL, zero_mul]
    · rw [ite_eq_right (fun hp ↦ hPL (hiff.mp hp).1), ite_eq_right hPL, zero_mul]
  have hQ : (∑ q : { q : { q : DyckWord // q.semilength = ij.1.1 } // IsPrimitiveDyck q.1 },
        if PL q.1.1 then f q.1.1 else 0) =
      ∑ q ∈ (Finset.univ : Finset { q : DyckWord // q.semilength = ij.1.1 }).filter
        (fun q ↦ IsPrimitiveDyck q.1 ∧ PL q.1), f q.1 := by
    have hsub : (∑ q : { q : { q : DyckWord // q.semilength = ij.1.1 } // IsPrimitiveDyck q.1 },
          if PL q.1.1 then f q.1.1 else 0) =
        ∑ q ∈ (Finset.univ : Finset { q : DyckWord // q.semilength = ij.1.1 }).filter
          (fun q ↦ IsPrimitiveDyck q.1), if PL q.1 then f q.1 else 0 :=
      Finset.sum_bij (fun q _ ↦ q.1)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub, ← Finset.sum_filter, Finset.filter_filter]
  rw [hterm, hQ, ← Finset.sum_filter]

private lemma dyckCombSeries_eq : dyckCombSeries = 1 + primCombSeries * dyckCombSeries := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    have h0 : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }) =
        {⟨0, DyckWord.semilength_zero⟩} := by
      ext ⟨p, hp⟩; simp [(dyckWord_semilength_eq_zero_iff p).mp hp]
    simp [dyckCombSeries, h0, dyckWeight_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_primCombSeries]
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_mul]
    simpa [dyckCombSeries, primCombSeries] using
      sum_firstReturn_filter m (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ True)
        (fun _ _ _ ↦ by simp) dyckWeight dyckWeight_add

private lemma coeff_primCombSeries_pow (n j : ℕ) :
    PowerSeries.coeff n (primCombSeries ^ j) =
      ∑ p ∈ (Finset.univ : Finset { p : DyckWord // p.semilength = n }).filter
        (fun p ↦ dyckReturns p.1 = j), dyckWeight p.1 := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases n with
    | zero =>
      have h0 : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }).filter
          (fun p ↦ dyckReturns p.1 = 0) = {⟨0, DyckWord.semilength_zero⟩} := by
        ext ⟨p, hp⟩; simp [(dyckWord_semilength_eq_zero_iff p).mp hp]
      simp [h0, dyckWeight_zero]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), eq_comm]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hne : p.1 ≠ 0 := fun h ↦ by have := p.2; simp [h] at this
      have hpos := one_le_dyckReturns_of_ne_zero hne; omega
  | succ j ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    cases n with
    | zero =>
      have hP0 : PowerSeries.coeff 0 primCombSeries = 0 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using constantCoeff_primCombSeries
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hP0, zero_mul, eq_comm]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      simp [(dyckWord_semilength_eq_zero_iff p.1).mp p.2] at hp
    | succ m =>
      have hP : ∀ q r : DyckWord, IsPrimitiveDyck q →
          (dyckReturns (q + r) = j + 1 ↔ True ∧ dyckReturns r = j) := fun q r hq ↦ by
        rw [dyckReturns_add, hq.2]; simp only [true_and]; omega
      rw [sum_firstReturn_filter m (fun p ↦ dyckReturns p = j + 1) (fun _ ↦ True)
        (fun r ↦ dyckReturns r = j) hP dyckWeight dyckWeight_add]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      have h1 : PowerSeries.coeff ij.1 primCombSeries =
          ∑ q ∈ (Finset.univ : Finset { q : DyckWord // q.semilength = ij.1 }).filter
            (fun q ↦ IsPrimitiveDyck q.1 ∧ True), dyckWeight q.1 := by
        rw [primCombSeries, PowerSeries.coeff_mk]; congr 1; ext q; simp
      rw [h1, ih ij.2]

private lemma primCombSeries_eq_implicitTreeSeries :
    primCombSeries = PowerSeries.implicitTreeSeries dyckPhi := by
  have hD_inv : (1 - primCombSeries) * dyckCombSeries = 1 := by
    linear_combination dyckCombSeries_eq
  have hP_subst : PowerSeries.HasSubst primCombSeries :=
    .of_constantCoeff_zero' constantCoeff_primCombSeries
  have hinv_subst :
      (PowerSeries.invOfUnit (1 - PowerSeries.X : BivPoly⟦X⟧) 1).subst primCombSeries =
        dyckCombSeries := by
    have h1 := congrArg (PowerSeries.substAlgHom hP_subst)
      (PowerSeries.mul_invOfUnit (1 - PowerSeries.X : BivPoly⟦X⟧) 1 (by simp))
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hP_subst] at h1
    calc (PowerSeries.invOfUnit (1 - PowerSeries.X : BivPoly⟦X⟧) 1).subst primCombSeries
        = (dyckCombSeries * (1 - primCombSeries)) *
            (PowerSeries.invOfUnit (1 - PowerSeries.X : BivPoly⟦X⟧) 1).subst primCombSeries := by
          rw [mul_comm dyckCombSeries, hD_inv, one_mul]
      _ = dyckCombSeries * ((1 - primCombSeries) *
            (PowerSeries.invOfUnit (1 - PowerSeries.X : BivPoly⟦X⟧) 1).subst primCombSeries) := by
          ring
      _ = dyckCombSeries := by rw [h1, mul_one]
  have hphi_subst : dyckPhi.subst primCombSeries =
      PowerSeries.C (MvPolynomial.X 0) + PowerSeries.C (MvPolynomial.X 1) * primCombSeries +
        (dyckCombSeries - 1 - primCombSeries) := by
    have h1 : dyckPhi.subst primCombSeries =
        PowerSeries.C (MvPolynomial.X 0) + primCombSeries *
          (PowerSeries.C (MvPolynomial.X 1) + primCombSeries * dyckCombSeries) := by
      rw [dyckPhi, ← PowerSeries.coe_substAlgHom hP_subst, map_add, map_mul, map_add, map_mul,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_C, ← PowerSeries.C_apply,
        PowerSeries.subst_C, ← PowerSeries.C_apply, PowerSeries.subst_X hP_subst, hinv_subst]
    have hPD : primCombSeries * dyckCombSeries = dyckCombSeries - 1 := by
      linear_combination -dyckCombSeries_eq
    rw [h1, hPD, mul_add, mul_sub, mul_one, hPD]; ring
  refine (PowerSeries.eq_implicitTreeSeries_iff dyckPhi).mpr ⟨constantCoeff_primCombSeries, ?_⟩
  rw [hphi_subst]; apply PowerSeries.ext; intro m
  rcases m with _ | _ | n
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_primCombSeries]
  · have hP0 : PowerSeries.coeff 0 primCombSeries = 0 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using constantCoeff_primCombSeries
    have hD0 : PowerSeries.coeff 0 dyckCombSeries = 1 := by
      have h0 : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }) =
          {⟨0, DyckWord.semilength_zero⟩} := by
        ext ⟨p, hp⟩; simp [(dyckWord_semilength_eq_zero_iff p).mp hp]
      simp [dyckCombSeries, h0, dyckWeight_zero]
    have h1 : (Finset.univ : Finset { p : DyckWord // p.semilength = 1 }).filter
        (fun p ↦ IsPrimitiveDyck p.1) = {⟨(0 : DyckWord).nest, rfl⟩} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hprim ↦ ?_, fun hp ↦ hp ▸ (isPrimitiveDyck_iff_exists_nest _).mpr ⟨0, rfl⟩⟩
      obtain ⟨σ, hσ⟩ := (isPrimitiveDyck_iff_exists_nest p.1).mp hprim
      have hlen := p.2; rw [hσ, DyckWord.semilength_nest] at hlen
      exact Subtype.ext (by rw [hσ, (dyckWord_semilength_eq_zero_iff σ).mp (by omega)])
    rw [PowerSeries.coeff_succ_X_mul, map_add, map_add, map_sub, map_sub,
      PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply dyckCombSeries, hD0,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply primCombSeries, hP0]
    simp [primCombSeries, h1, dyckWeight_nest, dyckWeight_zero]
  · rw [PowerSeries.coeff_succ_X_mul, map_add, map_add, map_sub, map_sub,
      PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero]
    let eNest : { q : DyckWord // q.semilength = n + 1 } ≃
        { p : { p : DyckWord // p.semilength = n + 2 } // IsPrimitiveDyck p.1 } :=
      { toFun := fun q ↦ ⟨⟨q.1.nest, by simp [q.2]⟩,
          (isPrimitiveDyck_iff_exists_nest _).mpr ⟨_, rfl⟩⟩
        invFun := fun p ↦ ⟨p.1.1.insidePart, by
          obtain ⟨σ, hσ⟩ := (isPrimitiveDyck_iff_exists_nest p.1.1).mp p.2
          have hlen := p.1.2; rw [hσ, DyckWord.semilength_nest] at hlen
          simpa [hσ] using hlen⟩
        left_inv := fun q ↦ Subtype.ext DyckWord.insidePart_nest
        right_inv := fun p ↦ by
          obtain ⟨σ, hσ⟩ := (isPrimitiveDyck_iff_exists_nest p.1.1).mp p.2
          exact Subtype.ext (Subtype.ext (by simp [hσ])) }
    have hbij : (∑ p ∈ (Finset.univ : Finset { p : DyckWord // p.semilength = n + 2 }).filter
          (fun p ↦ IsPrimitiveDyck p.1), dyckWeight p.1) =
        ∑ p : { p : { p : DyckWord // p.semilength = n + 2 } // IsPrimitiveDyck p.1 },
          dyckWeight p.1.1 :=
      (Finset.sum_bij (fun p _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hLHS : PowerSeries.coeff (n + 2) primCombSeries =
        ∑ q : { q : DyckWord // q.semilength = n + 1 }, dyckWeight q.1.nest := by
      rw [primCombSeries, PowerSeries.coeff_mk, hbij, Fintype.sum_equiv eNest.symm
          (fun p ↦ dyckWeight p.1.1) (fun q ↦ dyckWeight q.1.nest) (fun p ↦ by
            obtain ⟨σ, hσ⟩ := (isPrimitiveDyck_iff_exists_nest p.1.1).mp p.2
            change dyckWeight p.1.1 = dyckWeight p.1.1.insidePart.nest
            rw [hσ, DyckWord.insidePart_nest])]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset { q : DyckWord // q.semilength = n + 1 })
      (fun q ↦ IsPrimitiveDyck q.1) (fun q ↦ dyckWeight q.1)
    have hRHS_eq : MvPolynomial.X 1 * PowerSeries.coeff (n + 1) primCombSeries +
        (PowerSeries.coeff (n + 1) dyckCombSeries - PowerSeries.coeff (n + 1) primCombSeries) =
        ∑ q : { q : DyckWord // q.semilength = n + 1 },
          (if IsPrimitiveDyck q.1 then MvPolynomial.X 1 else 1) * dyckWeight q.1 := by
      have hsub : PowerSeries.coeff (n + 1) dyckCombSeries -
          PowerSeries.coeff (n + 1) primCombSeries =
          ∑ q ∈ Finset.univ.filter (fun q : { q : DyckWord // q.semilength = n + 1 } ↦
            ¬ IsPrimitiveDyck q.1), dyckWeight q.1 := by
        rw [dyckCombSeries, primCombSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← hsplit]
        ring
      have h1 : (∑ q ∈ Finset.univ.filter (fun q : { q : DyckWord // q.semilength = n + 1 } ↦
            IsPrimitiveDyck q.1), MvPolynomial.X 1 * dyckWeight q.1) =
          ∑ q ∈ Finset.univ.filter (fun q : { q : DyckWord // q.semilength = n + 1 } ↦
            IsPrimitiveDyck q.1),
            (if IsPrimitiveDyck q.1 then MvPolynomial.X 1 else 1) * dyckWeight q.1 :=
        Finset.sum_congr rfl fun q hq ↦ by rw [ite_eq_left (Finset.mem_filter.mp hq).2]
      have h2 : (∑ q ∈ Finset.univ.filter (fun q : { q : DyckWord // q.semilength = n + 1 } ↦
            ¬ IsPrimitiveDyck q.1), dyckWeight q.1) =
          ∑ q ∈ Finset.univ.filter (fun q : { q : DyckWord // q.semilength = n + 1 } ↦
            ¬ IsPrimitiveDyck q.1),
            (if IsPrimitiveDyck q.1 then MvPolynomial.X 1 else 1) * dyckWeight q.1 :=
        Finset.sum_congr rfl fun q hq ↦ by rw [ite_eq_right (Finset.mem_filter.mp hq).2, one_mul]
      rw [hsub, primCombSeries, PowerSeries.coeff_mk, Finset.mul_sum, h1, h2,
        Finset.sum_filter_add_sum_filter_not]
    rw [hLHS, hRHS_eq]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [dyckWeight_nest, ite_eq_right (fun h ↦ by have := q.2; simp [h] at this)]

private lemma coeff_dyckPhi_step_int (ℓ k j e : ℕ) (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (he : e ≤ ℓ - k) :
    PowerSeries.coeff (ℓ - j) ((PowerSeries.X : ℤ⟦X⟧) ^ (ℓ - k) *
        (PowerSeries.X * PowerSeries.mk 1) ^ (ℓ - k - e)) =
      intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) := by
  by_cases he_eq : e = ℓ - k
  · rw [he_eq, Nat.sub_self, pow_zero, mul_one, PowerSeries.coeff_X_pow,
      show (ℓ : ℤ) - (k : ℤ) - ((ℓ - k : ℕ) : ℤ) - 1 = -1 by omega, intBinom_neg_one_right]
    split_ifs with h1 h2 h2
    exacts [rfl, absurd (by omega : (k : ℤ) - (j : ℤ) - 1 = -1) h2,
      absurd (by omega : ℓ - j = ℓ - k) h1, rfl]
  · let b' := ℓ - k - e - 1
    rw [show ℓ - k - e = b' + 1 by omega, mul_pow, ← mul_assoc, ← pow_add,
      PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk,
        show b' + (ℓ - j - (ℓ - k + (b' + 1))) = k - j - 1 by omega,
        show (k : ℤ) - (j : ℤ) - 1 = ((k - j - 1 : ℕ) : ℤ) by omega,
        show (ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1 = (b' : ℤ) by omega, intBinom_natCast]
    · rw [eq_comm]; exact intBinom_eq_zero_of_lt (by omega)

private lemma coeff_dyckPhi_pow (ℓ k j e : ℕ) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    (PowerSeries.coeff (ℓ - j) (dyckPhi ^ ℓ)).coeff
        (Finsupp.single 0 k + Finsupp.single 1 e) =
      (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
        intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) := by
  let T_int : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.mk 1
  let T_R : BivPoly⟦X⟧ := PowerSeries.X * PowerSeries.mk 1
  let cHom := MvPolynomial.coeffAddMonoidHom (R := ℤ)
    (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 e)
  have hT_map : T_R = T_int.map (Int.castRingHom BivPoly) := by
    apply PowerSeries.ext; rintro (_ | m) <;> simp [T_R, T_int, PowerSeries.coeff_succ_X_mul]
  have hpow : dyckPhi ^ ℓ = ∑ i ∈ Finset.range (ℓ + 1),
      ∑ e' ∈ Finset.range (ℓ - i + 1),
        PowerSeries.C (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ e' *
          ((ℓ.choose i * (ℓ - i).choose e' : ℕ) : BivPoly)) *
          (PowerSeries.X ^ (ℓ - i) * T_R ^ (ℓ - i - e')) := by
    rw [show dyckPhi = PowerSeries.C (MvPolynomial.X 0) +
        PowerSeries.X * (PowerSeries.C (MvPolynomial.X 1) + T_R) by
      simp only [dyckPhi, invOfUnit_one_sub_X, T_R], add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, add_pow]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul]; ring
  change cHom (PowerSeries.coeff (ℓ - j) (dyckPhi ^ ℓ)) = _
  rw [hpow, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      cHom (PowerSeries.coeff (ℓ - j) (∑ e' ∈ Finset.range (ℓ - i + 1),
        PowerSeries.C (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ e' *
          ((ℓ.choose i * (ℓ - i).choose e' : ℕ) : BivPoly)) *
          (PowerSeries.X ^ (ℓ - i) * T_R ^ (ℓ - i - e')))) =
      if i = k ∧ e ≤ ℓ - k then
        (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
          PowerSeries.coeff (ℓ - j) ((PowerSeries.X : ℤ⟦X⟧) ^ (ℓ - k) * T_int ^ (ℓ - k - e))
      else 0 := fun i _ ↦ by
    rw [map_sum, map_sum]
    have hinner : ∀ e' ∈ Finset.range (ℓ - i + 1),
        cHom (PowerSeries.coeff (ℓ - j)
          (PowerSeries.C (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ e' *
            ((ℓ.choose i * (ℓ - i).choose e' : ℕ) : BivPoly)) *
            (PowerSeries.X ^ (ℓ - i) * T_R ^ (ℓ - i - e')))) =
        if i = k ∧ e' = e then
          ((ℓ.choose i * (ℓ - i).choose e' : ℕ) : ℤ) *
            PowerSeries.coeff (ℓ - j) ((PowerSeries.X : ℤ⟦X⟧) ^ (ℓ - i) * T_int ^ (ℓ - i - e'))
        else 0 := fun e' _ ↦ by
      have hcoeff_int : PowerSeries.coeff (ℓ - j)
            (PowerSeries.X ^ (ℓ - i) * T_R ^ (ℓ - i - e')) =
          MvPolynomial.C (PowerSeries.coeff (ℓ - j)
            ((PowerSeries.X : ℤ⟦X⟧) ^ (ℓ - i) * T_int ^ (ℓ - i - e'))) := by
        rw [hT_map, show (PowerSeries.X : BivPoly⟦X⟧) =
            (PowerSeries.X : ℤ⟦X⟧).map (Int.castRingHom BivPoly) by ext m; simp,
          ← map_pow, ← map_pow, ← map_mul, PowerSeries.coeff_map, eq_intCast]; simp
      rw [PowerSeries.coeff_C_mul, hcoeff_int,
        show ((ℓ.choose i * (ℓ - i).choose e' : ℕ) : BivPoly) =
          MvPolynomial.C (((ℓ.choose i * (ℓ - i).choose e' : ℕ) : ℤ)) by simp,
        mul_assoc, ← MvPolynomial.C_mul]
      exact coeff_X_pow_mul_C_fin2 i e' k e _
    rw [Finset.sum_congr rfl hinner]
    by_cases hik : i = k
    · subst hik
      by_cases he : e ≤ ℓ - i
      · rw [ite_eq_left ⟨rfl, he⟩, Finset.sum_eq_single e]
        · simp
        · intro b _ hb; rw [ite_eq_right (fun h ↦ hb h.2)]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right (fun h ↦ he h.2)]
        exact Finset.sum_eq_zero fun b hb ↦ by
          rw [Finset.mem_range] at hb; exact ite_eq_right (fun h ↦ he (by omega))
    · rw [ite_eq_right (fun h ↦ hik h.1)]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun h ↦ hik h.1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single k]
  · by_cases he : e ≤ ℓ - k
    · rw [ite_eq_left ⟨rfl, he⟩, coeff_dyckPhi_step_int ℓ k j e hjk hkℓ he]
    · rw [ite_eq_right (fun h ↦ he h.2),
        Nat.choose_eq_zero_of_lt (n := ℓ - k) (k := e) (by omega)]; simp
  · intro b _ hb; rw [ite_eq_right (fun h ↦ hb h.1)]
  · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'

/-- For all $\ell \ge 1$ and $k, j, e \in \mathbb{N}$, the number of Dyck paths of semilength
$\ell$ with $k$ peaks, $j$ returns, and $e$ potential levels equals $R(\ell, k, j, e)$. -/
theorem card_dyckWord_filter_peaks_returns_pot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k j e : ℕ) :
    ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckPeaks p.1 = k ∧ dyckReturns p.1 = j ∧ dyckPot p.1 = e).card =
      dyckRefinedR ℓ k j e := by
  by_cases hrange : 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ
  · obtain ⟨hj, hjk, hkℓ⟩ := hrange
    let cHom := MvPolynomial.coeffAddMonoidHom (R := ℤ)
      (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 e)
    have hL : (((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
          fun p ↦ dyckPeaks p.1 = k ∧ dyckReturns p.1 = j ∧ dyckPot p.1 = e).card : ℤ) =
        cHom (PowerSeries.coeff ℓ (primCombSeries ^ j)) := by
      rw [coeff_primCombSeries_pow, map_sum,
        Finset.sum_congr rfl (fun p (_ : p ∈ _) ↦ coeff_dyckWeight p.1 k e),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_filter]
      congr 2; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hLB : ℓ • PowerSeries.coeff ℓ (primCombSeries ^ j) =
        j • PowerSeries.coeff (ℓ - j) (dyckPhi ^ ℓ) := by
      rw [primCombSeries_eq_implicitTreeSeries]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hℓ
      rw [hm]; exact PowerSeries.nsmul_coeff_succ_implicitTreeSeries_pow dyckPhi hj (by omega)
    have hcoeff := congrArg cHom hLB
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← hL] at hcoeff
    change _ = (j : ℤ) * (PowerSeries.coeff (ℓ - j) (dyckPhi ^ ℓ)).coeff _ at hcoeff
    rw [coeff_dyckPhi_pow ℓ k j e hjk hkℓ, ← mul_assoc, ← mul_assoc,
      ← mul_dyckRefinedR hj hjk hkℓ] at hcoeff
    exact_mod_cast mul_left_cancel₀ (by omega : (ℓ : ℤ) ≠ 0) hcoeff
  · rw [dyckRefinedR_def, ite_eq_right hrange, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [Finset.mem_filter] at hp
    have hne : p.1 ≠ 0 := fun h ↦ by have := p.2; simp [h] at this; omega
    have := one_le_dyckReturns_of_ne_zero hne
    have := dyckReturns_le_dyckPeaks p.1
    have := dyckPeaks_le_semilength p.1; omega

end JointGeneratingFunction

section MarginalIdentities

open PaperLib

private lemma hockey_stick (a n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (a + m).choose m = (a + n + 1).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show a + (n + 1) + 1 = (a + n + 1) + 1 by omega,
      show a + (n + 1) = a + n + 1 by omega, Nat.choose_succ_succ (a + n + 1) n, add_comm]

private lemma succ_mul_choose_sub_one' {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    b * a.choose b = a * (a - 1).choose (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq a' b').symm

private lemma sum_Icc_choose_sub (a r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, ((a + r - j).choose (r - j) : ℤ) =
      if r = 0 then 0 else ((a + r).choose (r - 1) : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [ite_eq_right (by omega)]
    have hbij : ∑ j ∈ Finset.Icc 1 r, (a + r - j).choose (r - j) =
        ∑ m ∈ Finset.range r, (a + m).choose m :=
      Finset.sum_bij (fun j _ ↦ r - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun m hm ↦ ⟨r - m, Finset.mem_Icc.mpr
          ⟨by rw [Finset.mem_range] at hm; omega, by omega⟩,
          by rw [Finset.mem_range] at hm; omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show a + r - j = a + (r - j) by omega])
    have hhs := hockey_stick a (r - 1)
    rw [show r - 1 + 1 = r by omega, show a + (r - 1) + 1 = a + r by omega] at hhs
    exact_mod_cast hbij.trans hhs

/-- Potential-level marginal: summing $R(\ell, k, j, e)$ over $0 \le e < \ell$ recovers
$R(\ell, k, j)$ for $\ell \ge 1$. -/
theorem sum_dyckRefinedR_eq_dyckJointR {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k j : ℕ) :
    ∑ e ∈ Finset.range ℓ, dyckRefinedR ℓ k j e = dyckJointR ℓ k j := by
  by_cases hrange : 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ
  · obtain ⟨hj, hjk, hkℓ⟩ := hrange
    by_cases hkl : k = ℓ
    · by_cases hjl : j = ℓ
      · rw [hkl, hjl, dyckJointR_self hℓ, Finset.sum_eq_single 0]
        · simpa using dyckRefinedR_self (ℓ := ℓ) (k := ℓ) (j := ℓ) (e := 0) hℓ rfl (by omega)
        · intro e _ he0; exact dyckRefinedR_eq_zero_of_sub_lt_e (by omega)
        · intro h0; exact absurd (Finset.mem_range.mpr hℓ) h0
      · rw [hkl, dyckJointR_def, ite_eq_left ⟨hj, by omega, le_rfl, by omega⟩,
          Nat.choose_eq_zero_of_lt (n := ℓ - j - 1) (by omega), mul_zero, Nat.zero_div]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases he0 : e = 0
        · have hm := mul_dyckRefinedR (ℓ := ℓ) (k := ℓ) (j := j) (e := 0) hj (by omega) le_rfl
          rw [show (ℓ : ℤ) - (ℓ : ℤ) - ((0 : ℕ) : ℤ) - 1 = -1 by omega, intBinom_neg_one_right,
            ite_eq_right (by omega), mul_zero] at hm
          rw [he0]; exact_mod_cast (mul_eq_zero.mp hm).resolve_left (by omega)
        · exact dyckRefinedR_eq_zero_of_sub_lt_e (by omega)
    · by_cases hkj : k = j
      · rw [hkj, Finset.sum_eq_single (ℓ - j)]
        · have hs := dyckRefinedR_self (ℓ := ℓ) (k := j) (j := j) (e := ℓ - j) hj rfl (by omega)
          have hmul : ℓ * dyckJointR ℓ j j = ℓ * (ℓ - 1).choose (j - 1) := by
            rw [mul_dyckJointR hj le_rfl (by omega) (by omega), Nat.sub_self,
              Nat.choose_zero_right, mul_one]
            exact succ_mul_choose_sub_one' hℓ hj
          rw [hs]; exact (Nat.eq_of_mul_eq_mul_left hℓ hmul).symm
        · intro e _ hene
          by_cases he : ℓ - j < e
          · exact dyckRefinedR_eq_zero_of_sub_lt_e he
          · have hm := mul_dyckRefinedR (ℓ := ℓ) (k := j) (j := j) (e := e) hj le_rfl (by omega)
            rw [show (j : ℤ) - (j : ℤ) - 1 = -1 by omega, intBinom_neg_one_left,
              ite_eq_right (by omega), mul_zero] at hm
            exact_mod_cast (mul_eq_zero.mp hm).resolve_left (by omega)
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · have hsum_sub : ∑ e ∈ Finset.range ℓ, dyckRefinedR ℓ k j e =
            ∑ e ∈ Finset.range (ℓ - k), dyckRefinedR ℓ k j e :=
          (Finset.sum_subset (Finset.range_mono (by omega)) fun e he1 he2 ↦ by
            rw [Finset.mem_range] at he2
            by_cases he_lt : ℓ - k < e
            · exact dyckRefinedR_eq_zero_of_sub_lt_e he_lt
            · have hm := mul_dyckRefinedR (ℓ := ℓ) (k := k) (j := j) (e := e) hj hjk hkℓ
              rw [show (ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1 = -1 by omega, intBinom_neg_one_right,
                ite_eq_right (by omega), mul_zero] at hm
              exact_mod_cast (mul_eq_zero.mp hm).resolve_left (by omega)).symm
        have hmul_sum : ℓ * ∑ e ∈ Finset.range (ℓ - k), dyckRefinedR ℓ k j e =
            ℓ * dyckJointR ℓ k j := by
          rw [mul_dyckJointR hj hjk hkℓ (by omega)]
          have hz : ((ℓ : ℤ) * (∑ e ∈ Finset.range (ℓ - k), dyckRefinedR ℓ k j e : ℕ)) =
              (j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) := by
            push_cast [Finset.mul_sum]
            have hterm : ∀ e ∈ Finset.range (ℓ - k),
                (ℓ : ℤ) * (dyckRefinedR ℓ k j e : ℤ) =
                  (j : ℤ) * (ℓ.choose k : ℤ) *
                    (((ℓ - k).choose e * (k - j - 1).choose (ℓ - k - 1 - e) : ℕ) : ℤ) := by
              intro e he; rw [Finset.mem_range] at he
              rw [mul_dyckRefinedR hj hjk hkℓ,
                show (k : ℤ) - (j : ℤ) - 1 = ((k - j - 1 : ℕ) : ℤ) by omega,
                show (ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1 = ((ℓ - k - 1 - e : ℕ) : ℤ) by omega,
                intBinom_natCast]; push_cast; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
            have hv := Nat.add_choose_eq (ℓ - k) (k - j - 1) (ℓ - k - 1)
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun x y ↦ (ℓ - k).choose x * (k - j - 1).choose y) (ℓ - k - 1),
              Nat.succ_eq_add_one, show ℓ - k - 1 + 1 = ℓ - k by omega,
              show ℓ - k + (k - j - 1) = ℓ - j - 1 by omega] at hv
            rw [← Nat.choose_symm (by omega : k - j ≤ ℓ - j - 1),
              show ℓ - j - 1 - (k - j) = ℓ - k - 1 by omega]
            exact_mod_cast congrArg (j * ℓ.choose k * ·) hv.symm
          exact_mod_cast hz
        rw [hsum_sub]; exact Nat.eq_of_mul_eq_mul_left hℓ hmul_sum
  · rw [dyckJointR_def, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [dyckRefinedR_def, ite_eq_right hrange]

/-- Joint count of Dyck paths of semilength `ℓ ≥ 1` with `k` peaks and `j` returns. -/
theorem card_dyckWord_filter_peaks_returns {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k j : ℕ) :
    ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckPeaks p.1 = k ∧ dyckReturns p.1 = j).card =
      dyckJointR ℓ k j := by
  let S := (Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
    fun p ↦ dyckPeaks p.1 = k ∧ dyckReturns p.1 = j
  have hmaps : ∀ p ∈ S, dyckPot p.1 ∈ Finset.range ℓ := fun p _ ↦
    Finset.mem_range.mpr ((dyckPot_lt_semilength (fun h ↦ by have := p.2; simp [h] at this; omega)
      ).trans_eq p.2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← sum_dyckRefinedR_eq_dyckJointR hℓ k j]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← card_dyckWord_filter_peaks_returns_pot hℓ k j e]; congr 1; ext p; simp [S, and_assoc]

/-- Narayana marginal: for $\ell \ge 1$, $\sum_{j=1}^{\ell} R(\ell, k, j) = N(\ell, k)$. -/
theorem sum_dyckJointR_right_eq_narayana {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 ℓ, dyckJointR ℓ k j = Nat.narayanaNumber ℓ k := by
  by_cases hkr : 1 ≤ k ∧ k ≤ ℓ
  · obtain ⟨hk1, hkℓ⟩ := hkr
    by_cases hkl : k = ℓ
    · rw [hkl, Nat.narayanaNumber_self hℓ, Finset.sum_eq_single ℓ]
      · exact dyckJointR_self hℓ
      · intro j hj hjℓ; rw [Finset.mem_Icc] at hj
        rw [dyckJointR_def, ite_eq_left ⟨hj.1, hj.2, le_rfl, by omega⟩,
          Nat.choose_eq_zero_of_lt (n := ℓ - j - 1) (by omega), mul_zero, Nat.zero_div]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩) hmem
    · have hklt : k < ℓ := by omega
      have hz : (∑ j ∈ Finset.Icc 1 ℓ, (dyckJointR ℓ k j : ℤ)) =
          ((ℓ - 1).choose (k - 1) : ℤ) ^ 2 -
            ((ℓ - 1).choose k : ℤ) * (if k = 1 then (0 : ℤ) else ((ℓ - 1).choose (k - 2) : ℤ)) := by
        have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 ℓ := Finset.Icc_subset_Icc_right hkℓ
        rw [← Finset.sum_subset hsub (fun j hj1 hj2 ↦ by
          rw [Finset.mem_Icc] at hj1 hj2
          simp [dyckJointR_eq_zero_of_lt_left (by omega : k < j)])]
        have hterm : ∀ j ∈ Finset.Icc 1 k, (dyckJointR ℓ k j : ℤ) =
            ((ℓ - 1).choose (k - 1) : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) -
              if k = j then 0
              else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ) :=
          fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact intCast_dyckJointR_eq_sub hj.1 hj.2 hklt
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hsum1 : ∑ j ∈ Finset.Icc 1 k, ((ℓ - j - 1).choose (k - j) : ℤ) =
            ((ℓ - 1).choose (k - 1) : ℤ) := by
          have h := sum_Icc_choose_sub (ℓ - k - 1) k
          rw [ite_eq_right (by omega), show ℓ - k - 1 + k = ℓ - 1 by omega] at h
          exact (Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            rw [show ℓ - j - 1 = ℓ - 1 - j by omega]).trans h
        have hsum2 : (∑ j ∈ Finset.Icc 1 k, if k = j then (0 : ℤ)
              else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ)) =
            ((ℓ - 1).choose k : ℤ) * if k = 1 then (0 : ℤ) else ((ℓ - 1).choose (k - 2) : ℤ) := by
          by_cases hk1_eq : k = 1
          · subst hk1_eq; simp
          · rw [ite_eq_right hk1_eq,
              show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
                ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ite_eq_left rfl, zero_add]
            have hite : ∀ j ∈ Finset.Icc 1 (k - 1),
                (if k = j then (0 : ℤ)
                  else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ)) =
                ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ) :=
              fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [ite_eq_right (by omega)]
            rw [Finset.sum_congr rfl hite, ← Finset.mul_sum]; congr 1
            have h := sum_Icc_choose_sub (ℓ - k) (k - 1)
            rw [ite_eq_right (by omega), show ℓ - k + (k - 1) = ℓ - 1 by omega,
              show k - 1 - 1 = k - 2 by omega] at h
            exact (Finset.sum_congr rfl fun j hj ↦ by
              rw [Finset.mem_Icc] at hj
              rw [show ℓ - j - 1 = ℓ - 1 - j by omega,
                show k - j - 1 = k - 1 - j by omega]).trans h
        rw [hsum1, hsum2, sq]
      have hnonneg := hz ▸ Finset.sum_nonneg fun (j : ℕ) (_ : j ∈ Finset.Icc 1 ℓ) ↦
        (Nat.cast_nonneg (dyckJointR ℓ k j) : (0 : ℤ) ≤ _)
      have hle : (ℓ - 1).choose k * (if k - 1 = 0 then 0 else (ℓ - 1).choose (k - 2)) ≤
          (ℓ - 1).choose (k - 1) ^ 2 := by
        have hcast : ((ℓ - 1).choose k * (if k - 1 = 0 then 0 else (ℓ - 1).choose (k - 2)) : ℤ) ≤
            ((ℓ - 1).choose (k - 1) ^ 2 : ℤ) := by
          by_cases hk1' : k = 1
          · rw [hk1']; simp
          · rw [ite_eq_right hk1'] at hnonneg
            rw [ite_eq_right (by omega : k - 1 ≠ 0)]; linarith
        exact Int.ofNat_le.mp (by exact_mod_cast hcast)
      have hnar := Nat.narayanaNumber_succ_succ_eq_choose_sq_sub (ℓ - 1) (k - 1)
      rw [show ℓ - 1 + 1 = ℓ by omega, show k - 1 + 1 = k by omega,
        show k - 1 - 1 = k - 2 by omega] at hnar
      have hz' : (∑ j ∈ Finset.Icc 1 ℓ, (dyckJointR ℓ k j : ℤ)) = (Nat.narayanaNumber ℓ k : ℤ) := by
        rw [hz, hnar, Int.ofNat_sub hle]
        by_cases hk1' : k = 1
        · subst hk1'; simp
        · rw [ite_eq_right (by omega : k - 1 ≠ 0), ite_eq_right hk1']; push_cast; ring
      exact_mod_cast hz'
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Nat.narayanaNumber_eq_zero_of_zero (by omega)]
      exact Finset.sum_eq_zero fun j hj ↦ dyckJointR_eq_zero_of_lt_left (Finset.mem_Icc.mp hj).1
    · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega)]
      exact Finset.sum_eq_zero fun _ _ ↦ dyckJointR_eq_zero_of_lt_right (by omega)

/-- Count of Dyck paths of semilength `ℓ ≥ 1` with `k` peaks equals `Nat.narayanaNumber ℓ k`. -/
theorem card_dyckWord_filter_peaks {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckPeaks p.1 = k).card =
      Nat.narayanaNumber ℓ k := by
  let S := (Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
    fun p ↦ dyckPeaks p.1 = k
  have hmaps : ∀ p ∈ S, dyckReturns p.1 ∈ Finset.Icc 1 ℓ := fun p _ ↦
    Finset.mem_Icc.mpr
      ⟨one_le_dyckReturns_of_ne_zero (fun h ↦ by have := p.2; simp [h] at this; omega),
       (dyckReturns_le_semilength p.1).trans_eq p.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← sum_dyckJointR_right_eq_narayana hℓ k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← card_dyckWord_filter_peaks_returns hℓ k j]; congr 1; ext p; simp [S]

/-- Return-count marginal: for $\ell \ge 1$, $\sum_{k=1}^{\ell} R(\ell, k, j) = B(\ell, j)$. -/
theorem sum_dyckJointR_left_eq_dyckReturnB {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    ∑ k ∈ Finset.Icc 1 ℓ, dyckJointR ℓ k j = dyckReturnB ℓ j := by
  by_cases hjr : 1 ≤ j ∧ j ≤ ℓ
  · obtain ⟨hj, hjℓ⟩ := hjr
    by_cases hj_eq : j = ℓ
    · rw [hj_eq, dyckReturnB_self hℓ, Finset.sum_eq_single ℓ]
      · exact dyckJointR_self hℓ
      · intro k hk hkl; rw [Finset.mem_Icc] at hk; exact dyckJointR_eq_zero_of_lt_left (by omega)
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩) hmem
    · have hjlt : j < ℓ := lt_of_le_of_ne hjℓ hj_eq
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc hj (Nat.sub_le ℓ 1)) (fun k hk1 hk2 ↦ by
        rw [Finset.mem_Icc] at hk1 hk2
        by_cases hkl : k = ℓ
        · rw [hkl, dyckJointR_def, ite_eq_left ⟨hj, hjℓ, le_rfl, hjlt⟩,
            Nat.choose_eq_zero_of_lt (n := ℓ - j - 1) (by omega), mul_zero, Nat.zero_div]
        · exact dyckJointR_eq_zero_of_lt_left (by omega))]
      refine Nat.eq_of_mul_eq_mul_left hℓ ?_
      rw [Finset.mul_sum, mul_dyckReturnB_left hj hjℓ]
      have hterm : ∀ k ∈ Finset.Icc j (ℓ - 1),
          ℓ * dyckJointR ℓ k j = j * (ℓ.choose k * (ℓ - j - 1).choose (ℓ - 1 - k)) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        rw [mul_dyckJointR hj hk.1 (by omega) hjlt, mul_assoc,
          ← Nat.choose_symm (by omega : ℓ - 1 - k ≤ ℓ - j - 1),
          show ℓ - j - 1 - (ℓ - 1 - k) = k - j by omega]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrange_sum : ∑ k ∈ Finset.Icc j (ℓ - 1),
            ℓ.choose k * (ℓ - j - 1).choose (ℓ - 1 - k) =
          ∑ k ∈ Finset.range ℓ, ℓ.choose k * (ℓ - j - 1).choose (ℓ - 1 - k) :=
        Finset.sum_subset (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          fun k hk1 hk2 ↦ by
            rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2
            rw [Nat.choose_eq_zero_of_lt (n := ℓ - j - 1) (by omega), mul_zero]
      have hv := Nat.add_choose_eq ℓ (ℓ - j - 1) (ℓ - 1)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ ℓ.choose x * (ℓ - j - 1).choose y) (ℓ - 1),
        Nat.succ_eq_add_one, show ℓ - 1 + 1 = ℓ by omega,
        show ℓ + (ℓ - j - 1) = 2 * ℓ - j - 1 by omega] at hv
      rw [hrange_sum, ← hv]
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [dyckReturnB_eq_zero_of_zero hℓ]; simp
    · rw [dyckReturnB_eq_zero_of_lt (by omega)]
      exact Finset.sum_eq_zero fun k hk ↦
        dyckJointR_eq_zero_of_lt_left (by have := Finset.mem_Icc.mp hk; omega)

/-- Count of Dyck paths of semilength `ℓ` with `j` returns equals `dyckReturnB ℓ j`. -/
theorem card_dyckWord_filter_returns (ℓ j : ℕ) :
    ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckReturns p.1 = j).card =
      dyckReturnB ℓ j := by
  cases ℓ with
  | zero =>
    have h0 : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }) =
        {⟨0, DyckWord.semilength_zero⟩} := by
      ext ⟨p, hp⟩; simp [(dyckWord_semilength_eq_zero_iff p).mp hp]
    rw [h0, Finset.filter_singleton]
    by_cases hj : j = 0
    · subst hj; simp [dyckReturnB_zero_zero]
    · rw [Finset.card_eq_zero.mpr (by simp [Ne.symm hj]), dyckReturnB_def,
        ite_eq_right (fun h ↦ hj h.2), ite_eq_right (by omega)]
  | succ m =>
    have hℓ : 1 ≤ m + 1 := Nat.succ_pos m
    let S := (Finset.univ : Finset { p : DyckWord // p.semilength = m + 1 }).filter
      fun p ↦ dyckReturns p.1 = j
    have hmaps : ∀ p ∈ S, dyckPeaks p.1 ∈ Finset.Icc 1 (m + 1) := fun p _ ↦
      Finset.mem_Icc.mpr ⟨one_le_dyckPeaks_of_ne_zero (fun h ↦ by have := p.2; simp [h] at this),
        (dyckPeaks_le_semilength p.1).trans_eq p.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← sum_dyckJointR_left_eq_dyckReturnB hℓ j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← card_dyckWord_filter_peaks_returns hℓ k j]; congr 1; ext p; simp [S, and_comm]

private lemma eq_of_coeff_sq_add_recurrence {R : Type*} [CommRing R] (a b : R⟦X⟧)
    {F G : R⟦X⟧} (hF0 : PowerSeries.coeff 0 F = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (hF : F - 1 = PowerSeries.X * (F ^ 2 + a * F + b))
    (hG : G - 1 = PowerSeries.X * (G ^ 2 + a * G + b)) : F = G := by
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact hF0.trans hG0.symm
    | succ k =>
      have hstep : ∀ H : R⟦X⟧, H - 1 = PowerSeries.X * (H ^ 2 + a * H + b) →
          PowerSeries.coeff (k + 1) H = PowerSeries.coeff k (H ^ 2 + a * H + b) := fun H hH ↦ by
        have hc := congrArg (PowerSeries.coeff (k + 1)) hH
        rwa [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero,
          PowerSeries.coeff_succ_X_mul] at hc
      rw [hstep F hF, hstep G hG]; simp only [map_add, sq, PowerSeries.coeff_mul]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have := Finset.mem_antidiagonal.mp hij; rw [ih ij.1 (by omega), ih ij.2 (by omega)]
      · refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have := Finset.mem_antidiagonal.mp hij; rw [ih ij.2 (by omega)]

/-- Count of Dyck paths of semilength `ℓ ≥ 1` with `e` potential levels equals
`(ℓ - 1).choose e * Nat.motzkin (ℓ - e - 1)` for `e ≤ ℓ - 1` and `0` otherwise. -/
theorem card_dyckWord_filter_pot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e : ℕ) :
    ((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckPot p.1 = e).card =
      if e ≤ ℓ - 1 then (ℓ - 1).choose e * Nat.motzkin (ℓ - e - 1) else 0 := by
  let evalW : BivPoly →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
      (fun i : Fin 2 ↦ if i = 0 then 1 else Polynomial.X)
  have heval_wt : ∀ p : DyckWord, evalW (dyckWeight p) = Polynomial.X ^ dyckPot p := fun p ↦ by
    simp [dyckWeight, evalW]
  let P1 : (Polynomial ℤ)⟦X⟧ := primCombSeries.map evalW
  let D1 : (Polynomial ℤ)⟦X⟧ := dyckCombSeries.map evalW
  let phi1 : (Polynomial ℤ)⟦X⟧ := dyckPhi.map evalW
  have hD1_eq_sum : D1 = 1 + P1 * D1 := by
    simpa [D1, P1] using congrArg (PowerSeries.map evalW) dyckCombSeries_eq
  have hP1_0 : PowerSeries.constantCoeff P1 = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [P1, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_primCombSeries]
  have hP1_subst : PowerSeries.HasSubst P1 := .of_constantCoeff_zero' hP1_0
  have hP1_eq : P1 = PowerSeries.X * phi1.subst P1 := by
    have hmap : P1 = (PowerSeries.implicitTreeSeries dyckPhi).map evalW := by
      dsimp [P1]; rw [← primCombSeries_eq_implicitTreeSeries]
    rw [hmap, PowerSeries.map_implicitTreeSeries]
    exact PowerSeries.implicitTreeSeries_eq_X_mul_subst phi1
  have hphi1_eq : phi1 = 1 + PowerSeries.X *
      (PowerSeries.C Polynomial.X + PowerSeries.X * PowerSeries.mk 1) := by
    dsimp [phi1]; rw [dyckPhi, invOfUnit_one_sub_X]
    simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, evalW,
      MvPolynomial.eval₂Hom_X', Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      ite_eq_right]
    simp only [Fin.isValue, ↓reduceIte, map_one]
    rw [show (PowerSeries.mk 1 : BivPoly⟦X⟧).map _ = PowerSeries.mk 1 by ext m; simp]
  have hsubst_phi1 : (1 - P1) * phi1.subst P1 =
      1 + (PowerSeries.C Polynomial.X - 1) * P1 + (1 - PowerSeries.C Polynomial.X) * P1 ^ 2 := by
    have h1sub : (1 - PowerSeries.X) * phi1 =
        1 + (PowerSeries.C Polynomial.X - 1) * PowerSeries.X +
          (1 - PowerSeries.C Polynomial.X) * PowerSeries.X ^ 2 := by
      rw [hphi1_eq]
      have hmk : (1 - PowerSeries.X : (Polynomial ℤ)⟦X⟧) * PowerSeries.mk 1 = 1 := by
        rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one _
      calc ((1 : (Polynomial ℤ)⟦X⟧) - PowerSeries.X) *
              ((1 : (Polynomial ℤ)⟦X⟧) + PowerSeries.X *
                (PowerSeries.C Polynomial.X + PowerSeries.X * PowerSeries.mk 1))
          = (1 - PowerSeries.X) + (1 - PowerSeries.X) * PowerSeries.X *
              PowerSeries.C Polynomial.X +
              PowerSeries.X ^ 2 * ((1 - PowerSeries.X) * PowerSeries.mk 1) := by ring
        _ = _ := by rw [hmk]; ring
    simpa [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hP1_subst, PowerSeries.subst_C, ← PowerSeries.C_apply] using
      congrArg (PowerSeries.substAlgHom hP1_subst) h1sub
  have hD1_inv : (1 - P1) * D1 = 1 := by linear_combination hD1_eq_sum
  have hP1D1 : P1 * D1 = D1 - 1 := by linear_combination -hD1_eq_sum
  have hD1_rec : D1 - 1 = PowerSeries.X *
      (D1 ^ 2 + (PowerSeries.C Polynomial.X - 1) * D1 + (1 - PowerSeries.C Polynomial.X)) := by
    calc D1 - 1 = ((1 - P1) * D1) * (P1 * D1) := by rw [hD1_inv, one_mul, hP1D1]
      _ = D1 ^ 2 * ((1 - P1) * (PowerSeries.X * phi1.subst P1)) := by rw [← hP1_eq]; ring
      _ = PowerSeries.X * (D1 ^ 2 * ((1 - P1) * phi1.subst P1)) := by ring
      _ = PowerSeries.X * (D1 ^ 2 + (PowerSeries.C Polynomial.X - 1) * (P1 * D1) * D1 +
            (1 - PowerSeries.C Polynomial.X) * (P1 * D1) ^ 2) := by rw [hsubst_phi1]; ring
      _ = _ := by rw [hP1D1]; ring
  let u : (Polynomial ℤ)⟦X⟧ :=
    PowerSeries.X * PowerSeries.rescale Polynomial.X (PowerSeries.mk 1)
  let M : (Polynomial ℤ)⟦X⟧ := (PowerSeries.motzkinSeries (Polynomial ℤ)).subst u
  let F : (Polynomial ℤ)⟦X⟧ := 1 + u * M
  have hu_0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu_subst : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu_0
  have hu_eq : u = PowerSeries.X * (1 + PowerSeries.C Polynomial.X * u) := by
    have hres : (1 - PowerSeries.C Polynomial.X * PowerSeries.X) *
        PowerSeries.rescale Polynomial.X (PowerSeries.mk 1 : (Polynomial ℤ)⟦X⟧) = 1 := by
      have h := congrArg (PowerSeries.rescale Polynomial.X)
        (PowerSeries.mk_one_mul_one_sub_eq_one (Polynomial ℤ))
      rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, mul_comm] at h; simpa using h
    have hmul : (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * u = PowerSeries.X := by
      calc (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * u
          = ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) *
              PowerSeries.rescale Polynomial.X (PowerSeries.mk 1)) * PowerSeries.X := by
            dsimp [u]; ring
        _ = PowerSeries.X := by rw [hres, one_mul]
    linear_combination hmul
  have hM_eq : u ^ 2 * M ^ 2 + u * M + 1 = M := by
    simpa [M, map_add, map_mul, map_pow, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu_subst] using
      congrArg (PowerSeries.substAlgHom hu_subst) (PowerSeries.motzkinSeries_eq (Polynomial ℤ))
  have hF_rec : F - 1 = PowerSeries.X *
      (F ^ 2 + (PowerSeries.C Polynomial.X - 1) * F + (1 - PowerSeries.C Polynomial.X)) := by
    have h1 : F ^ 2 + (PowerSeries.C Polynomial.X - 1) * F + (1 - PowerSeries.C Polynomial.X) =
        (1 + PowerSeries.C Polynomial.X * u) * M := by dsimp [F]; linear_combination hM_eq
    rw [show F - 1 = u * M by dsimp [F]; ring, h1, ← mul_assoc, ← hu_eq]
  have hD1_0 : PowerSeries.coeff 0 D1 = 1 := by
    have hset : (Finset.univ : Finset { p : DyckWord // p.semilength = 0 }) =
        {⟨0, DyckWord.semilength_zero⟩} := by
      ext ⟨p, hp⟩; simp [(dyckWord_semilength_eq_zero_iff p).mp hp]
    simp [D1, dyckCombSeries, hset, dyckWeight_zero]
  have hDF : D1 = F := eq_of_coeff_sq_add_recurrence _ _ hD1_0
    (by simp [F, PowerSeries.coeff_zero_eq_constantCoeff, hu_0]) hD1_rec hF_rec
  have hD1_coeff : (PowerSeries.coeff ℓ D1).coeff e =
      (((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
        fun p ↦ dyckPot p.1 = e).card : ℤ) := by
    change (evalW (PowerSeries.coeff ℓ dyckCombSeries)).coeff e = _
    rw [dyckCombSeries, PowerSeries.coeff_mk, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, heval_wt, Polynomial.coeff_X_pow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext p; simp [eq_comm]
  have hF_coeff : (PowerSeries.coeff ℓ F).coeff e =
      ((if e ≤ ℓ - 1 then (ℓ - 1).choose e * Nat.motzkin (ℓ - e - 1) else 0 : ℕ) : ℤ) := by
    have hF_sub : F - 1 = (PowerSeries.X * PowerSeries.motzkinSeries (Polynomial ℤ)).subst u := by
      rw [show F - 1 = u * M by dsimp [F]; ring, ← PowerSeries.coe_substAlgHom hu_subst, map_mul,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hu_subst]
    have hF_eq_ℓ : PowerSeries.coeff ℓ F =
        PowerSeries.coeff ℓ
          ((PowerSeries.X * PowerSeries.motzkinSeries (Polynomial ℤ)).subst u) := by
      have hc := congrArg (PowerSeries.coeff ℓ) hF_sub
      rwa [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at hc
    have hu_pow : ∀ d : ℕ, u ^ d = PowerSeries.X ^ d *
        PowerSeries.rescale Polynomial.X ((PowerSeries.mk 1 : (Polynomial ℤ)⟦X⟧) ^ d) :=
      fun d ↦ by dsimp [u]; rw [mul_pow, ← map_pow]
    rw [hF_eq_ℓ, PowerSeries.coeff_subst' hu_subst,
      finsum_eq_sum_of_support_subset (s := Finset.Icc 1 ℓ)]
    · have hterm : ∀ d ∈ Finset.Icc 1 ℓ,
          (PowerSeries.coeff d (PowerSeries.X * PowerSeries.motzkinSeries (Polynomial ℤ)) •
            PowerSeries.coeff ℓ (u ^ d)) =
          ((Nat.motzkin (d - 1) * (ℓ - 1).choose (d - 1) : ℕ) : ℤ) •
            Polynomial.X ^ (ℓ - d) := fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd.1
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries, hu_pow (m + 1),
          PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.rescale_mk,
          PowerSeries.coeff_X_pow_mul', ite_eq_left hd.2, PowerSeries.coeff_mk,
          show m + (ℓ - (m + 1)) = ℓ - 1 by omega, show m + 1 - 1 = m by omega,
          smul_eq_mul, zsmul_eq_mul, Int.cast_natCast]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
        zsmul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases he : e ≤ ℓ - 1
      · rw [ite_eq_left he, Finset.sum_eq_single (ℓ - e)]
        · rw [ite_eq_left (by omega), show ℓ - e - 1 = ℓ - 1 - e by omega,
            Nat.choose_symm (by omega : e ≤ ℓ - 1), mul_comm]
          simp [show ℓ - 1 - e = ℓ - e - 1 by omega]
        · intro d hd hde; rw [Finset.mem_Icc] at hd; rw [ite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · rw [ite_eq_right he]
        exact Finset.sum_eq_zero fun d hd ↦ by
          rw [Finset.mem_Icc] at hd; exact ite_eq_right (by omega)
    · intro d hd
      rw [Function.mem_support, ne_eq] at hd; rw [Finset.coe_Icc, Set.mem_Icc]
      by_contra hnot
      rcases (by omega : d = 0 ∨ ℓ < d) with rfl | hdℓ
      · simp at hd
      · apply hd
        rw [hu_pow d, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff e) (congrArg (PowerSeries.coeff ℓ) hDF)
  rw [hD1_coeff, hF_coeff] at hc; exact_mod_cast hc

/-- Donaghey–Shapiro Motzkin marginal: for $\ell \ge 1$ and $0 \le e \le \ell - 1$,
$\sum_{k=1}^{\ell} \sum_{j=1}^{\ell} R(\ell, k, j, e) = \binom{\ell - 1}{e} M_{\ell - e - 1}$. -/
theorem sum_dyckRefinedR_eq_choose_mul_motzkin {ℓ e : ℕ} (hℓ : 1 ≤ ℓ) (he : e ≤ ℓ - 1) :
    ∑ k ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc 1 ℓ, dyckRefinedR ℓ k j e =
      (ℓ - 1).choose e * Nat.motzkin (ℓ - e - 1) := by
  let S := (Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
    fun p ↦ dyckPot p.1 = e
  have hmaps : ∀ p ∈ S, dyckPeaks p.1 ∈ Finset.Icc 1 ℓ := fun p _ ↦
    Finset.mem_Icc.mpr
      ⟨one_le_dyckPeaks_of_ne_zero (fun h ↦ by have := p.2; simp [h] at this; omega),
       (dyckPeaks_le_semilength p.1).trans_eq p.2⟩
  have hcard := card_dyckWord_filter_pot hℓ e; rw [ite_eq_left he] at hcard
  rw [← hcard]; change _ = S.card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let Sk := S.filter fun p ↦ dyckPeaks p.1 = k
  have hmaps2 : ∀ p ∈ Sk, dyckReturns p.1 ∈ Finset.Icc 1 ℓ := fun p _ ↦
    Finset.mem_Icc.mpr ⟨one_le_dyckReturns_of_ne_zero
        (fun h ↦ by have := p.2; simp [h] at this; omega),
      (dyckReturns_le_semilength p.1).trans_eq p.2⟩
  rw [show (S.filter fun p ↦ dyckPeaks p.1 = k).card = Sk.card from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← card_dyckWord_filter_peaks_returns_pot hℓ k j e]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sk, S]; tauto

end MarginalIdentities

end Papers.arxiv_2609_30097
