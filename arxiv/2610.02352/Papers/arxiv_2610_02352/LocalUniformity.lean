module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Papers.arxiv_2610_02352.Basic
public import Papers.arxiv_2610_02352.ResidueInvariant

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Perfect

/-!
# Local Residue Uniformity and Trace Equidistribution over $\mathbb{F}_2[T]$

This module establishes the uniform distribution of monic polynomials of degree `n ≥ deg M` across
residue classes modulo `M` (`monicCongrClass`, `admissiblePolys`) and trace equidistribution on
$\mathbb{F}_P = \mathrm{AdjoinRoot}(P)$ (`card_trace_eq_fiber`,
`card_ne_zero_trace_mul_inv_eq_zero`), supporting Section 3 (Theorem 3 / `thm:C`).

## Main declarations

- `Papers.«arxiv-2610.02352».monicCongrClass`, `Papers.«arxiv-2610.02352».monicCongrSet`:
  monic polynomials of degree `n` reducing to a given residue class or finset of classes modulo `M`.
- `Papers.«arxiv-2610.02352».card_monicCongrClass`: uniform fiber size `2 ^ (n - M.natDegree)`.
- `Papers.«arxiv-2610.02352».admissiblePolys`: monic polynomials of degree `n` not divisible by `P`.
- `Papers.«arxiv-2610.02352».card_admissiblePolys_prime_pow`,
  `Papers.«arxiv-2610.02352».card_admissiblePolys_prime_pow_sub`,
  `Papers.«arxiv-2610.02352».card_admissiblePolys_prime`: exact counts of admissible polynomials.
- `Papers.«arxiv-2610.02352».card_trace_eq_fiber`,
  `Papers.«arxiv-2610.02352».card_ne_zero_trace_mul_inv_eq_zero`: trace fiber cardinalities on
  $\mathbb{F}_P$.

## Source correspondence

`main.tex` Section 3 (lines 225–245).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- Monic polynomials of degree `n` in `F2Poly` whose residue modulo `M` equals `y`. -/
noncomputable def monicCongrClass (M : F2Poly) (n : ℕ)
    (y : F2Poly ⧸ Ideal.span {M}) : Finset F2Poly := by
  classical
  exact (Polynomial.monicPolysOfNatDegree (ZMod 2) n).filter
    (fun h ↦ Ideal.Quotient.mk (Ideal.span {M}) h = y)

/-- Membership characterization for `monicCongrClass`. -/
@[simp, grind =]
theorem mem_monicCongrClass_iff {M : F2Poly} {n : ℕ}
    {y : F2Poly ⧸ Ideal.span {M}} {h : F2Poly} :
    h ∈ monicCongrClass M n y ↔
      h.Monic ∧ h.natDegree = n ∧ Ideal.Quotient.mk (Ideal.span {M}) h = y := by
  classical
  simp only [monicCongrClass, Finset.mem_filter, Polynomial.mem_monicPolysOfNatDegree, and_assoc]

/-- Monic polynomials of degree `n` in `F2Poly` whose residue modulo `M` lies in `S`. -/
noncomputable def monicCongrSet (M : F2Poly) (n : ℕ)
    (S : Finset (F2Poly ⧸ Ideal.span {M})) : Finset F2Poly := by
  classical
  exact (Polynomial.monicPolysOfNatDegree (ZMod 2) n).filter
    (fun h ↦ Ideal.Quotient.mk (Ideal.span {M}) h ∈ S)

/-- Membership characterization for `monicCongrSet`. -/
@[simp, grind =]
theorem mem_monicCongrSet_iff {M : F2Poly} {n : ℕ}
    {S : Finset (F2Poly ⧸ Ideal.span {M})} {h : F2Poly} :
    h ∈ monicCongrSet M n S ↔
      h.Monic ∧ h.natDegree = n ∧ Ideal.Quotient.mk (Ideal.span {M}) h ∈ S := by
  classical
  simp only [monicCongrSet, Finset.mem_filter, Polynomial.mem_monicPolysOfNatDegree, and_assoc]

/-- Admissible monic polynomials of degree `n` in `F2Poly` not divisible by `P`. -/
noncomputable def admissiblePolys (P : F2Poly) (n : ℕ) : Finset F2Poly := by
  classical
  exact (Polynomial.monicPolysOfNatDegree (ZMod 2) n).filter (fun h ↦ ¬ (P ∣ h))

/-- Membership characterization for `admissiblePolys`. -/
@[simp, grind =]
theorem mem_admissiblePolys_iff {P : F2Poly} {n : ℕ} {h : F2Poly} :
    h ∈ admissiblePolys P n ↔ h.Monic ∧ h.natDegree = n ∧ ¬ (P ∣ h) := by
  classical
  simp only [admissiblePolys, Finset.mem_filter, Polynomial.mem_monicPolysOfNatDegree, and_assoc]

/-- **Uniform residue distribution for monic polynomials**: for monic `M : F2Poly`, any
`n ≥ M.natDegree`, and any remainder `r` with `r.natDegree < M.natDegree`, there are exactly
`2 ^ (n - M.natDegree)` monic polynomials `h` of degree `n` satisfying `h ≡ r (mod M)`. -/
theorem card_monicCongrClass_mk {M r : F2Poly}
    (hM : M.Monic) {n : ℕ} (hn : M.natDegree ≤ n) (hr : r.natDegree < M.natDegree) :
    (monicCongrClass M n (Ideal.Quotient.mk (Ideal.span {M}) r)).card =
      2 ^ (n - M.natDegree) := by
  have hcard_q : (Polynomial.monicPolysOfNatDegree (ZMod 2) (n - M.natDegree)).card =
      2 ^ (n - M.natDegree) := by
    rw [Polynomial.card_monicPolysOfNatDegree, Nat.card_zmod]
  rw [← hcard_q]
  symm
  refine Finset.card_bij (fun q _ ↦ q * M + r) ?_ ?_ ?_
  · intro q hq
    rw [Polynomial.mem_monicPolysOfNatDegree] at hq
    have hqM_monic : (q * M).Monic := hq.1.mul hM
    have hqM_deg : (q * M).natDegree = n := by
      rw [natDegree_mul hq.1.ne_zero hM.ne_zero, hq.2]; omega
    have hadd := monic_add_of_natDegree_lt (B := r) hqM_monic (by omega)
      (by rw [hqM_deg]; exact lt_of_lt_of_le hr hn)
    rw [mem_monicCongrClass_iff]
    refine ⟨hadd.1, hadd.2.trans hqM_deg, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, add_sub_cancel_right]
    exact dvd_mul_left M q
  · intro q₁ _ q₂ _ heq
    exact mul_right_cancel₀ hM.ne_zero (add_right_cancel heq)
  · intro h hh
    rw [mem_monicCongrClass_iff] at hh
    rcases hh with ⟨hhm, hhd, hmk⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmk
    obtain ⟨q, hq⟩ := hmk
    have hh_eq : h = q * M + r := by
      calc h = (h - r) + r := (sub_add_cancel h r).symm
        _ = M * q + r := by rw [hq]
        _ = q * M + r := by rw [mul_comm]
    have hqM_eq : q * M = h - r := eq_sub_of_add_eq hh_eq.symm
    have hsub : (h + r).Monic ∧ (h + r).natDegree = h.natDegree :=
      monic_add_of_natDegree_lt hhm (by omega) (by omega)
    have hr_neg : (-r : F2Poly) = r := CharTwo.neg_eq r
    have hqM_monic : (q * M).Monic := by
      rw [hqM_eq, sub_eq_add_neg, hr_neg]; exact hsub.1
    have hqM_deg : (q * M).natDegree = n := by
      rw [hqM_eq, sub_eq_add_neg, hr_neg, hsub.2, hhd]
    have hq_monic : q.Monic := monic_of_mul_monic_right hM hqM_monic
    have hq_deg : q.natDegree = n - M.natDegree := by
      have hmul_deg := natDegree_mul hq_monic.ne_zero hM.ne_zero; omega
    refine ⟨q, (Polynomial.mem_monicPolysOfNatDegree (n - M.natDegree)).mpr ⟨hq_monic, hq_deg⟩,
      hh_eq.symm⟩

/-- Every residue class `y : F2Poly ⧸ Ideal.span {M}` has fiber size `2 ^ (n - M.natDegree)` in
`Polynomial.monicPolysOfNatDegree (ZMod 2) n`. -/
theorem card_monicCongrClass {M : F2Poly}
    (hM : M.Monic) (hm : 1 ≤ M.natDegree) {n : ℕ} (hn : M.natDegree ≤ n)
    (y : F2Poly ⧸ Ideal.span {M}) :
    (monicCongrClass M n y).card = 2 ^ (n - M.natDegree) := by
  set r := (Quotient.out y) %ₘ M
  have hr_deg : r.natDegree < M.natDegree :=
    natDegree_lt_of_degree_lt_pos hm (degree_modByMonic_lt (Quotient.out y) hM)
  have hy_eq : Ideal.Quotient.mk (Ideal.span {M}) r = y := by
    have hcong : Ideal.Quotient.mk (Ideal.span {M}) r =
        Ideal.Quotient.mk (Ideal.span {M}) (Quotient.out y) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      dsimp [r]
      rw [modByMonic_eq_sub_mul_div (Quotient.out y) M, sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    rw [hcong]
    exact Ideal.Quotient.mk_out y
  rw [← hy_eq]
  exact card_monicCongrClass_mk hM hn hr_deg

/-- Fiber sum over a finite set `S` of residue classes modulo `M`. -/
theorem card_monicCongrSet {M : F2Poly}
    (hM : M.Monic) (hm : 1 ≤ M.natDegree) {n : ℕ} (hn : M.natDegree ≤ n)
    (S : Finset (F2Poly ⧸ Ideal.span {M})) :
    (monicCongrSet M n S).card = S.card * 2 ^ (n - M.natDegree) := by
  classical
  have hs_fib := Finset.card_eq_sum_card_fiberwise
    (s := monicCongrSet M n S)
    (f := fun h ↦ Ideal.Quotient.mk (Ideal.span {M}) h)
    (t := S) (fun h hh ↦ (mem_monicCongrSet_iff.mp hh).2.2)
  rw [hs_fib]
  have hterm : ∀ y ∈ S,
      ((monicCongrSet M n S).filter
        (fun h ↦ Ideal.Quotient.mk (Ideal.span {M}) h = y)).card =
      2 ^ (n - M.natDegree) := by
    intro y hy
    have hfilt : (monicCongrSet M n S).filter
          (fun h ↦ Ideal.Quotient.mk (Ideal.span {M}) h = y) =
        monicCongrClass M n y := by
      ext h
      simp only [Finset.mem_filter, mem_monicCongrSet_iff, mem_monicCongrClass_iff]
      exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3 ▸ hy⟩, h3⟩⟩
    rw [hfilt]
    exact card_monicCongrClass hM hm hn y
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Finiteness of the quotient ring `F2Poly ⧸ Ideal.span {M}` for monic `M`. -/
theorem finite_quotient_span {M : F2Poly} (hM : M.Monic) :
    Finite (F2Poly ⧸ Ideal.span {M}) :=
  Nat.finite_of_card_ne_zero (by
    rw [Polynomial.natCard_quotient_span_eq_polyNorm hM.ne_zero]
    exact (Polynomial.polyNorm_pos_iff.mpr hM.ne_zero).ne')

/-- Number of monic polynomials `h` of degree `n ≥ e * P.natDegree` (`e ≥ 1`) not divisible by a
monic irreducible `P`: `2 ^ (n - e * j) * (2 ^ ((e - 1) * j) * (2 ^ j - 1))`. -/
theorem card_admissiblePolys_prime_pow {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) {e n : ℕ} (he : 1 ≤ e)
    (hn : e * P.natDegree ≤ n) :
    (admissiblePolys P n).card =
      2 ^ (n - e * P.natDegree) * (2 ^ ((e - 1) * P.natDegree) * (2 ^ P.natDegree - 1)) := by
  classical
  have hPe : (P ^ e).Monic := hP.pow e
  have hPe_deg : (P ^ e).natDegree = e * P.natDegree := hP.natDegree_pow e
  have hPe_pos : 1 ≤ (P ^ e).natDegree := by
    rw [hPe_deg]; exact Nat.mul_pos he hPirr.natDegree_pos
  have : Finite (F2Poly ⧸ Ideal.span {P ^ e}) := finite_quotient_span hPe
  let : Fintype (F2Poly ⧸ Ideal.span {P ^ e}) := Fintype.ofFinite _
  let S : Finset (F2Poly ⧸ Ideal.span {P ^ e}) := Finset.univ.filter (fun y ↦ IsUnit y)
  have hfilt : admissiblePolys P n = monicCongrSet (P ^ e) n S := by
    ext h
    simp only [S, mem_admissiblePolys_iff, mem_monicCongrSet_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_dvd_iff_isUnit_quot_mk_pow hPirr he
  rw [hfilt, card_monicCongrSet hPe hPe_pos (by omega) S, hPe_deg, mul_comm S.card]
  congr 1
  have hS_card : S.card = Nat.card (F2Poly ⧸ Ideal.span {P ^ e})ˣ := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : {y : F2Poly ⧸ Ideal.span {P ^ e} // y ∈ S} ↦
        (Finset.mem_filter.mp x.2).2.unit)
      ⟨fun _ _ hx ↦ Subtype.ext (congrArg Units.val hx),
        fun u ↦ ⟨⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩, Units.ext rfl⟩⟩)
  rw [hS_card, ← Polynomial.polyTotient_of_ne_zero hPe.ne_zero,
    Polynomial.polyTotient_prime_pow hPirr he, hP.polyNorm, Nat.card_zmod]
  rw [← pow_mul, ← pow_mul, mul_comm P.natDegree e, mul_comm P.natDegree (e - 1)]
  have hsplit : e * P.natDegree = (e - 1) * P.natDegree + P.natDegree := by
    conv_lhs => rw [← Nat.sub_add_cancel he]
    rw [Nat.add_mul, one_mul]
  rw [hsplit, pow_add, ← Nat.mul_sub_one]

/-- Closed-form difference `2 ^ n - 2 ^ (n - P.natDegree)` for `(admissiblePolys P n).card` when
`n ≥ e * P.natDegree` (`e ≥ 1`). -/
theorem card_admissiblePolys_prime_pow_sub {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) {e n : ℕ} (he : 1 ≤ e)
    (hn : e * P.natDegree ≤ n) :
    (admissiblePolys P n).card = 2 ^ n - 2 ^ (n - P.natDegree) := by
  rw [card_admissiblePolys_prime_pow hP hPirr he hn, ← mul_assoc, ← pow_add]
  have hexp : n - e * P.natDegree + (e - 1) * P.natDegree = n - P.natDegree := by
    have hsplit : e * P.natDegree = (e - 1) * P.natDegree + P.natDegree := by
      conv_lhs => rw [← Nat.sub_add_cancel he]
      rw [Nat.add_mul, one_mul]
    omega
  rw [hexp, Nat.mul_sub_one, ← pow_add, Nat.sub_add_cancel (by
    have : 1 * P.natDegree ≤ e * P.natDegree := Nat.mul_le_mul_right _ he
    omega)]

/-- Specialization `e = 1`: there are `2 ^ (n - P.natDegree) * (2 ^ P.natDegree - 1)` monic
polynomials of degree `n ≥ P.natDegree` not divisible by `P`. -/
theorem card_admissiblePolys_prime {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) {n : ℕ} (hn : P.natDegree ≤ n) :
    (admissiblePolys P n).card = 2 ^ (n - P.natDegree) * (2 ^ P.natDegree - 1) := by
  simpa using card_admissiblePolys_prime_pow hP hPirr le_rfl (by simpa using hn)

/-- Existence of an element of `ResidueFieldPoly P` of trace `1` when `P` is monic irreducible. -/
theorem exists_trace_eq_one {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    ∃ x₀ : ResidueFieldPoly P,
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) x₀ = 1 := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  exact Algebra.trace_surjective (ZMod 2) (ResidueFieldPoly P) 1

/-- Exact fiber cardinality `2 ^ (P.natDegree - 1)` of `Algebra.trace (ZMod 2) (ResidueFieldPoly P)`
at each `t : ZMod 2`. -/
theorem card_trace_eq_fiber {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P) (t : ZMod 2) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    Nat.card {y : ResidueFieldPoly P //
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = t} = 2 ^ (P.natDegree - 1) := by
  classical
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  obtain ⟨x₀, hx₀⟩ := exists_trace_eq_one hP hPirr
  have hfiber_eq : ∀ a : ZMod 2,
      Nat.card {y : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = a} =
      Nat.card {y : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 0} := by
    intro a
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨y.1 + a • x₀, ?_⟩
        invFun := fun y ↦ ⟨y.1 + a • x₀, ?_⟩
        left_inv := fun y ↦ Subtype.ext (by
          dsimp only; rw [add_assoc, adjoinRoot_add_self P (a • x₀), add_zero])
        right_inv := fun y ↦ Subtype.ext (by
          dsimp only; rw [add_assoc, adjoinRoot_add_self P (a • x₀), add_zero]) }
    · rw [map_add, map_smul, y.2, hx₀, smul_eq_mul, mul_one]
      exact (zmod2_add_eq_zero_iff a a).mpr rfl
    · rw [map_add, map_smul, y.2, hx₀, smul_eq_mul, mul_one, zero_add]
  have hpart : Nat.card {y : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 0} +
      Nat.card {y : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 1} =
      Nat.card (ResidueFieldPoly P) := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun s ↦ match s with
          | Sum.inl y => y.1
          | Sum.inr y => y.1
        invFun := fun y ↦
          if h : Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 0 then
            Sum.inl ⟨y, h⟩
          else
            Sum.inr ⟨y, (zmod2_eq_zero_or_one _).resolve_left h⟩
        left_inv := fun s ↦ by
          rcases s with y | y
          · simp [y.2]
          · have hne : Algebra.trace (ZMod 2) (ResidueFieldPoly P) y.1 ≠ 0 := by
              rw [y.2]; exact one_ne_zero
            simp [hne]
        right_inv := fun y ↦ by
          by_cases h : Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 0 <;> simp [h] }
  rw [hfiber_eq 1, ← two_mul, card_adjoinRoot_of_monic hP] at hpart
  have hpow : 2 ^ P.natDegree = 2 * 2 ^ (P.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hPirr.natDegree_pos, pow_succ']
  rw [hpow] at hpart
  have h0 : Nat.card {y : ResidueFieldPoly P //
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = 0} = 2 ^ (P.natDegree - 1) := by omega
  rw [hfiber_eq t, h0]

/-- Count of nonzero units `y : (ResidueFieldPoly P)ˣ` where `trace (c * y⁻¹) = 0`:
`2 ^ (P.natDegree - 1) - 1`. -/
theorem card_ne_zero_trace_mul_inv_eq_zero {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) {c : ResidueFieldPoly P} (hc : c ≠ 0) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    Nat.card {y : ResidueFieldPoly P // y ≠ 0 ∧
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (c * y⁻¹) = 0} =
      2 ^ (P.natDegree - 1) - 1 := by
  classical
  dsimp only
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  have hbij : Nat.card {y : ResidueFieldPoly P // y ≠ 0 ∧
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) (c * y⁻¹) = 0} =
      Nat.card {z : ResidueFieldPoly P // z ≠ 0 ∧
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) z = 0} := by
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨c * y.1⁻¹, mul_ne_zero hc (inv_ne_zero y.2.1), y.2.2⟩
        invFun := fun z ↦ ⟨c * z.1⁻¹, mul_ne_zero hc (inv_ne_zero z.2.1), by
          have hinv : c * (c * z.1⁻¹)⁻¹ = z.1 := by
            rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
          rw [hinv]
          exact z.2.2⟩
        left_inv := fun y ↦ Subtype.ext (by
          dsimp only
          rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul])
        right_inv := fun z ↦ Subtype.ext (by
          dsimp only
          rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]) }
  rw [hbij]
  have hsplit : Nat.card {z : ResidueFieldPoly P // z ≠ 0 ∧
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) z = 0} + 1 =
      Nat.card {z : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) z = 0} := by
    have h1 : Nat.card Unit = 1 := Nat.card_unique
    rw [← h1, ← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun s ↦ match s with
          | Sum.inl z => ⟨z.1, z.2.2⟩
          | Sum.inr () => ⟨0, map_zero _⟩
        invFun := fun z ↦
          if hz : z.1 = 0 then Sum.inr () else Sum.inl ⟨z.1, hz, z.2⟩
        left_inv := fun s ↦ by
          rcases s with z | ⟨⟩
          · simp [z.2.1]
          · simp
        right_inv := fun z ↦ by
          by_cases hz : z.1 = 0
          · simp only [hz, ↓reduceDIte]; exact Subtype.ext hz.symm
          · simp [hz] }
  have hker := card_trace_eq_fiber hP hPirr 0
  omega

end Papers.arxiv_2610_02352
