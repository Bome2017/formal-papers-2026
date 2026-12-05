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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_02352.LocalUniformity

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Local Residue Distribution and Threshold Sharpness over $\mathbb{F}_2[T]$

This module proves the exact local distribution theorem for the trace residue invariant
$\psi_P(P^e h) \in \mathbb{F}_2$ (Theorem 3 / `thm:C`, Section 1 lines 136–151 and Section 3
lines 225–260) in both the simple-pole regime ($e = 1$) and the higher-order pole regime
($e \ge 2$, $n \ge e \deg P$), and establishes the sharpness witness below the threshold
$n \ge e \deg P$ (`sec:num`, lines 311–314) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02352».psiZeroPolys`: admissible monic polynomials `h` of degree `n`
  (`P ∤ h`) with `psiPrime P (P ^ e * h) = 0`.
- `Papers.«arxiv-2610.02352».card_psiZeroPolys_simple` and
  `Papers.«arxiv-2610.02352».prop_psiZeroPolys_simple`: Theorem 3(i) (`thm:C`(i)), exact count
  $2^{n-j}(2^{j-1} - 1)$ and proportion $(Q - 2)/(2(Q - 1))$ ($Q = |P| = 2^j$) of admissible
  `h` with $\psi_P(P h) = 0$.
- `Papers.«arxiv-2610.02352».card_psiZeroPolys_higher`,
  `Papers.«arxiv-2610.02352».card_psiZeroPolys_higher_eq`, and
  `Papers.«arxiv-2610.02352».prop_psiZeroPolys_higher`: Theorem 3(ii) (`thm:C`(ii)), exact count
  $2^{n-1} - 2^{n-j-1}$ (half of the admissible `h`) and proportion $1/2$ with
  $\psi_P(P^e h) = 0$ for $e \ge 2$ and $n \ge e j$.
- `Papers.«arxiv-2610.02352».not_half_psiZeroPolys_below_threshold`: sharpness witness at
  $P = T^2 + T + 1$ ($j = 2$), $e = 2$, $n = 2 < 2 \cdot 2$ showing that $n \ge e j$ cannot be
  weakened.

## Source correspondence

`main.tex` Theorem `thm:C` (L136–151, L225–260) and Section 4
(`sec:num`, L311–314).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- Admissible monic polynomials `h` of degree `n` in `F2Poly` (`P ∤ h`) satisfying
`psiPrime P (P ^ e * h) = 0`. -/
noncomputable def psiZeroPolys (P : F2Poly) (e n : ℕ) : Finset F2Poly := by
  classical
  exact (admissiblePolys P n).filter (fun h ↦ psiPrime P (P ^ e * h) = 0)

/-- Membership characterization for `psiZeroPolys`. -/
@[simp, grind =]
theorem mem_psiZeroPolys_iff {P : F2Poly} {e n : ℕ} {h : F2Poly} :
    h ∈ psiZeroPolys P e n ↔
      h.Monic ∧ h.natDegree = n ∧ ¬ (P ∣ h) ∧ psiPrime P (P ^ e * h) = 0 := by
  classical
  simp only [psiZeroPolys, Finset.mem_filter, mem_admissiblePolys_iff, and_assoc]

/-- Simple-pole specialization (`e = 1`) of `mem_psiZeroPolys_iff`. -/
theorem mem_psiZeroPolys_one_iff {P : F2Poly} {n : ℕ} {h : F2Poly} :
    h ∈ psiZeroPolys P 1 n ↔
      h.Monic ∧ h.natDegree = n ∧ ¬ (P ∣ h) ∧ psiPrime P (P * h) = 0 := by
  simp only [mem_psiZeroPolys_iff, pow_one]

/-! ### 1. Theorem 3(i) — Simple-Pole Local Distribution (`thm:C`(i)) -/

-- Section 3, Theorem 3(i) (`thm:C`(i), exact count)
/-- Simple-pole local zero-locus count: for a monic irreducible `P : F2Poly` of degree `j ≥ 2` and
any `n ≥ j`, the number of monic polynomials `h` of degree `n` with `P ∤ h` and
`psiPrime P (P * h) = 0` equals `2 ^ (n - j) * (2 ^ (j - 1) - 1)`. -/
theorem card_psiZeroPolys_simple {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    (psiZeroPolys P 1 n).card =
      2 ^ (n - P.natDegree) * (2 ^ (P.natDegree - 1) - 1) := by
  classical
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  let : Fintype (ResidueFieldPoly P) := Fintype.ofFinite _
  have hP01 : ¬ (P ∣ X * (X + 1)) := not_dvd_X_mul_X_add_one hPirr hdeg
  let d₀ : ResidueFieldPoly P := AdjoinRoot.mk P (X * (X + 1) * derivative P)
  have hd₀_ne : d₀ ≠ 0 := by
    rw [ne_eq, AdjoinRoot.mk_eq_zero]
    intro hdvd
    rcases hPirr.prime.dvd_mul.mp hdvd with h1 | h2
    · exact hP01 h1
    · exact not_dvd_derivative hP hPirr h2
  let c : ResidueFieldPoly P := d₀⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hd₀_ne
  let S : Finset (ResidueFieldPoly P) :=
    Finset.univ.filter (fun y ↦ y ≠ 0 ∧
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (c * y⁻¹) = 0)
  have hpsi_eq : ∀ h : F2Poly, ¬ (P ∣ h) →
      psiPrime P (P * h) =
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) (c * (AdjoinRoot.mk P h)⁻¹) := by
    intro h hndvd
    have hdvd1 : P ∣ P * h := dvd_mul_right P h
    have hdvd2 : ¬ (P ^ 2 ∣ P * h) := by
      rw [sq]
      intro hd2
      exact hndvd ((mul_dvd_mul_iff_left hP.ne_zero).mp hd2)
    have hdiv : (P * h) /ₘ P = h := by
      have hrem : (0 : F2Poly).degree < P.degree := by
        rw [degree_zero, degree_eq_natDegree hP.ne_zero]; exact WithBot.bot_lt_coe _
      exact (div_modByMonic_unique h 0 hP ⟨by ring, hrem⟩).1
    rw [psiPrime_of_exact_dvd hP hPirr hP01 hdvd1 hdvd2, hdiv]
    have hreorder : AdjoinRoot.mk P (X * (X + 1) * h * derivative P) =
        d₀ * AdjoinRoot.mk P h := by
      dsimp [d₀]
      rw [← map_mul]
      congr 1
      ring
    rw [hreorder, mul_inv]
  have hiff : ∀ h : F2Poly,
      (¬ (P ∣ h) ∧ psiPrime P (P * h) = 0) ↔ AdjoinRoot.mk P h ∈ S := by
    intro h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne_iff : ¬ (P ∣ h) ↔ AdjoinRoot.mk P h ≠ 0 := (AdjoinRoot.mk_eq_zero).not.symm
    constructor
    · rintro ⟨hndvd, hpsi⟩
      refine ⟨hne_iff.mp hndvd, ?_⟩
      rwa [← hpsi_eq h hndvd]
    · rintro ⟨hy_ne, htr⟩
      have hndvd : ¬ (P ∣ h) := hne_iff.mpr hy_ne
      exact ⟨hndvd, (hpsi_eq h hndvd).trans htr⟩
  let toQ : ResidueFieldPoly P ≃ F2Poly ⧸ Ideal.span {P} := (adjoinRootEquivQuotient P).toEquiv
  let S' : Finset (F2Poly ⧸ Ideal.span {P}) := S.map toQ.toEmbedding
  have hfilt : psiZeroPolys P 1 n = monicCongrSet P n S' := by
    ext h
    simp only [mem_psiZeroPolys_one_iff, mem_monicCongrSet_iff]
    have hmem_iff : Ideal.Quotient.mk (Ideal.span {P}) h ∈ S' ↔ AdjoinRoot.mk P h ∈ S := by
      simp only [S', toQ, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hy, hyh⟩ ↦ by
          have : y = AdjoinRoot.mk P h :=
            toQ.injective (hyh.trans (adjoinRootEquivQuotient_mk P h).symm)
          rwa [← this],
        fun hy ↦ ⟨AdjoinRoot.mk P h, hy, adjoinRootEquivQuotient_mk P h⟩⟩
    rw [hmem_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff h
  rw [hfilt, card_monicCongrSet hP (by omega) hn S', mul_comm S'.card]
  congr 1
  have hS_card : S'.card = Nat.card {y : ResidueFieldPoly P // y ≠ 0 ∧
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (c * y⁻¹) = 0} := by
    dsimp only [S', S]
    rw [Finset.card_map]
    exact card_univ_filter_eq_natCard _
  rw [hS_card]
  exact card_ne_zero_trace_mul_inv_eq_zero hP hPirr hc_ne

-- Section 3, Theorem 3(i) (`thm:C`(i), proportion)
/-- Simple-pole local zero-locus proportion: for a monic irreducible `P : F2Poly` of degree
`j ≥ 2` and any `n ≥ j` (with `Q = P.polyNorm = 2 ^ j`), the proportion of admissible monic
polynomials `h` of degree `n` (`P ∤ h`) with `psiPrime P (P * h) = 0` equals
`(Q - 2) / (2 * (Q - 1))`. -/
theorem prop_psiZeroPolys_simple {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    ((psiZeroPolys P 1 n).card : ℝ) / ((admissiblePolys P n).card : ℝ) =
      ((P.polyNorm : ℝ) - 2) / (2 * ((P.polyNorm : ℝ) - 1)) := by
  rw [card_psiZeroPolys_simple hP hPirr hdeg hn, card_admissiblePolys_prime hP hPirr hn,
    hP.polyNorm, Nat.card_zmod]
  have h1 : 1 ≤ 2 ^ (P.natDegree - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 2 ^ P.natDegree := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  have hpow_ne : ((2 : ℝ) ^ (n - P.natDegree)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ hpow_ne]
  have hpow_j : (2 : ℝ) ^ P.natDegree = 2 * (2 : ℝ) ^ (P.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree), pow_succ']
  have hden_ne : (2 : ℝ) ^ P.natDegree - 1 ≠ 0 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
      have : (4 : ℕ) ≤ 2 ^ P.natDegree := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ P.natDegree := Nat.pow_le_pow_right (by omega) hdeg
      exact_mod_cast this
    linarith
  have h2den_ne : 2 * ((2 : ℝ) ^ P.natDegree - 1) ≠ 0 := mul_ne_zero (by norm_num) hden_ne
  rw [div_eq_div_iff hden_ne h2den_ne, hpow_j]
  ring

/-! ### 2. Theorem 3(ii) — Higher-Order Local Distribution (`thm:C`(ii)) -/

private lemma factorization_prime_pow_mul_of_not_dvd {P h : F2Poly}
    (hPirr : Irreducible P) (hndvd : ¬ (P ∣ h)) (e : ℕ) :
    factorization (P ^ e * h) P = e := by
  have hh0 : h ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero P)
  have hPe0 : P ^ e ≠ 0 := pow_ne_zero e hPirr.ne_zero
  rw [factorization_mul hPe0 hh0, factorization_pow, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, factorization_irreducible_f2Poly hPirr,
    Finsupp.single_eq_same, mul_one]
  have hfh : factorization h P = 0 := by
    by_contra hne
    have hpos : 1 ≤ factorization h P := Nat.pos_of_ne_zero hne
    have hdvd : P ^ 1 ∣ h := (pow_dvd_iff_le_factorization hPirr hh0 1).mpr hpos
    rw [pow_one] at hdvd
    exact hndvd hdvd
  omega

private lemma prime_pow_mul_divByMonic {P : F2Poly} (hP : P.Monic) (e : ℕ) (h : F2Poly) :
    (P ^ e * h) /ₘ P ^ e = h := by
  have hrem : (0 : F2Poly).degree < (P ^ e).degree := by
    rw [degree_zero, degree_eq_natDegree (hP.pow e).ne_zero]; exact WithBot.bot_lt_coe _
  exact (div_modByMonic_unique h 0 (hP.pow e) ⟨by ring, hrem⟩).1

private lemma exists_inv_denom_mod_pow {P H : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (e : ℕ) (hndvd : ¬ (P ∣ H)) :
    ∃ U : F2Poly, Ideal.Quotient.mk (Ideal.span {P ^ e})
      (X * (X + 1) * H * derivative P * U) = 1 := by
  have hP01 : ¬ (P ∣ X * (X + 1)) := not_dvd_X_mul_X_add_one hPirr hdeg
  have hdP : ¬ (P ∣ derivative P) := not_dvd_derivative hP hPirr
  have hcop : IsCoprime (X * (X + 1) * H * derivative P) (P ^ e) := by
    have h1 : IsCoprime P (X * (X + 1)) := (hPirr.prime.coprime_iff_not_dvd).mpr hP01
    have h2 : IsCoprime P H := (hPirr.prime.coprime_iff_not_dvd).mpr hndvd
    have h3 : IsCoprime P (derivative P) := (hPirr.prime.coprime_iff_not_dvd).mpr hdP
    exact ((h1.mul_right h2).mul_right h3).symm.pow_right
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {P ^ e})
      (X * (X + 1) * H * derivative P)) := by
    have hq := hcop.map (Ideal.Quotient.mk (Ideal.span {P ^ e}))
    have hz : Ideal.Quotient.mk (Ideal.span {P ^ e}) (P ^ e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rwa [hz, isCoprime_zero_right] at hq
  refine ⟨Quotient.out (hunit.unit⁻¹).val, ?_⟩
  rw [map_mul, Ideal.Quotient.mk_out]
  exact hunit.unit.mul_inv

private lemma psiPrime_prime_pow_mul_of_inv {P h U : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 1 ≤ e) (hndvd : ¬ (P ∣ h))
    (hU : Ideal.Quotient.mk (Ideal.span {P ^ e})
      (X * (X + 1) * h * derivative P * U) = 1) :
    psiPrime P (P ^ e * h) =
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (pAdicDigit P (e - 1) U) := by
  have hh0 : h ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero P)
  have hf0 : P ^ e * h ≠ 0 := mul_ne_zero (pow_ne_zero e hP.ne_zero) hh0
  have hfac : factorization (P ^ e * h) P = e :=
    factorization_prime_pow_mul_of_not_dvd hPirr hndvd e
  have h0 := psiPrime_eq_trace_pAdicDigit_of_mul_modEq (u := U) hP hPirr hf0
    (by omega : 1 ≤ factorization (P ^ e * h) P) (not_dvd_X_mul_X_add_one hPirr hdeg)
  rw [hfac, prime_pow_mul_divByMonic hP e h] at h0
  exact h0 hU

private noncomputable def psiUnit (P : F2Poly) (e : ℕ)
    (u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ) : ZMod 2 :=
  psiPrime P (P ^ e * Quotient.out u.val)

private lemma psiPrime_prime_pow_mul_eq_psiUnit {P h : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 1 ≤ e) (hndvd : ¬ (P ∣ h))
    (u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ)
    (hu : Ideal.Quotient.mk (Ideal.span {P ^ e}) h = u.val) :
    psiPrime P (P ^ e * h) = psiUnit P e u := by
  set H₀ := Quotient.out u.val
  have hH₀_mk : Ideal.Quotient.mk (Ideal.span {P ^ e}) H₀ = u.val := Ideal.Quotient.mk_out u.val
  have hH₀_ndvd : ¬ (P ∣ H₀) :=
    (not_dvd_iff_isUnit_quot_mk_pow hPirr he).mpr (hH₀_mk ▸ u.isUnit)
  obtain ⟨U, hU_inv⟩ := exists_inv_denom_mod_pow hP hPirr hdeg e hH₀_ndvd
  have hU_inv_h : Ideal.Quotient.mk (Ideal.span {P ^ e})
      (X * (X + 1) * h * derivative P * U) = 1 := by
    have heq : Ideal.Quotient.mk (Ideal.span {P ^ e}) (X * (X + 1) * h * derivative P * U) =
        Ideal.Quotient.mk (Ideal.span {P ^ e}) (X * (X + 1) * H₀ * derivative P * U) := by
      simp only [map_mul, hu, hH₀_mk]
    rw [heq, hU_inv]
  rw [psiPrime_prime_pow_mul_of_inv hP hPirr hdeg he hndvd hU_inv_h, psiUnit,
    psiPrime_prime_pow_mul_of_inv hP hPirr hdeg he hH₀_ndvd hU_inv]

private noncomputable def embedShift {P : F2Poly} (e : ℕ) (s : ResidueFieldPoly P) :
    F2Poly ⧸ Ideal.span {P ^ e} :=
  Ideal.Quotient.mk (Ideal.span {P ^ e}) (P ^ (e - 1) * Quotient.out s)

private lemma embedShift_eq_mk {P : F2Poly} {e : ℕ} (he : 1 ≤ e) (S : F2Poly) :
    embedShift e (AdjoinRoot.mk P S) =
      Ideal.Quotient.mk (Ideal.span {P ^ e}) (P ^ (e - 1) * S) := by
  dsimp [embedShift]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hdiff : Quotient.out (AdjoinRoot.mk P S) - S ∈ Ideal.span {P} := by
    rw [← Ideal.Quotient.eq]
    exact Ideal.Quotient.mk_out _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff
  refine ⟨w, ?_⟩
  have he_eq : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  calc P ^ (e - 1) * Quotient.out (AdjoinRoot.mk P S) - P ^ (e - 1) * S
      = P ^ (e - 1) * (Quotient.out (AdjoinRoot.mk P S) - S) := by ring
    _ = P ^ (e - 1) * (P * w) := by rw [hw]
    _ = P ^ ((e - 1) + 1) * w := by rw [pow_succ]; ring
    _ = P ^ e * w := by rw [← he_eq]

private lemma embedShift_mul_embedShift {P : F2Poly} {e : ℕ} (he : 2 ≤ e)
    (s₁ s₂ : ResidueFieldPoly P) :
    embedShift e s₁ * embedShift e s₂ = 0 := by
  dsimp [embedShift]
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have he_le : e ≤ (e - 1) + (e - 1) := by omega
  have hpow_dvd : P ^ e ∣ P ^ ((e - 1) + (e - 1)) := pow_dvd_pow P he_le
  have hring : P ^ (e - 1) * Quotient.out s₁ * (P ^ (e - 1) * Quotient.out s₂) =
      P ^ ((e - 1) + (e - 1)) * (Quotient.out s₁ * Quotient.out s₂) := by
    rw [pow_add]; ring
  rw [hring]
  exact dvd_mul_of_dvd_left hpow_dvd _

private lemma embedShift_add {P : F2Poly} {e : ℕ} (he : 1 ≤ e)
    (s₁ s₂ : ResidueFieldPoly P) :
    embedShift e (s₁ + s₂) = embedShift e s₁ + embedShift e s₂ := by
  obtain ⟨S₁, rfl⟩ := AdjoinRoot.mk_surjective (g := P) s₁
  obtain ⟨S₂, rfl⟩ := AdjoinRoot.mk_surjective (g := P) s₂
  rw [← map_add, embedShift_eq_mk he (S₁ + S₂), embedShift_eq_mk he S₁,
    embedShift_eq_mk he S₂, mul_add, map_add]

private noncomputable def shiftUnit {P : F2Poly} {e : ℕ} (he : 2 ≤ e)
    (s : ResidueFieldPoly P) : (F2Poly ⧸ Ideal.span {P ^ e})ˣ where
  val := 1 + embedShift e s
  inv := 1 + embedShift e s
  val_inv := by
    have hchar2 : ∀ x : F2Poly ⧸ Ideal.span {P ^ e}, x + x = 0 := by
      intro x
      obtain ⟨X₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_add, CharTwo.add_self_eq_zero X₀, map_zero]
    calc (1 + embedShift e s) * (1 + embedShift e s)
        = 1 + (embedShift e s + embedShift e s) + embedShift e s * embedShift e s := by ring
      _ = 1 + 0 + 0 := by rw [hchar2, embedShift_mul_embedShift he]
      _ = 1 := by ring
  inv_val := by
    have hchar2 : ∀ x : F2Poly ⧸ Ideal.span {P ^ e}, x + x = 0 := by
      intro x
      obtain ⟨X₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_add, CharTwo.add_self_eq_zero X₀, map_zero]
    calc (1 + embedShift e s) * (1 + embedShift e s)
        = 1 + (embedShift e s + embedShift e s) + embedShift e s * embedShift e s := by ring
      _ = 1 + 0 + 0 := by rw [hchar2, embedShift_mul_embedShift he]
      _ = 1 := by ring

private lemma shiftUnit_add {P : F2Poly} {e : ℕ} (he : 2 ≤ e)
    (s₁ s₂ : ResidueFieldPoly P) :
    shiftUnit he (s₁ + s₂) = shiftUnit he s₁ * shiftUnit he s₂ := by
  ext
  change 1 + embedShift e (s₁ + s₂) = (1 + embedShift e s₁) * (1 + embedShift e s₂)
  rw [embedShift_add (by omega) s₁ s₂]
  calc 1 + (embedShift e s₁ + embedShift e s₂)
      = 1 + embedShift e s₁ + embedShift e s₂ + 0 := by ring
    _ = 1 + embedShift e s₁ + embedShift e s₂ + embedShift e s₁ * embedShift e s₂ := by
          rw [embedShift_mul_embedShift he]
    _ = (1 + embedShift e s₁) * (1 + embedShift e s₂) := by ring

private lemma psiUnit_mul_shiftUnit {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 2 ≤ e) (u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    ∃ u₀ : ResidueFieldPoly P, u₀ ≠ 0 ∧
      ∀ s : ResidueFieldPoly P,
        psiUnit P e (u * shiftUnit he s) =
          psiUnit P e u + Algebra.trace (ZMod 2) (ResidueFieldPoly P) (u₀ * s) := by
  dsimp only
  have : Fact (Irreducible P) := ⟨hPirr⟩
  set H := Quotient.out u.val
  have hH_mk : Ideal.Quotient.mk (Ideal.span {P ^ e}) H = u.val := Ideal.Quotient.mk_out u.val
  have hH_ndvd : ¬ (P ∣ H) :=
    (not_dvd_iff_isUnit_quot_mk_pow hPirr (by omega)).mpr (hH_mk ▸ u.isUnit)
  obtain ⟨U₀, hU₀_inv⟩ := exists_inv_denom_mod_pow hP hPirr hdeg e hH_ndvd
  let u₀ : ResidueFieldPoly P := AdjoinRoot.mk P U₀
  have hu₀_ne : u₀ ≠ 0 := by
    rw [ne_eq, AdjoinRoot.mk_eq_zero]
    intro hdvd_U₀
    have hdvd_1 : P ∣ 1 := by
      have hsub : P ^ e ∣ X * (X + 1) * H * derivative P * U₀ - 1 := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
          hU₀_inv, sub_self]
      have hPe_dvd : P ∣ P ^ e := dvd_pow_self P (by omega)
      have hd1 : P ∣ X * (X + 1) * H * derivative P * U₀ - 1 := dvd_trans hPe_dvd hsub
      have hd2 : P ∣ X * (X + 1) * H * derivative P * U₀ := dvd_mul_of_dvd_right hdvd_U₀ _
      simpa using dvd_sub hd2 hd1
    exact hPirr.not_isUnit (isUnit_of_dvd_one hdvd_1)
  refine ⟨u₀, hu₀_ne, fun s ↦ ?_⟩
  obtain ⟨S, rfl⟩ := AdjoinRoot.mk_surjective (g := P) s
  let H' := H * (1 + P ^ (e - 1) * S)
  let U₁ := U₀ * (1 + P ^ (e - 1) * S)
  have hH'_mk : Ideal.Quotient.mk (Ideal.span {P ^ e}) H' =
      (u * shiftUnit he (AdjoinRoot.mk P S)).val := by
    rw [Units.val_mul]
    change Ideal.Quotient.mk (Ideal.span {P ^ e}) (H * (1 + P ^ (e - 1) * S)) =
      u.val * (1 + embedShift e (AdjoinRoot.mk P S))
    rw [map_mul, map_add, map_one, hH_mk, embedShift_eq_mk (by omega) S]
  have hH'_ndvd : ¬ (P ∣ H') :=
    (not_dvd_iff_isUnit_quot_mk_pow hPirr (by omega)).mpr (hH'_mk ▸ (u * shiftUnit he _).isUnit)
  have hsq_mod : Ideal.Quotient.mk (Ideal.span {P ^ e})
      ((1 + P ^ (e - 1) * S) * (1 + P ^ (e - 1) * S)) = 1 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {P ^ e}) (1 + P ^ (e - 1) * S) =
        (shiftUnit he (AdjoinRoot.mk P S)).val := by
      change Ideal.Quotient.mk (Ideal.span {P ^ e}) (1 + P ^ (e - 1) * S) =
        1 + embedShift e (AdjoinRoot.mk P S)
      rw [map_add, map_one, embedShift_eq_mk (by omega) S]
    rw [map_mul, h1, ← Units.val_mul, ← shiftUnit_add he, adjoinRoot_add_self]
    have h0 : shiftUnit he (0 : ResidueFieldPoly P) = 1 := by
      ext
      change 1 + embedShift e (0 : ResidueFieldPoly P) = 1
      have he0 : embedShift e (0 : ResidueFieldPoly P) = 0 := by
        rw [← map_zero (AdjoinRoot.mk P), embedShift_eq_mk (by omega) 0, mul_zero, map_zero]
      rw [he0, add_zero]
    rw [h0, Units.val_one]
  have hU₁_inv : Ideal.Quotient.mk (Ideal.span {P ^ e})
      (X * (X + 1) * H' * derivative P * U₁) = 1 := by
    have hprod : X * (X + 1) * H' * derivative P * U₁ =
        (X * (X + 1) * H * derivative P * U₀) *
          ((1 + P ^ (e - 1) * S) * (1 + P ^ (e - 1) * S)) := by
      dsimp [H', U₁]; ring
    rw [hprod, map_mul, hU₀_inv, hsq_mod, mul_one]
  rw [← psiPrime_prime_pow_mul_eq_psiUnit hP hPirr hdeg (by omega) hH'_ndvd _ hH'_mk,
    psiPrime_prime_pow_mul_of_inv hP hPirr hdeg (by omega) hH'_ndvd hU₁_inv]
  have hU₁_eq : U₁ = U₀ + P ^ (e - 1) * (U₀ * S) := by dsimp [U₁]; ring
  rw [hU₁_eq, pAdicDigit_add_pow_mul hP (e - 1), map_add, map_mul]
  have hpsi_u : psiUnit P e u =
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (pAdicDigit P (e - 1) U₀) :=
    psiPrime_prime_pow_mul_of_inv hP hPirr hdeg (by omega) hH_ndvd hU₀_inv
  rw [hpsi_u]

private lemma card_shift_psiUnit_eq_zero {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 2 ≤ e) (u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ) :
    2 * Nat.card {s : ResidueFieldPoly P // psiUnit P e (u * shiftUnit he s) = 0} =
      Nat.card (ResidueFieldPoly P) := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  obtain ⟨u₀, hu₀, hshift⟩ := psiUnit_mul_shiftUnit hP hPirr hdeg he u
  have hbij : Nat.card {s : ResidueFieldPoly P // psiUnit P e (u * shiftUnit he s) = 0} =
      Nat.card {y : ResidueFieldPoly P //
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) y = psiUnit P e u} := by
    refine Nat.card_congr
      { toFun := fun s ↦ ⟨u₀ * s.1, by
          have hs := s.2
          rw [hshift s.1] at hs
          exact ((zmod2_add_eq_zero_iff _ _).mp hs).symm⟩
        invFun := fun y ↦ ⟨u₀⁻¹ * y.1, by
          rw [hshift (u₀⁻¹ * y.1), ← mul_assoc, mul_inv_cancel₀ hu₀, one_mul, y.2]
          exact (zmod2_add_eq_zero_iff _ _).mpr rfl⟩
        left_inv := fun s ↦ Subtype.ext (by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu₀, one_mul])
        right_inv := fun y ↦ Subtype.ext (by
          dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu₀, one_mul]) }
  rw [hbij, card_trace_eq_fiber hP hPirr (psiUnit P e u), card_adjoinRoot_of_monic hP]
  have hpow : 2 ^ P.natDegree = 2 * 2 ^ (P.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree), pow_succ']
  exact hpow.symm

private lemma two_mul_card_psiUnit_eq_zero {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 2 ≤ e) :
    2 * Nat.card {u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ // psiUnit P e u = 0} =
      Nat.card (F2Poly ⧸ Ideal.span {P ^ e})ˣ := by
  classical
  have hPe : (P ^ e).Monic := hP.pow e
  have : Finite (F2Poly ⧸ Ideal.span {P ^ e}) := finite_quotient_span hPe
  have : Finite (ResidueFieldPoly P) := finite_adjoinRoot_of_monic hP
  let : Fintype (F2Poly ⧸ Ideal.span {P ^ e})ˣ := Fintype.ofFinite _
  let : Fintype (ResidueFieldPoly P) := Fintype.ofFinite _
  have hsum_u : ∑ u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ,
      2 * (Finset.univ.filter (fun s : ResidueFieldPoly P ↦
        psiUnit P e (u * shiftUnit he s) = 0)).card =
      Fintype.card (ResidueFieldPoly P) * Fintype.card (F2Poly ⧸ Ideal.span {P ^ e})ˣ := by
    have hterm : ∀ u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ,
        2 * (Finset.univ.filter (fun s : ResidueFieldPoly P ↦
          psiUnit P e (u * shiftUnit he s) = 0)).card =
        Fintype.card (ResidueFieldPoly P) := by
      intro u
      rw [card_univ_filter_eq_natCard, ← Nat.card_eq_fintype_card]
      exact card_shift_psiUnit_eq_zero hP hPirr hdeg he u
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have hsum_s : ∑ u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ,
      2 * (Finset.univ.filter (fun s : ResidueFieldPoly P ↦
        psiUnit P e (u * shiftUnit he s) = 0)).card =
      Fintype.card (ResidueFieldPoly P) *
        (2 * (Finset.univ.filter (fun u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ ↦
          psiUnit P e u = 0)).card) := by
    rw [← Finset.mul_sum]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ s : ResidueFieldPoly P,
        ∑ u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ,
          (if psiUnit P e (u * shiftUnit he s) = 0 then 1 else 0) =
        ∑ u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ,
          (if psiUnit P e u = 0 then 1 else 0) := fun s ↦
      Fintype.sum_equiv (Equiv.mulRight (shiftUnit he s)) _ _ fun _ ↦ rfl
    rw [Finset.sum_congr rfl fun s _ ↦ hinner s, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hsum_u] at hsum_s
  have hpos : 0 < Fintype.card (ResidueFieldPoly P) := Fintype.card_pos
  have hcancel : 2 * (Finset.univ.filter (fun u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ ↦
      psiUnit P e u = 0)).card = Fintype.card (F2Poly ⧸ Ideal.span {P ^ e})ˣ :=
    Nat.eq_of_mul_eq_mul_left hpos hsum_s.symm
  rw [← card_univ_filter_eq_natCard, Nat.card_eq_fintype_card]
  exact hcancel

-- Section 3, Theorem 3(ii) (`thm:C`(ii), exact half)
/-- Higher-order pole local equidistribution: for a monic irreducible `P : F2Poly` of degree
`j ≥ 2`, any `e ≥ 2`, and any `n ≥ e * j`, the number of monic polynomials `h` of degree `n` with
`P ∤ h` and `psiPrime P (P ^ e * h) = 0` is exactly half of the admissible polynomials `h`. -/
theorem card_psiZeroPolys_higher {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e n : ℕ} (he : 2 ≤ e) (hn : e * P.natDegree ≤ n) :
    2 * (psiZeroPolys P e n).card = (admissiblePolys P n).card := by
  classical
  have hPe : (P ^ e).Monic := hP.pow e
  have hPe_deg : (P ^ e).natDegree = e * P.natDegree := hP.natDegree_pow e
  have hPe_pos : 1 ≤ (P ^ e).natDegree := by
    rw [hPe_deg]; exact Nat.mul_pos (by omega) hPirr.natDegree_pos
  have : Finite (F2Poly ⧸ Ideal.span {P ^ e}) := finite_quotient_span hPe
  let : Fintype (F2Poly ⧸ Ideal.span {P ^ e}) := Fintype.ofFinite _
  let : Fintype (F2Poly ⧸ Ideal.span {P ^ e})ˣ := Fintype.ofFinite _
  let S₀ : Finset (F2Poly ⧸ Ideal.span {P ^ e}) :=
    (Finset.univ.filter (fun u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ ↦
      psiUnit P e u = 0)).image Units.val
  have hfilt : psiZeroPolys P e n = monicCongrSet (P ^ e) n S₀ := by
    ext h
    simp only [mem_psiZeroPolys_iff, mem_monicCongrSet_iff, S₀, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hndvd, hpsi⟩
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {P ^ e}) h) :=
        (not_dvd_iff_isUnit_quot_mk_pow hPirr (by omega)).mp hndvd
      refine ⟨hu.unit, ?_, rfl⟩
      rw [← psiPrime_prime_pow_mul_eq_psiUnit hP hPirr hdeg (by omega) hndvd hu.unit rfl]
      exact hpsi
    · rintro ⟨u, hpsi_u, hmk⟩
      have hndvd : ¬ (P ∣ h) :=
        (not_dvd_iff_isUnit_quot_mk_pow hPirr (by omega)).mpr (hmk ▸ u.isUnit)
      refine ⟨hndvd, ?_⟩
      rw [psiPrime_prime_pow_mul_eq_psiUnit hP hPirr hdeg (by omega) hndvd u hmk.symm]
      exact hpsi_u
  rw [hfilt, card_monicCongrSet hPe hPe_pos (by omega) S₀]
  have hS₀_card : S₀.card =
      Nat.card {u : (F2Poly ⧸ Ideal.span {P ^ e})ˣ // psiUnit P e u = 0} := by
    dsimp only [S₀]
    rw [Finset.card_image_of_injective _ Units.val_injective, card_univ_filter_eq_natCard]
  have hpow_diff : (2 ^ P.natDegree) ^ e - (2 ^ P.natDegree) ^ (e - 1) =
      (2 ^ P.natDegree - 1) * 2 ^ ((e - 1) * P.natDegree) := by
    rw [← pow_mul, ← pow_mul, mul_comm P.natDegree e, mul_comm P.natDegree (e - 1)]
    have hsplit : e * P.natDegree = (e - 1) * P.natDegree + P.natDegree := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e)]
      rw [Nat.add_mul, one_mul]
    rw [hsplit, pow_add, ← Nat.mul_sub_one]
    ring
  rw [hS₀_card, ← mul_assoc, two_mul_card_psiUnit_eq_zero hP hPirr hdeg he,
    ← Polynomial.polyTotient_of_ne_zero hPe.ne_zero,
    Polynomial.polyTotient_prime_pow hPirr (by omega), hP.polyNorm, Nat.card_zmod, hPe_deg,
    hpow_diff, card_admissiblePolys_prime_pow hP hPirr (by omega) hn]
  ring

/-- Closed-form count `2 ^ (n - 1) - 2 ^ (n - P.natDegree - 1)` for `(psiZeroPolys P e n).card` in
the higher-order pole regime `2 ≤ e` and `e * P.natDegree ≤ n`. -/
theorem card_psiZeroPolys_higher_eq {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e n : ℕ} (he : 2 ≤ e) (hn : e * P.natDegree ≤ n) :
    (psiZeroPolys P e n).card = 2 ^ (n - 1) - 2 ^ (n - P.natDegree - 1) := by
  have h2 := card_psiZeroPolys_higher hP hPirr hdeg he hn
  rw [card_admissiblePolys_prime_pow_sub hP hPirr (by omega) hn] at h2
  have hn_ge : P.natDegree + 1 ≤ n := by
    have : 2 * P.natDegree ≤ e * P.natDegree := Nat.mul_le_mul_right _ he
    omega
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hpow2 : 2 ^ (n - P.natDegree) = 2 * 2 ^ (n - P.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - P.natDegree), pow_succ']
  rw [hpow1, hpow2] at h2
  omega

-- Section 3, Theorem 3(ii) (`thm:C`(ii), proportion `1 / 2`)
/-- Higher-order pole local zero-locus proportion: for a monic irreducible `P : F2Poly` of degree
`j ≥ 2`, any `e ≥ 2`, and any `n ≥ e * j`, the proportion of admissible monic polynomials `h` of
degree `n` (`P ∤ h`) with `psiPrime P (P ^ e * h) = 0` equals `1 / 2`. -/
theorem prop_psiZeroPolys_higher {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e n : ℕ} (he : 2 ≤ e) (hn : e * P.natDegree ≤ n) :
    ((psiZeroPolys P e n).card : ℝ) / ((admissiblePolys P n).card : ℝ) = (1 : ℝ) / 2 := by
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (card_psiZeroPolys_higher hP hPirr hdeg he hn)
  push_cast at h2
  have hadm_pos : 0 < (admissiblePolys P n).card := by
    rw [card_admissiblePolys_prime_pow hP hPirr (by omega) hn]
    have hpow1 : 0 < 2 ^ (n - e * P.natDegree) := pow_pos (by omega) _
    have hpow2 : 0 < 2 ^ ((e - 1) * P.natDegree) := pow_pos (by omega) _
    have hpow3 : 1 ≤ 2 ^ P.natDegree - 1 := by
      have : 4 ≤ 2 ^ P.natDegree := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ P.natDegree := Nat.pow_le_pow_right (by omega) hdeg
      omega
    exact Nat.mul_pos hpow1 (Nat.mul_pos hpow2 hpow3)
  have hadm_ne : ((admissiblePolys P n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hadm_pos.ne'
  rw [div_eq_div_iff hadm_ne (by norm_num)]
  ring_nf at h2 ⊢
  exact h2

/-! ### 3. Sharpness Witness Below Threshold (`sec:num`, lines 311–314) -/

private lemma monic_deg2_f2Poly_cases {h : F2Poly} (hm : h.Monic) (hd : h.natDegree = 2) :
    h = X ^ 2 ∨ h = X ^ 2 + 1 ∨ h = X ^ 2 + X ∨ h = X ^ 2 + X + 1 := by
  have hcoeff2 : h.coeff 2 = 1 := by
    have hlc := hm.leadingCoeff
    rw [leadingCoeff, hd] at hlc
    exact hlc
  have hzero : ∀ k : ℕ, 3 ≤ k → h.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt (by omega)
  rcases zmod2_eq_zero_or_one (h.coeff 1) with hc1 | hc1 <;>
    rcases zmod2_eq_zero_or_one (h.coeff 0) with hc0 | hc0
  · left; ext k
    rcases Nat.lt_trichotomy k 2 with hlt | rfl | hgt
    · interval_cases k <;> simp [hc0, hc1]
    · simp [hcoeff2]
    · simp [hzero k (by omega), coeff_X_pow,
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 2))]
  · right; left; ext k
    rcases Nat.lt_trichotomy k 2 with hlt | rfl | hgt
    · interval_cases k <;> simp [hc0, hc1, coeff_one]
    · simp [hcoeff2, coeff_one]
    · simp [hzero k (by omega), coeff_X_pow, coeff_one,
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 2)),
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 0))]
  · right; right; left; ext k
    rcases Nat.lt_trichotomy k 2 with hlt | rfl | hgt
    · interval_cases k <;> simp [hc0, hc1]
    · simp [hcoeff2, coeff_X]
    · simp [hzero k (by omega), coeff_X_pow, coeff_X,
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 2)),
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : 1 ≠ k))]
  · right; right; right; ext k
    rcases Nat.lt_trichotomy k 2 with hlt | rfl | hgt
    · interval_cases k <;> simp [hc0, hc1, coeff_one]
    · simp [hcoeff2, coeff_one, coeff_X]
    · simp [hzero k (by omega), coeff_X_pow, coeff_X, coeff_one,
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 2)),
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : 1 ≠ k)),
        ite_eq_right_iff.mpr (fun a ↦ absurd a (by omega : k ≠ 0))]

private lemma irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : F2Poly) := by
  have hm : (X ^ 2 + X + 1 : F2Poly).Monic := by
    have hdeg : (X + 1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
      rw [← C_1, degree_X_add_C, degree_X_pow]; exact by decide
    simpa [add_assoc] using (monic_X_pow 2 (R := ZMod 2)).add_of_left hdeg
  have hdeg2 : (X ^ 2 + X + 1 : F2Poly).natDegree = 2 := by
    have hdeg : (X + 1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
      rw [← C_1, degree_X_add_C, degree_X_pow]; exact by decide
    have h1 := Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_add_eq_left_of_degree_lt hdeg)
    rw [natDegree_X_pow] at h1
    simpa [add_assoc] using h1
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hm.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hm.ne_zero (by rw [hab, h0, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg2]
  have hno_root : ∀ r : ZMod 2, (X ^ 2 + X + 1 : F2Poly).eval r ≠ 0 := by
    intro r
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp
    · simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
  by_cases ha1 : a.natDegree = 1
  · have ha_lin : a = X + C (a.coeff 0) := by
      ext k
      rcases Nat.lt_trichotomy k 1 with hlt | rfl | hgt
      · interval_cases k; simp
      · have hlc : a.leadingCoeff = 1 := (zmod2_eq_zero_or_one _).resolve_left
          (leadingCoeff_ne_zero.mpr ha0)
        have hc1 : a.coeff 1 = 1 := by rw [leadingCoeff, ha1] at hlc; exact hlc
        simp [hc1]
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k), coeff_X, coeff_C,
          ite_eq_right_iff.mpr (fun a_1 ↦ absurd a_1 (by omega : 1 ≠ k)),
          ite_eq_right_iff.mpr (fun a_1 ↦ absurd a_1 (by omega : k ≠ 0))]
    have ha_zero : (X + C (a.coeff 0)).eval (a.coeff 0) = 0 := by
      simp [CharTwo.add_self_eq_zero]
    have hev : (X + C (a.coeff 0)).eval (a.coeff 0) * b.eval (a.coeff 0) =
        (X ^ 2 + X + 1 : F2Poly).eval (a.coeff 0) := by
      rw [← eval_mul, ← ha_lin, ← hab]
    rw [ha_zero, zero_mul] at hev
    exact False.elim (hno_root (a.coeff 0) hev.symm)
  · by_cases hb1 : b.natDegree = 1
    · have hb_lin : b = X + C (b.coeff 0) := by
        ext k
        rcases Nat.lt_trichotomy k 1 with hlt | rfl | hgt
        · interval_cases k; simp
        · have hlc : b.leadingCoeff = 1 := (zmod2_eq_zero_or_one _).resolve_left
            (leadingCoeff_ne_zero.mpr hb0)
          have hc1 : b.coeff 1 = 1 := by rw [leadingCoeff, hb1] at hlc; exact hlc
          simp [hc1]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k), coeff_X, coeff_C,
            ite_eq_right_iff.mpr (fun a_1 ↦ absurd a_1 (by omega : 1 ≠ k)),
            ite_eq_right_iff.mpr (fun a_1 ↦ absurd a_1 (by omega : k ≠ 0))]
      have hb_zero : (X + C (b.coeff 0)).eval (b.coeff 0) = 0 := by
        simp [CharTwo.add_self_eq_zero]
      have hev : a.eval (b.coeff 0) * (X + C (b.coeff 0)).eval (b.coeff 0) =
          (X ^ 2 + X + 1 : F2Poly).eval (b.coeff 0) := by
        rw [← eval_mul, ← hb_lin, ← hab]
      rw [hb_zero, mul_zero] at hev
      exact False.elim (hno_root (b.coeff 0) hev.symm)
    · rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0_deg | hb0_deg
      · left
        have ha_c := Polynomial.eq_C_of_natDegree_eq_zero ha0_deg
        have ha_ne : a.coeff 0 ≠ 0 := fun h0 ↦ ha0 (by rw [ha_c, h0, map_zero])
        have ha_one : a.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left ha_ne
        rw [ha_c, ha_one, map_one]
        exact isUnit_one
      · right
        have hb_c := Polynomial.eq_C_of_natDegree_eq_zero hb0_deg
        have hb_ne : b.coeff 0 ≠ 0 := fun h0 ↦ hb0 (by rw [hb_c, h0, map_zero])
        have hb_one : b.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hb_ne
        rw [hb_c, hb_one, map_one]
        exact isUnit_one

private lemma not_dvd_of_monic_deg2_ne {P h : F2Poly}
    (hP : P.Monic) (hPd : P.natDegree = 2) (hh : h.Monic) (hhd : h.natDegree = 2)
    (hne : h ≠ P) : ¬ (P ∣ h) := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h0 ↦ hh.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := natDegree_mul hP.ne_zero hq0
    rw [← hq, hhd, hPd] at hmul
    omega
  have hq_monic : q.Monic := f2Poly_monic_of_ne_zero hq0
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq1, mul_one] at hq
  exact hne hq

-- Section 4 (`sec:num`, lines 311–314)
/-- Threshold sharpness witness: for $P = T^2 + T + 1$ ($j = 2$), $e = 2$, and $n = 2 < 2 \cdot 2$,
the exact-half identity fails because there are $3$ admissible monic polynomials of degree $2$
coprime to $P$, which is odd, so twice the zero-locus count cannot equal the admissible count. -/
theorem not_half_psiZeroPolys_below_threshold :
    let P : F2Poly := X ^ 2 + X + 1
    P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree ∧ 2 < 2 * P.natDegree ∧
    2 * (psiZeroPolys P 2 2).card ≠ (admissiblePolys P 2).card := by
  dsimp only
  have hP_irr : Irreducible (X ^ 2 + X + 1 : F2Poly) := irreducible_X_sq_add_X_add_one
  have hP_monic : (X ^ 2 + X + 1 : F2Poly).Monic := by
    have hdeg : (X + 1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
      rw [← C_1, degree_X_add_C, degree_X_pow]; exact by decide
    simpa [add_assoc] using (monic_X_pow 2 (R := ZMod 2)).add_of_left hdeg
  have hP_deg : (X ^ 2 + X + 1 : F2Poly).natDegree = 2 := by
    have hdeg : (X + 1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
      rw [← C_1, degree_X_add_C, degree_X_pow]; exact by decide
    have h1 := Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_add_eq_left_of_degree_lt hdeg)
    rw [natDegree_X_pow] at h1
    simpa [add_assoc] using h1
  refine ⟨hP_monic, hP_irr, by omega, by omega, ?_⟩
  have h1_ne_P : (X ^ 2 : F2Poly) ≠ X ^ 2 + X + 1 := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have h2_ne_P : (X ^ 2 + 1 : F2Poly) ≠ X ^ 2 + X + 1 := fun h ↦ by
    have := congrArg (eval 1) h
    simp only [eval_add, eval_pow, eval_X, one_pow, eval_one] at this
    exact absurd this (by decide)
  have h3_ne_P : (X ^ 2 + X : F2Poly) ≠ X ^ 2 + X + 1 := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have hadm_eq : admissiblePolys (X ^ 2 + X + 1) 2 = {X ^ 2, X ^ 2 + 1, X ^ 2 + X} := by
    ext h
    simp only [mem_admissiblePolys_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hhm, hhd, hndvd⟩
      rcases monic_deg2_f2Poly_cases hhm hhd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd dvd_rfl hndvd
    · rintro (rfl | rfl | rfl)
      · exact ⟨monic_X_pow 2, natDegree_X_pow 2,
          not_dvd_of_monic_deg2_ne hP_monic hP_deg (monic_X_pow 2) (natDegree_X_pow 2) h1_ne_P⟩
      · have hdeg0 : (1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
          rw [degree_one, degree_X_pow]; exact by decide
        have hm2 : (X ^ 2 + 1 : F2Poly).Monic := (monic_X_pow 2).add_of_left hdeg0
        have hd2 : (X ^ 2 + 1 : F2Poly).natDegree = 2 := by
          rw [Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_add_eq_left_of_degree_lt hdeg0), natDegree_X_pow]
        exact ⟨hm2, hd2, not_dvd_of_monic_deg2_ne hP_monic hP_deg hm2 hd2 h2_ne_P⟩
      · have hdegX : (X : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
          rw [degree_X, degree_X_pow]; exact by decide
        have hm3 : (X ^ 2 + X : F2Poly).Monic := (monic_X_pow 2).add_of_left hdegX
        have hd3 : (X ^ 2 + X : F2Poly).natDegree = 2 := by
          rw [Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_add_eq_left_of_degree_lt hdegX), natDegree_X_pow]
        exact ⟨hm3, hd3, not_dvd_of_monic_deg2_ne hP_monic hP_deg hm3 hd3 h3_ne_P⟩
  rw [hadm_eq]
  have h12 : (X ^ 2 : F2Poly) ≠ X ^ 2 + 1 := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have h13 : (X ^ 2 : F2Poly) ≠ X ^ 2 + X := fun h ↦ by
    have := congrArg (eval 1) h
    simp only [eval_pow, eval_X, one_pow, eval_add] at this
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11] at this
    exact one_ne_zero this
  have h23 : (X ^ 2 + 1 : F2Poly) ≠ X ^ 2 + X := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have hcard3 : ({X ^ 2, X ^ 2 + 1, X ^ 2 + X} : Finset F2Poly).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  rw [hcard3]
  omega

end Papers.arxiv_2610_02352
