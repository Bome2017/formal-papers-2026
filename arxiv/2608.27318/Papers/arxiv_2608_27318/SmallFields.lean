module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma and Dhiren Kumar Basnet,
   "On Consecutive Non-primitive Elements over Finite Fields", arXiv:2608.27318v1,
   https://arxiv.org/abs/2608.27318v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_27318.Defs

/-!
# Small-Field Exclusions, $\mathbb{F}_{16}$, and Witness Fields ($q = 4, 8, 16, 64, 256, 512$)

Small-field case analysis and explicit field constructions for Bidushi Sharma and Dhiren Kumar
Basnet, *On Consecutive Non-primitive Elements over Finite Fields*
(`main.tex`).

## Main declarations

- `FiniteField.no_isNPPair_of_card_four`, `FiniteField.no_isNTLPair_three_of_card_four`,
  `FiniteField.no_isNPPair_of_card_eight`, `FiniteField.no_isNTLPair_seven_of_card_eight`:
  exclusion of NP and $\mathrm{NT}\ell$ pairs in $\mathbb{F}_4$ and $\mathbb{F}_8$.
- `FiniteField.eq_of_irreducible_zmodTwo_of_natDegree_le_four`,
  `FiniteField.irreducible_zmodTwo_of_natDegree_le_nine`:
  algebraic classification of irreducible polynomials of degree $1 \le d \le 4$ over
  $\mathbb{F}_2$ and irreducibility criterion up to degree $9$.
- `FiniteField.poly16`, `FiniteField.poly64`, `FiniteField.poly256`, `FiniteField.poly512`,
  with irreducibility proofs (`FiniteField.irreducible_poly16`, etc.) and
  `FiniteField.card_adjoinRoot_zmodTwo`.
- `FiniteField.root_poly16_pow_four`, `FiniteField.root_poly16_pow_five`,
  `FiniteField.root_poly16_pow_ten`, `FiniteField.isPrimitiveRoot_root_poly16`,
  `FiniteField.card_npPairFinset_of_card_sixteen`, `FiniteField.exists_isNPPair_of_card_sixteen`,
  `FiniteField.no_isNTLPair_three_of_card_sixteen`: explicit structure of $\mathbb{F}_{16}$,
  exact NP pair count ($2$), and absence of $\mathrm{NT}3$ pairs.
- `FiniteField.exists_isNTLPair_three_of_card_sixtyFour`,
  `FiniteField.exists_isNTLPair_three_of_card_twoHundredFiftySix`,
  `FiniteField.exists_isNTLPair_seven_of_card_fiveHundredTwelve`:
  explicit $\mathrm{NT}3$ and $\mathrm{NT}7$ witnesses for $\mathbb{F}_{64}$,
  $\mathbb{F}_{256}$, and $\mathbb{F}_{512}$.

## Source correspondence

- Section 1 exceptions and Section 2 Remark (lines 419–421):
  `FiniteField.no_isNPPair_of_card_four`, `FiniteField.no_isNTLPair_three_of_card_four`,
  `FiniteField.no_isNPPair_of_card_eight`, `FiniteField.no_isNTLPair_seven_of_card_eight`.
- Section 3 (lines 424–461) and Table 1 (`\label{tab:nt3}`, line 225):
  `FiniteField.poly16`, `FiniteField.irreducible_poly16`,
  `FiniteField.root_poly16_pow_four`, `FiniteField.root_poly16_pow_five`,
  `FiniteField.root_poly16_pow_ten`, `FiniteField.isPrimitiveRoot_root_poly16`,
  `FiniteField.card_npPairFinset_of_card_sixteen`,
  `FiniteField.exists_isNPPair_of_card_sixteen`,
  `FiniteField.no_isNTLPair_three_of_card_sixteen`.
- Section 2 (`\label{L2.2}`, Table 1 `\label{tab:nt3}`, lines 213–267):
  `FiniteField.poly64`, `FiniteField.irreducible_poly64`,
  `FiniteField.exists_isNTLPair_three_of_card_sixtyFour`,
  `FiniteField.poly256`, `FiniteField.irreducible_poly256`,
  `FiniteField.exists_isNTLPair_three_of_card_twoHundredFiftySix`.
- Section 2 (`\label{L2.3}`, Table 2 `\label{tab:nt7}`, lines 295–362):
  `FiniteField.poly512`, `FiniteField.irreducible_poly512`,
  `FiniteField.exists_isNTLPair_seven_of_card_fiveHundredTwelve`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_27318

namespace FiniteField

/-! ### 1. Exclusions for $q = 4$ and $q = 8$ -/

section CardFourAndEight

private lemma eq_one_of_isNonPrimitive_of_prime_sub_one {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F - 1).Prime) {x : F} (hx : IsNonPrimitive x) : x = 1 := by
  rw [isNonPrimitive_iff] at hx
  by_contra hx1
  exact hx.2 (isPrimitiveRoot_of_prime_sub_one hp hx.1 hx1)

private lemma no_isNPPair_of_prime_sub_one {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F - 1).Prime) : ¬ ∃ a b : F, IsNPPair a b := by
  rintro ⟨a, b, hab⟩
  rw [isNPPair_iff] at hab
  have ha1 : a = 1 := eq_one_of_isNonPrimitive_of_prime_sub_one hp hab.2.1
  have hb1 : b = 1 := eq_one_of_isNonPrimitive_of_prime_sub_one hp hab.2.2
  have h1 : (1 : F) + 1 = 1 := by
    calc (1 : F) + 1 = a + 1 := by rw [ha1]
      _ = b := hab.1.symm
      _ = 1 := hb1
  exact one_ne_zero (add_eq_right.mp h1)

/-- No finite field of cardinality `4` contains an NP pair. -/
theorem no_isNPPair_of_card_four {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 4) : ¬ ∃ a b : F, IsNPPair a b :=
  no_isNPPair_of_prime_sub_one (by rw [hF]; decide)

/-- No finite field of cardinality `4` contains an `NT3` pair. -/
theorem no_isNTLPair_three_of_card_four {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 4) : ¬ ∃ a b : F, IsNTLPair F 3 a b :=
  fun ⟨a, b, h⟩ ↦ no_isNPPair_of_card_four hF
    ⟨a, b, isNTLPair_imp_isNPPair (by decide) (by rw [hF]) h⟩

/-- No finite field of cardinality `8` contains an NP pair. -/
theorem no_isNPPair_of_card_eight {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 8) : ¬ ∃ a b : F, IsNPPair a b :=
  no_isNPPair_of_prime_sub_one (by rw [hF]; decide)

/-- No finite field of cardinality `8` contains an `NT7` pair. -/
theorem no_isNTLPair_seven_of_card_eight {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 8) : ¬ ∃ a b : F, IsNTLPair F 7 a b :=
  fun ⟨a, b, h⟩ ↦ no_isNPPair_of_card_eight hF
    ⟨a, b, isNTLPair_imp_isNPPair (by decide) (by rw [hF]) h⟩

end CardFourAndEight

/-! ### 2. Irreducibility over $\mathbb{F}_2$ and `AdjoinRoot` cardinality -/

section IrreducibilityZModTwo

open scoped CharTwo

private lemma zmodTwo_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c

private lemma monic_of_ne_zero_zmodTwo {P : (ZMod 2)[X]} (hP : P ≠ 0) : P.Monic := by
  rw [Polynomial.Monic]
  rcases zmodTwo_eq_zero_or_one P.leadingCoeff with h0 | h1
  · exact absurd (Polynomial.leadingCoeff_eq_zero.mp h0) hP
  · exact h1

private lemma one_le_natDegree_of_not_isUnit {P : (ZMod 2)[X]}
    (hP0 : P ≠ 0) (hPu : ¬ IsUnit P) : 1 ≤ P.natDegree := by
  by_contra hlt
  have h0 : P.natDegree = 0 := by omega
  have hc0 : P.coeff 0 ≠ 0 := fun h ↦
    hP0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero])
  exact hPu (Polynomial.isUnit_iff.mpr
    ⟨P.coeff 0, isUnit_iff_ne_zero.mpr hc0, (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)

private lemma not_isRoot_of_irreducible_of_one_lt_natDegree {K : Type*} [Field K] {D : K[X]}
    (hD : Irreducible D) (hdeg : 1 < D.natDegree) (r : K) : D.eval r ≠ 0 := by
  intro hr
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hD.isUnit_or_isUnit hQ with hX | hQunit
  · have hdeg1 : (X - C r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hX
    rw [Polynomial.natDegree_X_sub_C] at hdeg1
    omega
  · have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
    have hdegD : D.natDegree = (X - C r).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQunit.ne_zero]
    rw [Polynomial.natDegree_X_sub_C, hQdeg] at hdegD
    omega

private lemma coeff_zero_eq_one_of_irreducible_zmodTwo {D : (ZMod 2)[X]}
    (hD : Irreducible D) (hdeg : 1 < D.natDegree) : D.coeff 0 = 1 := by
  have hne : D.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact not_isRoot_of_irreducible_of_one_lt_natDegree hD hdeg 0
  exact (zmodTwo_eq_zero_or_one (D.coeff 0)).resolve_left hne

private lemma eval_one_eq_one_of_irreducible_zmodTwo {D : (ZMod 2)[X]}
    (hD : Irreducible D) (hdeg : 1 < D.natDegree) : D.eval 1 = 1 := by
  have hne : D.eval 1 ≠ 0 := not_isRoot_of_irreducible_of_one_lt_natDegree hD hdeg 1
  exact (zmodTwo_eq_zero_or_one (D.eval 1)).resolve_left hne

/-- Every irreducible polynomial over `ZMod 2` of degree `1 ≤ D.natDegree ≤ 4` is one of the
eight monic irreducibles of degree at most `4`. -/
theorem eq_of_irreducible_zmodTwo_of_natDegree_le_four {D : (ZMod 2)[X]}
    (hD : Irreducible D) (h1 : 1 ≤ D.natDegree) (h4 : D.natDegree ≤ 4) :
    D = X ∨ D = X + 1 ∨ D = X ^ 2 + X + 1 ∨
      D = X ^ 3 + X + 1 ∨ D = X ^ 3 + X ^ 2 + 1 ∨
      D = X ^ 4 + X + 1 ∨ D = X ^ 4 + X ^ 3 + 1 ∨
      D = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have hmon : D.Monic := monic_of_ne_zero_zmodTwo hD.ne_zero
  have hsum : D = ∑ i ∈ Finset.range (D.natDegree + 1), C (D.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow D
  have hlead : D.coeff D.natDegree = 1 := hmon.leadingCoeff
  rcases (by omega :
      D.natDegree = 1 ∨ D.natDegree = 2 ∨ D.natDegree = 3 ∨ D.natDegree = 4) with
    hd | hd | hd | hd
  · rw [hd] at hsum hlead
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hlead, map_one, one_mul] at hsum
    rcases zmodTwo_eq_zero_or_one (D.coeff 0) with h0 | h0 <;> rw [h0] at hsum
    · left; simpa using hsum
    · right; left; rw [hsum, map_one, add_comm]
  · have hc0 := coeff_zero_eq_one_of_irreducible_zmodTwo hD (by omega)
    have he1 := eval_one_eq_one_of_irreducible_zmodTwo hD (by omega)
    rw [hd] at hsum hlead
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hc0, hlead, map_one, one_mul] at hsum
    have heval : D.eval 1 = 1 + D.coeff 1 + 1 := by
      conv_lhs => rw [hsum]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [heval] at he1
    rcases zmodTwo_eq_zero_or_one (D.coeff 1) with c1 | c1
    · rw [c1] at he1; exact absurd he1 (by decide)
    · right; right; left; rw [hsum, c1, map_one, one_mul]; ring
  · have hc0 := coeff_zero_eq_one_of_irreducible_zmodTwo hD (by omega)
    have he1 := eval_one_eq_one_of_irreducible_zmodTwo hD (by omega)
    rw [hd] at hsum hlead
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hc0, hlead, map_one, one_mul] at hsum
    have heval : D.eval 1 = 1 + D.coeff 1 + D.coeff 2 + 1 := by
      conv_lhs => rw [hsum]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [heval] at he1
    rcases zmodTwo_eq_zero_or_one (D.coeff 1) with c1 | c1 <;>
      rcases zmodTwo_eq_zero_or_one (D.coeff 2) with c2 | c2
    · rw [c1, c2] at he1; exact absurd he1 (by decide)
    · right; right; right; right; left
      rw [hsum, c1, c2, map_zero, map_one, zero_mul, one_mul]; ring
    · right; right; right; left
      rw [hsum, c1, c2, map_zero, map_one, zero_mul, one_mul]; ring
    · rw [c1, c2] at he1; exact absurd he1 (by decide)
  · have hc0 := coeff_zero_eq_one_of_irreducible_zmodTwo hD (by omega)
    have he1 := eval_one_eq_one_of_irreducible_zmodTwo hD (by omega)
    rw [hd] at hsum hlead
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hc0, hlead, map_one, one_mul] at hsum
    have heval : D.eval 1 = 1 + D.coeff 1 + D.coeff 2 + D.coeff 3 + 1 := by
      conv_lhs => rw [hsum]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [heval] at he1
    rcases zmodTwo_eq_zero_or_one (D.coeff 1) with c1 | c1 <;>
      rcases zmodTwo_eq_zero_or_one (D.coeff 2) with c2 | c2 <;>
      rcases zmodTwo_eq_zero_or_one (D.coeff 3) with c3 | c3
    · rw [c1, c2, c3] at he1; exact absurd he1 (by decide)
    · right; right; right; right; right; right; left
      rw [hsum, c1, c2, c3, map_zero, map_one, zero_mul, one_mul]; ring
    · exfalso
      have hsq : D = (X ^ 2 + X + 1) * (X ^ 2 + X + 1) := by
        rw [hsum, c1, c2, c3, map_zero, map_one, zero_mul, one_mul]; ring_nf; simp
      have hunit : IsUnit (X ^ 2 + X + 1 : (ZMod 2)[X]) := (hD.isUnit_or_isUnit hsq).elim id id
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      omega
    · rw [c1, c2, c3] at he1; exact absurd he1 (by decide)
    · right; right; right; right; right; left
      rw [hsum, c1, c2, c3, map_zero, map_one, zero_mul, one_mul]; ring
    · rw [c1, c2, c3] at he1; exact absurd he1 (by decide)
    · rw [c1, c2, c3] at he1; exact absurd he1 (by decide)
    · right; right; right; right; right; right; right
      rw [hsum, c1, c2, c3, map_one, one_mul]; ring

/-- A nonzero polynomial `P` over `ZMod 2` of degree `2 ≤ P.natDegree ≤ 9` is irreducible
whenever none of the eight small monic irreducibles of degree at most `P.natDegree / 2` divides
`P`. -/
theorem irreducible_zmodTwo_of_natDegree_le_nine {P : (ZMod 2)[X]}
    (hP0 : P ≠ 0) (h2 : 2 ≤ P.natDegree) (h9 : P.natDegree ≤ 9)
    (hdvd : ∀ D ∈ ([X, X + 1, X ^ 2 + X + 1, X ^ 3 + X + 1, X ^ 3 + X ^ 2 + 1,
        X ^ 4 + X + 1, X ^ 4 + X ^ 3 + 1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1] :
        List (ZMod 2)[X]),
      2 * D.natDegree ≤ P.natDegree → ¬ D ∣ P) :
    Irreducible P := by
  have hPunit : ¬ IsUnit P := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine irreducible_iff.mpr ⟨hPunit, fun A B hPAB ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hAn, hBn⟩ := hnot
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hPAB ▸ hP0)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hPAB ▸ hP0)
  have hAdeg := one_le_natDegree_of_not_isUnit hA0 hAn
  have hBdeg := one_le_natDegree_of_not_isUnit hB0 hBn
  have hsum : P.natDegree = A.natDegree + B.natDegree := by
    rw [hPAB, Polynomial.natDegree_mul hA0 hB0]
  have hC : ∃ C : (ZMod 2)[X], C ≠ 0 ∧ ¬ IsUnit C ∧ C ∣ P ∧
      1 ≤ C.natDegree ∧ 2 * C.natDegree ≤ P.natDegree := by
    rcases le_or_gt A.natDegree B.natDegree with hAB | hBA
    · exact ⟨A, hA0, hAn, ⟨B, hPAB⟩, hAdeg, by omega⟩
    · exact ⟨B, hB0, hBn, ⟨A, by rw [mul_comm]; exact hPAB⟩, hBdeg, by omega⟩
  obtain ⟨C, hC0, hCnu, hCP, hC1, hC2⟩ := hC
  obtain ⟨D, hDirr, hDC⟩ := WfDvdMonoid.exists_irreducible_factor hCnu hC0
  have hD1 := one_le_natDegree_of_not_isUnit hDirr.ne_zero hDirr.not_isUnit
  have hDCdeg : D.natDegree ≤ C.natDegree := Polynomial.natDegree_le_of_dvd hDC hC0
  have hD4 : D.natDegree ≤ 4 := by omega
  have hDmem : D ∈ ([X, X + 1, X ^ 2 + X + 1, X ^ 3 + X + 1, X ^ 3 + X ^ 2 + 1,
      X ^ 4 + X + 1, X ^ 4 + X ^ 3 + 1, X ^ 4 + X ^ 3 + X ^ 2 + X + 1] :
      List (ZMod 2)[X]) := by
    rcases eq_of_irreducible_zmodTwo_of_natDegree_le_four hDirr hD1 hD4 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact hdvd D hDmem (by omega) (hDC.trans hCP)

private lemma not_dvd_of_eq_mul_add {D P Q R : (ZMod 2)[X]} (dR dD : ℕ)
    (hdiv : P = D * Q + R) (hR0 : R ≠ 0) (hRdeg : R.natDegree = dR)
    (hDdeg : D.natDegree = dD) (hlt : dR < dD) : ¬ D ∣ P := by
  rintro ⟨K, rfl⟩
  have hdvd : D ∣ R := ⟨K - Q, by linear_combination -hdiv⟩
  exact (Polynomial.natDegree_le_of_dvd hdvd hR0).not_gt (by omega)

private lemma false_of_two_mul_natDegree_le {D P : (ZMod 2)[X]} (d : ℕ)
    (h : 2 * D.natDegree ≤ P.natDegree) (hD : D.natDegree = d)
    (hP : P.natDegree < 2 * d) : False := by
  omega

private lemma ne_zero_of_coeff_ne_zero {R : (ZMod 2)[X]} {i : ℕ} (hi : R.coeff i ≠ 0) :
    R ≠ 0 :=
  fun h ↦ hi (by simp [h])

/-- Defining polynomial `X ^ 4 + X + 1` for $\mathbb{F}_{16}$ over `ZMod 2`. -/
noncomputable def poly16 : (ZMod 2)[X] := X ^ 4 + X + 1

/-- Definitional formula for `FiniteField.poly16`. -/
theorem poly16_def : poly16 = X ^ 4 + X + 1 := rfl

/-- Defining polynomial `X ^ 6 + X ^ 4 + X ^ 3 + X + 1` for $\mathbb{F}_{64}$ over `ZMod 2`. -/
noncomputable def poly64 : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X + 1

/-- Definitional formula for `FiniteField.poly64`. -/
theorem poly64_def : poly64 = X ^ 6 + X ^ 4 + X ^ 3 + X + 1 := rfl

/-- Defining polynomial `X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1` for $\mathbb{F}_{256}$ over
`ZMod 2`. -/
noncomputable def poly256 : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

/-- Definitional formula for `FiniteField.poly256`. -/
theorem poly256_def : poly256 = X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := rfl

/-- Defining polynomial `X ^ 9 + X ^ 4 + 1` for $\mathbb{F}_{512}$ over `ZMod 2`. -/
noncomputable def poly512 : (ZMod 2)[X] := X ^ 9 + X ^ 4 + 1

/-- Definitional formula for `FiniteField.poly512`. -/
theorem poly512_def : poly512 = X ^ 9 + X ^ 4 + 1 := rfl

/-- `FiniteField.poly16` is irreducible over `ZMod 2`. -/
theorem irreducible_poly16 : Irreducible poly16 := by
  have hdeg : poly16.natDegree = 4 := by rw [poly16_def]; compute_degree!
  have hne : poly16 ≠ 0 := ne_zero_of_coeff_ne_zero (i := 0) (by rw [poly16_def]; simp)
  refine irreducible_zmodTwo_of_natDegree_le_nine hne (by omega) (by omega) ?_
  intro D hD hDdeg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 3 + 1) (R := 1)
      (by rw [poly16_def]; ring) one_ne_zero natDegree_one (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 3 + X ^ 2 + X) (R := 1)
      (by rw [poly16_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 2 (Q := X ^ 2 + X) (R := 1)
      (by rw [poly16_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact (false_of_two_mul_natDegree_le 3 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 3 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim

/-- `FiniteField.poly64` is irreducible over `ZMod 2`. -/
theorem irreducible_poly64 : Irreducible poly64 := by
  have hdeg : poly64.natDegree = 6 := by rw [poly64_def]; compute_degree!
  have hne : poly64 ≠ 0 := ne_zero_of_coeff_ne_zero (i := 0) (by rw [poly64_def]; simp)
  refine irreducible_zmodTwo_of_natDegree_le_nine hne (by omega) (by omega) ?_
  intro D hD hDdeg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 5 + X ^ 3 + X ^ 2 + 1) (R := 1)
      (by rw [poly64_def]; ring) one_ne_zero natDegree_one (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 5 + X ^ 4 + X ^ 2 + X) (R := 1)
      (by rw [poly64_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 2 (Q := X ^ 4 + X ^ 3 + X ^ 2 + X) (R := 1)
      (by rw [poly64_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 3 (Q := X ^ 3) (R := X + 1)
      (by rw [poly64_def]; ring)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 2 3 (Q := X ^ 3 + X ^ 2) (R := X ^ 2 + X + 1)
      (by rw [poly64_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim
  · exact (false_of_two_mul_natDegree_le 4 hDdeg (by compute_degree!) (by omega)).elim

/-- `FiniteField.poly256` is irreducible over `ZMod 2`. -/
theorem irreducible_poly256 : Irreducible poly256 := by
  have hdeg : poly256.natDegree = 8 := by rw [poly256_def]; compute_degree!
  have hne : poly256 ≠ 0 := ne_zero_of_coeff_ne_zero (i := 0) (by rw [poly256_def]; simp)
  refine irreducible_zmodTwo_of_natDegree_le_nine hne (by omega) (by omega) ?_
  intro D hD _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 7 + X ^ 3 + X ^ 2 + X) (R := 1)
      (by rw [poly256_def]; ring) one_ne_zero natDegree_one (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2) (R := 1)
      (by rw [poly256_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 2 (Q := X ^ 6 + X ^ 5 + X ^ 3 + 1) (R := X)
      (by rw [poly256_def]; ring_nf; simp) X_ne_zero natDegree_X
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 3 (Q := X ^ 5 + X ^ 3 + X ^ 2 + 1) (R := X)
      (by rw [poly256_def]; ring_nf; simp) X_ne_zero natDegree_X
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 2 3 (Q := X ^ 5 + X ^ 4 + X ^ 3) (R := X ^ 2 + 1)
      (by rw [poly256_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 3 4 (Q := X ^ 4 + X) (R := X ^ 3 + X + 1)
      (by rw [poly256_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 3 4 (Q := X ^ 4 + X ^ 3 + X ^ 2 + X + 1) (R := X ^ 3 + X)
      (by rw [poly256_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 1) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 3 4 (Q := X ^ 4 + X ^ 3 + 1) (R := X ^ 3 + X)
      (by rw [poly256_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 1) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)

/-- `FiniteField.poly512` is irreducible over `ZMod 2`. -/
theorem irreducible_poly512 : Irreducible poly512 := by
  have hdeg : poly512.natDegree = 9 := by rw [poly512_def]; compute_degree!
  have hne : poly512 ≠ 0 := ne_zero_of_coeff_ne_zero (i := 0) (by rw [poly512_def]; simp)
  refine irreducible_zmodTwo_of_natDegree_le_nine hne (by omega) (by omega) ?_
  intro D hD _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 8 + X ^ 3) (R := 1)
      (by rw [poly512_def]; ring) one_ne_zero natDegree_one (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 1 (Q := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4) (R := 1)
      (by rw [poly512_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 2 (Q := X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1) (R := X)
      (by rw [poly512_def]; ring_nf; simp) X_ne_zero natDegree_X
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 3 (Q := X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X) (R := X + 1)
      (by rw [poly512_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 1 3 (Q := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1) (R := X)
      (by rw [poly512_def]; ring_nf; simp) X_ne_zero natDegree_X
      (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 3 4 (Q := X ^ 5 + X ^ 2 + X + 1) (R := X ^ 3)
      (by rw [poly512_def]; ring_nf; simp)
      (pow_ne_zero 3 X_ne_zero)
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 3 4 (Q := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) (R := X ^ 3 + X ^ 2 + 1)
      (by rw [poly512_def]; ring_nf; simp)
      (ne_zero_of_coeff_ne_zero (i := 0) (by simp))
      (by compute_degree!) (by compute_degree!) (by decide)
  · exact not_dvd_of_eq_mul_add 0 4 (Q := X ^ 5 + X ^ 4) (R := 1)
      (by rw [poly512_def]; ring_nf; simp) one_ne_zero natDegree_one
      (by compute_degree!) (by decide)

/-- For any nonzero polynomial `P : (ZMod 2)[X]`, `AdjoinRoot P` has cardinality
`2 ^ P.natDegree`. -/
theorem card_adjoinRoot_zmodTwo {P : (ZMod 2)[X]} (hP : P ≠ 0) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasis hP).basis.equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

private lemma charP_adjoinRoot_zmodTwo {P : (ZMod 2)[X]} (hPmon : P.Monic)
    (hPdeg : 0 < P.natDegree) : CharP (AdjoinRoot P) 2 := by
  have hdegpos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hPmon.ne_zero]
    exact Nat.cast_pos.mpr hPdeg
  have hinj : Function.Injective (AdjoinRoot.of P) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hPmon hdegpos
  have h1 : (1 : AdjoinRoot P) ≠ 0 := fun h ↦
    one_ne_zero (hinj (by simpa only [map_one, map_zero] using h))
  have h2 : (2 : AdjoinRoot P) = 0 := by
    trans AdjoinRoot.of P (2 : ZMod 2)
    · exact (map_ofNat (AdjoinRoot.of P) 2).symm
    · rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  exact CharTwo.of_one_ne_zero_of_two_eq_zero h1 h2

end IrreducibilityZModTwo

/-! ### 3. Structure of $\mathbb{F}_{16}$ and NP / $\mathrm{NT}3$ pairs -/

section CardSixteen

open scoped CharTwo

private lemma poly16_monic : poly16.Monic := by rw [poly16_def]; monicity!

private lemma poly16_natDegree : poly16.natDegree = 4 := by rw [poly16_def]; compute_degree!

private lemma charP_adjoinRoot_poly16 : CharP (AdjoinRoot poly16) 2 :=
  charP_adjoinRoot_zmodTwo poly16_monic (by rw [poly16_natDegree]; decide)

private instance instFactIrreduciblePoly16 : Fact (Irreducible poly16) := ⟨irreducible_poly16⟩

private noncomputable instance instFintypeAdjoinRootPoly16 : Fintype (AdjoinRoot poly16) :=
  let _ : Module.Finite (ZMod 2) (AdjoinRoot poly16) := poly16_monic.finite_adjoinRoot
  let _ : Finite (AdjoinRoot poly16) := Module.finite_of_finite (ZMod 2)
  Fintype.ofFinite (AdjoinRoot poly16)

/-- The adjoined root `α := AdjoinRoot.root poly16` satisfies `α ^ 4 = α + 1`. -/
theorem root_poly16_pow_four :
    (AdjoinRoot.root poly16) ^ 4 = AdjoinRoot.root poly16 + 1 := by
  let α := AdjoinRoot.root poly16
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have hroot : α ^ 4 + α + 1 = 0 := by
    have h := AdjoinRoot.mk_self (f := poly16)
    rw [poly16_def, map_add, map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
    exact h
  exact CharTwo.add_eq_zero.mp (by linear_combination hroot)

/-- The adjoined root `α := AdjoinRoot.root poly16` satisfies `α ^ 5 = α ^ 2 + α`. -/
theorem root_poly16_pow_five :
    (AdjoinRoot.root poly16) ^ 5 = (AdjoinRoot.root poly16) ^ 2 + AdjoinRoot.root poly16 := by
  let α := AdjoinRoot.root poly16
  calc α ^ 5 = α * α ^ 4 := by ring
    _ = α * (α + 1) := by rw [root_poly16_pow_four]
    _ = α ^ 2 + α := by ring

/-- The adjoined root `α := AdjoinRoot.root poly16` satisfies
`α ^ 10 = α ^ 2 + α + 1 = α ^ 5 + 1`. -/
theorem root_poly16_pow_ten :
    (AdjoinRoot.root poly16) ^ 10 =
        (AdjoinRoot.root poly16) ^ 2 + AdjoinRoot.root poly16 + 1 ∧
      (AdjoinRoot.root poly16) ^ 10 = (AdjoinRoot.root poly16) ^ 5 + 1 := by
  let α := AdjoinRoot.root poly16
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have h5 : α ^ 5 = α ^ 2 + α := root_poly16_pow_five
  have h10 : α ^ 10 = α ^ 2 + α + 1 := by
    calc α ^ 10 = (α ^ 5) ^ 2 := by ring
      _ = (α ^ 2 + α) ^ 2 := by rw [h5]
      _ = (α ^ 2) ^ 2 + α ^ 2 := CharTwo.add_sq (α ^ 2) α
      _ = α ^ 4 + α ^ 2 := by ring
      _ = (α + 1) + α ^ 2 := by rw [root_poly16_pow_four]
      _ = α ^ 2 + α + 1 := by ring
  exact ⟨h10, by rw [h10, h5]⟩

/-- The adjoined root `AdjoinRoot.root poly16` is a primitive `15`-th root of unity. -/
theorem isPrimitiveRoot_root_poly16 : IsPrimitiveRoot (AdjoinRoot.root poly16) 15 := by
  let α := AdjoinRoot.root poly16
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have h5 := root_poly16_pow_five
  have h10 := root_poly16_pow_ten.2
  have h15 : α ^ 15 = 1 := by
    calc α ^ 15 = α ^ 5 * α ^ 10 := by ring
      _ = α ^ 5 * (α ^ 5 + 1) := by rw [h10]
      _ = α ^ 10 + α ^ 5 := by ring
      _ = (α ^ 5 + 1) + α ^ 5 := by rw [h10]
      _ = 1 := by rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h3_ne : α ^ 3 ≠ 1 := by
    intro h
    have hmk : AdjoinRoot.mk poly16 (X ^ 3 + 1) = 0 := by
      simpa [α] using CharTwo.add_eq_zero.mpr h
    have hne0 : (X ^ 3 + 1 : (ZMod 2)[X]) ≠ 0 :=
      ne_zero_of_coeff_ne_zero (i := 0) (by simp)
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt poly16_monic hne0
      (by rw [poly16_natDegree]; compute_degree!) hmk
  have h5_ne : α ^ 5 ≠ 1 := by
    intro h
    have hmk : AdjoinRoot.mk poly16 (X ^ 2 + X + 1) = 0 := by
      have hadd : α ^ 2 + α + 1 = 0 := by rw [← h5, h, CharTwo.add_self_eq_zero]
      simpa [α] using hadd
    have hne0 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 :=
      ne_zero_of_coeff_ne_zero (i := 0) (by simp)
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt poly16_monic hne0
      (by rw [poly16_natDegree]; compute_degree!) hmk
  refine (IsPrimitiveRoot.iff_def α 15).mpr ⟨h15, fun k hk ↦ ?_⟩
  set d := Nat.gcd k 15
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_left k 15
  have hd_dvd_15 : d ∣ 15 := Nat.gcd_dvd_right k 15
  have hαd : α ^ d = 1 := pow_gcd_eq_one.mpr ⟨hk, h15⟩
  have hd_mem : d ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hd_dvd_15, by decide⟩
  have hdiv15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv15] at hd_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
  rcases hd_mem with hd | hd | hd | hd
  · exfalso; rw [hd, pow_one] at hαd; exact h3_ne (by rw [hαd, one_pow])
  · exfalso; rw [hd] at hαd; exact h3_ne hαd
  · exfalso; rw [hd] at hαd; exact h5_ne hαd
  · rwa [← hd]

private lemma card_adjoinRoot_poly16 : Fintype.card (AdjoinRoot poly16) = 16 := by
  rw [card_adjoinRoot_zmodTwo irreducible_poly16.ne_zero, poly16_natDegree]
  norm_num

private lemma exists_pow_lt_fifteen_of_ne_zero {x : AdjoinRoot poly16} (hx : x ≠ 0) :
    ∃ k < 15, x = (AdjoinRoot.root poly16) ^ k := by
  let α := AdjoinRoot.root poly16
  have hα := isPrimitiveRoot_root_poly16
  let f : Fin 15 → (AdjoinRoot poly16)ˣ :=
    fun k ↦ Units.mk0 (α ^ k.1) (pow_ne_zero k.1 (hα.ne_zero (by decide)))
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hα.pow_inj i.isLt j.isLt (congrArg Units.val hij))
  have hcard : Fintype.card (Fin 15) = Fintype.card (AdjoinRoot poly16)ˣ := by
    rw [Fintype.card_fin, Fintype.card_units, card_adjoinRoot_poly16]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
  obtain ⟨k, hk⟩ := hf_surj (Units.mk0 x hx)
  exact ⟨k.1, k.isLt, (congrArg Units.val hk).symm⟩

private lemma not_coprime_fifteen_iff (k : ℕ) : ¬ k.Coprime 15 ↔ 3 ∣ k ∨ 5 ∣ k := by
  have h3 : k.Coprime 3 ↔ ¬ 3 ∣ k :=
    Nat.coprime_comm.trans (by decide : Nat.Prime 3).coprime_iff_not_dvd
  have h5 : k.Coprime 5 ↔ ¬ 5 ∣ k :=
    Nat.coprime_comm.trans (by decide : Nat.Prime 5).coprime_iff_not_dvd
  rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.coprime_mul_iff_right, not_and_or, h3, h5,
    not_not, not_not]

private lemma mem_h3_iff_pow_three_eq_one {x : AdjoinRoot poly16} :
    x ^ 3 = 1 ↔ x ∈ ({1, (AdjoinRoot.root poly16) ^ 5, (AdjoinRoot.root poly16) ^ 10} :
      Set (AdjoinRoot poly16)) := by
  let α := AdjoinRoot.root poly16
  have hα := isPrimitiveRoot_root_poly16
  constructor
  · intro hx3
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx3
    obtain ⟨k, hk15, rfl⟩ := exists_pow_lt_fifteen_of_ne_zero hx0
    have hdvd : 15 ∣ k * 3 := (hα.pow_eq_one_iff_dvd (k * 3)).mp (by rw [pow_mul]; exact hx3)
    have h5 : 5 ∣ k := by omega
    rcases (by omega : k = 0 ∨ k = 5 ∨ k = 10) with rfl | rfl | rfl <;> simp
  · intro hx
    rcases hx with rfl | rfl | rfl
    · simp
    · rw [← pow_mul, hα.pow_eq_one]
    · rw [← pow_mul, show 10 * 3 = 15 * 2 by decide, pow_mul, hα.pow_eq_one, one_pow]

private lemma mem_h5_iff_pow_five_eq_one {x : AdjoinRoot poly16} :
    x ^ 5 = 1 ↔ x ∈ ({1, (AdjoinRoot.root poly16) ^ 3, (AdjoinRoot.root poly16) ^ 6,
      (AdjoinRoot.root poly16) ^ 9, (AdjoinRoot.root poly16) ^ 12} :
      Set (AdjoinRoot poly16)) := by
  let α := AdjoinRoot.root poly16
  have hα := isPrimitiveRoot_root_poly16
  constructor
  · intro hx5
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx5
    obtain ⟨k, hk15, rfl⟩ := exists_pow_lt_fifteen_of_ne_zero hx0
    have hdvd : 15 ∣ k * 5 := (hα.pow_eq_one_iff_dvd (k * 5)).mp (by rw [pow_mul]; exact hx5)
    have h3 : 3 ∣ k := by omega
    rcases (by omega : k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 9 ∨ k = 12) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [← pow_mul, hα.pow_eq_one]
    · rw [← pow_mul, show 6 * 5 = 15 * 2 by decide, pow_mul, hα.pow_eq_one, one_pow]
    · rw [← pow_mul, show 9 * 5 = 15 * 3 by decide, pow_mul, hα.pow_eq_one, one_pow]
    · rw [← pow_mul, show 12 * 5 = 15 * 4 by decide, pow_mul, hα.pow_eq_one, one_pow]

private lemma mem_h5_iff_exists_cube {x : AdjoinRoot poly16} :
    (x ≠ 0 ∧ ∃ y : AdjoinRoot poly16, y ^ 3 = x) ↔ x ^ 5 = 1 := by
  let α := AdjoinRoot.root poly16
  constructor
  · rintro ⟨hx0, y, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by rw [h0]; simp)
    have hy15 : y ^ 15 = 1 := by
      simpa [card_adjoinRoot_poly16] using _root_.FiniteField.pow_card_sub_one_eq_one y hy0
    calc (y ^ 3) ^ 5 = y ^ 15 := by ring
      _ = 1 := hy15
  · intro hx5
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx5
    refine ⟨hx0, ?_⟩
    rcases mem_h5_iff_pow_five_eq_one.mp hx5 with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨α, rfl⟩
    · exact ⟨α ^ 2, by ring⟩
    · exact ⟨α ^ 3, by ring⟩
    · exact ⟨α ^ 4, by ring⟩

private lemma poly16_sq_add_one_of_add_one {x : AdjoinRoot poly16} {k m : ℕ}
    (h : x + 1 = (AdjoinRoot.root poly16) ^ k) (hm : 2 * k = 15 + m) :
    x ^ 2 + 1 = (AdjoinRoot.root poly16) ^ m := by
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have h15 : (AdjoinRoot.root poly16) ^ 15 = 1 := isPrimitiveRoot_root_poly16.pow_eq_one
  calc x ^ 2 + 1 = (x + 1) ^ 2 := by rw [CharTwo.add_sq, one_pow]
    _ = (AdjoinRoot.root poly16) ^ (2 * k) := by rw [h, ← pow_mul, mul_comm]
    _ = (AdjoinRoot.root poly16) ^ 15 * (AdjoinRoot.root poly16) ^ m := by rw [hm, pow_add]
    _ = (AdjoinRoot.root poly16) ^ m := by rw [h15, one_mul]

private lemma poly16_cube_add_one_pows :
    let α := AdjoinRoot.root poly16
    (α ^ 3 + 1 = α ^ 14 ∧ α ^ 6 + 1 = α ^ 13 ∧
      α ^ 12 + 1 = α ^ 11 ∧ α ^ 9 + 1 = α ^ 7) := by
  let α := AdjoinRoot.root poly16
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have hα := isPrimitiveRoot_root_poly16
  have h3 : α ^ 3 + 1 = α ^ 14 := by
    apply mul_left_cancel₀ (hα.ne_zero (by decide))
    calc α * (α ^ 3 + 1) = (α ^ 4 + α) := by ring
      _ = 1 := by rw [root_poly16_pow_four, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      _ = α * α ^ 14 := by rw [← pow_succ', hα.pow_eq_one]
  have h6 : α ^ 6 + 1 = α ^ 13 := by
    simpa [← pow_mul] using poly16_sq_add_one_of_add_one (m := 13) h3 (by decide)
  have h12 : α ^ 12 + 1 = α ^ 11 := by
    simpa [← pow_mul] using poly16_sq_add_one_of_add_one (m := 11) h6 (by decide)
  have h9 : α ^ 9 + 1 = α ^ 7 := by
    have h24 : (α ^ 12) ^ 2 + 1 = α ^ 7 :=
      poly16_sq_add_one_of_add_one (m := 7) h12 (by decide)
    have h15 : α ^ 15 = 1 := hα.pow_eq_one
    rwa [← pow_mul, show 12 * 2 = 15 + 9 by decide, pow_add, h15, one_mul] at h24
  exact ⟨h3, h6, h12, h9⟩

private lemma isNonPrimitive_adjoinRoot_poly16_iff {x : AdjoinRoot poly16} :
    IsNonPrimitive x ↔ x ^ 3 = 1 ∨ x ^ 5 = 1 := by
  let α := AdjoinRoot.root poly16
  have hα := isPrimitiveRoot_root_poly16
  rw [isNonPrimitive_iff, card_adjoinRoot_poly16, show (16 - 1 : ℕ) = 15 by norm_num]
  constructor
  · rintro ⟨hx0, hnp⟩
    obtain ⟨k, _, rfl⟩ := exists_pow_lt_fifteen_of_ne_zero hx0
    have hknc : ¬ k.Coprime 15 := fun hc ↦ hnp ((hα.pow_iff_coprime (by decide) k).mpr hc)
    rcases (not_coprime_fifteen_iff k).mp hknc with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · right; rw [← pow_mul, show 3 * m * 5 = 15 * m by ring, pow_mul, hα.pow_eq_one, one_pow]
    · left; rw [← pow_mul, show 5 * m * 3 = 15 * m by ring, pow_mul, hα.pow_eq_one, one_pow]
  · intro h
    rcases h with h3 | h5
    · exact ⟨fun h0 ↦ by simp [h0] at h3, fun hp ↦
        absurd h3 (hp.pow_ne_one_of_pos_of_lt (by decide) (by decide))⟩
    · exact ⟨fun h0 ↦ by simp [h0] at h5, fun hp ↦
        absurd h5 (hp.pow_ne_one_of_pos_of_lt (by decide) (by decide))⟩

private lemma not_isNPPair_of_add_one_eq_pow {x : AdjoinRoot poly16} {k : ℕ}
    (hk : k.Coprime 15) (h : x + 1 = (AdjoinRoot.root poly16) ^ k)
    (hb : IsNonPrimitive (x + 1)) : False := by
  have hα := isPrimitiveRoot_root_poly16
  rw [h, isNonPrimitive_iff, card_adjoinRoot_poly16, show (16 - 1 : ℕ) = 15 by norm_num] at hb
  exact hb.2 ((hα.pow_iff_coprime (by decide) k).mpr hk)

private lemma npPairFinset_adjoinRoot_poly16 :
    npPairFinset (AdjoinRoot poly16) =
      {((AdjoinRoot.root poly16) ^ 5, (AdjoinRoot.root poly16) ^ 10),
        ((AdjoinRoot.root poly16) ^ 10, (AdjoinRoot.root poly16) ^ 5)} := by
  classical
  let α := AdjoinRoot.root poly16
  have : CharP (AdjoinRoot poly16) 2 := charP_adjoinRoot_poly16
  have h10 := root_poly16_pow_ten.2
  have h10_add : α ^ 10 + 1 = α ^ 5 := by
    rw [h10, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hnp5 : IsNonPrimitive (α ^ 5) :=
    isNonPrimitive_adjoinRoot_poly16_iff.mpr
      (Or.inl (mem_h3_iff_pow_three_eq_one.mpr (Or.inr (Or.inl rfl))))
  have hnp10 : IsNonPrimitive (α ^ 10) :=
    isNonPrimitive_adjoinRoot_poly16_iff.mpr
      (Or.inl (mem_h3_iff_pow_three_eq_one.mpr (Or.inr (Or.inr rfl))))
  ext ⟨a, b⟩
  simp only [mem_npPairFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hab
    rw [isNPPair_iff] at hab
    rcases hab with ⟨rfl, ha, hb⟩
    have hc := poly16_cube_add_one_pows
    rcases isNonPrimitive_adjoinRoot_poly16_iff.mp ha with ha3 | ha5
    · rcases mem_h3_iff_pow_three_eq_one.mp ha3 with rfl | rfl | rfl
      · exfalso; rw [CharTwo.add_self_eq_zero] at hb; exact not_isNonPrimitive_zero hb
      · left; exact ⟨rfl, h10.symm⟩
      · right; exact ⟨rfl, h10_add⟩
    · rcases mem_h5_iff_pow_five_eq_one.mp ha5 with rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [CharTwo.add_self_eq_zero] at hb; exact not_isNonPrimitive_zero hb
      · exact (not_isNPPair_of_add_one_eq_pow (by decide) hc.1 hb).elim
      · exact (not_isNPPair_of_add_one_eq_pow (by decide) hc.2.1 hb).elim
      · exact (not_isNPPair_of_add_one_eq_pow (by decide) hc.2.2.2 hb).elim
      · exact (not_isNPPair_of_add_one_eq_pow (by decide) hc.2.2.1 hb).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (isNPPair_iff _ _).mpr ⟨h10, hnp5, hnp10⟩
    · exact (isNPPair_iff _ _).mpr ⟨h10_add.symm, hnp10, hnp5⟩

private lemma card_npPairFinset_adjoinRoot_poly16 :
    (npPairFinset (AdjoinRoot poly16)).card = 2 := by
  let α := AdjoinRoot.root poly16
  rw [npPairFinset_adjoinRoot_poly16]
  refine Finset.card_pair fun heq ↦ ?_
  have : (5 : ℕ) = 10 := isPrimitiveRoot_root_poly16.pow_inj (by decide) (by decide)
    (congrArg Prod.fst heq)
  omega

private lemma no_isNTLPair_three_adjoinRoot_poly16 :
    ¬ ∃ a b : AdjoinRoot poly16, IsNTLPair (AdjoinRoot poly16) 3 a b := by
  rintro ⟨a, b, hab⟩
  have hnp : IsNPPair a b :=
    isNTLPair_imp_isNPPair (by decide) (by rw [card_adjoinRoot_poly16]; decide) hab
  have hmem : (a, b) ∈ npPairFinset (AdjoinRoot poly16) := mem_npPairFinset.mpr hnp
  rw [npPairFinset_adjoinRoot_poly16, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Prod.mk.injEq] at hmem
  obtain ⟨ha0, _, y, rfl⟩ := (isNontrivialPow_iff 3 a).mp ((isNTLPair_iff 3 a b).mp hab).2.1
  have ha5 : (y ^ 3) ^ 5 = 1 := mem_h5_iff_exists_cube.mp ⟨ha0, y, rfl⟩
  have hα := isPrimitiveRoot_root_poly16
  rcases hmem with ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩
  · rw [ha_eq, ← pow_mul] at ha5
    have : 15 ∣ 25 := (hα.pow_eq_one_iff_dvd 25).mp ha5
    omega
  · rw [ha_eq, ← pow_mul] at ha5
    have : 15 ∣ 50 := (hα.pow_eq_one_iff_dvd 50).mp ha5
    omega

/-- Any finite field of cardinality `16` contains exactly `2` NP pairs. -/
theorem card_npPairFinset_of_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 16) : (npPairFinset F).card = 2 := by
  let e : F ≃+* AdjoinRoot poly16 :=
    _root_.FiniteField.ringEquivOfCardEq (by rw [hF, card_adjoinRoot_poly16])
  rw [RingEquiv.card_npPairFinset_eq e, card_npPairFinset_adjoinRoot_poly16]

/-- Any finite field of cardinality `16` contains an NP pair. -/
theorem exists_isNPPair_of_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 16) : ∃ a b : F, IsNPPair a b := by
  rw [← npPairFinset_nonempty_iff, ← Finset.card_pos, card_npPairFinset_of_card_sixteen hF]
  decide

/-- No finite field of cardinality `16` contains an `NT3` pair. -/
theorem no_isNTLPair_three_of_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 16) : ¬ ∃ a b : F, IsNTLPair F 3 a b := by
  rintro ⟨a, b, hab⟩
  let e : F ≃+* AdjoinRoot poly16 :=
    _root_.FiniteField.ringEquivOfCardEq (by rw [hF, card_adjoinRoot_poly16])
  exact no_isNTLPair_three_adjoinRoot_poly16
    ⟨e a, e b, (RingEquiv.isNTLPair_map_iff e 3 a b).mpr hab⟩

end CardSixteen

/-! ### 4. Witness fields for $q = 64, 256, 512$ -/

section WitnessFields

open scoped CharTwo

private lemma exists_isNTLPair_of_adjoinRoot {P : (ZMod 2)[X]} (hPirr : Irreducible P)
    (hPmon : P.Monic) (hPdeg : 0 < P.natDegree) (ℓ : ℕ) {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ P.natDegree)
    {gβ : (ZMod 2)[X]} (hgβ0 : gβ ≠ 0) (hgβdeg : gβ.natDegree < P.natDegree)
    (hgβ10 : gβ + 1 ≠ 0) (hgβ1deg : (gβ + 1).natDegree < P.natDegree)
    (hu : ∃ u : AdjoinRoot P, u ^ ℓ = AdjoinRoot.mk P gβ)
    (hv : ∃ v : AdjoinRoot P, v ^ ℓ = AdjoinRoot.mk P gβ + 1) :
    ∃ a b : F, IsNTLPair F ℓ a b := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Module.Finite (ZMod 2) (AdjoinRoot P) := hPmon.finite_adjoinRoot
  have : Finite (AdjoinRoot P) := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
  have : CharP (AdjoinRoot P) 2 := charP_adjoinRoot_zmodTwo hPmon hPdeg
  have hcard : Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree :=
    card_adjoinRoot_zmodTwo hPirr.ne_zero
  let β : AdjoinRoot P := AdjoinRoot.mk P gβ
  have hβ0 : β ≠ 0 := AdjoinRoot.mk_ne_zero_of_natDegree_lt hPmon hgβ0 hgβdeg
  have hβ10 : β + 1 ≠ 0 := by
    have hmk : β + 1 = AdjoinRoot.mk P (gβ + 1) := by simp [β, map_add, map_one]
    rw [hmk]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hPmon hgβ10 hgβ1deg
  have hβ1 : β ≠ 1 := fun h ↦ hβ10 (by rw [h, CharTwo.add_self_eq_zero])
  have hβ11 : β + 1 ≠ 1 := fun h ↦ hβ0 (add_eq_right.mp h)
  have hntl : IsNTLPair (AdjoinRoot P) ℓ β (β + 1) :=
    (isNTLPair_iff ℓ β (β + 1)).mpr ⟨rfl,
      (isNontrivialPow_iff ℓ β).mpr ⟨hβ0, hβ1, hu⟩,
      (isNontrivialPow_iff ℓ (β + 1)).mpr ⟨hβ10, hβ11, hv⟩⟩
  let e : AdjoinRoot P ≃+* F := _root_.FiniteField.ringEquivOfCardEq (by rw [hcard, hF])
  exact ⟨e β, e (β + 1), (RingEquiv.isNTLPair_map_iff e ℓ β (β + 1)).mpr hntl⟩

/-- Any finite field of cardinality `64` contains an `NT3` pair. -/
theorem exists_isNTLPair_three_of_card_sixtyFour {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 64) : ∃ a b : F, IsNTLPair F 3 a b := by
  have hmon : poly64.Monic := by rw [poly64_def]; monicity!
  have hdeg : poly64.natDegree = 6 := by rw [poly64_def]; compute_degree!
  let a := AdjoinRoot.root poly64
  have : CharP (AdjoinRoot poly64) 2 := charP_adjoinRoot_zmodTwo hmon (by rw [hdeg]; decide)
  have hroot : a ^ 6 + a ^ 4 + a ^ 3 + a + 1 = 0 := by
    have h := AdjoinRoot.mk_self (f := poly64)
    rw [poly64_def, map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow,
      map_one, AdjoinRoot.mk_X] at h
    exact h
  have hmk : AdjoinRoot.mk poly64 (X ^ 5 + X) = a ^ 5 + a := by simp [a]
  refine exists_isNTLPair_of_adjoinRoot irreducible_poly64 hmon (by omega) 3
    (by rw [hF, hdeg]; norm_num) (gβ := X ^ 5 + X)
    (ne_zero_of_coeff_ne_zero (i := 1) (by simp)) (by rw [hdeg]; compute_degree!)
    (ne_zero_of_coeff_ne_zero (i := 0) (by simp)) (by rw [hdeg]; compute_degree!) ?_ ?_
  · refine ⟨a ^ 4 + a ^ 2 + a, ?_⟩
    rw [hmk]
    apply CharTwo.add_eq_zero.mp
    have hid : (a ^ 4 + a ^ 2 + a) ^ 3 + (a ^ 5 + a) =
        (a ^ 6 + a ^ 4 + a ^ 3 + a + 1) * (a ^ 6 + a ^ 2 + a) := by
      ring_nf; simp
    rw [hid, hroot, zero_mul]
  · refine ⟨a ^ 2 + a, ?_⟩
    rw [hmk]
    apply CharTwo.add_eq_zero.mp
    have hid : (a ^ 2 + a) ^ 3 + (a ^ 5 + a + 1) = a ^ 6 + a ^ 4 + a ^ 3 + a + 1 := by
      ring_nf; simp
    rw [hid, hroot]

/-- Any finite field of cardinality `256` contains an `NT3` pair. -/
theorem exists_isNTLPair_three_of_card_twoHundredFiftySix {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 256) : ∃ a b : F, IsNTLPair F 3 a b := by
  have hmon : poly256.Monic := by rw [poly256_def]; monicity!
  have hdeg : poly256.natDegree = 8 := by rw [poly256_def]; compute_degree!
  let a := AdjoinRoot.root poly256
  have : CharP (AdjoinRoot poly256) 2 := charP_adjoinRoot_zmodTwo hmon (by rw [hdeg]; decide)
  have hroot : a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + 1 = 0 := by
    have h := AdjoinRoot.mk_self (f := poly256)
    rw [poly256_def, map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
      map_one, AdjoinRoot.mk_X] at h
    exact h
  have hmk : AdjoinRoot.mk poly256 (X ^ 6 + X ^ 5) = a ^ 6 + a ^ 5 := by simp [a]
  refine exists_isNTLPair_of_adjoinRoot irreducible_poly256 hmon (by omega) 3
    (by rw [hF, hdeg]; norm_num) (gβ := X ^ 6 + X ^ 5)
    (ne_zero_of_coeff_ne_zero (i := 5) (by simp)) (by rw [hdeg]; compute_degree!)
    (ne_zero_of_coeff_ne_zero (i := 0) (by simp)) (by rw [hdeg]; compute_degree!) ?_ ?_
  · refine ⟨a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2, ?_⟩
    rw [hmk]
    apply CharTwo.add_eq_zero.mp
    have hid : (a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2) ^ 3 + (a ^ 6 + a ^ 5) =
        (a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + 1) * (a ^ 10 + a ^ 9 + a ^ 7 + a ^ 5) := by
      ring_nf; simp
    rw [hid, hroot, zero_mul]
  · refine ⟨a ^ 6 + a ^ 5 + a ^ 3, ?_⟩
    rw [hmk]
    apply CharTwo.add_eq_zero.mp
    have hid : (a ^ 6 + a ^ 5 + a ^ 3) ^ 3 + (a ^ 6 + a ^ 5 + 1) =
        (a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + 1) *
          (a ^ 10 + a ^ 9 + a ^ 8 + a ^ 6 + a ^ 5 + a ^ 3 + a ^ 2 + 1) := by
      ring_nf; simp
    rw [hid, hroot, zero_mul]

/-- Any finite field of cardinality `512` contains an `NT7` pair. -/
theorem exists_isNTLPair_seven_of_card_fiveHundredTwelve {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 512) : ∃ a b : F, IsNTLPair F 7 a b := by
  have hmon : poly512.Monic := by rw [poly512_def]; monicity!
  have hdeg : poly512.natDegree = 9 := by rw [poly512_def]; compute_degree!
  let a := AdjoinRoot.root poly512
  have : CharP (AdjoinRoot poly512) 2 := charP_adjoinRoot_zmodTwo hmon (by rw [hdeg]; decide)
  have hroot : a ^ 9 + a ^ 4 + 1 = 0 := by
    have h := AdjoinRoot.mk_self (f := poly512)
    rw [poly512_def, map_add, map_add, map_pow, map_pow, map_one, AdjoinRoot.mk_X] at h
    exact h
  have ha9 : a ^ 9 = a ^ 4 + 1 := CharTwo.add_eq_zero.mp (by linear_combination hroot)
  have ha10 : a ^ 10 = a ^ 5 + a := by rw [show 10 = 1 + 9 by decide, pow_add, pow_one, ha9]; ring
  have ha11 : a ^ 11 = a ^ 6 + a ^ 2 := by
    rw [show 11 = 1 + 10 by decide, pow_add, pow_one, ha10]; ring
  have ha12 : a ^ 12 = a ^ 7 + a ^ 3 := by
    rw [show 12 = 1 + 11 by decide, pow_add, pow_one, ha11]; ring
  have ha13 : a ^ 13 = a ^ 8 + a ^ 4 := by
    rw [show 13 = 1 + 12 by decide, pow_add, pow_one, ha12]; ring
  have ha14 : a ^ 14 = a ^ 5 + a ^ 4 + 1 := by
    rw [show 14 = 1 + 13 by decide, pow_add, pow_one, ha13,
      show a * (a ^ 8 + a ^ 4) = a ^ 9 + a ^ 5 by ring, ha9]; ring
  have ha15 : a ^ 15 = a ^ 6 + a ^ 5 + a := by
    rw [show 15 = 1 + 14 by decide, pow_add, pow_one, ha14]; ring
  have ha16 : a ^ 16 = a ^ 7 + a ^ 6 + a ^ 2 := by
    rw [show 16 = 7 + 9 by decide, pow_add, ha9,
      show a ^ 7 * (a ^ 4 + 1) = a ^ 11 + a ^ 7 by ring, ha11]; ring
  have hmk : AdjoinRoot.mk poly512 (X ^ 5 + X ^ 3 + X) = a ^ 5 + a ^ 3 + a := by simp [a]
  refine exists_isNTLPair_of_adjoinRoot irreducible_poly512 hmon (by omega) 7
    (by rw [hF, hdeg]; norm_num) (gβ := X ^ 5 + X ^ 3 + X)
    (ne_zero_of_coeff_ne_zero (i := 1) (by simp)) (by rw [hdeg]; compute_degree!)
    (ne_zero_of_coeff_ne_zero (i := 0) (by simp)) (by rw [hdeg]; compute_degree!) ?_ ?_
  · let u := a ^ 5 + a
    refine ⟨u, ?_⟩
    rw [hmk]
    have hu2 : u ^ 2 = a ^ 5 + a ^ 2 + a := by
      rw [show u = a ^ 5 + a from rfl, CharTwo.add_sq, ← pow_mul, ha10]; ring
    have hu4 : u ^ 4 = a ^ 5 + a ^ 4 + a ^ 2 + a := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, CharTwo.add_sq, CharTwo.add_sq,
        ← pow_mul, ← pow_mul, ha10]; ring
    have hu6 : u ^ 2 * u ^ 4 = a ^ 6 + a ^ 2 + a + 1 := by
      rw [hu2, hu4]
      calc (a ^ 5 + a ^ 2 + a) * (a ^ 5 + a ^ 4 + a ^ 2 + a)
          = a ^ 10 + a ^ 9 + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 := by ring_nf; simp
        _ = (a ^ 5 + a) + (a ^ 4 + 1) + a ^ 6 + a ^ 5 + a ^ 4 + a ^ 2 := by rw [ha10, ha9]
        _ = a ^ 6 + a ^ 2 + a + 1 := by ring_nf; simp
    calc u ^ 7 = u * (u ^ 2 * u ^ 4) := by ring
      _ = (a ^ 5 + a) * (a ^ 6 + a ^ 2 + a + 1) := by rw [hu6]
      _ = a ^ 11 + a ^ 6 + a ^ 5 + a ^ 3 + a ^ 2 + a := by ring_nf; simp
      _ = (a ^ 6 + a ^ 2) + a ^ 6 + a ^ 5 + a ^ 3 + a ^ 2 + a := by rw [ha11]
      _ = a ^ 5 + a ^ 3 + a := by ring_nf; simp
  · let v := a ^ 5 + a ^ 4 + a + 1
    refine ⟨v, ?_⟩
    rw [hmk]
    have hv2 : v ^ 2 = a ^ 8 + a ^ 5 + a ^ 2 + a + 1 := by
      rw [show v = (a ^ 5 + a ^ 4) + (a + 1) by ring, CharTwo.add_sq, CharTwo.add_sq,
        CharTwo.add_sq, ← pow_mul, ← pow_mul, ha10]; ring
    have hv4 : v ^ 4 = a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a + 1 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]
      simp only [CharTwo.add_sq]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ha16, ha10]
      ring_nf; simp
    have hv6 : v ^ 2 * v ^ 4 = a ^ 7 + a ^ 3 + a ^ 2 + 1 := by
      rw [hv2, hv4]
      calc (a ^ 8 + a ^ 5 + a ^ 2 + a + 1) * (a ^ 7 + a ^ 6 + a ^ 5 + a ^ 4 + a + 1)
          = a ^ 15 + a ^ 14 + a ^ 13 + a ^ 11 + a ^ 10 + a ^ 9 + a ^ 8 + a ^ 7 +
              a ^ 5 + a ^ 4 + a ^ 3 + 1 := by ring_nf; simp
        _ = (a ^ 6 + a ^ 5 + a) + (a ^ 5 + a ^ 4 + 1) + (a ^ 8 + a ^ 4) +
              (a ^ 6 + a ^ 2) + (a ^ 5 + a) + (a ^ 4 + 1) + a ^ 8 + a ^ 7 +
              a ^ 5 + a ^ 4 + a ^ 3 + 1 := by
            rw [ha15, ha14, ha13, ha11, ha10, ha9]
        _ = a ^ 7 + a ^ 3 + a ^ 2 + 1 := by ring_nf; simp
    calc v ^ 7 = v * (v ^ 2 * v ^ 4) := by ring
      _ = (a ^ 5 + a ^ 4 + a + 1) * (a ^ 7 + a ^ 3 + a ^ 2 + 1) := by rw [hv6]
      _ = a ^ 12 + a ^ 11 + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 2 + a + 1 := by ring_nf; simp
      _ = (a ^ 7 + a ^ 3) + (a ^ 6 + a ^ 2) + a ^ 7 + a ^ 6 + a ^ 5 + a ^ 2 + a + 1 := by
          rw [ha12, ha11]
      _ = a ^ 5 + a ^ 3 + a + 1 := by ring_nf; simp

end WitnessFields

end FiniteField

end Papers.arxiv_2608_27318
