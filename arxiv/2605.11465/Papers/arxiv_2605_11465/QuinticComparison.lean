module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11465.EllipticQuintic
public import Papers.arxiv_2605_11465.GaloisConstructions

import Papers.arxiv_2605_11465.GenusRamificationBounds
import Papers.arxiv_2605_11465.TameInertia

/-!
# Polynomial Benchmark `M_q(d)` and Quintic Comparison for Section 5.2

This module completes Section 5.2 (`Constructions and comparisons`) of `arXiv:2605.11465v2` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- defines the polynomial benchmark `M_q(d)` (`maxPolyTSplitOne K d`) recording the maximum number
  of totally split rational places among all degree-`d` polynomials over `K`, together with its
  basic API and strict comparison against the Galois constructions `gal1RatFunc` (`r = 2`) and
  `gal2RatFunc` (`r = 3`);
- proves the genus bound `g_f ≤ 49` for the Galois closure of any quintic polynomial `f ∈ K[X]`
  with exact constant field `K` when `char(K) > 5` and `|K| ≡ 2, 3 (mod 5)`, and deduces
  `M_q(5) ≤ (q + 1 + 98 √q) / 120`;
- combines this upper bound with the elliptic quintic lower bound from `EllipticQuintic` to
  establish `#T^1_split(quinticRatFunc K) > M_q(5)` for all `q ≥ 163`.

## Main declarations

- `Papers.arxiv_2605_11465.maxPolyTSplitOne`
- `Papers.arxiv_2605_11465.ncard_tSplitOne_le_maxPolyTSplitOne`
- `Papers.arxiv_2605_11465.maxPolyTSplitOne_le_iff`
- `Papers.arxiv_2605_11465.exists_poly_ncard_tSplitOne_eq_maxPolyTSplitOne`
- `Papers.arxiv_2605_11465.maxPolyTSplitOne_le_div`
- `Papers.arxiv_2605_11465.maxPolyTSplitOne_three_lt_gal1`
- `Papers.arxiv_2605_11465.maxPolyTSplitOne_four_lt_gal2`
- `Papers.arxiv_2605_11465.genus_galoisClosure_le_49_of_quintic_poly`
- `Papers.arxiv_2605_11465.ncard_tSplitOne_quintic_poly_le`
- `Papers.arxiv_2605_11465.maxPolyTSplitOne_five_le`
- `Papers.arxiv_2605_11465.quinticRatFunc_section52_main`

## Source correspondence

- `maina.tex` (`arXiv:2605.11465v2`), lines 1298–1301 and
  1475–1581.
-/

public section

namespace Papers.arxiv_2605_11465

open scoped IntermediateField Polynomial

section PolynomialBenchmark

/-- The polynomial benchmark `M_q(d) = max_{f ∈ K[X], deg f = d} #T^1_split(f)` measuring the
maximum number of totally split rational places among all degree-`d` polynomials over `K`. -/
noncomputable def maxPolyTSplitOne (K : Type*) [Field K] [DecidableEq K] (d : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ f : K[X], f.natDegree = d ∧
    (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard = n }

private lemma polyTSplitOneSet_nonempty {K : Type*} [Field K] [DecidableEq K] (d : ℕ) :
    { n : ℕ | ∃ f : K[X], f.natDegree = d ∧
      (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard = n }.Nonempty :=
  ⟨_, Polynomial.X ^ d, Polynomial.natDegree_X_pow d, rfl⟩

private lemma polyTSplitOneSet_bddAbove {K : Type*} [Field K] [Finite K] [DecidableEq K] (d : ℕ) :
    BddAbove { n : ℕ | ∃ f : K[X], f.natDegree = d ∧
      (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard = n } := by
  have : Fintype K := Fintype.ofFinite K
  refine ⟨Fintype.card K + 1, ?_⟩
  rintro n ⟨f, -, rfl⟩
  rw [ncard_tSplitOne_eq_card_tSplitOneFin]
  calc
    (tSplitOneFin (algebraMap K[X] (RatFunc K) f)).card ≤ Fintype.card (Option K) :=
      Finset.card_le_univ _
    _ = Fintype.card K + 1 := Fintype.card_option

/-- For any polynomial `f : K[X]` of degree `d`, `#T^1_split(f) ≤ M_q(d)`. -/
theorem ncard_tSplitOne_le_maxPolyTSplitOne {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {d : ℕ} {f : K[X]} (hf : f.natDegree = d) :
    (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard ≤ maxPolyTSplitOne K d :=
  le_csSup (polyTSplitOneSet_bddAbove (K := K) d) ⟨f, hf, rfl⟩

/-- `M_q(d) ≤ B` if and only if every degree-`d` polynomial `f : K[X]` satisfies
`#T^1_split(f) ≤ B`. -/
theorem maxPolyTSplitOne_le_iff {K : Type*} [Field K] [Finite K] [DecidableEq K] {d B : ℕ} :
    maxPolyTSplitOne K d ≤ B ↔
      ∀ f : K[X], f.natDegree = d → (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard ≤ B := by
  refine ⟨fun hB f hf ↦ (ncard_tSplitOne_le_maxPolyTSplitOne hf).trans hB, fun hall ↦ ?_⟩
  exact csSup_le (polyTSplitOneSet_nonempty (K := K) d) fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ hall f hf

/-- The maximum `M_q(d)` is attained by some degree-`d` polynomial `f : K[X]`. -/
theorem exists_poly_ncard_tSplitOne_eq_maxPolyTSplitOne (K : Type*) [Field K] [Finite K]
    [DecidableEq K] (d : ℕ) :
    ∃ f : K[X], f.natDegree = d ∧
      (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard = maxPolyTSplitOne K d :=
  Nat.sSup_mem (polyTSplitOneSet_nonempty (K := K) d) (polyTSplitOneSet_bddAbove (K := K) d)

/-- For every `1 ≤ r`, the polynomial benchmark satisfies `M_q(r + 1) ≤ q / (r + 1)`. -/
theorem maxPolyTSplitOne_le_div {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {r : ℕ} (hr : 1 ≤ r) :
    maxPolyTSplitOne K (r + 1) ≤ Fintype.card K / (r + 1) :=
  maxPolyTSplitOne_le_iff.mpr fun _ hf ↦ ncard_tSplitOne_polynomial_le_div hr hf

/-- When `q ≡ 2 (mod 3)` and `w ≠ 0`, the cubic Galois rational function `gal1RatFunc w`
strictly beats the polynomial benchmark `M_q(3)`. -/
theorem maxPolyTSplitOne_three_lt_gal1 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 3 = 2) {w : K} (hw : w ≠ 0) :
    maxPolyTSplitOne K 3 < (tSplitOne (gal1RatFunc w)).ncard := by
  have hle : maxPolyTSplitOne K 3 ≤ Fintype.card K / 3 :=
    maxPolyTSplitOne_le_div (r := 2) (by omega)
  have hgal := (gal1RatFunc_mod_three_eq_two hw hq).1
  omega

/-- When `q ≡ 3 (mod 4)` and `d ≠ 0`, the quartic Galois rational function `gal2RatFunc d`
strictly beats the polynomial benchmark `M_q(4)`. -/
theorem maxPolyTSplitOne_four_lt_gal2 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 3) {d : K} (hd : d ≠ 0) :
    maxPolyTSplitOne K 4 < (tSplitOne (gal2RatFunc d)).ncard := by
  have hle : maxPolyTSplitOne K 4 ≤ Fintype.card K / 4 :=
    maxPolyTSplitOne_le_div (r := 3) (by omega)
  have hgal := (gal2RatFunc_mod_four_eq_three hd hq).1
  omega

end PolynomialBenchmark

section QuinticPolyUpperBound

variable {K : Type*} [Field K]

private lemma prime_not_dvd_120 {p : ℕ} (hp : Nat.Prime p) (h5 : 5 < p) : ¬ p ∣ 120 := fun hdvd ↦ by
  rcases hp.dvd_mul.mp (show p ∣ 2 ^ 3 * 3 * 5 from hdvd) with h23 | h5'
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  · have := Nat.le_of_dvd (by decide) h5'; omega

private lemma coprime_card_factorial_five [Fintype K] (hchar5 : 5 < ringChar K) :
    Nat.Coprime (Fintype.card K) (4 + 1).factorial := by
  obtain ⟨p, hp_char, n, hp_prime, hcard⟩ := FiniteField.card' (K := K)
  have hp_eq : ringChar K = p := ringChar.eq_iff.mpr hp_char
  rw [hcard]
  exact Nat.Coprime.pow_left n.1
    ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr (prime_not_dvd_120 hp_prime (by omega)))

private lemma ringChar_not_dvd_120 [Finite K] (hchar5 : 5 < ringChar K) :
    ¬ ringChar K ∣ 120 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hp_char, _, hp_prime, _⟩ := FiniteField.card' (K := K)
  have hp_eq : ringChar K = p := ringChar.eq_iff.mpr hp_char
  rw [hp_eq]
  exact prime_not_dvd_120 hp_prime (by omega)

private lemma monicIrreducibleFactors_one :
    monicIrreducibleFactors (1 : K[X]) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hq ↦
    let h := mem_monicIrreducibleFactors_iff.mp hq
    h.2.1.not_isUnit (isUnit_of_dvd_one h.2.2.2)

private lemma genus_galoisClosure_le_49_aux {M : Type*} [Finite K] [Field M]
    (hchar5 : 5 < ringChar K) (f : K[X]) (hfdeg : f.natDegree = 5)
    (h : RatFunc K) (heq_poly : h = algebraMap K[X] (RatFunc K) f)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M)
    (hG120 : Nat.card (M ≃ₐ[K⟮h⟯] M) = 120) :
    TauCeti.genus K M ≤ 49 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) 1 := by
    rw [heq_poly, map_one, div_one]
  have hdeg : ratDeg h = 5 := by rw [heq_poly, ratDeg_algebraMap_poly, hfdeg]
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have : Algebra.IsSeparable K⟮h⟯ (RatFunc K) :=
    isSeparable_adjoin_of_coprime_card_factorial (r := 4) hdeg (coprime_card_factorial_five hchar5)
  have hcharG : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [hG120]; exact ringChar_not_dvd_120 hchar5
  have hlt1 : (1 : K[X]).natDegree < f.natDegree := by rw [Polynomial.natDegree_one, hfdeg]; omega
  let fib : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ (placeAdjoin h hh none)).toFinset
  have hfib_eq : fib = {TauCeti.Place.infty K} := by
    ext P'
    rw [Set.Finite.mem_toFinset]
    change P'.restrict K K⟮h⟯ = placeAdjoin h hh none ↔ P' ∈ ({TauCeti.Place.infty K} : Finset _)
    rw [restrict_eq_placeAdjoin_none_iff isCoprime_one_right one_ne_zero heq hh P',
      monicIrreducibleFactors_one, Finset.mem_singleton]
    simp [hfdeg]
  have hram_inf : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = 5 := by
    rw [ramificationIdx_infty_of_lt isCoprime_one_right one_ne_zero heq hh hlt1,
      hfdeg, Polynomial.natDegree_one]
  have he_inf : (placeAdjoin h hh none).ramificationIdxIn M = 5 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hcharG (placeAdjoin h hh none)]
    change fib.lcm (fun P' ↦ TauCeti.Place.ramificationIdx K⟮h⟯ P') = 5
    rw [hfib_eq, Finset.lcm_singleton, hram_inf]
    rfl
  have hgen := genus_galoisClosure_le_with_infty isCoprime_one_right one_ne_zero heq hh ι hnorm
    hcharG hex
  rw [hG120, hdeg, monicIrreducibleFactors_one, Finset.sum_empty, deltaGT_of_lt hlt1, he_inf]
    at hgen
  have hle_real : (TauCeti.genus K M : ℝ) ≤ ((49 : ℕ) : ℝ) := by
    push_cast at hgen ⊢
    linarith
  exact_mod_cast hle_real

/-- For a degree-`5` polynomial `f ∈ K[X]` over a finite field `K` with `5 < char K` and
`|K| ≡ 2, 3 (mod 5)`, any Galois closure `M` of `K(X) / K(f)` with exact constant field `K` has
genus at most `49`. -/
theorem genus_galoisClosure_le_49_of_quintic_poly {M : Type*} [Fintype K] [Field M]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3)
    (f : K[X]) (hfdeg : f.natDegree = 5)
    [Algebra K M] [Algebra K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [IsScalarTower K K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [FiniteDimensional K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    [IsGalois K⟮algebraMap K[X] (RatFunc K) f⟯ M]
    (ι : RatFunc K →ₐ[K⟮algebraMap K[X] (RatFunc K) f⟯] M)
    (hnorm : IntermediateField.normalClosure
      K⟮algebraMap K[X] (RatFunc K) f⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    TauCeti.genus K M ≤ 49 :=
  genus_galoisClosure_le_49_aux hchar5 f hfdeg (algebraMap K[X] (RatFunc K) f) rfl ι hnorm hex
    (card_aut_galoisClosure_eq_120_of_quintic_poly hchar5 hq5 f hfdeg ι hnorm hex)

/-- For every degree-`5` polynomial `f ∈ K[X]` over a finite field `K` with `5 < char K` and
`|K| ≡ 2, 3 (mod 5)`, `#T^1_split(f) ≤ (q + 1 + 98 √q) / 120`. -/
theorem ncard_tSplitOne_quintic_poly_le [Fintype K] [DecidableEq K]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3)
    (f : K[X]) (hfdeg : f.natDegree = 5) :
    ((tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard : ℝ) ≤
      ((Fintype.card K : ℝ) + 1 + 98 * Real.sqrt (Fintype.card K)) / 120 := by
  by_cases hgood : IsGood (algebraMap K[X] (RatFunc K) f)
  · have hdeg : ratDeg (algebraMap K[X] (RatFunc K) f) = 5 := by
      rw [ratDeg_algebraMap_poly, hfdeg]
    have hh : ¬ ∃ c : K, algebraMap K[X] (RatFunc K) f = RatFunc.C c := by
      rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
    have : Algebra.IsSeparable K⟮algebraMap K[X] (RatFunc K) f⟯ (RatFunc K) :=
      isSeparable_adjoin_of_coprime_card_factorial (r := 4) hdeg
        (coprime_card_factorial_five hchar5)
    obtain ⟨M, _, _, _, _, _, _, ι, hnorm⟩ := exists_galoisClosure _ hh
    have hex : IsIntegrallyClosedIn K M :=
      isIntegrallyClosedIn_of_isGood (algebraMap K[X] (RatFunc K) f) hh M ι hnorm hgood
    have hG120 : Nat.card (M ≃ₐ[K⟮algebraMap K[X] (RatFunc K) f⟯] M) = 120 :=
      card_aut_galoisClosure_eq_120_of_quintic_poly hchar5 hq5 f hfdeg ι hnorm hex
    have hg49 : (TauCeti.genus K M : ℝ) ≤ 49 := by
      exact_mod_cast genus_galoisClosure_le_49_of_quintic_poly hchar5 hq5 f hfdeg ι hnorm hex
    have hle := ncard_tSplitOne_le_real (algebraMap K[X] (RatFunc K) f) hh ι hnorm hex
    rw [hG120] at hle
    have hsqrt : 0 ≤ Real.sqrt (Fintype.card K) := Real.sqrt_nonneg _
    have hmul : 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K) ≤
        98 * Real.sqrt (Fintype.card K) := by nlinarith
    have hnum : ((Fintype.card K : ℝ) + 1 +
        2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) / (120 : ℕ) ≤
        ((Fintype.card K : ℝ) + 1 + 98 * Real.sqrt (Fintype.card K)) / 120 := by
      push_cast
      linarith
    exact hle.trans hnum
  · have hempty : tSplitOne (algebraMap K[X] (RatFunc K) f) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        hgood ((isGood_iff_tSplitOne_nonempty (algebraMap K[X] (RatFunc K) f)).mpr hne)
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- Over any finite field `K` with `5 < char K` and `|K| ≡ 2, 3 (mod 5)`, the quintic polynomial
benchmark satisfies `M_q(5) ≤ (q + 1 + 98 √q) / 120`. -/
theorem maxPolyTSplitOne_five_le [Fintype K] [DecidableEq K]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3) :
    (maxPolyTSplitOne K 5 : ℝ) ≤
      ((Fintype.card K : ℝ) + 1 + 98 * Real.sqrt (Fintype.card K)) / 120 := by
  obtain ⟨f, hfdeg, hfeq⟩ := exists_poly_ncard_tSplitOne_eq_maxPolyTSplitOne K 5
  rw [← hfeq]
  exact ncard_tSplitOne_quintic_poly_le hchar5 hq5 f hfdeg

end QuinticPolyUpperBound

section Section52Main

variable {K : Type*} [Field K]

/-- Full Section 5.2 `r = 4` non-Galois quintic theorem: over any finite field `K` with
`5 < char K` and `|K| ≡ 2, 3 (mod 5)`, the elliptic quintic `quinticRatFunc K` induces a separable
non-Galois extension, satisfies `#T^1_split(h) ≥ (q + 1 - 2 √q - 20) / 10` whereas
`M_q(5) ≤ (q + 1 + 98 √q) / 120`, and strictly beats every quintic polynomial (`#T^1_split(h) >
M_q(5)`) whenever `|K| ≥ 163`. -/
theorem quinticRatFunc_section52_main [Fintype K] [DecidableEq K]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3) :
    Algebra.IsSeparable K⟮quinticRatFunc K⟯ (RatFunc K) ∧
      ¬ IsGalois K⟮quinticRatFunc K⟯ (RatFunc K) ∧
      ((Fintype.card K : ℝ) + 1 - 2 * Real.sqrt (Fintype.card K) - 20) / 10 ≤
        ((tSplitOne (quinticRatFunc K)).ncard : ℝ) ∧
      (maxPolyTSplitOne K 5 : ℝ) ≤
        ((Fintype.card K : ℝ) + 1 + 98 * Real.sqrt (Fintype.card K)) / 120 ∧
      (163 ≤ Fintype.card K →
        maxPolyTSplitOne K 5 < (tSplitOne (quinticRatFunc K)).ncard) := by
  refine ⟨isSeparable_quinticRatFunc K, not_isGalois_quinticRatFunc K,
    le_ncard_tSplitOne_quinticRatFunc hchar5 hq5, maxPolyTSplitOne_five_le hchar5 hq5,
    fun hq163 ↦ ?_⟩
  have hpoly := maxPolyTSplitOne_five_le hchar5 hq5
  have hgap := quinticRatFunc_lowerBound_gt_polyUpperBound (q := (Fintype.card K : ℝ))
    (by exact_mod_cast hq163)
  have hquintic := le_ncard_tSplitOne_quinticRatFunc hchar5 hq5
  exact Nat.cast_lt.mp (hpoly.trans_lt (hgap.trans_le hquintic))

/-- Direct polynomial-by-polynomial consequence of `quinticRatFunc_section52_main`: when
`5 < char K`, `|K| ≡ 2, 3 (mod 5)`, and `163 ≤ |K|`, `quinticRatFunc K` has strictly more totally
split rational places than every degree-`5` polynomial `f : K[X]`. -/
theorem quinticRatFunc_strictly_beats_quintic_poly [Fintype K] [DecidableEq K]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3)
    (hq163 : 163 ≤ Fintype.card K) (f : K[X]) (hfdeg : f.natDegree = 5) :
    (tSplitOne (algebraMap K[X] (RatFunc K) f)).ncard <
      (tSplitOne (quinticRatFunc K)).ncard :=
  lt_of_le_of_lt (ncard_tSplitOne_le_maxPolyTSplitOne hfdeg)
    ((quinticRatFunc_section52_main hchar5 hq5).2.2.2.2 hq163)

local instance instFactPrime163Quintic : Fact (Nat.Prime 163) := ⟨by decide⟩

/-- Non-vacuity witness at the threshold field `ZMod 163`: `quinticRatFunc (ZMod 163)` satisfies
all hypotheses of `quinticRatFunc_section52_main` and strictly beats `M_{163}(5)`. -/
theorem witness_quintic_section52_zmod163 :
    maxPolyTSplitOne (ZMod 163) 5 < (tSplitOne (quinticRatFunc (ZMod 163))).ncard := by
  have hchar : 5 < ringChar (ZMod 163) := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : Fintype.card (ZMod 163) = 163 := ZMod.card 163
  exact (quinticRatFunc_section52_main hchar (Or.inr (by rw [hcard]))).2.2.2.2 (by omega)

end Section52Main

end Papers.arxiv_2605_11465
