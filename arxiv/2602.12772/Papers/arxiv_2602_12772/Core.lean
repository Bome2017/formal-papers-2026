module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi,
   "Formalizing Gröbner Basis Theory in Lean", arXiv:2602.12772,
   https://arxiv.org/abs/2602.12772. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import TauCeti.RingTheory.MvPolynomial.Groebner.Finite

import Mathlib.Algebra.MvPolynomial.Division

/-!
# Core Gröbner Basis Theory over Arbitrary Variable Types

Formalization of Sections 2–3 of Guo, Shen, Liu, and Zhi, *Formalizing Gröbner Basis Theory in
Lean* (`arXiv:2602.12772`), recalling the upstreamed foundations in
`Mathlib.RingTheory.MvPolynomial`, `TauCeti.RingTheory.MvPolynomial.Groebner`, and
`PaperLib.RingTheory.Groebner.MinimalBasis` and proving the remaining paper results inside
`Papers.arxiv_2602_12772`.

## Main declarations

- **Preliminaries (Section 2)**: `Papers.arxiv_2602_12772.MonomialOrder` (Def. 1),
  `Papers.arxiv_2602_12772.lexOrder` (Def. 2), `Papers.arxiv_2602_12772.leadingTerm` (Def. 3),
  `Papers.arxiv_2602_12772.leadingCoeff` (Def. 4), and
  `Papers.arxiv_2602_12772.leadingMonomial` (Def. 5) with its algebraic and divisibility API.
- **Degree with bottom element (Section 3.1)**: `Papers.arxiv_2602_12772.withBotDegree` and its
  zero, nonzero-constant, and multiplicative properties.
- **Polynomial division and remainder (Section 3.2)**: `Papers.arxiv_2602_12772.IsRemainder`
  (Def. 6), `Papers.arxiv_2602_12772.isRemainder_range`,
  `Papers.arxiv_2602_12772.isRemainder_range_fin`, `Papers.arxiv_2602_12772.exists_isRemainder`,
  `Papers.arxiv_2602_12772.exists_isRemainder_tuple`, and
  `Papers.arxiv_2602_12772.exists_isRemainder_tuple_field` (Thm. 1).
- **Gröbner bases (Section 3.3)**: `Papers.arxiv_2602_12772.IsGroebnerBasis` (Def. 7),
  `Papers.arxiv_2602_12772.exists_isGroebnerBasis_finite` (Thm. 2),
  `Papers.arxiv_2602_12772.isRemainder_zero_iff_mem_ideal` (Thm. 3),
  `Papers.arxiv_2602_12772.ideal_eq_span` (Prop. 4),
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_span_eq_and_degree_le` and
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_span_eq_and_leadingMonomial_dvd` (Prop. 5),
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_subset_ideal_and_isRemainder_zero` (Prop. 6), and
  `Papers.arxiv_2602_12772.existsUnique_isRemainder` (Thm. 7).
- **Buchberger's criterion (Section 3.4)**: `Papers.arxiv_2602_12772.sPolynomial` (Def. 8),
  `Papers.arxiv_2602_12772.sPolynomial_field_scaling`,
  `Papers.arxiv_2602_12772.sPolynomial_decomposition_of_degree_sum_smul_le`,
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_isRemainder_sPolynomial_zero`, and
  `Papers.arxiv_2602_12772.isGroebnerBasis_iff_eq_span_and_sPolynomial_subtype` (Thm. 8).
- **Minimal and reduced Gröbner bases (Section 3.5)**:
  `Papers.arxiv_2602_12772.IsMinimalGroebnerBasis` (Def. 9),
  `Papers.arxiv_2602_12772.IsReducedGroebnerBasis` (Def. 10),
  `Papers.arxiv_2602_12772.existsUnique_isReducedGroebnerBasis`,
  `Papers.arxiv_2602_12772.existsUnique_monic_isRemainder_sdiff`,
  `Papers.arxiv_2602_12772.existsUnique_isReducedGroebnerBasis_of_isGroebnerBasis`, and
  `Papers.arxiv_2602_12772.existsUnique_monic_isRemainder_sdiff_of_isGroebnerBasis` (Thm. 9).

## Source correspondence

Corresponds to `main.tex` (Sections 2–3, lines 155–597):
- `\label{monomial_order}` (Def. 1), `\label{lex_order}` (Def. 2), `\label{leadingterm}` (Def. 3),
  `\label{leadingcoeff}` (Def. 4), and Leading Monomial (Def. 5, lines 204–207).
- `\label{subsec:degree}` (lines 285–309): `withBotDegree` and its basic identities.
- `\label{isremainder}` (Def. 6), lines 334–352, and `\label{remainder_exist}` (Thm. 1).
- `\label{gb}` (Def. 7), `\label{exist_gb}` (Thm. 2), `\label{ideal_mem}` (Thm. 3),
  `\label{ideal_eq_span}` (Prop. 4), `\label{gb_characterization_via_degree}` (Prop. 5),
  `\label{gb_remainder}` (Prop. 6), and `\label{unique_of_remainder}` (Thm. 7).
- `\label{spoly}` (Def. 8), lines 493–500, and `\label{buchberger}` (Thm. 8).
- `\label{minimal_gb}` (Def. 9), `\label{reduced_gb}` (Def. 10), and
  `\label{uniqueExists_reduced_gb}` (Thm. 9).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12772

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Preliminaries: monomial orders, leading terms, and leading monomials -/

section Preliminaries

/-- **Monomial order (Definition 1).** A well-order on `σ →₀ ℕ` compatible with addition with
`0` as minimum element. -/
abbrev MonomialOrder := _root_.MonomialOrder

/-- Every monomial order induces a well-founded strict order on its synonym type. -/
theorem monomialOrder_wellFoundedLT {σ : Type*} (m : MonomialOrder σ) : WellFoundedLT m.syn :=
  m.wellFoundedLT_syn

/-- Monomial orders are compatible with right addition of exponent vectors. -/
theorem monomialOrder_add_le_add_right {σ : Type*} (m : MonomialOrder σ)
    {a b c : σ →₀ ℕ} (h : a ≼[m] b) : a + c ≼[m] b + c := by
  simpa only [map_add] using add_le_add_left h (m.toSyn c)

/-- The zero exponent vector is minimum with respect to any monomial order. -/
theorem monomialOrder_zero_le {σ : Type*} (m : MonomialOrder σ) (a : σ →₀ ℕ) :
    (0 : σ →₀ ℕ) ≼[m] a := by
  simpa only [map_zero] using m.zero_le (m.toSyn a)

/-- **Lexicographic order (Definition 2).** Lexicographic monomial order on `σ →₀ ℕ`. -/
noncomputable abbrev lexOrder := @_root_.MonomialOrder.lex

/-- Characterization of strict inequality in `lexOrder` via `Finsupp.Lex`. -/
theorem lexOrder_lt_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] {c d : σ →₀ ℕ} :
    c ≺[lexOrder] d ↔ toLex c < toLex d :=
  _root_.MonomialOrder.lex_lt_iff

/-- Characterization of strict inequality in `lexOrder` via the least differing coordinate. -/
theorem lexOrder_lt_iff_exists {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] {c d : σ →₀ ℕ} :
    c ≺[lexOrder] d ↔ ∃ i : σ, (∀ j : σ, j < i → c j = d j) ∧ c i < d i := by
  rw [_root_.MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  rfl

/-- **Leading term (Definition 3).** The maximal term `LT(f)` of `f` (`0` when `f = 0`). -/
noncomputable abbrev leadingTerm := @_root_.MonomialOrder.leadingTerm

/-- The leading term of the zero polynomial is `0`. -/
theorem leadingTerm_zero {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ) :
    leadingTerm m (0 : MvPolynomial σ R) = 0 :=
  m.leadingTerm_zero

/-- Explicit formula `LT(f) = monomial (m.degree f) (m.leadingCoeff f)`. -/
theorem leadingTerm_eq_monomial {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) :
    leadingTerm m f = monomial (m.degree f) (m.leadingCoeff f) :=
  rfl

/-- **Leading coefficient (Definition 4).** The coefficient `LC(f)` of the leading term of `f`. -/
noncomputable abbrev leadingCoeff := @_root_.MonomialOrder.leadingCoeff

/-- The leading coefficient of `f` is its coefficient at `m.degree f`. -/
theorem leadingCoeff_eq_coeff_degree {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) :
    leadingCoeff m f = f.coeff (m.degree f) :=
  rfl

end Preliminaries

section LeadingMonomialSemiring

variable {σ R : Type*} [CommSemiring R]

/-- **Leading monomial (Definition 5).** The leading monomial `LM(f)` of `f`:
`monomial (m.degree f) 1` when `f ≠ 0`, and `0` when `f = 0`. -/
noncomputable def leadingMonomial (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    MvPolynomial σ R :=
  by classical exact if f = 0 then 0 else monomial (m.degree f) (1 : R)

variable {m : MonomialOrder σ}

/-- Unfolding formula for `Papers.arxiv_2602_12772.leadingMonomial`. -/
theorem leadingMonomial_def (f : MvPolynomial σ R) [Decidable (f = 0)] :
    leadingMonomial m f = if f = 0 then 0 else monomial (m.degree f) 1 := by
  rw [leadingMonomial]
  congr

@[simp]
theorem leadingMonomial_zero : leadingMonomial m (0 : MvPolynomial σ R) = 0 := by
  classical
  simp [leadingMonomial_def]

/-- The leading monomial of a nonzero polynomial `f` is `monomial (m.degree f) 1`. -/
theorem leadingMonomial_of_ne_zero {f : MvPolynomial σ R} (hf : f ≠ 0) :
    leadingMonomial m f = monomial (m.degree f) 1 := by
  classical
  simp [leadingMonomial_def, hf]

@[simp]
theorem leadingMonomial_eq_zero_iff [Nontrivial R] {f : MvPolynomial σ R} :
    leadingMonomial m f = 0 ↔ f = 0 := by
  classical
  rw [leadingMonomial_def]
  split_ifs with hf <;> simp [hf]

/-- The leading monomial of `monomial d c` is `0` when `c = 0` and `monomial d 1` otherwise. -/
theorem leadingMonomial_monomial (d : σ →₀ ℕ) (c : R) [Decidable (c = 0)] :
    leadingMonomial m (monomial d c) = if c = 0 then 0 else monomial d 1 := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · split_ifs with hc
    · simp [hc]
    · rw [leadingMonomial_of_ne_zero (monomial_eq_zero.not.2 hc), m.degree_monomial,
        ite_eq_right hc]

@[simp]
theorem leadingMonomial_one : leadingMonomial m (1 : MvPolynomial σ R) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [leadingMonomial_of_ne_zero one_ne_zero, m.degree_one, MvPolynomial.one_def]

@[simp]
theorem leadingMonomial_X {s : σ} : leadingMonomial m (X s : MvPolynomial σ R) = X s := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [leadingMonomial_of_ne_zero (X_ne_zero s), m.degree_X, X]

/-- The degree of `leadingMonomial m f` equals `m.degree f`. -/
theorem degree_leadingMonomial (f : MvPolynomial σ R) :
    m.degree (leadingMonomial m f) = m.degree f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have h1 : (1 : R) ≠ 0 := fun h0 ↦ hf (by
      have : Subsingleton R := subsingleton_of_zero_eq_one h0.symm
      exact Subsingleton.elim _ _)
    rw [leadingMonomial_of_ne_zero hf, m.degree_monomial, ite_eq_right h1]

/-- The leading coefficient of `leadingMonomial m f` is `1` whenever `f ≠ 0`. -/
theorem leadingCoeff_leadingMonomial {f : MvPolynomial σ R} (hf : f ≠ 0) :
    m.leadingCoeff (leadingMonomial m f) = 1 := by
  rw [leadingMonomial_of_ne_zero hf, m.leadingCoeff_monomial]

/-- The leading monomial of any nonzero polynomial is monic. -/
theorem monic_leadingMonomial {f : MvPolynomial σ R} (hf : f ≠ 0) :
    m.Monic (leadingMonomial m f) :=
  leadingCoeff_leadingMonomial hf

/-- Decomposition `LT(f) = C (LC(f)) * LM(f)`. -/
theorem C_leadingCoeff_mul_leadingMonomial (f : MvPolynomial σ R) :
    C (m.leadingCoeff f) * leadingMonomial m f = m.leadingTerm f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [leadingMonomial_of_ne_zero hf, m.C_mul_leadingCoeff_monomial_degree]

@[simp]
theorem leadingMonomial_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) :
    leadingMonomial m (f * g) = leadingMonomial m f * leadingMonomial m g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rcases eq_or_ne f 0 with rfl | hf
    · simp
    · rcases eq_or_ne g 0 with rfl | hg
      · simp
      · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
        rw [leadingMonomial_of_ne_zero hfg, leadingMonomial_of_ne_zero hf,
          leadingMonomial_of_ne_zero hg, m.degree_mul hf hg, monomial_mul_monomial, mul_one]

/-- Over a nontrivial commutative semiring, `leadingMonomial m f` divides `monomial c 1` if and
only if `f ≠ 0` and `m.degree f ≤ c`. -/
theorem leadingMonomial_dvd_monomial_one_iff [Nontrivial R] {f : MvPolynomial σ R}
    {c : σ →₀ ℕ} :
    leadingMonomial m f ∣ monomial c (1 : R) ↔ f ≠ 0 ∧ m.degree f ≤ c := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [leadingMonomial_of_ne_zero hf, monomial_one_dvd_monomial_one]
    simp [hf]

/-- Over a nontrivial commutative semiring, divisibility of leading monomials of nonzero
polynomials is equivalent to componentwise comparison of their leading exponents. -/
theorem leadingMonomial_dvd_leadingMonomial_iff [Nontrivial R] {f g : MvPolynomial σ R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingMonomial m f ∣ leadingMonomial m g ↔ m.degree f ≤ m.degree g := by
  rw [leadingMonomial_of_ne_zero hf, leadingMonomial_of_ne_zero hg,
    monomial_one_dvd_monomial_one]

end LeadingMonomialSemiring

section LeadingMonomialRing

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}

@[simp]
theorem leadingMonomial_neg {f : MvPolynomial σ R} :
    leadingMonomial m (-f) = leadingMonomial m f := by
  classical
  simp [leadingMonomial_def]

end LeadingMonomialRing

/-! ### 2. Degree with bottom element (Section 3.1) -/

section WithBotDegree

variable {σ R : Type*} [CommSemiring R]

/-- **Degree with bottom element (Section 3.1).** Extension of `m.degree` to `WithBot (σ →₀ ℕ)`
sending `0` to `⊥` and nonzero polynomials `f` to `↑(m.degree f)`. -/
noncomputable abbrev withBotDegree := @_root_.MonomialOrder.withBotDegree

/-- The bottom-extended degree of `0` is `⊥`. -/
theorem withBotDegree_zero_eq_bot (m : MonomialOrder σ) :
    withBotDegree m (0 : MvPolynomial σ R) = ⊥ :=
  m.withBotDegree_zero

/-- The bottom-extended degree of a nonzero constant polynomial is `0`. -/
theorem withBotDegree_C_of_ne_zero (m : MonomialOrder σ) {c : R} (hc : c ≠ 0) :
    withBotDegree m (C c) = 0 := by
  classical
  rw [withBotDegree, m.withBotDegree_C, ite_eq_right hc]

/-- The bottom-extended degree of `0` is strictly less than that of any nonzero constant. -/
theorem withBotDegree_zero_lt_C (m : MonomialOrder σ) {c : R} (hc : c ≠ 0) :
    withBotDegree m (0 : MvPolynomial σ R) ≺'[m] withBotDegree m (C c) :=
  (m.withBotDegree_lt_withBotDegree_iff 0 (C c)).2 (Or.inr ⟨rfl, C_ne_zero.2 hc⟩)

/-- Over a commutative semiring without zero divisors, `withBotDegree` is additive under
multiplication. -/
theorem withBotDegree_mul_eq_add [NoZeroDivisors R] (m : MonomialOrder σ)
    (f g : MvPolynomial σ R) :
    withBotDegree m (f * g) = withBotDegree m f + withBotDegree m g :=
  m.withBotDegree_mul f g

end WithBotDegree

/-! ### 3. Polynomial division and remainder (Section 3.2) -/

section RangeRemainder

/-- **Remainder on division by a set (Definition 6).** `IsRemainder m f B r` holds when `f` has a
degree-bounded linear combination over `B` with remainder `r` whose support contains no multiple of
any nonzero leading monomial in `B`. -/
abbrev IsRemainder := @_root_.MonomialOrder.IsRemainder

/-- Unfolding characterization of `Papers.arxiv_2602_12772.IsRemainder`. -/
theorem isRemainder_def {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) (B : Set (MvPolynomial σ R)) (r : MvPolynomial σ R) :
    IsRemainder m f B r ↔
      (∃ g : B →₀ MvPolynomial σ R,
        f = Finsupp.linearCombination _ (fun b : B ↦ b.val) g + r ∧
          ∀ b : B, m.toWithBotSyn (m.withBotDegree b.val) +
            m.toWithBotSyn (m.withBotDegree (g b)) ≤ m.toWithBotSyn (m.withBotDegree f)) ∧
        ∀ c ∈ r.support, ∀ b ∈ B, b ≠ 0 → ¬ m.degree b ≤ c :=
  m.isRemainder_iff

variable {σ R : Type*} [CommSemiring R] [NoZeroDivisors R] {m : MonomialOrder σ}

/-- Characterization of `IsRemainder` with respect to the range of an indexed family
`b : ι → MvPolynomial σ R` over a commutative semiring without zero divisors. -/
theorem isRemainder_range {ι : Type*} (f : MvPolynomial σ R) (b : ι → MvPolynomial σ R)
    (r : MvPolynomial σ R) :
    IsRemainder m f (Set.range b) r ↔
      (∃ g : ι →₀ MvPolynomial σ R,
        f = Finsupp.linearCombination _ b g + r ∧
          ∀ i : ι, m.withBotDegree (b i * g i) ≼'[m] m.withBotDegree f) ∧
        ∀ c ∈ r.support, ∀ i : ι, b i ≠ 0 → ¬ m.degree (b i) ≤ c := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨⟨g, hfg, hdeg⟩, hr⟩ ↦ ?_⟩
  · obtain ⟨g', hfg', hdeg'⟩ := h.exists_linearCombination
    let idx : Set.range b → ι := fun x ↦ Classical.choose x.2
    have hidx : ∀ x : Set.range b, b (idx x) = x.1 := fun x ↦ Classical.choose_spec x.2
    have hinj : Function.Injective idx := fun x y hxy ↦
      Subtype.ext (by rw [← hidx x, hxy, hidx y])
    refine ⟨⟨g'.mapDomain idx, ?_, fun i ↦ ?_⟩,
      fun c hc i hbi ↦ h.not_degree_le hc ⟨i, rfl⟩ hbi⟩
    · rw [Finsupp.linearCombination_mapDomain]
      simpa [Function.comp_def, hidx] using hfg'
    · by_cases hi : i ∈ Set.range idx
      · obtain ⟨x, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective hinj g' x, hidx, m.withBotDegree_mul, map_add]
        exact hdeg' x
      · rw [Finsupp.mapDomain_of_notMem_range g' i hi, mul_zero, m.withBotDegree_zero,
          m.toWithBotSyn_apply_bot]
        exact bot_le
  · refine isRemainder_iff.2 ⟨⟨g.mapDomain (Set.rangeFactorization b), ?_, fun x ↦ ?_⟩, ?_⟩
    · rwa [Finsupp.linearCombination_mapDomain]
    · rw [← map_add, ← m.withBotDegree_mul, Finsupp.mapDomain_apply, Finsupp.sum, Finset.mul_sum]
      refine m.withBotDegree_sum_le.trans (Finset.sup_le fun i _ ↦ ?_)
      rw [Finsupp.single_apply]
      split_ifs with hix
      · have hbx : (x : MvPolynomial σ R) = b i := congrArg Subtype.val hix.symm
        rw [hbx]
        exact hdeg i
      · simp
    · rintro c hc _ ⟨i, rfl⟩ hbi
      exact hr c hc i hbi

/-- Finite-index characterization of `IsRemainder` with respect to `Set.range b` using ordinary
`m.degree` bounds over a commutative semiring without zero divisors. -/
theorem isRemainder_range_fin {ι : Type*} [Fintype ι] (f : MvPolynomial σ R)
    (b : ι → MvPolynomial σ R) (r : MvPolynomial σ R) :
    IsRemainder m f (Set.range b) r ↔
      (∃ g : ι → MvPolynomial σ R,
        f = (∑ i : ι, b i * g i) + r ∧
          ∀ i : ι, m.degree (b i * g i) ≼[m] m.degree f) ∧
        ∀ c ∈ r.support, ∀ i : ι, b i ≠ 0 → ¬ m.degree (b i) ≤ c := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨⟨g, hfg, hdeg⟩, hr⟩ ↦ ?_⟩
  · obtain ⟨⟨g, hfg, hdeg⟩, hr⟩ := (isRemainder_range f b r).1 h
    refine ⟨⟨g, ?_, fun i ↦ (m.withBotDegree_le_withBotDegree_iff _ _).1 (hdeg i) |>.1⟩, hr⟩
    rw [hfg, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [smul_eq_mul, mul_comm (g _)]
  · rcases eq_or_ne f 0 with rfl | hf
    · refine isRemainder_zero_left_iff.2 (by_contra fun hr0 ↦ ?_)
      by_cases hex : ∃ i : ι, b i * g i ≠ 0
      · obtain ⟨i, hbg⟩ := hex
        have hbi : b i ≠ 0 := left_ne_zero_of_mul hbg
        have hgi : g i ≠ 0 := right_ne_zero_of_mul hbg
        have h0 : m.degree (b i * g i) = 0 := m.toSyn.injective <|
          le_antisymm (by simpa using hdeg i) (by simp)
        rw [m.degree_mul hbi hgi] at h0
        have hbdeg : m.degree (b i) = 0 := by
          ext s
          exact Nat.eq_zero_of_add_eq_zero_right (DFunLike.congr_fun h0 s)
        exact hr (m.degree r) (m.degree_mem_support hr0) i hbi (by simp [hbdeg])
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ hex i, zero_add] at hfg
        exact hr0 hfg.symm
    · refine (isRemainder_range f b r).2 ⟨⟨Finsupp.equivFunOnFinite.symm g, ?_, fun i ↦ ?_⟩, hr⟩
      · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        simpa [smul_eq_mul, mul_comm (g _)] using hfg
      · rw [Finsupp.coe_equivFunOnFinite_symm]
        exact (m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hf).2 (hdeg i)

end RangeRemainder

section TupleRemainder

/-- **Existence of remainders (Theorem 1, set form).** Over a commutative ring, if every nonzero
element of `B` has a unit leading coefficient, then every `f` has a remainder modulo `B`. -/
theorem exists_isRemainder {σ R : Type*} [CommRing R] (m : MonomialOrder σ)
    {B : Set (MvPolynomial σ R)} (hB : ∀ b ∈ B, b ≠ 0 → IsUnit (m.leadingCoeff b))
    (f : MvPolynomial σ R) :
    ∃ r : MvPolynomial σ R, IsRemainder m f B r :=
  m.exists_isRemainder hB f

/-- **Existence of remainders for polynomial tuples (Theorem 1).** Over a commutative ring, if every
nonzero entry of `b : Fin s → MvPolynomial σ R` has a unit leading coefficient, then every `f`
admits quotients `a : Fin s → MvPolynomial σ R` and a remainder `r` modulo `Set.range b` such that
`f = (∑ i, a i * b i) + r` and `deg(b i * a i) ≼[m] deg(f)` for every `i`. -/
theorem exists_isRemainder_tuple {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {s : ℕ}
    {b : Fin s → MvPolynomial σ R} (hb : ∀ i : Fin s, b i ≠ 0 → IsUnit (m.leadingCoeff (b i)))
    (f : MvPolynomial σ R) :
    ∃ (a : Fin s → MvPolynomial σ R) (r : MvPolynomial σ R),
      f = (∑ i, a i * b i) + r ∧ (∀ i, m.degree (b i * a i) ≼[m] m.degree f) ∧
        IsRemainder m f (Set.range b) r := by
  classical
  have hB : ∀ x ∈ Set.range b, x ≠ 0 → IsUnit (m.leadingCoeff x) := by
    rintro _ ⟨i, rfl⟩ hi
    exact hb i hi
  obtain ⟨r, hr⟩ := m.exists_isRemainder hB f
  obtain ⟨g, hfg, hdeg⟩ := hr.exists_linearCombination
  let idx : Set.range b → Fin s := fun x ↦ Classical.choose x.2
  have hidx : ∀ x : Set.range b, b (idx x) = x.1 := fun x ↦ Classical.choose_spec x.2
  have hinj : Function.Injective idx := fun x y hxy ↦
    Subtype.ext (by rw [← hidx x, hxy, hidx y])
  let a₀ : Fin s →₀ MvPolynomial σ R := g.mapDomain idx
  refine ⟨a₀, r, ?_, fun i ↦ ?_, hr⟩
  · have hfun : (fun x : Set.range b ↦ x.1) = b ∘ idx := funext fun x ↦ (hidx x).symm
    have hlin : Finsupp.linearCombination _ (fun x : Set.range b ↦ x.1) g =
        Finsupp.linearCombination _ b a₀ := by
      rw [hfun, ← Finsupp.linearCombination_mapDomain]
    rw [hfg, hlin, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [smul_eq_mul]
  · by_cases hi : i ∈ Set.range idx
    · obtain ⟨x, rfl⟩ := hi
      have ha : a₀ (idx x) = g x := Finsupp.mapDomain_apply_of_injective hinj g x
      rw [ha, hidx x]
      rcases eq_or_ne (x.1 * g x) 0 with h0 | h0
      · simp [h0]
      · have hx0 : x.1 ≠ 0 := left_ne_zero_of_mul h0
        have hgx0 : g x ≠ 0 := right_ne_zero_of_mul h0
        have hf0 : f ≠ 0 := by
          rintro rfl
          have hbot := hdeg x
          simp [(m.withBotDegree_eq_coe_degree_iff x.1).2 hx0,
            (m.withBotDegree_eq_coe_degree_iff (g x)).2 hgx0, toWithBotSyn_apply_coe,
            ← WithBot.coe_add] at hbot
        exact m.toSyn_degree_mul_le.trans
          ((toWithBotSyn_withBotDegree_add_le_iff hx0 hgx0 hf0).1 (hdeg x))
    · have ha0 : a₀ i = 0 := Finsupp.mapDomain_of_notMem_range g i hi
      simp [ha0]

/-- **Existence of remainders for polynomial tuples over a field (Theorem 1).** For any `f` and
tuple `b : Fin s → MvPolynomial σ k`, there exist quotients `a : Fin s → MvPolynomial σ k` and a
remainder `r` modulo `Set.range b` with `f = (∑ i, a i * b i) + r` and
`deg(b i * a i) ≼[m] deg(f)` for every `i`. -/
theorem exists_isRemainder_tuple_field {σ k : Type*} [Field k] (m : MonomialOrder σ) {s : ℕ}
    (b : Fin s → MvPolynomial σ k) (f : MvPolynomial σ k) :
    ∃ (a : Fin s → MvPolynomial σ k) (r : MvPolynomial σ k),
      f = (∑ i, a i * b i) + r ∧ (∀ i, m.degree (b i * a i) ≼[m] m.degree f) ∧
        IsRemainder m f (Set.range b) r :=
  exists_isRemainder_tuple (fun _ hi ↦ m.isUnit_leadingCoeff.2 hi) f

end TupleRemainder

/-! ### 4. Gröbner bases and ideal membership (Section 3.3) -/

section GroebnerBases

/-- **Gröbner basis (Definition 7).** `G ⊆ I` is a Gröbner basis of `I` if `LT '' G` and `LT '' I`
generate the same ideal. -/
abbrev IsGroebnerBasis := @_root_.MonomialOrder.IsGroebnerBasis

/-- Unfolding characterization of `Papers.arxiv_2602_12772.IsGroebnerBasis`. -/
theorem isGroebnerBasis_def {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (G : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) :
    IsGroebnerBasis m G I ↔
      G ⊆ I ∧ Ideal.span (m.leadingTerm '' (I : Set (MvPolynomial σ R))) =
        Ideal.span (m.leadingTerm '' G) :=
  m.isGroebnerBasis_iff

/-- **Existence of finite Gröbner bases (Theorem 2).** Over a field `k` and finite `σ`, every
ideal `I` admits a finite Gröbner basis. -/
theorem exists_isGroebnerBasis_finite {σ k : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    ∃ G : Finset (MvPolynomial σ k), IsGroebnerBasis m (G : Set (MvPolynomial σ k)) I :=
  m.exists_finset_isGroebnerBasis I

/-- **Ideal membership via Gröbner bases (Theorem 3).** If `G` is a Gröbner basis of `I`, then
`0` is a remainder of `p` on division by `G` if and only if `p ∈ I`. -/
theorem isRemainder_zero_iff_mem_ideal {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {p : MvPolynomial σ R} {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsGroebnerBasis m G I) : IsRemainder m p G 0 ↔ p ∈ I :=
  h.isRemainder_zero_iff_mem

/-- **Ideal generation by a Gröbner basis (Proposition 4).** If `G` is a Gröbner basis of `I`,
then `I = Ideal.span G`. -/
theorem ideal_eq_span {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsGroebnerBasis m G I) : I = Ideal.span G :=
  h.ideal_eq_span

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- **Characterization of Gröbner bases via leading degrees (Proposition 5).** A set `G` whose
elements have unit leading coefficients is a Gröbner basis of `I` iff `Ideal.span G = I` and every
nonzero `p ∈ I` has `m.degree g ≤ m.degree p` for some `g ∈ G`. -/
theorem isGroebnerBasis_iff_span_eq_and_degree_le (hG : ∀ g ∈ G, IsUnit (m.leadingCoeff g)) :
    IsGroebnerBasis m G I ↔
      Ideal.span G = I ∧ ∀ p ∈ I, p ≠ 0 → ∃ g ∈ G, m.degree g ≤ m.degree p := by
  refine ⟨fun h ↦ ⟨h.ideal_eq_span.symm, fun p hp hp0 ↦ ?_⟩, fun ⟨hspan, hdeg⟩ ↦ ?_⟩
  · obtain ⟨g, hgG, -, hgp⟩ := h.exists_degree_le_degree hp hp0
    exact ⟨g, hgG, hgp⟩
  · have hGI : G ⊆ I := hspan ▸ Ideal.subset_span
    refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g hg _ ↦ hG g hg)).2 ⟨hGI, fun p hp hp0 ↦ ?_⟩
    have : Nontrivial R := nontrivial_of_ne _ _ (m.leadingCoeff_ne_zero_iff.2 hp0)
    obtain ⟨g, hgG, hgp⟩ := hdeg p hp hp0
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hu0 : IsUnit (0 : R) := by simpa using hG 0 hgG
      exact not_isUnit_zero hu0
    exact ⟨g, hgG, hg0, hgp⟩

/-- **Characterization of Gröbner bases via leading-monomial divisibility (Proposition 5).** Over
a nontrivial commutative ring, a set `G` whose nonzero members have unit leading coefficients is a
Gröbner basis of `I` iff `Ideal.span G = I` and `leadingMonomial m g ∣ leadingMonomial m p` for
every nonzero `p ∈ I` and some `g ∈ G`. -/
theorem isGroebnerBasis_iff_span_eq_and_leadingMonomial_dvd [Nontrivial R]
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    IsGroebnerBasis m G I ↔
      Ideal.span G = I ∧ ∀ p ∈ I, p ≠ 0 → ∃ g ∈ G, leadingMonomial m g ∣ leadingMonomial m p := by
  refine ⟨fun h ↦ ⟨h.ideal_eq_span.symm, fun p hp hp0 ↦ ?_⟩, fun ⟨hspan, hdvd⟩ ↦ ?_⟩
  · obtain ⟨g, hgG, hg0, hgp⟩ := h.exists_degree_le_degree hp hp0
    exact ⟨g, hgG, (leadingMonomial_dvd_leadingMonomial_iff hg0 hp0).2 hgp⟩
  · refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree hG).2
      ⟨hspan ▸ Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
    obtain ⟨g, hgG, hgp⟩ := hdvd p hp hp0
    rw [leadingMonomial_of_ne_zero hp0, leadingMonomial_dvd_monomial_one_iff] at hgp
    exact ⟨g, hgG, hgp.1, hgp.2⟩

/-- **Remainder characterization of Gröbner bases (Proposition 6).** `G` is a Gröbner basis of `I`
iff `G ⊆ I` and every `p ∈ I` has remainder `0` on division by `G`. -/
theorem isGroebnerBasis_iff_subset_ideal_and_isRemainder_zero
    (m : MonomialOrder σ) (G : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) :
    IsGroebnerBasis m G I ↔ G ⊆ I ∧ ∀ p ∈ I, IsRemainder m p G 0 :=
  m.isGroebnerBasis_iff_isRemainder_zero

/-- **Uniqueness of remainders modulo a Gröbner basis (Theorem 7).** If `G` is a Gröbner basis of
`I` whose nonzero elements have unit leading coefficients, then every `p` has a unique remainder
on division by `G`. -/
theorem existsUnique_isRemainder
    (h : IsGroebnerBasis m G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (p : MvPolynomial σ R) : ∃! r : MvPolynomial σ R, IsRemainder m p G r :=
  h.existsUnique_isRemainder hG p

end GroebnerBases

/-! ### 5. S-polynomials and Buchberger's criterion (Section 3.4) -/

section Buchberger

/-- **`S`-polynomial (Definition 8).** The `S`-polynomial of `f` and `g` with respect to `m`. -/
noncomputable abbrev sPolynomial := @_root_.MonomialOrder.sPolynomial

/-- Explicit difference formula for `Papers.arxiv_2602_12772.sPolynomial`. -/
theorem sPolynomial_eq {σ R : Type*} [CommRing R] (m : MonomialOrder σ)
    (f g : MvPolynomial σ R) :
    sPolynomial m f g =
      monomial (m.degree g - m.degree f) (m.leadingCoeff g) * f -
        monomial (m.degree f - m.degree g) (m.leadingCoeff f) * g := by
  rw [sPolynomial, m.sPolynomial_def]
  have h1 : m.degree f ⊔ m.degree g - m.degree f = m.degree g - m.degree f := by
    ext s; simp only [Finsupp.tsub_apply, Finsupp.sup_apply]; omega
  have h2 : m.degree f ⊔ m.degree g - m.degree g = m.degree f - m.degree g := by
    ext s; simp only [Finsupp.tsub_apply, Finsupp.sup_apply]; omega
  rw [h1, h2]

/-- Over a field, rescaling `sPolynomial m f g` by `(LC(f) * LC(g))⁻¹` recovers the monic
textbook `S`-polynomial `(x^γ / LT(f)) * f - (x^γ / LT(g)) * g`. -/
theorem sPolynomial_field_scaling {σ k : Type*} [Field k] (m : MonomialOrder σ)
    {f g : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    C (m.leadingCoeff f * m.leadingCoeff g)⁻¹ * sPolynomial m f g =
      monomial (m.degree g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
        monomial (m.degree f - m.degree g) (m.leadingCoeff g)⁻¹ * g := by
  have hlcf : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hf
  have hlcg : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hg
  rw [sPolynomial_eq, mul_sub, ← mul_assoc, ← mul_assoc, C_mul_monomial, C_mul_monomial]
  have hc1 : (m.leadingCoeff f * m.leadingCoeff g)⁻¹ * m.leadingCoeff g =
      (m.leadingCoeff f)⁻¹ := by
    rw [mul_inv_rev, mul_comm (m.leadingCoeff g)⁻¹, inv_mul_cancel_right₀ hlcg]
  have hc2 : (m.leadingCoeff f * m.leadingCoeff g)⁻¹ * m.leadingCoeff f =
      (m.leadingCoeff g)⁻¹ := by
    rw [mul_inv_rev, inv_mul_cancel_right₀ hlcf]
  rw [hc1, hc2]

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}

/-- **Cancellation of leading terms via `S`-polynomials.** If every nonzero `g b` (`b ∈ B`) has
leading exponent `d` and unit leading coefficient, and `∑ b ∈ B, c b • g b` has degree strictly
below `d`, then `∑ b ∈ B, c b • g b` is an `R`-linear combination of pairwise `S`-polynomials. -/
lemma sPolynomial_decomposition_of_degree_sum_smul_le {d : m.syn} {ι : Type*}
    {B : Finset ι} {c : ι → R} {g : ι → MvPolynomial σ R}
    (hd : ∀ b ∈ B,
      (m.toSyn <| m.degree <| g b) = d ∧ IsUnit (m.leadingCoeff <| g b) ∨ g b = 0)
    (hfd : (m.toSyn <| m.degree <| ∑ b ∈ B, c b • g b) < d) :
    ∃ c' : ι → ι → R,
      ∑ b ∈ B, c b • g b = ∑ b₁ ∈ B, ∑ b₂ ∈ B, c' b₁ b₂ • sPolynomial m (g b₁) (g b₂) := by
  classical
  by_cases hex : ∃ b₀ ∈ B, g b₀ ≠ 0
  · obtain ⟨b₀, hb₀, hb₀0⟩ := hex
    obtain ⟨rfl, hu₀⟩ := (hd b₀ hb₀).resolve_right hb₀0
    set D : σ →₀ ℕ := m.degree (g b₀)
    have hcoeff_eq : ∀ b ∈ B, (g b).coeff D = m.leadingCoeff (g b) := fun b hb ↦ by
      rcases hd b hb with ⟨hdeg, -⟩ | hz
      · rw [_root_.MonomialOrder.leadingCoeff, m.toSyn.injective hdeg]
      · simp [hz]
    have hsum_lc : ∑ b ∈ B, c b * m.leadingCoeff (g b) = 0 := by
      have h0 : (∑ b ∈ B, c b • g b).coeff D = 0 := m.coeff_eq_zero_of_lt hfd
      rw [coeff_sum] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [coeff_smul, smul_eq_mul, hcoeff_eq b hb]
    have hterm : ∀ b ∈ B, (c b * ↑hu₀.unit⁻¹) • sPolynomial m (g b) (g b₀) =
        c b • g b - (c b * m.leadingCoeff (g b) * ↑hu₀.unit⁻¹) • g b₀ := fun b hb ↦ by
      rcases hd b hb with ⟨hdeg, -⟩ | hz
      · have hdeg' : m.degree (g b) = D := m.toSyn.injective hdeg
        rw [sPolynomial_eq, hdeg', tsub_self, monomial_zero', C_mul', C_mul', smul_sub, ← mul_smul,
          ← mul_smul, mul_assoc (c b), hu₀.val_inv_mul, mul_one]
        congr 2
        ring
      · simp [hz]
    refine ⟨fun b₁ b₂ ↦ if b₂ = b₀ then c b₁ * ↑hu₀.unit⁻¹ else 0, ?_⟩
    have hrhs : (∑ b₁ ∈ B, ∑ b₂ ∈ B,
          (if b₂ = b₀ then c b₁ * ↑hu₀.unit⁻¹ else 0) • sPolynomial m (g b₁) (g b₂)) =
        ∑ b ∈ B, (c b * ↑hu₀.unit⁻¹) • sPolynomial m (g b) (g b₀) := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      simp [Finset.sum_ite_eq', hb₀]
    rw [hrhs, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.sum_mul, hsum_lc, zero_mul, zero_smul, sub_zero]
  · push Not at hex
    refine ⟨0, ?_⟩
    rw [Finset.sum_eq_zero fun b hb ↦ by simp [hex b hb]]
    simp

/-- **Buchberger's criterion (Theorem 8, span form).** `G` (with unit nonzero leading
coefficients) is a Gröbner basis of `Ideal.span G` iff every pairwise `S`-polynomial
`sPolynomial m g₁ g₂` (`g₁, g₂ ∈ G`) has remainder `0` modulo `G`. -/
theorem isGroebnerBasis_iff_isRemainder_sPolynomial_zero
    (m : MonomialOrder σ) {G : Set (MvPolynomial σ R)}
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    IsGroebnerBasis m G (Ideal.span G) ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, IsRemainder m (sPolynomial m g₁ g₂) G 0 :=
  m.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero hG

/-- **Buchberger's criterion (Theorem 8, subtype formulation).** If every member of `G` has a unit
leading coefficient or vanishes, then `G` is a Gröbner basis of `I` iff `I = Ideal.span G` and
every `S`-polynomial `sPolynomial m g₁ g₂` (`g₁, g₂ : G`) has remainder `0` modulo `G`. -/
theorem isGroebnerBasis_iff_eq_span_and_sPolynomial_subtype
    {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}
    (hG : ∀ g ∈ G, IsUnit (m.leadingCoeff g) ∨ g = 0) :
    IsGroebnerBasis m G I ↔
      I = Ideal.span G ∧
        ∀ g₁ g₂ : G, IsRemainder m (sPolynomial m (g₁ : MvPolynomial σ R) g₂) G 0 := by
  dsimp only [IsGroebnerBasis, IsRemainder, sPolynomial]
  rw [m.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero
    (fun g hg hg0 ↦ (hG g hg).resolve_right hg0), eq_comm]
  exact and_congr_right'
    ⟨fun h g₁ g₂ ↦ h g₁ g₁.2 g₂ g₂.2, fun h g₁ hg₁ g₂ hg₂ ↦ h ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩⟩

end Buchberger

/-! ### 6. Minimal and reduced Gröbner bases (Section 3.5) -/

section MinimalAndReducedSemiring

/-- **Minimal Gröbner basis (Definition 9).** A Gröbner basis `G` of `I` consisting of monic
polynomials with pairwise incomparable leading exponents. -/
abbrev IsMinimalGroebnerBasis := @_root_.MonomialOrder.IsMinimalGroebnerBasis

/-- **Reduced Gröbner basis (Definition 10).** A Gröbner basis `G` of `I` consisting of monic
polynomials such that no term of any `p ∈ G` is divisible by `LM(q)` for `q ∈ G \ {p}`. -/
abbrev IsReducedGroebnerBasis := @_root_.MonomialOrder.IsReducedGroebnerBasis

variable {σ R : Type*} [CommSemiring R] [Nontrivial R] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- Over a nontrivial commutative semiring, `G` is a minimal Gröbner basis of `I` iff `G` is a
Gröbner basis of `I`, every `p ∈ G` is monic, and distinct elements of `G` have incomparable
leading exponents under componentwise order. -/
theorem isMinimalGroebnerBasis_iff_monic :
    IsMinimalGroebnerBasis m G I ↔
      IsGroebnerBasis m G I ∧ (∀ p ∈ G, m.Monic p) ∧
        ∀ p ∈ G, ∀ q ∈ G, q ≠ p → ¬ m.degree q ≤ m.degree p := by
  dsimp only [IsMinimalGroebnerBasis, IsGroebnerBasis]
  rw [isMinimalGroebnerBasis_iff]
  refine ⟨fun ⟨hGB, hmon, hnd⟩ ↦ ⟨hGB, fun p hp ↦ (hmon p hp).2,
    fun p hp q hq hqp ↦ hnd p hp q hq hqp.symm⟩,
    fun ⟨hGB, hmon, hnd⟩ ↦ ⟨hGB, fun g hg ↦ ⟨(hmon g hg).ne_zero, (hmon g hg).leadingCoeff_eq_one⟩,
      fun g hg h hh hgh ↦ hnd g hg h hh hgh.symm⟩⟩

/-- Over a nontrivial commutative semiring, `G` is a minimal Gröbner basis of `I` iff `G` is a
Gröbner basis of `I`, every `p ∈ G` is monic, and for distinct `p, q ∈ G`, `leadingMonomial m p`
does not divide `leadingMonomial m q`. -/
theorem isMinimalGroebnerBasis_iff_monic_and_not_dvd_leadingMonomial :
    IsMinimalGroebnerBasis m G I ↔
      IsGroebnerBasis m G I ∧ (∀ p ∈ G, m.Monic p) ∧
        ∀ p ∈ G, ∀ q ∈ G, p ≠ q → ¬ leadingMonomial m p ∣ leadingMonomial m q := by
  rw [isMinimalGroebnerBasis_iff_monic]
  refine and_congr_right fun _ ↦ and_congr_right fun hmon ↦ ?_
  refine ⟨fun h p hp q hq hpq hdvd ↦ h q hq p hp hpq
      ((leadingMonomial_dvd_leadingMonomial_iff (hmon p hp).ne_zero (hmon q hq).ne_zero).1 hdvd),
    fun h p hp q hq hqp hle ↦ h q hq p hp hqp
      ((leadingMonomial_dvd_leadingMonomial_iff (hmon q hq).ne_zero (hmon p hp).ne_zero).2 hle)⟩

/-- Over a nontrivial commutative semiring, `G` is a reduced Gröbner basis of `I` iff `G` is a
Gröbner basis of `I`, every `p ∈ G` is monic, and every `p ∈ G` is its own remainder modulo
`G \ {p}`. -/
theorem isReducedGroebnerBasis_iff_monic_and_isRemainder_sdiff :
    IsReducedGroebnerBasis m G I ↔
      IsGroebnerBasis m G I ∧ (∀ p ∈ G, m.Monic p) ∧ ∀ p ∈ G, IsRemainder m p (G \ {p}) p := by
  refine ⟨fun h ↦ ⟨h.isGroebnerBasis, h.monic, fun p hp ↦
      isRemainder_self_iff.2 fun c hc q hq hq0 ↦ h.not_degree_le p hp c hc q hq.1 hq.2⟩,
    fun ⟨hGB, hmon, hrem⟩ ↦ ⟨hGB, fun g hg ↦ (hmon g hg).ne_zero, hmon,
      fun g hg c hc h hh hne ↦
        (isRemainder_self_iff.1 (hrem g hg)) c hc h ⟨hh, hne⟩ (hmon h hh).ne_zero⟩⟩

/-- Over a nontrivial commutative semiring, `G` is a reduced Gröbner basis of `I` iff `G` is a
Gröbner basis of `I`, every `p ∈ G` is monic, and for distinct `p, q ∈ G`, no monomial appearing
in `p` is divisible by `leadingMonomial m q`. -/
theorem isReducedGroebnerBasis_iff_monic_and_not_dvd_leadingMonomial :
    IsReducedGroebnerBasis m G I ↔
      IsGroebnerBasis m G I ∧ (∀ p ∈ G, m.Monic p) ∧
        ∀ p ∈ G, ∀ c ∈ p.support, ∀ q ∈ G, q ≠ p → ¬ leadingMonomial m q ∣ monomial c 1 := by
  rw [isReducedGroebnerBasis_iff_monic_and_isRemainder_sdiff]
  refine and_congr_right fun _ ↦ and_congr_right fun hmon ↦ ?_
  refine forall₂_congr fun p hp ↦ ?_
  dsimp only [IsRemainder]
  rw [isRemainder_self_iff]
  refine forall₂_congr fun c hc ↦ ⟨fun h q hq hqp hdvd ↦ ?_, fun h q hq hq0 ↦ ?_⟩
  · obtain ⟨hq0, hle⟩ := leadingMonomial_dvd_monomial_one_iff.1 hdvd
    exact h q ⟨hq, hqp⟩ hq0 hle
  · intro hle
    exact h q hq.1 hq.2 (leadingMonomial_dvd_monomial_one_iff.2 ⟨hq0, hle⟩)

end MinimalAndReducedSemiring

section MinimalAndReducedField

variable {σ k : Type*} [Field k]

/-- **Existence and uniqueness of reduced Gröbner bases (Theorem 9, field case).** Over a field,
every ideal `I` admits a unique reduced Gröbner basis. -/
theorem existsUnique_isReducedGroebnerBasis (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) :
    ∃! B : Set (MvPolynomial σ k), IsReducedGroebnerBasis m B I :=
  m.existsUnique_isReducedGroebnerBasis I

/-- Over a field, every ideal `I` admits a unique Gröbner basis `G` consisting of monic
polynomials each equal to its own remainder modulo `G \ {p}`. -/
theorem existsUnique_monic_isRemainder_sdiff (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) :
    ∃! G : Set (MvPolynomial σ k),
      IsGroebnerBasis m G I ∧ (∀ p ∈ G, m.Monic p) ∧ ∀ p ∈ G, IsRemainder m p (G \ {p}) p := by
  simp_rw [← isReducedGroebnerBasis_iff_monic_and_isRemainder_sdiff]
  exact existsUnique_isReducedGroebnerBasis m I

end MinimalAndReducedField

section MinimalAndReducedRing

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- **Existence and uniqueness of reduced Gröbner bases (Theorem 9, commutative ring case).** Over
any commutative ring, an ideal admitting a Gröbner basis whose nonzero members have unit leading
coefficients admits a unique reduced monic Gröbner basis. -/
theorem existsUnique_isReducedGroebnerBasis_of_isGroebnerBasis
    (hG : IsGroebnerBasis m G I) (hGu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    ∃! B : Set (MvPolynomial σ R), IsReducedGroebnerBasis m B I :=
  let ⟨B, hB⟩ := hG.exists_isReducedGroebnerBasis hGu
  ⟨B, hB, fun _ hB' ↦ hB'.eq hB⟩

/-- Over a nontrivial commutative ring, an ideal admitting a Gröbner basis whose nonzero members
have unit leading coefficients admits a unique Gröbner basis `B` consisting of monic polynomials
each equal to its own remainder modulo `B \ {p}`. -/
theorem existsUnique_monic_isRemainder_sdiff_of_isGroebnerBasis [Nontrivial R]
    (hG : IsGroebnerBasis m G I) (hGu : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    ∃! B : Set (MvPolynomial σ R),
      IsGroebnerBasis m B I ∧ (∀ p ∈ B, m.Monic p) ∧ ∀ p ∈ B, IsRemainder m p (B \ {p}) p := by
  simp_rw [← isReducedGroebnerBasis_iff_monic_and_isRemainder_sdiff]
  exact existsUnique_isReducedGroebnerBasis_of_isGroebnerBasis hG hGu

end MinimalAndReducedRing

end Papers.arxiv_2602_12772
