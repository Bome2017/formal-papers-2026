module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uzma Shafiq, Matthew England, AmirHosein
   Sadeghimanesh, Nayyar Zaidi, "Letting Homogeneity Entropy Select S-Pairs in Buchberger's
   Algorithm", arXiv:2606.07321 (v1), https://arxiv.org/abs/2606.07321. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07321.Preliminaries

/-!
# S-Pair Reduction Criteria and Pair-Queue Update Algorithms

Formalizes S-pair reduction criteria and candidate queue update algorithms over `R = k[x₁, ..., xₙ]`
(Algorithm 1 and Theorem 2 live in `Papers.arxiv_2606_07321.BuchbergerAlgorithm`):

1. **First criterion**: $\mathrm{L}(f, g) = \mathrm{LM}(f)\,\mathrm{LM}(g)$ and zero remainder.
2. **Second criterion**: LCM relations ($\mathrm{L}(f, g, h) = \mathrm{L}(f, g)$), chain identities,
   and strict degree bounds.
3. **Candidate queues and updates (Algorithms 2–4)**: `IsValidPairQueue`, `naivePairsUpdate`,
   `basicNewPairs`, `IsBasicChainRedundant`, `basicPairsUpdate`, `basicPairsSeqStep`,
   `basicPairsSeqLoop`, `basicPairsSeqUpdate`, `IsGebauerMollerOldRedundant`,
   `gebauerMollerOldPairs`, `gebauerMollerDedupNewPairs`, `gebauerMollerNonCoprimeNewPairs`,
   `gebauerMollerNewPairs`, `gebauerMollerPairsUpdate`, Stage 2a/3 uniqueness, and minimal-LCM.
   (Concrete polynomial witnesses live in `Papers.arxiv_2606_07321.Benchmarks`.)

## Main declarations

- `monomial_pairLcm_eq_leadingMonomial_mul_iff`,
  `isRemainder_sPolynomial_zero_of_pairLcm_eq_add`,
  `isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add`, `sPolynomial_chain_identity`,
  `fieldSPolynomial_chain_identity`, `IsValidPairQueue`, `naivePairsUpdate`, `basicNewPairs`,
  `basicPairsUpdate`, `basicPairsSeqUpdate`, `gebauerMollerOldPairs`, `gebauerMollerNewPairs`,
  `gebauerMollerPairsUpdate`, `pairLcm_injOn_gebauerMollerDedupNewPairs`,
  `exists_mem_gebauerMollerDedupNewPairs_pairLcm_eq`,
  `exists_mem_gebauerMollerNewPairs_lt_of_notMem` (in `Papers.arxiv_2606_07321`)

## Source correspondence

Corresponds to `main.tex`:
- Algorithm 2 (`\label{alg:Naive_PairsUpdate}`, lines 152–163), Algorithm 3
  (`\label{alg:Basic_PairsUpdate}`, lines 165–194; sequential loop `\ell < |Q|` at line 183), and
  Algorithm 4 (`\label{alg:GebauerMoller_PairsUpdate}`, lines 196–225).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Buchberger's first criterion (coprime leading monomials) -/

section FirstCriterionSemiring
variable {σ R : Type*} [CommSemiring R]
/-- For nonzero polynomials `f` and `g`, the product of their monic leading monomials is the monic
monomial of exponent `m.degree f + m.degree g`. -/
theorem leadingMonomial_mul_leadingMonomial (m : MonomialOrder σ) {f g : MvPolynomial σ R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingMonomial m f * leadingMonomial m g = monomial (m.degree f + m.degree g) (1 : R) := by
  rw [leadingMonomial_of_ne_zero m hf, leadingMonomial_of_ne_zero m hg,
    monomial_mul_monomial, mul_one]
/-- Over a nontrivial commutative semiring, the monic monomial with exponent `pairLcm m f g`
coincides with $\mathrm{LM}(f)\,\mathrm{LM}(g)$ for nonzero `f` and `g` iff
`pairLcm m f g = m.degree f + m.degree g`. -/
theorem monomial_pairLcm_eq_leadingMonomial_mul_iff [Nontrivial R] (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    monomial (pairLcm m f g) (1 : R) = leadingMonomial m f * leadingMonomial m g ↔
      pairLcm m f g = m.degree f + m.degree g := by
  rw [leadingMonomial_mul_leadingMonomial m hf hg]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  classical
  have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (pairLcm m f g)) h
  simp only [coeff_monomial, ite_true] at hcoeff
  split_ifs at hcoeff with heq <;> [exact heq.symm; exact absurd hcoeff one_ne_zero]
/-- Over a nontrivial commutative semiring, $x^{\mathrm{L}(f, g)} = \mathrm{LM}(f)\,\mathrm{LM}(g)$
for nonzero `f` and `g` holds iff their leading exponents have disjoint variable supports. -/
theorem monomial_pairLcm_eq_leadingMonomial_mul_iff_disjoint_support [Nontrivial R]
    (m : MonomialOrder σ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    monomial (pairLcm m f g) (1 : R) = leadingMonomial m f * leadingMonomial m g ↔
      Disjoint (m.degree f).support (m.degree g).support :=
  (monomial_pairLcm_eq_leadingMonomial_mul_iff m hf hg).trans
    (pairLcm_eq_add_iff_disjoint_support m f g)
end FirstCriterionSemiring

section FirstCriterionRing
variable {σ R : Type*} [CommRing R]
/-- **Buchberger's first criterion in exponent-sum form.** If `f` and `g` have unit leading
coefficients whenever nonzero and `pairLcm m f g = m.degree f + m.degree g`, then
`m.sPolynomial f g` has remainder `0` on division by `{f, g}`. -/
theorem isRemainder_sPolynomial_zero_of_pairLcm_eq_add (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} (hf : f ≠ 0 → IsUnit (m.leadingCoeff f))
    (hg : g ≠ 0 → IsUnit (m.leadingCoeff g)) (hadd : pairLcm m f g = m.degree f + m.degree g) :
    m.IsRemainder (m.sPolynomial f g) ({f, g} : Set (MvPolynomial σ R)) 0 :=
  m.isRemainder_sPolynomial_zero_of_disjoint_support hf hg
    ((pairLcm_eq_add_iff_disjoint_support m f g).1 hadd)
/-- If `f, g ∈ F` have unit leading coefficients whenever nonzero and satisfy
`pairLcm m f g = m.degree f + m.degree g`, then `m.sPolynomial f g` has remainder `0` modulo `F`. -/
theorem isRemainder_sPolynomial_zero_of_pairLcm_eq_add_of_mem (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} {F : Set (MvPolynomial σ R)} (hfF : f ∈ F) (hgF : g ∈ F)
    (hf : f ≠ 0 → IsUnit (m.leadingCoeff f)) (hg : g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hadd : pairLcm m f g = m.degree f + m.degree g) :
    m.IsRemainder (m.sPolynomial f g) F 0 :=
  (isRemainder_sPolynomial_zero_of_pairLcm_eq_add m hf hg hadd).zero_mono (Set.pair_subset hfF hgF)
end FirstCriterionRing

section FirstCriterionField
variable {σ k : Type*} [Field k]
/-- **Buchberger's first criterion for `fieldSPolynomial`.** Over a field, if
`pairLcm m f g = m.degree f + m.degree g`, then `fieldSPolynomial m f g` has remainder `0` on
division by `{f, g}`. -/
theorem isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add (m : MonomialOrder σ)
    {f g : MvPolynomial σ k} (hadd : pairLcm m f g = m.degree f + m.degree g) :
    m.IsRemainder (fieldSPolynomial m f g) ({f, g} : Set (MvPolynomial σ k)) 0 := by
  rw [isRemainder_fieldSPolynomial_zero_iff]
  exact isRemainder_sPolynomial_zero_of_pairLcm_eq_add m
    (fun hf ↦ m.isUnit_leadingCoeff.2 hf) (fun hg ↦ m.isUnit_leadingCoeff.2 hg) hadd
/-- Over a field, if `f, g ∈ F` satisfy `pairLcm m f g = m.degree f + m.degree g`, then
`fieldSPolynomial m f g` has remainder `0` on division by `F`. -/
theorem isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add_of_mem (m : MonomialOrder σ)
    {f g : MvPolynomial σ k} {F : Set (MvPolynomial σ k)} (hfF : f ∈ F) (hgF : g ∈ F)
    (hadd : pairLcm m f g = m.degree f + m.degree g) :
    m.IsRemainder (fieldSPolynomial m f g) F 0 :=
  (isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add m hadd).zero_mono (Set.pair_subset hfF hgF)
/-- Over a field, a set `F` is a Gröbner basis of `Ideal.span F` iff `fieldSPolynomial m f g` has
remainder `0` modulo `F` for all distinct `f, g ∈ F` with
`pairLcm m f g ≠ m.degree f + m.degree g`. -/
theorem isGroebnerBasis_span_iff_forall_pairLcm_ne_add_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    m.IsGroebnerBasis F (Ideal.span F) ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → pairLcm m f g ≠ m.degree f + m.degree g →
        m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [isGroebnerBasis_span_iff_forall_ne_isRemainder_fieldSPolynomial_zero]
  refine ⟨fun h f hf g hg hne _ ↦ h f hf g hg hne, fun h f hf g hg hne ↦ ?_⟩
  by_cases hadd : pairLcm m f g = m.degree f + m.degree g
  · exact isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add_of_mem m hf hg hadd
  · exact h f hf g hg hne hadd
/-- **Buchberger's criterion with the coprime leading-monomial filter.** Over a field,
`IsPaperGroebnerBasis m F` holds iff `fieldSPolynomial m f g` has remainder `0` modulo `F` for all
distinct `f, g ∈ F` with `pairLcm m f g ≠ m.degree f + m.degree g`. -/
theorem isPaperGroebnerBasis_iff_forall_pairLcm_ne_add_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → pairLcm m f g ≠ m.degree f + m.degree g →
        m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [isPaperGroebnerBasis_iff_isGroebnerBasis,
    isGroebnerBasis_span_iff_forall_pairLcm_ne_add_isRemainder_fieldSPolynomial_zero]
end FirstCriterionField

/-! ### 2. Buchberger's second criterion (three-term S-polynomial chain identity) -/

section SecondCriterionLcm
variable {σ R : Type*} [CommSemiring R]
/-- If `m.degree h ≤ pairLcm m f g`, then `pairLcm m f h ≤ pairLcm m f g`. -/
theorem pairLcm_le_pairLcm_left_of_degree_le (m : MonomialOrder σ) {f g h : MvPolynomial σ R}
    (hdeg : m.degree h ≤ pairLcm m f g) : pairLcm m f h ≤ pairLcm m f g := by
  rw [pairLcm_def]; exact sup_le (degree_le_pairLcm_left m f g) hdeg
/-- If `m.degree h ≤ pairLcm m f g`, then `pairLcm m h g ≤ pairLcm m f g`. -/
theorem pairLcm_le_pairLcm_right_of_degree_le (m : MonomialOrder σ) {f g h : MvPolynomial σ R}
    (hdeg : m.degree h ≤ pairLcm m f g) : pairLcm m h g ≤ pairLcm m f g := by
  rw [pairLcm_def]; exact sup_le hdeg (degree_le_pairLcm_right m f g)
/-- If `tripleLcm m f g h = pairLcm m f g`, then `pairLcm m f h ≤ pairLcm m f g`. -/
theorem pairLcm_le_pairLcm_left_of_tripleLcm_eq (m : MonomialOrder σ)
    {f g h : MvPolynomial σ R} (hdiv : tripleLcm m f g h = pairLcm m f g) :
    pairLcm m f h ≤ pairLcm m f g :=
  pairLcm_le_pairLcm_left_of_degree_le m ((tripleLcm_eq_pairLcm_iff m f g h).1 hdiv)
/-- If `tripleLcm m f g h = pairLcm m f g`, then `pairLcm m h g ≤ pairLcm m f g`. -/
theorem pairLcm_le_pairLcm_right_of_tripleLcm_eq (m : MonomialOrder σ)
    {f g h : MvPolynomial σ R} (hdiv : tripleLcm m f g h = pairLcm m f g) :
    pairLcm m h g ≤ pairLcm m f g :=
  pairLcm_le_pairLcm_right_of_degree_le m ((tripleLcm_eq_pairLcm_iff m f g h).1 hdiv)
/-- If `tripleLcm m f g h = pairLcm m f g`, then `pairLcm m f h ⊔ pairLcm m h g = pairLcm m f g`. -/
theorem pairLcm_sup_pairLcm_eq_of_tripleLcm_eq (m : MonomialOrder σ)
    {f g h : MvPolynomial σ R} (hdiv : tripleLcm m f g h = pairLcm m f g) :
    pairLcm m f h ⊔ pairLcm m h g = pairLcm m f g := by
  refine le_antisymm (sup_le (pairLcm_le_pairLcm_left_of_tripleLcm_eq m hdiv)
    (pairLcm_le_pairLcm_right_of_tripleLcm_eq m hdiv)) ?_
  rw [pairLcm_def m f g]; exact sup_le ((degree_le_pairLcm_left m f h).trans le_sup_left)
    ((degree_le_pairLcm_right m h g).trans le_sup_right)
end SecondCriterionLcm

section SecondCriterionRing
variable {σ R : Type*} [CommRing R]
/-- **Three-term S-polynomial chain identity over a commutative ring (divisibility form).**
Whenever `m.degree h ≤ pairLcm m f g`, multiplying `m.sPolynomial f g` by `C (m.leadingCoeff h)`
decomposes into a linear combination of `m.sPolynomial f h` and `m.sPolynomial h g`. -/
theorem sPolynomial_chain_identity_of_le (m : MonomialOrder σ) {f g h : MvPolynomial σ R}
    (hdeg : m.degree h ≤ pairLcm m f g) :
    C (m.leadingCoeff h) * m.sPolynomial f g =
      monomial (pairLcm m f g - pairLcm m f h) (m.leadingCoeff g) * m.sPolynomial f h +
        monomial (pairLcm m f g - pairLcm m h g) (m.leadingCoeff f) * m.sPolynomial h g := by
  have hfh := pairLcm_le_pairLcm_left_of_degree_le m hdeg
  have hhg := pairLcm_le_pairLcm_right_of_degree_le m hdeg
  rw [m.sPolynomial_def f g, m.sPolynomial_def f h, m.sPolynomial_def h g,
    ← pairLcm_def m f g, ← pairLcm_def m f h, ← pairLcm_def m h g]
  simp only [mul_sub, ← mul_assoc, C_mul_monomial, monomial_mul_monomial,
    tsub_add_tsub_cancel hfh (degree_le_pairLcm_left m f h),
    tsub_add_tsub_cancel hfh (degree_le_pairLcm_right m f h),
    tsub_add_tsub_cancel hhg (degree_le_pairLcm_left m h g),
    tsub_add_tsub_cancel hhg (degree_le_pairLcm_right m h g)]
  rw [mul_comm (m.leadingCoeff h) (m.leadingCoeff g),
    mul_comm (m.leadingCoeff h) (m.leadingCoeff f),
    mul_comm (m.leadingCoeff g) (m.leadingCoeff f)]; ring
/-- **Three-term S-polynomial chain identity over a commutative ring (triple-LCM form).**
Whenever `tripleLcm m f g h = pairLcm m f g`, multiplying `m.sPolynomial f g` by
`C (m.leadingCoeff h)` decomposes into a linear combination of `m.sPolynomial f h` and
`m.sPolynomial h g`. -/
theorem sPolynomial_chain_identity (m : MonomialOrder σ) {f g h : MvPolynomial σ R}
    (hdiv : tripleLcm m f g h = pairLcm m f g) :
    C (m.leadingCoeff h) * m.sPolynomial f g =
      monomial (pairLcm m f g - pairLcm m f h) (m.leadingCoeff g) * m.sPolynomial f h +
        monomial (pairLcm m f g - pairLcm m h g) (m.leadingCoeff f) * m.sPolynomial h g :=
  sPolynomial_chain_identity_of_le m ((tripleLcm_eq_pairLcm_iff m f g h).1 hdiv)
end SecondCriterionRing

section SecondCriterionField
variable {σ k : Type*} [Field k]
/-- **Three-term S-polynomial chain identity for `fieldSPolynomial` (divisibility form).**
For nonzero polynomials `f`, `g`, `h` over a field with `m.degree h ≤ pairLcm m f g`,
$\mathrm{S}(f, g) = x^{\mathrm{L}(f, g) - \mathrm{L}(f, h)}\,\mathrm{S}(f, h) +
  x^{\mathrm{L}(f, g) - \mathrm{L}(h, g)}\,\mathrm{S}(h, g)$. -/
theorem fieldSPolynomial_chain_identity_of_le (m : MonomialOrder σ)
    {f g h : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hdeg : m.degree h ≤ pairLcm m f g) :
    fieldSPolynomial m f g =
      monomial (pairLcm m f g - pairLcm m f h) 1 * fieldSPolynomial m f h +
        monomial (pairLcm m f g - pairLcm m h g) 1 * fieldSPolynomial m h g := by
  have hfh := pairLcm_le_pairLcm_left_of_degree_le m hdeg
  have hhg := pairLcm_le_pairLcm_right_of_degree_le m hdeg
  rw [fieldSPolynomial_of_ne_zero m hf hg, fieldSPolynomial_of_ne_zero m hf hh,
    fieldSPolynomial_of_ne_zero m hh hg]
  simp only [mul_sub, ← mul_assoc, monomial_mul_monomial, one_mul,
    tsub_add_tsub_cancel hfh (degree_le_pairLcm_left m f h),
    tsub_add_tsub_cancel hfh (degree_le_pairLcm_right m f h),
    tsub_add_tsub_cancel hhg (degree_le_pairLcm_left m h g),
    tsub_add_tsub_cancel hhg (degree_le_pairLcm_right m h g)]; ring
/-- **Three-term S-polynomial chain identity for `fieldSPolynomial` (triple-LCM form).**
For nonzero polynomials `f`, `g`, `h` over a field with `tripleLcm m f g h = pairLcm m f g`,
$\mathrm{S}(f, g) = x^{\mathrm{L}(f, g) - \mathrm{L}(f, h)}\,\mathrm{S}(f, h) +
  x^{\mathrm{L}(f, g) - \mathrm{L}(h, g)}\,\mathrm{S}(h, g)$. -/
theorem fieldSPolynomial_chain_identity (m : MonomialOrder σ)
    {f g h : MvPolynomial σ k} (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hdiv : tripleLcm m f g h = pairLcm m f g) :
    fieldSPolynomial m f g =
      monomial (pairLcm m f g - pairLcm m f h) 1 * fieldSPolynomial m f h +
        monomial (pairLcm m f g - pairLcm m h g) 1 * fieldSPolynomial m h g :=
  fieldSPolynomial_chain_identity_of_le m hf hg hh ((tripleLcm_eq_pairLcm_iff m f g h).1 hdiv)
/-- Each monomial-shifted summand $x^{L - \mathrm{L}(f, h)}\,\mathrm{S}(f, h)$ in the chain
identity has leading exponent strictly below $L$ whenever $\mathrm{S}(f, h) \neq 0$ and
$\mathrm{L}(f, h) \le L$. -/
theorem degree_monomial_mul_fieldSPolynomial_lt_pairLcm (m : MonomialOrder σ)
    {f h : MvPolynomial σ k} {L : σ →₀ ℕ} (hL : pairLcm m f h ≤ L)
    (hne : fieldSPolynomial m f h ≠ 0) :
    m.degree (monomial (L - pairLcm m f h) (1 : k) * fieldSPolynomial m f h) ≺[m] L := by
  calc m.toSyn (m.degree (monomial (L - pairLcm m f h) (1 : k) * fieldSPolynomial m f h))
      ≤ m.toSyn ((L - pairLcm m f h) + m.degree (fieldSPolynomial m f h)) :=
        m.toSyn_degree_monomial_mul_le _ _ _
    _ = m.toSyn (L - pairLcm m f h) + m.toSyn (m.degree (fieldSPolynomial m f h)) := map_add _ _ _
    _ < m.toSyn (L - pairLcm m f h) + m.toSyn (pairLcm m f h) := by
        gcongr; exact degree_fieldSPolynomial_lt_pairLcm m hne
    _ = m.toSyn L := by rw [← map_add, tsub_add_cancel_of_le hL]
end SecondCriterionField

section SecondCriterionOrder
variable {σ : Type*}
/-- Pointwise divisibility `a ≤ b` on monomial exponents respects the monomial order `m`. -/
theorem toSyn_le_of_le (m : MonomialOrder σ) {a b : σ →₀ ℕ} (h : a ≤ b) :
    m.toSyn a ≤ m.toSyn b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h; rw [map_add]; exact le_add_of_nonneg_right (m.zero_le _)
/-- Strict pointwise divisibility `a < b` on monomial exponents implies `a ≺[m] b`. -/
theorem toSyn_lt_of_lt (m : MonomialOrder σ) {a b : σ →₀ ℕ} (h : a < b) : a ≺[m] b :=
  lt_of_le_of_ne (toSyn_le_of_le m h.le) (m.toSyn.injective.ne h.ne)
end SecondCriterionOrder

/-! ### 3. S-pair candidate queues and update algorithms (naive, basic, Gebauer–Möller) -/

section PairCandidateQueues
variable {σ R : Type*}
/-- A list `Q : List (ℕ × ℕ)` of 0-indexed S-pair candidates is valid for a basis of size `n` if
every pair `(i, j) ∈ Q` satisfies `i < j` and `j < n`. -/
def IsValidPairQueue (n : ℕ) (Q : List (ℕ × ℕ)) : Prop := ∀ p ∈ Q, p.1 < p.2 ∧ p.2 < n
theorem isValidPairQueue_def (n : ℕ) (Q : List (ℕ × ℕ)) :
    IsValidPairQueue n Q = (∀ p ∈ Q, p.1 < p.2 ∧ p.2 < n) := by unfold IsValidPairQueue; rfl
@[grind =] theorem isValidPairQueue_iff (n : ℕ) (Q : List (ℕ × ℕ)) :
    IsValidPairQueue n Q ↔ ∀ p ∈ Q, p.1 < p.2 ∧ p.2 < n := by rw [isValidPairQueue_def]
@[simp] theorem isValidPairQueue_nil (n : ℕ) : IsValidPairQueue n [] := by
  simp [isValidPairQueue_def]
@[simp, grind =] theorem isValidPairQueue_append {n : ℕ} {Q₁ Q₂ : List (ℕ × ℕ)} :
    IsValidPairQueue n (Q₁ ++ Q₂) ↔ IsValidPairQueue n Q₁ ∧ IsValidPairQueue n Q₂ := by
  simp only [isValidPairQueue_def]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (List.mem_append_left _ hp),
    fun p hp ↦ h p (List.mem_append_right _ hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ (List.mem_append.1 hp).elim (h₁ p) (h₂ p)⟩
/-- Enlarging the basis size bound preserves `IsValidPairQueue`. -/
theorem IsValidPairQueue.mono {m n : ℕ} {Q : List (ℕ × ℕ)} (h : IsValidPairQueue m Q)
    (hmn : m ≤ n) : IsValidPairQueue n Q := by
  rw [isValidPairQueue_iff] at h ⊢; exact fun p hp ↦ ⟨(h p hp).1, (h p hp).2.trans_le hmn⟩
/-- Filtering a valid pair queue by any boolean predicate preserves `IsValidPairQueue`. -/
theorem IsValidPairQueue.filter {n : ℕ} {Q : List (ℕ × ℕ)} (h : IsValidPairQueue n Q)
    (pred : ℕ × ℕ → Bool) : IsValidPairQueue n (Q.filter pred) := by
  rw [isValidPairQueue_iff] at h ⊢; exact fun p hp ↦ h p (List.mem_filter.1 hp).1
/-- Any sublist of a valid pair queue is a valid pair queue. -/
theorem IsValidPairQueue.sublist {n : ℕ} {Q₁ Q₂ : List (ℕ × ℕ)} (h : IsValidPairQueue n Q₂)
    (hsub : List.Sublist Q₁ Q₂) : IsValidPairQueue n Q₁ := by
  rw [isValidPairQueue_iff] at h ⊢; exact fun p hp ↦ h p (hsub.subset hp)
/-- **Naive S-pair candidate queue update.** Appends all pairs `(i, r)` with `0 ≤ i < r` formed
with the newly adjoined polynomial at index `r`. -/
def naivePairsUpdate (r : ℕ) (Q : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Q ++ (List.range r).map (fun i ↦ (i, r))
theorem naivePairsUpdate_def (r : ℕ) (Q : List (ℕ × ℕ)) :
    naivePairsUpdate r Q = Q ++ (List.range r).map (fun i ↦ (i, r)) := by
  unfold naivePairsUpdate; rfl
@[simp, grind =] theorem mem_naivePairsUpdate_iff {r : ℕ} {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ naivePairsUpdate r Q ↔ p ∈ Q ∨ (p.1 < r ∧ p.2 = r) := by
  simp only [naivePairsUpdate_def, List.mem_append, List.mem_map, List.mem_range]
  refine or_congr_right ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, Prod.ext rfl h2.symm⟩⟩
  rintro ⟨i, hi, rfl⟩; exact ⟨hi, rfl⟩
/-- `Q` is a sublist of `naivePairsUpdate r Q`. -/
theorem sublist_naivePairsUpdate (r : ℕ) (Q : List (ℕ × ℕ)) :
    List.Sublist Q (naivePairsUpdate r Q) := by
  rw [naivePairsUpdate_def]; exact List.sublist_append_left Q _
/-- The naive pair update extends a valid queue for `r` polynomials to a valid queue for `r + 1`
polynomials. -/
theorem IsValidPairQueue.naivePairsUpdate {r : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : IsValidPairQueue r Q) : IsValidPairQueue (r + 1) (naivePairsUpdate r Q) := by
  rw [isValidPairQueue_iff] at hQ ⊢
  intro p hp; rcases mem_naivePairsUpdate_iff.1 hp with hpQ | ⟨h1, h2⟩
  · exact ⟨(hQ p hpQ).1, (hQ p hpQ).2.trans (Nat.lt_succ_self r)⟩
  · exact ⟨h2 ▸ h1, h2 ▸ Nat.lt_succ_self r⟩

section BasicPairsUpdate
variable [CommSemiring R]
/-- The new candidate pairs `(i, r)` (`i < r`) retained in the first stage of the basic pair
update: those whose leading monomials are not coprime. -/
noncomputable def basicNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) : List (ℕ × ℕ) :=
  ((List.range r).map (fun i ↦ (i, r))).filter fun p ↦
    @decide (pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠
      m.degree (F.getD p.1 0) + m.degree (F.getD p.2 0)) (Classical.propDecidable _)
theorem basicNewPairs_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R)) (r : ℕ) :
    basicNewPairs m F r = ((List.range r).map (fun i ↦ (i, r))).filter fun p ↦
      @decide (pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠
        m.degree (F.getD p.1 0) + m.degree (F.getD p.2 0)) (Classical.propDecidable _) := by
  unfold basicNewPairs; rfl
@[simp, grind =] theorem mem_basicNewPairs_iff (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (p : ℕ × ℕ) :
    p ∈ basicNewPairs m F r ↔ p.1 < r ∧ p.2 = r ∧
      pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠
        m.degree (F.getD p.1 0) + m.degree (F.getD p.2 0) := by
  simp only [basicNewPairs_def, List.mem_filter, List.mem_map, List.mem_range,
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨?_, fun ⟨h1, h2, hne⟩ ↦ ⟨⟨p.1, h1, Prod.ext rfl h2.symm⟩, hne⟩⟩
  rintro ⟨⟨i, hi, rfl⟩, hne⟩; exact ⟨hi, rfl, hne⟩
/-- Every pair in `basicNewPairs m F r` has non-coprime leading monomials. -/
theorem pairLcm_ne_add_of_mem_basicNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) {p : ℕ × ℕ} (hp : p ∈ basicNewPairs m F r) :
    pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠
      m.degree (F.getD p.1 0) + m.degree (F.getD p.2 0) :=
  ((mem_basicNewPairs_iff m F r p).1 hp).2.2
/-- If `i < r` and `(i, r)` is skipped by `basicNewPairs m F r`, then `F.getD i 0` and `F.getD r 0`
satisfy `pairLcm m (F.getD i 0) (F.getD r 0) = m.degree (F.getD i 0) + m.degree (F.getD r 0)`. -/
theorem pairLcm_eq_add_of_notMem_basicNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    {i r : ℕ} (hi : i < r) (hnot : (i, r) ∉ basicNewPairs m F r) :
    pairLcm m (F.getD i 0) (F.getD r 0) = m.degree (F.getD i 0) + m.degree (F.getD r 0) := by
  by_contra hne; exact hnot ((mem_basicNewPairs_iff m F r (i, r)).2 ⟨hi, rfl, hne⟩)
/-- `basicNewPairs m F r` is a valid pair queue for `r + 1` polynomials. -/
theorem isValidPairQueue_basicNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) : IsValidPairQueue (r + 1) (basicNewPairs m F r) := by
  rw [isValidPairQueue_iff]; intro p hp; obtain ⟨h1, h2, _⟩ := (mem_basicNewPairs_iff m F r p).1 hp
  exact ⟨h2 ▸ h1, h2 ▸ Nat.lt_succ_self r⟩
/-- Buchberger's chain-criterion redundancy condition used in the second stage of the basic pair
update: `p = (i, j)` is redundant with respect to `Q₁` and `F` of active size `r + 1` if there is
`k < r + 1` distinct from `i, j` with $\mathrm{L}(f_i, f_j, f_k) = \mathrm{L}(f_i, f_j)$ and none
of `(i, k)`, `(k, i)`, `(j, k)`, `(k, j)` in `Q₁`. -/
def IsBasicChainRedundant (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q₁ : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  ∃ k < r + 1, k ≠ p.1 ∧ k ≠ p.2 ∧
    tripleLcm m (F.getD p.1 0) (F.getD p.2 0) (F.getD k 0) =
      pairLcm m (F.getD p.1 0) (F.getD p.2 0) ∧
    (p.1, k) ∉ Q₁ ∧ (k, p.1) ∉ Q₁ ∧ (p.2, k) ∉ Q₁ ∧ (k, p.2) ∉ Q₁
theorem isBasicChainRedundant_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q₁ : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    IsBasicChainRedundant m F r Q₁ p =
      (∃ k < r + 1, k ≠ p.1 ∧ k ≠ p.2 ∧
        tripleLcm m (F.getD p.1 0) (F.getD p.2 0) (F.getD k 0) =
          pairLcm m (F.getD p.1 0) (F.getD p.2 0) ∧
        (p.1, k) ∉ Q₁ ∧ (k, p.1) ∉ Q₁ ∧ (p.2, k) ∉ Q₁ ∧ (k, p.2) ∉ Q₁) := by
  unfold IsBasicChainRedundant; rfl
/-- **Basic S-pair candidate queue update.** Appends the non-coprime new pairs
`basicNewPairs m F r` to `Q` and filters out pairs satisfying `IsBasicChainRedundant`. -/
noncomputable def basicPairsUpdate (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let Q₁ := Q ++ basicNewPairs m F r
  Q₁.filter fun p ↦ @decide (¬ IsBasicChainRedundant m F r Q₁ p) (Classical.propDecidable _)
theorem basicPairsUpdate_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) :
    basicPairsUpdate m F r Q = (Q ++ basicNewPairs m F r).filter fun p ↦
      @decide (¬ IsBasicChainRedundant m F r (Q ++ basicNewPairs m F r) p)
        (Classical.propDecidable _) := by unfold basicPairsUpdate; rfl
@[simp, grind =] theorem mem_basicPairsUpdate_iff (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ basicPairsUpdate m F r Q ↔ p ∈ Q ++ basicNewPairs m F r ∧
      ¬ IsBasicChainRedundant m F r (Q ++ basicNewPairs m F r) p := by
  rw [basicPairsUpdate_def, List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
/-- `basicPairsUpdate m F r Q` is a sublist of `Q ++ basicNewPairs m F r`. -/
theorem sublist_basicPairsUpdate_append (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) :
    List.Sublist (basicPairsUpdate m F r Q) (Q ++ basicNewPairs m F r) := by
  rw [basicPairsUpdate_def]; exact List.filter_sublist
/-- `basicPairsUpdate m F r Q` is a sublist of `naivePairsUpdate r Q`. -/
theorem sublist_basicPairsUpdate_naivePairsUpdate (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) :
    List.Sublist (basicPairsUpdate m F r Q) (naivePairsUpdate r Q) := by
  rw [naivePairsUpdate_def]; refine (sublist_basicPairsUpdate_append m F r Q).trans ?_
  rw [basicNewPairs_def]; exact (List.append_sublist_append_left Q).2 List.filter_sublist
/-- The basic pair update preserves `IsValidPairQueue`, advancing the bound from `r` to `r + 1`. -/
theorem IsValidPairQueue.basicPairsUpdate (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    {r : ℕ} {Q : List (ℕ × ℕ)} (hQ : IsValidPairQueue r Q) :
    IsValidPairQueue (r + 1) (basicPairsUpdate m F r Q) :=
  (hQ.naivePairsUpdate).sublist (sublist_basicPairsUpdate_naivePairsUpdate m F r Q)

/-- Single-step sequential chain check in Algorithm 3: removes
`p` from `Q` if `IsBasicChainRedundant m F r Q p` holds relative to the current queue `Q`. -/
noncomputable def basicPairsSeqStep (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if @decide (IsBasicChainRedundant m F r Q p) (Classical.propDecidable _) then Q.filter (· != p)
  else Q
theorem basicPairsSeqStep_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    basicPairsSeqStep m F r Q p =
      if @decide (IsBasicChainRedundant m F r Q p) (Classical.propDecidable _) then
        Q.filter (· != p) else Q := by unfold basicPairsSeqStep; rfl
@[simp, grind =] theorem mem_basicPairsSeqStep_iff (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) (p q : ℕ × ℕ) :
    q ∈ basicPairsSeqStep m F r Q p ↔ q ∈ Q ∧ (IsBasicChainRedundant m F r Q p → q ≠ p) := by
  rw [basicPairsSeqStep_def]; split_ifs with h
  · rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at h; simp [bne_iff_ne, h]
  · rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at h; simp [h]
/-- `basicPairsSeqStep m F r Q p` is a sublist of `Q`. -/
theorem sublist_basicPairsSeqStep (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    List.Sublist (basicPairsSeqStep m F r Q p) Q := by
  rw [basicPairsSeqStep_def]; split_ifs <;> [exact List.filter_sublist; exact List.Sublist.refl Q]
/-- Sequential second-stage loop of Algorithm 3: iterates
`idx` while `idx + cut < Q.length` (`cut = 1` matches literal `\ell < |Q|` at line 183 of
`main.tex`; `cut = 0` performs a full pass) and deletes chain-redundant pairs from `Q` in place. -/
noncomputable def basicPairsSeqLoop (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (Q : List (ℕ × ℕ)) (idx : ℕ) : List (ℕ × ℕ) :=
  if h : idx + cut < Q.length then
    have hidx : idx < Q.length := by omega
    basicPairsSeqLoop m F r cut (basicPairsSeqStep m F r Q Q[idx]) (idx + 1)
  else Q
termination_by Q.length - idx
decreasing_by have := (sublist_basicPairsSeqStep m F r Q Q[idx]).length_le; omega
/-- Invariant-preservation induction principle for `basicPairsSeqLoop`. -/
theorem basicPairsSeqLoop_ind (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (P : List (ℕ × ℕ) → Prop)
    (hstep : ∀ Q p, p ∈ Q → P Q → P (basicPairsSeqStep m F r Q p))
    {Q : List (ℕ × ℕ)} (idx : ℕ) (hQ : P Q) : P (basicPairsSeqLoop m F r cut Q idx) := by
  induction hn : Q.length - idx using Nat.strong_induction_on generalizing Q idx with
  | ind n ih =>
    rw [basicPairsSeqLoop.eq_1]; split_ifs with h
    · have hlen := (sublist_basicPairsSeqStep m F r Q Q[idx]).length_le
      exact ih ((basicPairsSeqStep m F r Q Q[idx]).length - (idx + 1)) (by omega)
        (idx + 1) (hstep Q Q[idx] (List.getElem_mem (by omega)) hQ) rfl
    · exact hQ
/-- `basicPairsSeqLoop m F r cut Q idx` is a sublist of `Q`. -/
theorem sublist_basicPairsSeqLoop (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (Q : List (ℕ × ℕ)) (idx : ℕ) :
    List.Sublist (basicPairsSeqLoop m F r cut Q idx) Q :=
  basicPairsSeqLoop_ind m F r cut (fun Q' ↦ List.Sublist Q' Q)
    (fun Q' p _ hsub ↦ (sublist_basicPairsSeqStep m F r Q' p).trans hsub) idx (List.Sublist.refl Q)
/-- **Sequential basic S-pair candidate queue update** (Algorithm 3, lines 177–192 of `main.tex`).
`cut = 1` models the literal `\ell < |Q|` loop bound (`main.tex:183`); `cut = 0` checks the final
element as well. -/
noncomputable def basicPairsSeqUpdate (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (Q : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  basicPairsSeqLoop m F r cut (Q ++ basicNewPairs m F r) 0
theorem basicPairsSeqUpdate_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (Q : List (ℕ × ℕ)) :
    basicPairsSeqUpdate m F r cut Q =
      basicPairsSeqLoop m F r cut (Q ++ basicNewPairs m F r) 0 := by
  unfold basicPairsSeqUpdate; rfl
/-- `basicPairsSeqUpdate m F r cut Q` is a sublist of `Q ++ basicNewPairs m F r`. -/
theorem sublist_basicPairsSeqUpdate_append (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r cut : ℕ) (Q : List (ℕ × ℕ)) :
    List.Sublist (basicPairsSeqUpdate m F r cut Q) (Q ++ basicNewPairs m F r) := by
  rw [basicPairsSeqUpdate_def]; exact sublist_basicPairsSeqLoop m F r cut _ 0
/-- `basicPairsSeqUpdate m F r cut Q` is a sublist of `naivePairsUpdate r Q`. -/
theorem sublist_basicPairsSeqUpdate_naivePairsUpdate (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r cut : ℕ) (Q : List (ℕ × ℕ)) :
    List.Sublist (basicPairsSeqUpdate m F r cut Q) (naivePairsUpdate r Q) := by
  rw [naivePairsUpdate_def]; refine (sublist_basicPairsSeqUpdate_append m F r cut Q).trans ?_
  rw [basicNewPairs_def]; exact (List.append_sublist_append_left Q).2 List.filter_sublist
/-- The sequential basic pair update preserves `IsValidPairQueue`, advancing `r` to `r + 1`. -/
theorem IsValidPairQueue.basicPairsSeqUpdate (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (cut : ℕ) {r : ℕ} {Q : List (ℕ × ℕ)} (hQ : IsValidPairQueue r Q) :
    IsValidPairQueue (r + 1) (basicPairsSeqUpdate m F r cut Q) :=
  (hQ.naivePairsUpdate).sublist (sublist_basicPairsSeqUpdate_naivePairsUpdate m F r cut Q)
end BasicPairsUpdate

section BasicPairsSkippedCriterion
/-- Any new pair `(i, r)` (`i < r`) skipped in the first stage of `basicPairsUpdate` has
S-polynomial remainder `0` on division by `{F.getD i 0, F.getD r 0}` whenever the two polynomials
have unit leading coefficients when nonzero. -/
theorem isRemainder_sPolynomial_zero_of_notMem_basicNewPairs [CommRing R] (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {i r : ℕ} (hi : i < r)
    (hfi : F.getD i 0 ≠ 0 → IsUnit (m.leadingCoeff (F.getD i 0)))
    (hfr : F.getD r 0 ≠ 0 → IsUnit (m.leadingCoeff (F.getD r 0)))
    (hnot : (i, r) ∉ basicNewPairs m F r) :
    m.IsRemainder (m.sPolynomial (F.getD i 0) (F.getD r 0))
      ({F.getD i 0, F.getD r 0} : Set (MvPolynomial σ R)) 0 :=
  isRemainder_sPolynomial_zero_of_pairLcm_eq_add m hfi hfr
    (pairLcm_eq_add_of_notMem_basicNewPairs m F hi hnot)
/-- Over a field, any new pair `(i, r)` (`i < r`) skipped by `basicNewPairs m F r` has
`fieldSPolynomial` remainder `0` on division by `{F.getD i 0, F.getD r 0}`. -/
theorem isRemainder_fieldSPolynomial_zero_of_notMem_basicNewPairs {k : Type*} [Field k]
    (m : MonomialOrder σ) (F : List (MvPolynomial σ k)) {i r : ℕ} (hi : i < r)
    (hnot : (i, r) ∉ basicNewPairs m F r) :
    m.IsRemainder (fieldSPolynomial m (F.getD i 0) (F.getD r 0))
      ({F.getD i 0, F.getD r 0} : Set (MvPolynomial σ k)) 0 :=
  isRemainder_fieldSPolynomial_zero_of_pairLcm_eq_add m
    (pairLcm_eq_add_of_notMem_basicNewPairs m F hi hnot)
end BasicPairsSkippedCriterion

section GebauerMollerPairsUpdate
variable [CommSemiring R]
/-- The Gebauer–Möller back-criterion redundancy condition for an old pair `p = (i, j) ∈ Q` upon
adjoining `g = F.getD r 0`: $\mathrm{L}(f_i, f_j, g) = \mathrm{L}(f_i, f_j)$ and the three pair
LCMs $\mathrm{L}(f_i, f_j)$, $\mathrm{L}(f_i, g)$, $\mathrm{L}(f_j, g)$ are pairwise distinct. -/
def IsGebauerMollerOldRedundant (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (p : ℕ × ℕ) : Prop :=
  let fi := F.getD p.1 0; let fj := F.getD p.2 0; let g := F.getD r 0
  tripleLcm m fi fj g = pairLcm m fi fj ∧ pairLcm m fi fj ≠ pairLcm m fi g ∧
    pairLcm m fi fj ≠ pairLcm m fj g ∧ pairLcm m fi g ≠ pairLcm m fj g
theorem isGebauerMollerOldRedundant_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (p : ℕ × ℕ) :
    IsGebauerMollerOldRedundant m F r p =
      (tripleLcm m (F.getD p.1 0) (F.getD p.2 0) (F.getD r 0) =
          pairLcm m (F.getD p.1 0) (F.getD p.2 0) ∧
        pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠ pairLcm m (F.getD p.1 0) (F.getD r 0) ∧
        pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠ pairLcm m (F.getD p.2 0) (F.getD r 0) ∧
        pairLcm m (F.getD p.1 0) (F.getD r 0) ≠ pairLcm m (F.getD p.2 0) (F.getD r 0)) := by
  unfold IsGebauerMollerOldRedundant; rfl
/-- Stage 1 of the Gebauer–Möller pair update ($Q'$): retains old pairs `p ∈ Q` not satisfying
`IsGebauerMollerOldRedundant m F r p`. -/
noncomputable def gebauerMollerOldPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Q.filter fun p ↦ @decide (¬ IsGebauerMollerOldRedundant m F r p) (Classical.propDecidable _)
theorem gebauerMollerOldPairs_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) :
    gebauerMollerOldPairs m F r Q = Q.filter fun p ↦
      @decide (¬ IsGebauerMollerOldRedundant m F r p) (Classical.propDecidable _) := by
  unfold gebauerMollerOldPairs; rfl
@[simp, grind =] theorem mem_gebauerMollerOldPairs_iff (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ gebauerMollerOldPairs m F r Q ↔ p ∈ Q ∧ ¬ IsGebauerMollerOldRedundant m F r p := by
  rw [gebauerMollerOldPairs_def, List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
/-- One step of the Gebauer–Möller new-pair label deduplication loop: inserts `(i, r)` if no pair
in `acc` has the same LCM with `F.getD r 0`, or replaces any existing pair of the same LCM label
with `(i, r)` when `F.getD i 0` and `F.getD r 0` have coprime leading monomials. -/
noncomputable def gebauerMollerInsertNewPair (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (acc : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  let fi := F.getD i 0; let g := F.getD r 0
  @ite _ (∀ p ∈ acc, pairLcm m (F.getD p.1 0) g ≠ pairLcm m fi g) (Classical.propDecidable _)
    (acc ++ [(i, r)])
    (@ite _ (pairLcm m fi g = m.degree fi + m.degree g) (Classical.propDecidable _)
      (acc.map fun p ↦
        @ite _ (pairLcm m (F.getD p.1 0) g = pairLcm m fi g) (Classical.propDecidable _) (i, r) p)
      acc)
/-- Stage 2a of the Gebauer–Möller pair update: folds `gebauerMollerInsertNewPair` across
`List.range r` to select one representative per LCM class, preferring coprime pairs. -/
noncomputable def gebauerMollerDedupNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) : List (ℕ × ℕ) := (List.range r).foldl (gebauerMollerInsertNewPair m F r) []
/-- Stage 2b of the Gebauer–Möller pair update: removes all pairs `(i, r)` from
`gebauerMollerDedupNewPairs m F r` whose leading monomials are coprime. -/
noncomputable def gebauerMollerNonCoprimeNewPairs (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) : List (ℕ × ℕ) :=
  (gebauerMollerDedupNewPairs m F r).filter fun p ↦
    @decide (pairLcm m (F.getD p.1 0) (F.getD r 0) ≠
      m.degree (F.getD p.1 0) + m.degree (F.getD r 0)) (Classical.propDecidable _)
/-- Stage 2 & 3 of the Gebauer–Möller pair update ($Q''$): filters
`gebauerMollerNonCoprimeNewPairs m F r` by removing any `(i, r)` whose leading-monomial LCM is
divisible by that of another pair `(j, r)` with `j ≠ i`. -/
noncomputable def gebauerMollerNewPairs (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) : List (ℕ × ℕ) :=
  let Q'' := gebauerMollerNonCoprimeNewPairs m F r
  Q''.filter fun p ↦ @decide (∀ q ∈ Q'', q.1 ≠ p.1 →
    ¬ (pairLcm m (F.getD q.1 0) (F.getD r 0) ≤ pairLcm m (F.getD p.1 0) (F.getD r 0)))
    (Classical.propDecidable _)
theorem gebauerMollerNewPairs_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R)) (r : ℕ) :
    gebauerMollerNewPairs m F r = (gebauerMollerNonCoprimeNewPairs m F r).filter fun p ↦
      @decide (∀ q ∈ gebauerMollerNonCoprimeNewPairs m F r, q.1 ≠ p.1 →
        ¬ (pairLcm m (F.getD q.1 0) (F.getD r 0) ≤ pairLcm m (F.getD p.1 0) (F.getD r 0)))
        (Classical.propDecidable _) := by unfold gebauerMollerNewPairs; rfl
/-- **Gebauer–Möller S-pair candidate queue update.** Combines `gebauerMollerOldPairs m F r Q`
with `gebauerMollerNewPairs m F r`. -/
noncomputable def gebauerMollerPairsUpdate (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  gebauerMollerOldPairs m F r Q ++ gebauerMollerNewPairs m F r
theorem gebauerMollerPairsUpdate_def (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) (Q : List (ℕ × ℕ)) : gebauerMollerPairsUpdate m F r Q =
      gebauerMollerOldPairs m F r Q ++ gebauerMollerNewPairs m F r := by
  unfold gebauerMollerPairsUpdate; rfl
private theorem gebauerMollerInsertNewPair_bounds (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {r i : ℕ} {acc : List (ℕ × ℕ)}
    (hacc : ∀ p ∈ acc, p.1 < r ∧ p.2 = r) (hi : i < r) :
    ∀ p ∈ gebauerMollerInsertNewPair m F r acc i, p.1 < r ∧ p.2 = r := by
  classical
  intro p hp; unfold gebauerMollerInsertNewPair at hp; dsimp only at hp
  split_ifs at hp with hnew hcop
  · rcases List.mem_append.1 hp with hp' | hp'
    · exact hacc p hp'
    · rcases List.mem_singleton.1 hp' with rfl; exact ⟨hi, rfl⟩
  · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hp
    split_ifs at hqp <;> [ (subst hqp; exact ⟨hi, rfl⟩); (subst hqp; exact hacc q hq) ]
  · exact hacc p hp
private theorem gebauerMollerInsertNewPair_inv (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {r i : ℕ} {acc : List (ℕ × ℕ)}
    (hinj : ∀ p₁ ∈ acc, ∀ p₂ ∈ acc,
      pairLcm m (F.getD p₁.1 0) (F.getD r 0) = pairLcm m (F.getD p₂.1 0) (F.getD r 0) →
        p₁ = p₂) :
    (∀ p₁ ∈ gebauerMollerInsertNewPair m F r acc i,
      ∀ p₂ ∈ gebauerMollerInsertNewPair m F r acc i,
        pairLcm m (F.getD p₁.1 0) (F.getD r 0) = pairLcm m (F.getD p₂.1 0) (F.getD r 0) →
          p₁ = p₂) ∧
    (∃ p ∈ gebauerMollerInsertNewPair m F r acc i,
      pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD i 0) (F.getD r 0)) ∧
    (∀ q ∈ acc, ∃ p ∈ gebauerMollerInsertNewPair m F r acc i,
      pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD q.1 0) (F.getD r 0)) := by
  classical
  unfold gebauerMollerInsertNewPair; dsimp only; split_ifs with hnew hcop
  · refine ⟨fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, ⟨(i, r), List.mem_append_right _ List.mem_cons_self, rfl⟩,
      fun q hq ↦ ⟨q, List.mem_append_left _ hq, rfl⟩⟩
    rcases List.mem_append.1 hp₁ with hp₁ | hp₁ <;> rcases List.mem_append.1 hp₂ with hp₂ | hp₂
    · exact hinj p₁ hp₁ p₂ hp₂ heq
    · rcases List.mem_singleton.1 hp₂ with rfl; exact absurd heq (hnew p₁ hp₁)
    · rcases List.mem_singleton.1 hp₁ with rfl; exact absurd heq.symm (hnew p₂ hp₂)
    · rcases List.mem_singleton.1 hp₁ with rfl; rcases List.mem_singleton.1 hp₂ with rfl; rfl
  · push Not at hnew
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ @ite _
      (pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD i 0) (F.getD r 0))
      (Classical.propDecidable _) (i, r) p
    have hf_lcm (p : ℕ × ℕ) : pairLcm m (F.getD (f p).1 0) (F.getD r 0) =
        pairLcm m (F.getD p.1 0) (F.getD r 0) := by
      dsimp only [f]; split_ifs with hl <;> [exact hl.symm; rfl]
    refine ⟨fun p₁' hp₁' p₂' hp₂' heq ↦ ?_, ?_, fun q hq ↦ ⟨f q, List.mem_map.2 ⟨q, hq, rfl⟩,
      hf_lcm q⟩⟩
    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 hp₁'; obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.1 hp₂'
      rw [hf_lcm p₁, hf_lcm p₂] at heq; rw [hinj p₁ hp₁ p₂ hp₂ heq]
    · obtain ⟨q, hq, _⟩ := hnew
      refine ⟨(i, r), List.mem_map.2 ⟨q, hq, ?_⟩, rfl⟩
      split_ifs; rfl
  · push Not at hnew; exact ⟨hinj, hnew, fun q hq ↦ ⟨q, hq, rfl⟩⟩
private theorem gebauerMollerDedupNewPairs_fold_inv (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) (l : List ℕ) (acc : List (ℕ × ℕ))
    (hinj : ∀ p₁ ∈ acc, ∀ p₂ ∈ acc, pairLcm m (F.getD p₁.1 0) (F.getD r 0) =
      pairLcm m (F.getD p₂.1 0) (F.getD r 0) → p₁ = p₂) :
    (∀ p₁ ∈ l.foldl (gebauerMollerInsertNewPair m F r) acc,
      ∀ p₂ ∈ l.foldl (gebauerMollerInsertNewPair m F r) acc,
        pairLcm m (F.getD p₁.1 0) (F.getD r 0) = pairLcm m (F.getD p₂.1 0) (F.getD r 0) →
          p₁ = p₂) ∧
    (∀ i ∈ l, ∃ p ∈ l.foldl (gebauerMollerInsertNewPair m F r) acc,
      pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD i 0) (F.getD r 0)) ∧
    (∀ q ∈ acc, ∃ p ∈ l.foldl (gebauerMollerInsertNewPair m F r) acc,
      pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD q.1 0) (F.getD r 0)) := by
  induction l generalizing acc with
  | nil => exact ⟨hinj, by simp, fun q hq ↦ ⟨q, hq, rfl⟩⟩
  | cons i l ih =>
    have hstep := gebauerMollerInsertNewPair_inv m F (i := i) hinj
    obtain ⟨hinj', hcov_l, hcov_acc'⟩ := ih _ hstep.1
    refine ⟨hinj', fun j hj ↦ ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hjl
      · obtain ⟨p₀, hp₀, e₀⟩ := hstep.2.1; obtain ⟨p, hp, e⟩ := hcov_acc' p₀ hp₀
        exact ⟨p, hp, e.trans e₀⟩
      · exact hcov_l j hjl
    · obtain ⟨p₀, hp₀, e₀⟩ := hstep.2.2 q hq; obtain ⟨p, hp, e⟩ := hcov_acc' p₀ hp₀
      exact ⟨p, hp, e.trans e₀⟩
/-- Every pair in `gebauerMollerDedupNewPairs m F r` has the form `(i, r)` with `i < r`. -/
theorem mem_gebauerMollerDedupNewPairs_bounds (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) {p : ℕ × ℕ} (hp : p ∈ gebauerMollerDedupNewPairs m F r) : p.1 < r ∧ p.2 = r := by
  unfold gebauerMollerDedupNewPairs at hp
  have hfold : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)), (∀ i ∈ l, i < r) →
      (∀ q ∈ acc, q.1 < r ∧ q.2 = r) →
      ∀ q ∈ l.foldl (gebauerMollerInsertNewPair m F r) acc, q.1 < r ∧ q.2 = r := by
    intro l; induction l with
    | nil => exact fun _ _ hacc ↦ hacc
    | cons i l ih =>
      intro acc hl hacc
      exact ih _ (fun j hj ↦ hl j (List.mem_cons_of_mem i hj))
        (gebauerMollerInsertNewPair_bounds m F hacc (hl i List.mem_cons_self))
  exact hfold (List.range r) [] (fun _ hi ↦ List.mem_range.1 hi) (by simp) p hp
/-- Distinct pairs in `gebauerMollerDedupNewPairs m F r` have distinct LCMs with `F.getD r 0`. -/
theorem pairLcm_injOn_gebauerMollerDedupNewPairs (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ gebauerMollerDedupNewPairs m F r) (hp₂ : p₂ ∈ gebauerMollerDedupNewPairs m F r)
    (heq : pairLcm m (F.getD p₁.1 0) (F.getD r 0) = pairLcm m (F.getD p₂.1 0) (F.getD r 0)) :
    p₁ = p₂ :=
  (gebauerMollerDedupNewPairs_fold_inv m F r (List.range r) [] (by simp)).1 p₁ hp₁ p₂ hp₂ heq
/-- Every index `i < r` has an LCM-equivalent representative in `gebauerMollerDedupNewPairs`. -/
theorem exists_mem_gebauerMollerDedupNewPairs_pairLcm_eq (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {i r : ℕ} (hi : i < r) :
    ∃ p ∈ gebauerMollerDedupNewPairs m F r,
      pairLcm m (F.getD p.1 0) (F.getD r 0) = pairLcm m (F.getD i 0) (F.getD r 0) :=
  (gebauerMollerDedupNewPairs_fold_inv m F r (List.range r) [] (by simp)).2.1
    i (List.mem_range.2 hi)
private lemma mem_dedup_of_mem_nonCoprime (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    {r : ℕ} {p : ℕ × ℕ} (hp : p ∈ gebauerMollerNonCoprimeNewPairs m F r) :
    p ∈ gebauerMollerDedupNewPairs m F r := (List.mem_filter.1 hp).1
/-- A pair in `gebauerMollerDedupNewPairs m F r` omitted from `gebauerMollerNonCoprimeNewPairs`
has coprime leading monomials with `F.getD r 0`. -/
theorem pairLcm_eq_add_of_mem_dedup_notMem_nonCoprime (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {r : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gebauerMollerDedupNewPairs m F r) (hnot : p ∉ gebauerMollerNonCoprimeNewPairs m F r) :
    pairLcm m (F.getD p.1 0) (F.getD r 0) = m.degree (F.getD p.1 0) + m.degree (F.getD r 0) := by
  unfold gebauerMollerNonCoprimeNewPairs at hnot
  rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _),
    not_and, not_not] at hnot; exact hnot hp
/-- Every pair in `gebauerMollerNewPairs m F r` has the form `(i, r)` with `i < r`. -/
theorem mem_gebauerMollerNewPairs_bounds (m : MonomialOrder σ) (F : List (MvPolynomial σ R))
    (r : ℕ) {p : ℕ × ℕ} (hp : p ∈ gebauerMollerNewPairs m F r) : p.1 < r ∧ p.2 = r :=
  mem_gebauerMollerDedupNewPairs_bounds m F r
    (mem_dedup_of_mem_nonCoprime m F (List.mem_filter.1 hp).1)
/-- No pair `p ∈ gebauerMollerNewPairs m F r` has coprime leading monomials. -/
theorem pairLcm_ne_add_of_mem_gebauerMollerNewPairs (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) {p : ℕ × ℕ} (hp : p ∈ gebauerMollerNewPairs m F r) :
    pairLcm m (F.getD p.1 0) (F.getD p.2 0) ≠
      m.degree (F.getD p.1 0) + m.degree (F.getD p.2 0) := by
  rw [(mem_gebauerMollerNewPairs_bounds m F r hp).2]
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).1
    (List.mem_filter.1 (List.mem_filter.1 hp).1).2
/-- **Divisibility minimality of `gebauerMollerNewPairs`.** For any two pairs
`(i, r), (j, r) ∈ gebauerMollerNewPairs m F r` with `i ≠ j`, the LCM
`pairLcm m (F.getD j 0) (F.getD r 0)` does not divide `pairLcm m (F.getD i 0) (F.getD r 0)`. -/
theorem not_pairLcm_le_of_mem_gebauerMollerNewPairs (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {i j r : ℕ}
    (hi : (i, r) ∈ gebauerMollerNewPairs m F r) (hj : (j, r) ∈ gebauerMollerNewPairs m F r)
    (hij : i ≠ j) :
    ¬ (pairLcm m (F.getD j 0) (F.getD r 0) ≤ pairLcm m (F.getD i 0) (F.getD r 0)) :=
  ((@decide_eq_true_iff _ (Classical.propDecidable _)).1 (List.mem_filter.1 hi).2)
    (j, r) (List.mem_filter.1 hj).1 hij.symm
/-- Any pair `p ∈ gebauerMollerNonCoprimeNewPairs m F r` pruned in Stage 3 is strictly divisible by
the LCM of some retained pair `q ∈ gebauerMollerNewPairs m F r` with `q.1 ≠ p.1`. -/
theorem exists_mem_gebauerMollerNewPairs_lt_of_notMem (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {r : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gebauerMollerNonCoprimeNewPairs m F r) (hp_not : p ∉ gebauerMollerNewPairs m F r) :
    ∃ q ∈ gebauerMollerNewPairs m F r, q.1 ≠ p.1 ∧
      pairLcm m (F.getD q.1 0) (F.getD r 0) < pairLcm m (F.getD p.1 0) (F.getD r 0) := by
  classical
  let S := (gebauerMollerNonCoprimeNewPairs m F r).toFinset.filter fun q ↦
    pairLcm m (F.getD q.1 0) (F.getD r 0) ≤ pairLcm m (F.getD p.1 0) (F.getD r 0)
  have hpS : p ∈ S := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp, le_rfl⟩
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image
    (fun q ↦ m.toSyn (pairLcm m (F.getD q.1 0) (F.getD r 0))) ⟨p, hpS⟩
  obtain ⟨hqQ, hqle⟩ := Finset.mem_filter.1 hqS; rw [List.mem_toFinset] at hqQ
  have hq_dedup := mem_dedup_of_mem_nonCoprime m F hqQ
  have hp_dedup := mem_dedup_of_mem_nonCoprime m F hp
  have hq_new : q ∈ gebauerMollerNewPairs m F r := by
    rw [gebauerMollerNewPairs_def, List.mem_filter,
      @decide_eq_true_iff _ (Classical.propDecidable _)]
    refine ⟨hqQ, fun u hu huq hule ↦ huq ?_⟩
    have huS : u ∈ S := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu, hule.trans hqle⟩
    have hlcm := m.toSyn.injective (le_antisymm (hqmin u huS) (toSyn_le_of_le m hule))
    exact congrArg Prod.fst (pairLcm_injOn_gebauerMollerDedupNewPairs m F r
      (mem_dedup_of_mem_nonCoprime m F hu) hq_dedup hlcm.symm)
  have hqp : q.1 ≠ p.1 := fun hfst ↦ hp_not <|
    (Prod.ext hfst <| (mem_gebauerMollerDedupNewPairs_bounds m F r hq_dedup).2.trans
      (mem_gebauerMollerDedupNewPairs_bounds m F r hp_dedup).2.symm) ▸ hq_new
  exact ⟨q, hq_new, hqp, lt_of_le_of_ne hqle fun heq ↦ hqp (congrArg Prod.fst
    (pairLcm_injOn_gebauerMollerDedupNewPairs m F r hq_dedup hp_dedup heq))⟩
/-- `gebauerMollerNewPairs m F r` is a valid pair queue for `r + 1` polynomials. -/
theorem isValidPairQueue_gebauerMollerNewPairs (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) (r : ℕ) :
    IsValidPairQueue (r + 1) (gebauerMollerNewPairs m F r) := by
  intro p hp; obtain ⟨h1, h2⟩ := mem_gebauerMollerNewPairs_bounds m F r hp
  exact ⟨h2 ▸ h1, h2 ▸ Nat.lt_succ_self r⟩
/-- The Gebauer–Möller pair update preserves `IsValidPairQueue`, advancing the basis size bound
from `r` to `r + 1`. -/
theorem IsValidPairQueue.gebauerMollerPairsUpdate (m : MonomialOrder σ)
    (F : List (MvPolynomial σ R)) {r : ℕ} {Q : List (ℕ × ℕ)} (hQ : IsValidPairQueue r Q) :
    IsValidPairQueue (r + 1) (gebauerMollerPairsUpdate m F r Q) := by
  rw [gebauerMollerPairsUpdate_def, isValidPairQueue_append]
  exact ⟨(hQ.filter _).mono (Nat.le_succ r), isValidPairQueue_gebauerMollerNewPairs m F r⟩
end GebauerMollerPairsUpdate
end PairCandidateQueues

end Papers.arxiv_2606_07321
