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

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Papers.arxiv_2606_07321.HomogeneityEntropy
public import Papers.arxiv_2606_07321.Preliminaries
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

/-!
# Classical and Homogeneity-Entropy S-Pair Selection Strategies in Buchberger's Algorithm

This module formalizes the classical and homogeneity-entropy S-pair selection strategies for
Buchberger's algorithm over multivariate polynomial rings $R = k[x_1, \dots, x_n]$ equipped with a
monomial order, together with their degree inequalities, tie-breaking rules, and priority
properties, under standard Lean axioms (with concrete benchmarks over $\mathbb{Q}$ and
$\mathbb{Z}/32003\mathbb{Z}$ in `Papers.arxiv_2606_07321.Benchmarks`):

1. **Degree-compatible monomial orders and the degree-strategy inequality chain**:
   bridges to canonical `MonomialOrder.IsDegreeCompatible`
   (`isDegreeCompatible_iff_degree_mono`, `isDegreeCompatible_degLex`,
   `isDegreeCompatible_degRevLex`, `not_isDegreeCompatible_lex`), degree identity
   `totalDegree_eq_degree_degree_of_isDegreeCompatible`, and the degree chain
   $\deg(\overline{\mathrm{S}(f, g)}^F) \le \deg(\mathrm{S}(f, g)) \le \deg(\mathrm{L}(f, g))$
   (`degree_strategy_inequality_sPolynomial_of_isDegreeCompatible`,
   `degree_strategy_inequality_fieldSPolynomial_of_isDegreeCompatible`).
2. **Sugar degree, the sugar upper bound on S-polynomial degree, and sugar collapse**:
   non-truncation guards (`degree_pairLcm_sub_degree_left`, `degree_pairLcm_sub_degree_right`),
   `sugarDegree`, $\deg(\mathrm{S}(f, g)) \le \mathrm{sugar}(f, g)$
   (`totalDegree_sPolynomial_le_sugarDegree`, `totalDegree_fieldSPolynomial_le_sugarDegree`), and
   collapse $\mathrm{sugar}(f, g) = \deg(\mathrm{L}(f, g))$
   (`sugarDegree_eq_degree_pairLcm_of_isDegreeCompatible`,
   `sugarDegree_eq_degree_pairLcm_of_isHomogeneous`).
3. **S-polynomial homogeneity entropy and the five S-pair selection strategies**:
   invariance of `degreeSpectrum`, `homogeneityProb`, and `homogeneityEntropy` between
   `fieldSPolynomial` and `m.sPolynomial`, candidate scoring functions (`normalScore`,
   `degreeScore`, `sugarScore`, `sugarNormalScore`, `entropyScore`), the FIFO minimum selector
   `selectMinByScore`, the five selectors (`selectFirst`, `selectNormal`, `selectDegree`,
   `selectSugar`, `selectEntropy`), coincidence `selectSugar_eq_selectNormal_of_isDegreeCompatible`,
   and priority of homogeneous S-polynomials (`exists_isHomogeneous_of_selectEntropy`,
   `exists_isHomogeneous_fieldSPolynomial_of_selectEntropy`).

## Main declarations

- `Papers.arxiv_2606_07321.isDegreeCompatible_iff_degree_mono`,
  `Papers.arxiv_2606_07321.isDegreeCompatible_degLex`,
  `Papers.arxiv_2606_07321.isDegreeCompatible_degRevLex`,
  `Papers.arxiv_2606_07321.not_isDegreeCompatible_lex`
- `Papers.arxiv_2606_07321.totalDegree_eq_degree_degree_of_isDegreeCompatible`,
  `Papers.arxiv_2606_07321.degree_strategy_inequality_sPolynomial_of_isDegreeCompatible`,
  `Papers.arxiv_2606_07321.degree_strategy_inequality_fieldSPolynomial_of_isDegreeCompatible`
- `Papers.arxiv_2606_07321.sugarDegree`,
  `Papers.arxiv_2606_07321.totalDegree_sPolynomial_le_sugarDegree`,
  `Papers.arxiv_2606_07321.totalDegree_fieldSPolynomial_le_sugarDegree`,
  `Papers.arxiv_2606_07321.sugarDegree_eq_degree_pairLcm_of_isDegreeCompatible`,
  `Papers.arxiv_2606_07321.sugarDegree_eq_degree_pairLcm_of_isHomogeneous`
- `Papers.arxiv_2606_07321.normalScore`, `Papers.arxiv_2606_07321.degreeScore`,
  `Papers.arxiv_2606_07321.sugarScore`, `Papers.arxiv_2606_07321.entropyScore`,
  `Papers.arxiv_2606_07321.selectFirst`, `Papers.arxiv_2606_07321.selectNormal`,
  `Papers.arxiv_2606_07321.selectDegree`, `Papers.arxiv_2606_07321.selectSugar`,
  `Papers.arxiv_2606_07321.selectEntropy`
- `Papers.arxiv_2606_07321.exists_isHomogeneous_of_selectEntropy`,
  `Papers.arxiv_2606_07321.exists_isHomogeneous_fieldSPolynomial_of_selectEntropy`,
  `Papers.arxiv_2606_07321.selectSugar_eq_selectNormal_of_isDegreeCompatible`

## Source correspondence

Corresponds to `main.tex`:
- Subsections 2.3.1–2.3.3 (lines 243–266): First, Normal, and Degree strategies and
  degree-compatible monomial orders (`MonomialOrder.IsDegreeCompatible`).
- Subsection 2.3.4, Equation (2) (`\label{eq:sugar_inequality}`, lines 267–275): sugar degree,
  Equation (2), sugar collapse, and the Sugar strategy.
- Section 3 (`\label{sec:entropy}`, lines 304–312): Homogeneity Entropy S-pair selection strategy
  and priority of homogeneous S-polynomials.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Degree-compatible monomial orders and the degree-strategy inequality chain -/

section DegreeCompatibleSemiring
variable {σ R : Type*} [CommSemiring R]

/-- Under a degree-compatible order `m`, `a.degree ≤ b.degree` implies
`a.degree = b.degree ∨ a ≺[m] b`. -/
theorem eq_or_lt_of_degree_le_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {a b : σ →₀ ℕ} (hab : a.degree ≤ b.degree) :
    a.degree = b.degree ∨ a ≺[m] b :=
  (eq_or_lt_of_le hab).elim Or.inl fun hlt ↦ Or.inr (hm a b hlt)
/-- `m.IsDegreeCompatible` holds iff `Finsupp.degree` is monotone with respect to `m`. -/
theorem isDegreeCompatible_iff_degree_mono {m : MonomialOrder σ} :
    m.IsDegreeCompatible ↔ ∀ a b : σ →₀ ℕ, a ≼[m] b → a.degree ≤ b.degree := by
  refine ⟨fun hm a b hab ↦ hm.degree_le_of_le hab, fun h a b hlt ↦ ?_⟩
  by_contra! hge; exact not_le_of_gt hlt (h b a hge)
/-- Graded lexicographic order (`MonomialOrder.degLex`) is degree-compatible. -/
theorem isDegreeCompatible_degLex [LinearOrder σ] [WellFoundedGT σ] :
    (MonomialOrder.degLex (σ := σ)).IsDegreeCompatible :=
  MonomialOrder.isDegreeCompatible_degLex
/-- Graded reverse lexicographic order (`TauCeti.MonomialOrder.degRevLex`) is degree-compatible. -/
theorem isDegreeCompatible_degRevLex [LinearOrder σ] [WellFoundedGT σ] :
    (TauCeti.MonomialOrder.degRevLex (σ := σ)).IsDegreeCompatible := by
  intro a b hab; rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
  exact Or.inl hab
/-- Lexicographic order (`MonomialOrder.lex`) on `Fin (n + 2)` is not degree-compatible, witnessed
by $x_1^2 \prec_{\mathrm{lex}} x_0$ despite $\deg(x_1^2) = 2 > 1 = \deg(x_0)$. -/
theorem not_isDegreeCompatible_lex (n : ℕ) :
    ¬ (MonomialOrder.lex (σ := Fin (n + 2))).IsDegreeCompatible := by
  intro hm
  let a : Fin (n + 2) →₀ ℕ := Finsupp.single 1 2
  let b : Fin (n + 2) →₀ ℕ := Finsupp.single 0 1
  have hba : b ≺[MonomialOrder.lex] a := hm b a (by simp [a, b, Finsupp.degree_single])
  have hab : a ≺[MonomialOrder.lex] b := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [a, b]⟩
  exact lt_asymm hab hba
/-- If `m` is a degree-compatible monomial order, then $\deg(h) = \deg(\mathrm{LM}(h))$. -/
theorem totalDegree_eq_degree_degree_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (h : MvPolynomial σ R) : h.totalDegree = (m.degree h).degree :=
  hm.totalDegree_eq_degree h
/-- Over `[Nontrivial R]`, `(leadingMonomial m h).totalDegree = (m.degree h).degree`. -/
@[simp, grind =] theorem totalDegree_leadingMonomial [Nontrivial R]
    (m : MonomialOrder σ) (h : MvPolynomial σ R) :
    (leadingMonomial m h).totalDegree = (m.degree h).degree := by
  rcases eq_or_ne h 0 with rfl | hh; · simp
  rw [leadingMonomial_of_ne_zero m hh, totalDegree_monomial _ one_ne_zero]; rfl
/-- Over `[Nontrivial R]`, if `m` is degree-compatible, then `h.totalDegree` equals
`(leadingMonomial m h).totalDegree`. -/
theorem totalDegree_eq_totalDegree_leadingMonomial_of_isDegreeCompatible [Nontrivial R]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) (h : MvPolynomial σ R) :
    h.totalDegree = (leadingMonomial m h).totalDegree := by
  rw [totalDegree_leadingMonomial, hm.totalDegree_eq_degree h]
/-- Under a degree-compatible monomial order `m`, if `r` is a remainder of `h` modulo `F`, then
$\deg(r) \le \deg(h)$. -/
theorem totalDegree_le_of_isRemainder_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {h r : MvPolynomial σ R} {F : Set (MvPolynomial σ R)}
    (hr : m.IsRemainder h F r) : r.totalDegree ≤ h.totalDegree := by
  rw [hm.totalDegree_eq_degree r, hm.totalDegree_eq_degree h]
  exact hm.degree_le_of_le (degree_le_of_isRemainder hr)
end DegreeCompatibleSemiring

section DegreeCompatibleRing
variable {σ R : Type*} [CommRing R]

/-- Under a degree-compatible monomial order `m`,
`(m.sPolynomial f g).totalDegree ≤ (pairLcm m f g).degree`. -/
theorem totalDegree_sPolynomial_le_pairLcm_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (f g : MvPolynomial σ R) :
    (m.sPolynomial f g).totalDegree ≤ (pairLcm m f g).degree := by
  rw [hm.totalDegree_eq_degree]
  exact hm.degree_le_of_le (degree_sPolynomial_le_pairLcm m f g)
/-- **Degree-strategy total-degree inequality chain for `m.sPolynomial`.** Under a
degree-compatible monomial order `m`, for any remainder `r` of `m.sPolynomial f g` modulo `F`,
$\deg(r) \le \deg(\mathrm{S}(f, g)) \le \deg(\mathrm{L}(f, g))$. -/
theorem degree_strategy_inequality_sPolynomial_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {f g r : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (hr : m.IsRemainder (m.sPolynomial f g) F r) :
    r.totalDegree ≤ (m.sPolynomial f g).totalDegree ∧
      (m.sPolynomial f g).totalDegree ≤ (pairLcm m f g).degree :=
  ⟨totalDegree_le_of_isRemainder_of_isDegreeCompatible hm hr,
    totalDegree_sPolynomial_le_pairLcm_of_isDegreeCompatible hm f g⟩
/-- Under a degree-compatible order `m`, any remainder `r` of `m.sPolynomial f g` modulo `F`
satisfies `r.totalDegree ≤ (pairLcm m f g).degree`. -/
theorem totalDegree_remainder_sPolynomial_le_pairLcm_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {f g r : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (hr : m.IsRemainder (m.sPolynomial f g) F r) :
    r.totalDegree ≤ (pairLcm m f g).degree :=
  (totalDegree_le_of_isRemainder_of_isDegreeCompatible hm hr).trans
    (totalDegree_sPolynomial_le_pairLcm_of_isDegreeCompatible hm f g)
end DegreeCompatibleRing

section DegreeCompatibleField
variable {σ k : Type*} [Field k]

/-- Under a degree-compatible monomial order `m` over a field `k`,
`(fieldSPolynomial m f g).totalDegree ≤ (pairLcm m f g).degree`. -/
theorem totalDegree_fieldSPolynomial_le_pairLcm_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (f g : MvPolynomial σ k) :
    (fieldSPolynomial m f g).totalDegree ≤ (pairLcm m f g).degree := by
  rw [totalDegree_fieldSPolynomial]
  exact totalDegree_sPolynomial_le_pairLcm_of_isDegreeCompatible hm f g
/-- **Degree-strategy total-degree inequality chain for `fieldSPolynomial`.** Under a
degree-compatible monomial order `m` over a field `k`, for any remainder `r` of
`fieldSPolynomial m f g` modulo `F`,
$\deg(r) \le \deg(\mathrm{S}(f, g)) \le \deg(\mathrm{L}(f, g))$. -/
theorem degree_strategy_inequality_fieldSPolynomial_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {f g r : MvPolynomial σ k} {F : Set (MvPolynomial σ k)}
    (hr : m.IsRemainder (fieldSPolynomial m f g) F r) :
    r.totalDegree ≤ (fieldSPolynomial m f g).totalDegree ∧
      (fieldSPolynomial m f g).totalDegree ≤ (pairLcm m f g).degree :=
  ⟨totalDegree_le_of_isRemainder_of_isDegreeCompatible hm hr,
    totalDegree_fieldSPolynomial_le_pairLcm_of_isDegreeCompatible hm f g⟩
/-- Under a degree-compatible order `m` over a field `k`, any remainder `r` of
`fieldSPolynomial m f g` modulo `F` satisfies `r.totalDegree ≤ (pairLcm m f g).degree`. -/
theorem totalDegree_remainder_fieldSPolynomial_le_pairLcm_of_isDegreeCompatible
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {f g r : MvPolynomial σ k}
    {F : Set (MvPolynomial σ k)} (hr : m.IsRemainder (fieldSPolynomial m f g) F r) :
    r.totalDegree ≤ (pairLcm m f g).degree :=
  (totalDegree_le_of_isRemainder_of_isDegreeCompatible hm hr).trans
    (totalDegree_fieldSPolynomial_le_pairLcm_of_isDegreeCompatible hm f g)
end DegreeCompatibleField

/-! ### 2. Sugar degree, the sugar upper bound on S-polynomial degree, and sugar collapse -/

section SugarDegreeSemiring
variable {σ R : Type*} [CommSemiring R]

private theorem finsupp_degree_mono {a b : σ →₀ ℕ} (h : a ≤ b) : a.degree ≤ b.degree := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h; rw [map_add]; exact Nat.le_add_right a.degree c.degree
private theorem finsupp_degree_tsub {a b : σ →₀ ℕ} (h : a ≤ b) :
    (b - a).degree = b.degree - a.degree := by
  have hadd : (b - a).degree + a.degree = b.degree := by
    rw [← map_add, tsub_add_cancel_of_le h]
  omega
/-- The total degree of the leading exponent `m.degree f` is at most `(pairLcm m f g).degree`. -/
theorem degree_degree_le_degree_pairLcm_left (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (m.degree f).degree ≤ (pairLcm m f g).degree :=
  finsupp_degree_mono (degree_le_pairLcm_left m f g)
/-- The total degree of the leading exponent `m.degree g` is at most `(pairLcm m f g).degree`. -/
theorem degree_degree_le_degree_pairLcm_right (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (m.degree g).degree ≤ (pairLcm m f g).degree :=
  finsupp_degree_mono (degree_le_pairLcm_right m f g)
/-- `(pairLcm m f g - m.degree f).degree = (pairLcm m f g).degree - (m.degree f).degree`. -/
theorem degree_pairLcm_sub_degree_left (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (pairLcm m f g - m.degree f).degree = (pairLcm m f g).degree - (m.degree f).degree :=
  finsupp_degree_tsub (degree_le_pairLcm_left m f g)
/-- `(pairLcm m f g - m.degree g).degree = (pairLcm m f g).degree - (m.degree g).degree`. -/
theorem degree_pairLcm_sub_degree_right (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (pairLcm m f g - m.degree g).degree = (pairLcm m f g).degree - (m.degree g).degree :=
  finsupp_degree_tsub (degree_le_pairLcm_right m f g)
/-- The sugar degree
$\mathrm{sugar}(f, g) = \max(\deg(\mathrm{L}(f, g)) - \deg(\mathrm{LM}(f)) + \deg(f),
  \deg(\mathrm{L}(f, g)) - \deg(\mathrm{LM}(g)) + \deg(g))$ of an S-pair $(f, g)$. -/
noncomputable def sugarDegree (m : MonomialOrder σ) (f g : MvPolynomial σ R) : ℕ :=
  max ((pairLcm m f g).degree - (m.degree f).degree + f.totalDegree)
    ((pairLcm m f g).degree - (m.degree g).degree + g.totalDegree)
/-- Definitional unfolding of `sugarDegree`. -/
theorem sugarDegree_def (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    sugarDegree m f g =
      max ((pairLcm m f g).degree - (m.degree f).degree + f.totalDegree)
        ((pairLcm m f g).degree - (m.degree g).degree + g.totalDegree) := by
  unfold sugarDegree; rfl
/-- The sugar degree of a pair $(f, g)$ is symmetric in $f$ and $g$. -/
theorem sugarDegree_comm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    sugarDegree m f g = sugarDegree m g f := by
  simp only [sugarDegree_def, pairLcm_comm m f g, max_comm]
/-- The sugar degree of $(f, f)$ equals `f.totalDegree`. -/
@[simp, grind =] theorem sugarDegree_self (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    sugarDegree m f f = f.totalDegree := by simp [sugarDegree_def]
/-- The sugar degree of $(0, g)$ equals `g.totalDegree`. -/
@[simp, grind =] theorem sugarDegree_zero_left (m : MonomialOrder σ) (g : MvPolynomial σ R) :
    sugarDegree m 0 g = g.totalDegree := by
  simp [sugarDegree_def, degree_degree_le_totalDegree m g]
/-- The sugar degree of $(f, 0)$ equals `f.totalDegree`. -/
@[simp, grind =] theorem sugarDegree_zero_right (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    sugarDegree m f 0 = f.totalDegree := by rw [sugarDegree_comm, sugarDegree_zero_left]
/-- The total degree of $\mathrm{L}(f, g)$ is at most $\mathrm{sugar}(f, g)$. -/
theorem degree_pairLcm_le_sugarDegree (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (pairLcm m f g).degree ≤ sugarDegree m f g := by
  have h1 := degree_degree_le_degree_pairLcm_left m f g
  have h2 := degree_degree_le_totalDegree m f
  have h3 : (pairLcm m f g).degree ≤
      (pairLcm m f g).degree - (m.degree f).degree + f.totalDegree := by omega
  exact h3.trans (le_max_left _ _)
private theorem totalDegree_monomial_le (d : σ →₀ ℕ) (c : R) :
    (monomial d c).totalDegree ≤ d.degree := by
  rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
  have hsd : s = d := Finset.mem_singleton.1 (support_monomial_subset hs); subst hsd; exact le_rfl
private theorem totalDegree_monomial_mul_le (d : σ →₀ ℕ) (c : R) (f : MvPolynomial σ R) :
    (monomial d c * f).totalDegree ≤ d.degree + f.totalDegree :=
  (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_monomial_le d c) _)
/-- **Sugar degree collapse for degree-compatible monomial orders.** When `m` is
degree-compatible, $\mathrm{sugar}(f, g) = \deg(\mathrm{L}(f, g))$ for all `f` and `g`. -/
theorem sugarDegree_eq_degree_pairLcm_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (f g : MvPolynomial σ R) :
    sugarDegree m f g = (pairLcm m f g).degree := by
  rw [sugarDegree_def, hm.totalDegree_eq_degree f, hm.totalDegree_eq_degree g,
    tsub_add_cancel_of_le (degree_degree_le_degree_pairLcm_left m f g),
    tsub_add_cancel_of_le (degree_degree_le_degree_pairLcm_right m f g), max_self]
/-- **Sugar degree collapse for homogeneous polynomials.** When `f` and `g` are homogeneous,
$\mathrm{sugar}(f, g) = \deg(\mathrm{L}(f, g))$ for any monomial order `m`. -/
theorem sugarDegree_eq_degree_pairLcm_of_isHomogeneous (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} {df dg : ℕ} (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    sugarDegree m f g = (pairLcm m f g).degree := by
  rw [sugarDegree_def, ← degree_degree_eq_totalDegree_of_isHomogeneous m hf,
    ← degree_degree_eq_totalDegree_of_isHomogeneous m hg,
    tsub_add_cancel_of_le (degree_degree_le_degree_pairLcm_left m f g),
    tsub_add_cancel_of_le (degree_degree_le_degree_pairLcm_right m f g), max_self]
end SugarDegreeSemiring

section SugarDegreeRing
variable {σ R : Type*} [CommRing R]

/-- **Sugar degree upper bound on S-polynomial total degree.** For any monomial order `m` and any
polynomials `f, g : MvPolynomial σ R`, $\deg(\mathrm{S}(f, g)) \le \mathrm{sugar}(f, g)$. -/
theorem totalDegree_sPolynomial_le_sugarDegree (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    (m.sPolynomial f g).totalDegree ≤ sugarDegree m f g := by
  rw [m.sPolynomial_def, ← pairLcm_def, sugarDegree_def]
  refine (totalDegree_sub _ _).trans (max_le_max ?_ ?_)
  · rw [← degree_pairLcm_sub_degree_left]; exact totalDegree_monomial_mul_le _ _ _
  · rw [← degree_pairLcm_sub_degree_right]; exact totalDegree_monomial_mul_le _ _ _
end SugarDegreeRing

section SugarDegreeField
variable {σ k : Type*} [Field k]

/-- **Sugar degree upper bound on field-normalized S-polynomial total degree.** Over a field `k`,
$\deg(\mathrm{S}(f, g)) \le \mathrm{sugar}(f, g)$. -/
theorem totalDegree_fieldSPolynomial_le_sugarDegree (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) : (fieldSPolynomial m f g).totalDegree ≤ sugarDegree m f g := by
  rw [totalDegree_fieldSPolynomial]; exact totalDegree_sPolynomial_le_sugarDegree m f g
end SugarDegreeField

/-! ### 3. S-polynomial homogeneity entropy and candidate S-pair scoring functions -/

section SPolynomialEntropyRing
variable {σ R : Type*} [CommRing R]

private theorem sPolynomial_antisymm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    m.sPolynomial f g = -m.sPolynomial g f := by
  rw [m.sPolynomial_def, m.sPolynomial_def, sup_comm, neg_sub]
/-- The degree spectrum of `m.sPolynomial f g` is symmetric in `f` and `g`. -/
theorem degreeSpectrum_sPolynomial_comm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    degreeSpectrum (m.sPolynomial f g) = degreeSpectrum (m.sPolynomial g f) := by
  rw [sPolynomial_antisymm m f g, degreeSpectrum_neg]
/-- The homogeneity probability distribution of `m.sPolynomial f g` is symmetric in `f` and `g`. -/
theorem homogeneityProb_sPolynomial_comm (m : MonomialOrder σ) (f g : MvPolynomial σ R) (i : ℕ) :
    homogeneityProb (m.sPolynomial f g) i = homogeneityProb (m.sPolynomial g f) i := by
  rw [sPolynomial_antisymm m f g, homogeneityProb_neg]
/-- The homogeneity entropy of `m.sPolynomial f g` is symmetric in `f` and `g`. -/
theorem homogeneityEntropy_sPolynomial_comm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    homogeneityEntropy (m.sPolynomial f g) = homogeneityEntropy (m.sPolynomial g f) := by
  rw [sPolynomial_antisymm m f g, homogeneityEntropy_neg]
/-- If `f` and `g` are homogeneous polynomials, then `m.sPolynomial f g` has zero entropy. -/
theorem homogeneityEntropy_sPolynomial_of_isHomogeneous (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} {df dg : ℕ} (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    homogeneityEntropy (m.sPolynomial f g) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_sPolynomial m hf hg)
/-- The Homogeneity Entropy strategy score of a candidate index pair `p = (i, j)` in a polynomial
list `G`, defined as $\mathrm{E}_{\mathrm{S}(G_i, G_j)}$. -/
noncomputable def entropyScore (m : MonomialOrder σ) (G : List (MvPolynomial σ R))
    (p : ℕ × ℕ) : ℝ := homogeneityEntropy (m.sPolynomial (G.getD p.1 0) (G.getD p.2 0))
/-- Definitional unfolding of `entropyScore`. -/
theorem entropyScore_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    entropyScore m G p = homogeneityEntropy (m.sPolynomial (G.getD p.1 0) (G.getD p.2 0)) := by
  unfold entropyScore; rfl
/-- `entropyScore` is invariant under swapping the components of the candidate pair `p`. -/
@[simp, grind =] theorem entropyScore_swap
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    entropyScore m G p.swap = entropyScore m G p := by
  simp [entropyScore_def, homogeneityEntropy_sPolynomial_comm]
/-- The entropy score of any candidate pair `p` is nonnegative. -/
theorem entropyScore_nonneg (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    0 ≤ entropyScore m G p := homogeneityEntropy_nonneg _
/-- The entropy score of `p` vanishes iff `m.sPolynomial (G.getD p.1 0) (G.getD p.2 0)` is
homogeneous of some degree `d`. -/
theorem entropyScore_eq_zero_iff (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    entropyScore m G p = 0 ↔
      ∃ d, (m.sPolynomial (G.getD p.1 0) (G.getD p.2 0)).IsHomogeneous d :=
  homogeneityEntropy_eq_zero_iff
end SPolynomialEntropyRing

section SPolynomialEntropyField
variable {σ k : Type*} [Field k]

/-- Over a field `k`, `fieldSPolynomial m f g` and `m.sPolynomial f g` have the same degree
spectrum. -/
@[simp, grind =] theorem degreeSpectrum_fieldSPolynomial
    (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    degreeSpectrum (fieldSPolynomial m f g) = degreeSpectrum (m.sPolynomial f g) :=
  degreeSpectrum_eq_of_support_eq (support_fieldSPolynomial m f g)
/-- Over a field `k`, `fieldSPolynomial m f g` and `m.sPolynomial f g` have equal degree fibers. -/
@[simp, grind =] theorem degreeFiber_fieldSPolynomial
    (m : MonomialOrder σ) (f g : MvPolynomial σ k) (i : ℕ) :
    degreeFiber (fieldSPolynomial m f g) i = degreeFiber (m.sPolynomial f g) i :=
  degreeFiber_eq_of_support_eq (support_fieldSPolynomial m f g) i
/-- Over a field `k`, `fieldSPolynomial m f g` and `m.sPolynomial f g` have the same homogeneity
probability distribution. -/
@[simp, grind =] theorem homogeneityProb_fieldSPolynomial
    (m : MonomialOrder σ) (f g : MvPolynomial σ k) (i : ℕ) :
    homogeneityProb (fieldSPolynomial m f g) i = homogeneityProb (m.sPolynomial f g) i :=
  homogeneityProb_eq_of_support_eq (support_fieldSPolynomial m f g) i
/-- Over a field `k`, `fieldSPolynomial m f g` and `m.sPolynomial f g` have identical homogeneity
entropy. -/
@[simp, grind =] theorem homogeneityEntropy_fieldSPolynomial
    (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    homogeneityEntropy (fieldSPolynomial m f g) = homogeneityEntropy (m.sPolynomial f g) :=
  homogeneityEntropy_eq_of_support_eq (support_fieldSPolynomial m f g)
/-- The homogeneity entropy of `fieldSPolynomial m f g` is symmetric in `f` and `g`. -/
theorem homogeneityEntropy_fieldSPolynomial_comm (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    homogeneityEntropy (fieldSPolynomial m f g) = homogeneityEntropy (fieldSPolynomial m g f) := by
  rw [fieldSPolynomial_antisymm m f g, homogeneityEntropy_neg]
/-- If `f` and `g` are homogeneous polynomials over a field `k`, then `fieldSPolynomial m f g` has
zero homogeneity entropy. -/
theorem homogeneityEntropy_fieldSPolynomial_of_isHomogeneous (m : MonomialOrder σ)
    {f g : MvPolynomial σ k} {df dg : ℕ} (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    homogeneityEntropy (fieldSPolynomial m f g) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_fieldSPolynomial m hf hg)
/-- Over a field `k`, `entropyScore m G p` coincides with the homogeneity entropy of
`fieldSPolynomial m (G.getD p.1 0) (G.getD p.2 0)`. -/
theorem entropyScore_eq_homogeneityEntropy_fieldSPolynomial
    (m : MonomialOrder σ) (G : List (MvPolynomial σ k)) (p : ℕ × ℕ) :
    entropyScore m G p =
      homogeneityEntropy (fieldSPolynomial m (G.getD p.1 0) (G.getD p.2 0)) :=
  (homogeneityEntropy_fieldSPolynomial m _ _).symm
end SPolynomialEntropyField

section ClassicalScoresSemiring
variable {σ R : Type*} [CommSemiring R]

/-- The Normal strategy score of a candidate pair `p = (i, j)` in `G`, defined as the image of
$\mathrm{L}(G_i, G_j)$ in `m.syn`. -/
noncomputable def normalScore
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) : m.syn :=
  m.toSyn (pairLcm m (G.getD p.1 0) (G.getD p.2 0))
/-- Definitional unfolding of `normalScore`. -/
theorem normalScore_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    normalScore m G p = m.toSyn (pairLcm m (G.getD p.1 0) (G.getD p.2 0)) := by
  unfold normalScore; rfl
/-- The Degree strategy score of a candidate pair `p = (i, j)` in `G`, defined as
$\deg(\mathrm{L}(G_i, G_j))$. -/
noncomputable def degreeScore
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) : ℕ :=
  (pairLcm m (G.getD p.1 0) (G.getD p.2 0)).degree
/-- Definitional unfolding of `degreeScore`. -/
theorem degreeScore_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    degreeScore m G p = (pairLcm m (G.getD p.1 0) (G.getD p.2 0)).degree := by
  unfold degreeScore; rfl
/-- The Sugar strategy primary score of a candidate pair `p = (i, j)` in `G`, defined as
$\mathrm{sugar}(G_i, G_j)$. -/
noncomputable def sugarScore
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) : ℕ :=
  sugarDegree m (G.getD p.1 0) (G.getD p.2 0)
/-- Definitional unfolding of `sugarScore`. -/
theorem sugarScore_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    sugarScore m G p = sugarDegree m (G.getD p.1 0) (G.getD p.2 0) := by
  unfold sugarScore; rfl
/-- The combined Sugar strategy lexicographic score `(sugarScore, normalScore)` in `ℕ ×ₗ m.syn`. -/
noncomputable def sugarNormalScore
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) : ℕ ×ₗ m.syn :=
  toLex (sugarScore m G p, normalScore m G p)
/-- Definitional unfolding of `sugarNormalScore`. -/
theorem sugarNormalScore_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    sugarNormalScore m G p = toLex (sugarScore m G p, normalScore m G p) := by
  unfold sugarNormalScore; rfl
/-- `normalScore` is invariant under swapping the components of the candidate pair `p`. -/
@[simp, grind =] theorem normalScore_swap
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    normalScore m G p.swap = normalScore m G p := by simp [normalScore_def, pairLcm_comm]
/-- `degreeScore` is invariant under swapping the components of the candidate pair `p`. -/
@[simp, grind =] theorem degreeScore_swap
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    degreeScore m G p.swap = degreeScore m G p := by simp [degreeScore_def, pairLcm_comm]
/-- `sugarScore` is invariant under swapping the components of the candidate pair `p`. -/
@[simp, grind =] theorem sugarScore_swap
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    sugarScore m G p.swap = sugarScore m G p := by simp [sugarScore_def, sugarDegree_comm]
/-- `sugarNormalScore` is invariant under swapping the components of the candidate pair `p`. -/
@[simp, grind =] theorem sugarNormalScore_swap
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    sugarNormalScore m G p.swap = sugarNormalScore m G p := by simp [sugarNormalScore_def]
/-- For every candidate pair `p`, `degreeScore m G p ≤ sugarScore m G p`. -/
theorem degreeScore_le_sugarScore
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    degreeScore m G p ≤ sugarScore m G p := degree_pairLcm_le_sugarDegree m _ _
/-- Under a degree-compatible monomial order `m`, `sugarScore m G p = degreeScore m G p`. -/
theorem sugarScore_eq_degreeScore_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : List (MvPolynomial σ R)) (p : ℕ × ℕ) :
    sugarScore m G p = degreeScore m G p :=
  sugarDegree_eq_degree_pairLcm_of_isDegreeCompatible hm _ _
/-- Under a degree-compatible monomial order `m`, `sugarNormalScore m G p ≤ sugarNormalScore m G q`
if and only if `normalScore m G p ≤ normalScore m G q`. -/
theorem sugarNormalScore_le_iff_normalScore_le_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : List (MvPolynomial σ R)) (p q : ℕ × ℕ) :
    sugarNormalScore m G p ≤ sugarNormalScore m G q ↔
      normalScore m G p ≤ normalScore m G q := by
  rw [sugarNormalScore_def, sugarNormalScore_def, Prod.Lex.toLex_le_toLex,
    sugarScore_eq_degreeScore_of_isDegreeCompatible hm,
    sugarScore_eq_degreeScore_of_isDegreeCompatible hm]
  refine ⟨fun h ↦ h.elim (fun hlt ↦ le_of_lt (hm _ _ hlt)) And.right, fun h ↦ ?_⟩
  exact (eq_or_lt_of_le (hm.degree_le_of_le h)).elim (fun heq ↦ Or.inr ⟨heq, h⟩) Or.inl
end ClassicalScoresSemiring

/-! ### 4. Queue-minimum selector with FIFO tie-breaking and the five selection strategies -/

section QueueSelector
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Selects from a candidate queue `Q : List (ℕ × ℕ)` the earliest pair minimizing `score`,
breaking ties by the First (FIFO) strategy. -/
def selectMinByScore (score : ℕ × ℕ → α) : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => none
  | p :: Q =>
    match selectMinByScore score Q with
    | none => some p
    | some q => if score p ≤ score q then some p else some q
@[simp, grind =] theorem selectMinByScore_nil (score : ℕ × ℕ → α) :
    selectMinByScore score [] = none := by rw [selectMinByScore.eq_1]
theorem selectMinByScore_cons (score : ℕ × ℕ → α) (p : ℕ × ℕ) (Q : List (ℕ × ℕ)) :
    selectMinByScore score (p :: Q) =
      match selectMinByScore score Q with
      | none => some p
      | some q => if score p ≤ score q then some p else some q := by
  rw [selectMinByScore.eq_2]; cases selectMinByScore score Q <;> rfl
@[simp, grind =] theorem selectMinByScore_singleton (score : ℕ × ℕ → α) (p : ℕ × ℕ) :
    selectMinByScore score [p] = some p := by
  rw [selectMinByScore_cons, selectMinByScore_nil]
@[simp, grind =] theorem selectMinByScore_pair (score : ℕ × ℕ → α) (p q : ℕ × ℕ) :
    selectMinByScore score [p, q] = if score p ≤ score q then some p else some q := by
  rw [selectMinByScore_cons, selectMinByScore_cons, selectMinByScore_nil]
/-- `selectMinByScore score Q` returns `none` if and only if the queue `Q` is empty. -/
@[simp, grind =] theorem selectMinByScore_eq_none_iff (score : ℕ × ℕ → α) {Q : List (ℕ × ℕ)} :
    selectMinByScore score Q = none ↔ Q = [] := by
  cases Q with
  | nil => simp
  | cons p Q =>
    rw [selectMinByScore_cons]
    cases selectMinByScore score Q with
    | none => simp
    | some q => dsimp only; split_ifs <;> simp
/-- `selectMinByScore score Q` returns a pair (`isSome`) if and only if `Q` is nonempty. -/
@[simp, grind =] theorem selectMinByScore_isSome_iff (score : ℕ × ℕ → α) {Q : List (ℕ × ℕ)} :
    (selectMinByScore score Q).isSome ↔ Q ≠ [] := by
  rw [Option.isSome_iff_ne_none, ne_eq, selectMinByScore_eq_none_iff]
/-- Every pair selected by `selectMinByScore score Q` is a member of `Q`. -/
theorem selectMinByScore_mem (score : ℕ × ℕ → α)
    {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectMinByScore score Q = some p) : p ∈ Q := by
  induction Q generalizing p with
  | nil => simp at h
  | cons a Q ih =>
    rw [selectMinByScore_cons] at h
    cases hQ : selectMinByScore score Q with
    | none => rw [hQ] at h; injection h with hpa; subst hpa; exact List.mem_cons_self
    | some q =>
      rw [hQ] at h; dsimp only at h; split_ifs at h with hle
      · injection h with hpa; subst hpa; exact List.mem_cons_self
      · injection h with hqp; subst hqp; exact List.mem_cons_of_mem a (ih hQ)
/-- **Optimality of `selectMinByScore`.** If `selectMinByScore score Q = some p`, then
`score p ≤ score q` for every candidate `q ∈ Q`. -/
theorem score_le_of_selectMinByScore (score : ℕ × ℕ → α) {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ}
    (h : selectMinByScore score Q = some p) (hq : q ∈ Q) : score p ≤ score q := by
  induction Q generalizing p with
  | nil => simp at h
  | cons a Q ih =>
    rw [selectMinByScore_cons] at h
    rcases List.mem_cons.1 hq with rfl | hqQ
    · cases hQ : selectMinByScore score Q with
      | none => rw [hQ] at h; injection h with hpa; subst hpa; exact le_rfl
      | some r =>
        rw [hQ] at h; dsimp only at h; split_ifs at h with hle
        · injection h with hpa; subst hpa; exact le_rfl
        · injection h with hrp; subst hrp; exact le_of_not_ge hle
    · cases hQ : selectMinByScore score Q with
      | none =>
        have hnil : Q = [] := (selectMinByScore_eq_none_iff score).1 hQ; subst hnil; simp at hqQ
      | some r =>
        rw [hQ] at h; dsimp only at h; have hrq : score r ≤ score q := ih hQ hqQ
        split_ifs at h with hle
        · injection h with hpa; subst hpa; exact hle.trans hrq
        · injection h with hrp; subst hrp; exact hrq
/-- **FIFO tie-breaking characterization of `selectMinByScore`.** If `Q = Q₁ ++ p :: Q₂` where `p`
has strictly smaller score than all earlier elements `q ∈ Q₁` and score at most that of all later
elements `q ∈ Q₂`, then `selectMinByScore score Q = some p`. -/
theorem selectMinByScore_eq_some_of_lt_of_le (score : ℕ × ℕ → α)
    {Q₁ Q₂ : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h₁ : ∀ q ∈ Q₁, score p < score q) (h₂ : ∀ q ∈ Q₂, score p ≤ score q) :
    selectMinByScore score (Q₁ ++ p :: Q₂) = some p := by
  induction Q₁ with
  | nil =>
    simp only [List.nil_append, selectMinByScore_cons]
    cases hQ₂ : selectMinByScore score Q₂ with
    | none => rfl
    | some r =>
      have hr : score p ≤ score r := h₂ r (selectMinByScore_mem score hQ₂)
      dsimp only; exact ite_eq_left_iff.2 fun h ↦ absurd hr h
  | cons a Q₁ ih =>
    simp only [List.cons_append, selectMinByScore_cons]
    rw [ih (fun q hq ↦ h₁ q (List.mem_cons_of_mem a hq))]
    have hlt : score p < score a := h₁ a List.mem_cons_self
    dsimp only; exact ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le_of_gt hlt)
/-- If two scoring functions induce the same pairwise `≤` comparisons on `ℕ × ℕ`, then
`selectMinByScore` produces identical selections for every queue `Q`. -/
theorem selectMinByScore_congr_le (score₁ : ℕ × ℕ → α) (score₂ : ℕ × ℕ → β)
    (h : ∀ p q : ℕ × ℕ, score₁ p ≤ score₁ q ↔ score₂ p ≤ score₂ q) (Q : List (ℕ × ℕ)) :
    selectMinByScore score₁ Q = selectMinByScore score₂ Q := by
  induction Q with
  | nil => rfl
  | cons p Q ih =>
    rw [selectMinByScore_cons, selectMinByScore_cons, ih]
    cases selectMinByScore score₂ Q with
    | none => rfl
    | some q => simp [h p q]
/-- If all pairs in `Q` have equal score, `selectMinByScore score Q` coincides with `Q.head?`. -/
theorem selectMinByScore_eq_head?_of_forall_eq (score : ℕ × ℕ → α)
    {Q : List (ℕ × ℕ)} (h : ∀ p ∈ Q, ∀ q ∈ Q, score p = score q) :
    selectMinByScore score Q = Q.head? := by
  cases Q with
  | nil => rfl
  | cons p Q =>
    rw [List.head?_cons, selectMinByScore_cons]
    cases hQ : selectMinByScore score Q with
    | none => rfl
    | some q =>
      have hq : q ∈ Q := selectMinByScore_mem score hQ
      have hpq : score p ≤ score q := (h p List.mem_cons_self q (List.mem_cons_of_mem p hq)).le
      dsimp only; exact ite_eq_left_iff.2 fun hnot ↦ absurd hpq hnot
/-- **The First Strategy**: selects the candidate S-pair at the head of the queue `Q`. -/
def selectFirst (Q : List (ℕ × ℕ)) : Option (ℕ × ℕ) := Q.head?
/-- Definitional unfolding of `selectFirst`. -/
theorem selectFirst_def (Q : List (ℕ × ℕ)) : selectFirst Q = Q.head? := by
  unfold selectFirst; rfl
@[simp, grind =] theorem selectFirst_nil : selectFirst [] = none := by simp [selectFirst_def]
@[simp, grind =] theorem selectFirst_eq_none_iff {Q : List (ℕ × ℕ)} :
    selectFirst Q = none ↔ Q = [] := by simp [selectFirst_def]
/-- Every pair selected by `selectFirst Q` belongs to `Q`. -/
theorem selectFirst_mem {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectFirst Q = some p) :
    p ∈ Q := by rw [selectFirst_def] at h; exact List.mem_of_head? h
end QueueSelector

section ClassicalStrategiesSemiring
variable {σ R : Type*} [CommSemiring R]

/-- **The Normal Strategy**: selects the candidate S-pair minimizing $\mathrm{L}(G_i, G_j)$ with
respect to the monomial order `m`, breaking ties by the First strategy. -/
noncomputable def selectNormal
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  selectMinByScore (normalScore m G) Q
/-- Definitional unfolding of `selectNormal`. -/
theorem selectNormal_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) :
    selectNormal m G Q = selectMinByScore (normalScore m G) Q := by unfold selectNormal; rfl
/-- **The Degree Strategy**: selects the candidate S-pair minimizing $\deg(\mathrm{L}(G_i, G_j))$,
breaking ties by the First strategy. -/
noncomputable def selectDegree
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  selectMinByScore (degreeScore m G) Q
/-- Definitional unfolding of `selectDegree`. -/
theorem selectDegree_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) :
    selectDegree m G Q = selectMinByScore (degreeScore m G) Q := by unfold selectDegree; rfl
/-- **The Sugar Strategy**: selects the candidate S-pair minimizing $\mathrm{sugar}(G_i, G_j)$,
breaking ties first by the Normal strategy and then by the First strategy. -/
noncomputable def selectSugar
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  selectMinByScore (sugarNormalScore m G) Q
/-- Definitional unfolding of `selectSugar`. -/
theorem selectSugar_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) :
    selectSugar m G Q = selectMinByScore (sugarNormalScore m G) Q := by unfold selectSugar; rfl
@[simp, grind =] theorem selectNormal_nil
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) : selectNormal m G [] = none := by
  simp [selectNormal_def]
@[simp, grind =] theorem selectDegree_nil
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) : selectDegree m G [] = none := by
  simp [selectDegree_def]
@[simp, grind =] theorem selectSugar_nil
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) : selectSugar m G [] = none := by
  simp [selectSugar_def]
@[simp, grind =] theorem selectNormal_eq_none_iff
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) {Q : List (ℕ × ℕ)} :
    selectNormal m G Q = none ↔ Q = [] := selectMinByScore_eq_none_iff (normalScore m G)
@[simp, grind =] theorem selectDegree_eq_none_iff
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) {Q : List (ℕ × ℕ)} :
    selectDegree m G Q = none ↔ Q = [] := selectMinByScore_eq_none_iff (degreeScore m G)
@[simp, grind =] theorem selectSugar_eq_none_iff
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) {Q : List (ℕ × ℕ)} :
    selectSugar m G Q = none ↔ Q = [] := selectMinByScore_eq_none_iff (sugarNormalScore m G)
/-- Every pair selected by `selectNormal m G Q` belongs to `Q`. -/
theorem selectNormal_mem {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectNormal m G Q = some p) : p ∈ Q :=
  selectMinByScore_mem (normalScore m G) h
/-- Every pair selected by `selectDegree m G Q` belongs to `Q`. -/
theorem selectDegree_mem {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectDegree m G Q = some p) : p ∈ Q :=
  selectMinByScore_mem (degreeScore m G) h
/-- Every pair selected by `selectSugar m G Q` belongs to `Q`. -/
theorem selectSugar_mem {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectSugar m G Q = some p) : p ∈ Q :=
  selectMinByScore_mem (sugarNormalScore m G) h
/-- **Optimality of the Normal strategy.** If `selectNormal m G Q = some p`, then for every
candidate `q ∈ Q`, `normalScore m G p ≤ normalScore m G q`. -/
theorem normalScore_le_of_selectNormal {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : selectNormal m G Q = some p) (hq : q ∈ Q) :
    normalScore m G p ≤ normalScore m G q := score_le_of_selectMinByScore (normalScore m G) h hq
/-- **Monomial-order optimality of the Normal strategy.** If `selectNormal m G Q = some p`, then
for every `q ∈ Q`, $\mathrm{L}(G_{p_1}, G_{p_2}) \preceq_m \mathrm{L}(G_{q_1}, G_{q_2})$. -/
theorem pairLcm_le_of_selectNormal {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : selectNormal m G Q = some p) (hq : q ∈ Q) :
    pairLcm m (G.getD p.1 0) (G.getD p.2 0) ≼[m] pairLcm m (G.getD q.1 0) (G.getD q.2 0) :=
  normalScore_le_of_selectNormal h hq
/-- **Optimality of the Degree strategy.** If `selectDegree m G Q = some p`, then for every
candidate `q ∈ Q`, `degreeScore m G p ≤ degreeScore m G q`. -/
theorem degreeScore_le_of_selectDegree {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : selectDegree m G Q = some p) (hq : q ∈ Q) :
    degreeScore m G p ≤ degreeScore m G q := score_le_of_selectMinByScore (degreeScore m G) h hq
/-- **Sugar-degree optimality of the Sugar strategy.** If `selectSugar m G Q = some p`, then for
every candidate `q ∈ Q`, `sugarScore m G p ≤ sugarScore m G q`. -/
theorem sugarScore_le_of_selectSugar {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : selectSugar m G Q = some p) (hq : q ∈ Q) :
    sugarScore m G p ≤ sugarScore m G q := by
  have hlex := score_le_of_selectMinByScore (sugarNormalScore m G) h hq
  rw [sugarNormalScore_def, sugarNormalScore_def, Prod.Lex.toLex_le_toLex] at hlex
  exact hlex.elim (fun hlt ↦ hlt.le) fun ⟨heq, _⟩ ↦ heq.le
/-- **Normal-strategy tie-breaking of the Sugar strategy.** If `selectSugar m G Q = some p` and
`q ∈ Q` has equal sugar score `sugarScore m G p = sugarScore m G q`, then
`normalScore m G p ≤ normalScore m G q`. -/
theorem normalScore_le_of_selectSugar_of_sugarScore_eq
    {m : MonomialOrder σ} {G : List (MvPolynomial σ R)} {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ}
    (h : selectSugar m G Q = some p) (hq : q ∈ Q) (heq : sugarScore m G p = sugarScore m G q) :
    normalScore m G p ≤ normalScore m G q := by
  have hlex := score_le_of_selectMinByScore (sugarNormalScore m G) h hq
  rw [sugarNormalScore_def, sugarNormalScore_def, Prod.Lex.toLex_le_toLex] at hlex
  exact hlex.elim (fun hlt ↦ absurd heq hlt.ne) And.right
/-- **Coincidence of the Sugar and Normal strategies for degree-compatible monomial orders.**
When `m` is degree-compatible, `selectSugar m G Q = selectNormal m G Q` for every `G` and `Q`. -/
theorem selectSugar_eq_selectNormal_of_isDegreeCompatible {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)) :
    selectSugar m G Q = selectNormal m G Q :=
  selectMinByScore_congr_le (sugarNormalScore m G) (normalScore m G)
    (sugarNormalScore_le_iff_normalScore_le_of_isDegreeCompatible hm G) Q
end ClassicalStrategiesSemiring

section EntropyStrategyRing
variable {σ R : Type*} [CommRing R]
/-- **The Homogeneity Entropy Strategy**: selects the candidate S-pair minimizing the homogeneity
entropy $\mathrm{E}_{\mathrm{S}(G_i, G_j)}$ of its S-polynomial, breaking ties by `First`. -/
noncomputable def selectEntropy (m : MonomialOrder σ) (G : List (MvPolynomial σ R))
    (Q : List (ℕ × ℕ)) : Option (ℕ × ℕ) := selectMinByScore (entropyScore m G) Q
/-- Definitional unfolding of `selectEntropy`. -/
theorem selectEntropy_def (m : MonomialOrder σ) (G : List (MvPolynomial σ R))
    (Q : List (ℕ × ℕ)) : selectEntropy m G Q = selectMinByScore (entropyScore m G) Q := by
  unfold selectEntropy; rfl
@[simp, grind =] theorem selectEntropy_nil (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) :
    selectEntropy m G [] = none := by simp [selectEntropy_def]
@[simp, grind =] theorem selectEntropy_eq_none_iff
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) {Q : List (ℕ × ℕ)} :
    selectEntropy m G Q = none ↔ Q = [] := selectMinByScore_eq_none_iff (entropyScore m G)
/-- Every pair selected by `selectEntropy m G Q` belongs to `Q`. -/
theorem selectEntropy_mem {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : selectEntropy m G Q = some p) : p ∈ Q :=
  selectMinByScore_mem (entropyScore m G) h
/-- **Optimality of the Homogeneity Entropy strategy.** If `selectEntropy m G Q = some p`, then for
every candidate `q ∈ Q`, `entropyScore m G p ≤ entropyScore m G q`. -/
theorem entropyScore_le_of_selectEntropy {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} (h : selectEntropy m G Q = some p) (hq : q ∈ Q) :
    entropyScore m G p ≤ entropyScore m G q := score_le_of_selectMinByScore (entropyScore m G) h hq
/-- **Priority of homogeneous S-polynomials under the Homogeneity Entropy strategy.** If `Q`
contains any pair `q ∈ Q` whose S-polynomial is homogeneous of some degree `d`, then any pair `p`
selected by `selectEntropy m G Q = some p` has `entropyScore m G p = 0` and its S-polynomial is
likewise homogeneous. -/
theorem exists_isHomogeneous_of_selectEntropy {m : MonomialOrder σ} {G : List (MvPolynomial σ R)}
    {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} {d : ℕ} (h : selectEntropy m G Q = some p) (hq : q ∈ Q)
    (hq_hom : (m.sPolynomial (G.getD q.1 0) (G.getD q.2 0)).IsHomogeneous d) :
    entropyScore m G p = 0 ∧
      ∃ d', (m.sPolynomial (G.getD p.1 0) (G.getD p.2 0)).IsHomogeneous d' := by
  have hle : entropyScore m G p ≤ entropyScore m G q := entropyScore_le_of_selectEntropy h hq
  have hq0 : entropyScore m G q = 0 := homogeneityEntropy_eq_zero_of_isHomogeneous hq_hom
  have hp0 : entropyScore m G p = 0 := le_antisymm (hle.trans hq0.le) (entropyScore_nonneg m G p)
  exact ⟨hp0, (entropyScore_eq_zero_iff m G p).1 hp0⟩
end EntropyStrategyRing

section EntropyStrategyField
variable {σ k : Type*} [Field k]
/-- Over a field `k`, if `Q` contains a pair `q ∈ Q` whose `fieldSPolynomial` is homogeneous of
degree `d`, then the pair `p` selected by `selectEntropy m G Q = some p` has zero entropy score
and a homogeneous `fieldSPolynomial`. -/
theorem exists_isHomogeneous_fieldSPolynomial_of_selectEntropy {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {Q : List (ℕ × ℕ)} {p q : ℕ × ℕ} {d : ℕ}
    (h : selectEntropy m G Q = some p) (hq : q ∈ Q)
    (hq_hom : (fieldSPolynomial m (G.getD q.1 0) (G.getD q.2 0)).IsHomogeneous d) :
    entropyScore m G p = 0 ∧
      ∃ d', (fieldSPolynomial m (G.getD p.1 0) (G.getD p.2 0)).IsHomogeneous d' := by
  have hle : entropyScore m G p ≤ entropyScore m G q := entropyScore_le_of_selectEntropy h hq
  have hq0 : entropyScore m G q = 0 := by
    rw [entropyScore_eq_homogeneityEntropy_fieldSPolynomial]
    exact homogeneityEntropy_eq_zero_of_isHomogeneous hq_hom
  have hp0 : entropyScore m G p = 0 := le_antisymm (hle.trans hq0.le) (entropyScore_nonneg m G p)
  have hp_hom : ∃ d', (fieldSPolynomial m (G.getD p.1 0) (G.getD p.2 0)).IsHomogeneous d' := by
    rw [← homogeneityEntropy_eq_zero_iff,
      ← entropyScore_eq_homogeneityEntropy_fieldSPolynomial]; exact hp0
  exact ⟨hp0, hp_hom⟩
end EntropyStrategyField

end Papers.arxiv_2606_07321
