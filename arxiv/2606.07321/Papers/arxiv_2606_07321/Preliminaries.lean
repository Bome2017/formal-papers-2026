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

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Algebraic Preliminaries, Initial Ideals, Field S-Polynomials, and Buchberger's Criterion

Formalizes algebraic background and Gröbner basis preliminaries for $k[x_1, \dots, x_n]$:
homogeneous components (`sum_homogeneousComponent_eq`, unique nonzero component for homogeneous
polynomials), monic leading monomials `leadingMonomial`, initial-ideal bridge to canonical
`MonomialOrder.initialIdeal`, Definition 1 (`IsPaperGroebnerBasis`), LCM exponents (`leadingLcm`,
`pairLcm`, `tripleLcm`), field-normalized S-polynomials `fieldSPolynomial` and scalar bridges to
`MonomialOrder.sPolynomial`, reduced polynomials (`IsReducedMod`), Buchberger's criterion
(Theorem 1), and the normal-strategy degree chain (Equation (1)).

## Main declarations

- `Papers.arxiv_2606_07321.sum_homogeneousComponent_eq`,
  `Papers.arxiv_2606_07321.exists_isHomogeneous_iff_existsUnique_homogeneousComponent_ne_zero`
- `Papers.arxiv_2606_07321.leadingMonomial`,
  `Papers.arxiv_2606_07321.initialIdeal_eq_span_leadingMonomial`
- `Papers.arxiv_2606_07321.IsPaperGroebnerBasis`,
  `Papers.arxiv_2606_07321.isPaperGroebnerBasis_iff_isGroebnerBasis`
- `Papers.arxiv_2606_07321.leadingLcm`, `Papers.arxiv_2606_07321.pairLcm`,
  `Papers.arxiv_2606_07321.tripleLcm`, `Papers.arxiv_2606_07321.fieldSPolynomial`
- `Papers.arxiv_2606_07321.IsReducedMod`,
  `Papers.arxiv_2606_07321.isPaperGroebnerBasis_iff_forall_ne_isRemainder_fieldSPolynomial_zero`
- `Papers.arxiv_2606_07321.normal_inequality_fieldSPolynomial`

## Source correspondence (`main.tex`)

- Section 2 (`\label{sec:algebra}`, lines 95–102): degrees, homogeneous components
  (Mathlib's $\mathbb{N}$-indexed `homogeneousComponent` includes degree-$0$ constants whereas
  `main.tex` line 97 writes $m \in \mathbb{Z}_{>0}$), $\mathrm{LM}(f)$, $\mathrm{LC}(f)$,
  $\mathrm{LT}(f)$, and $\mathrm{in}(I)$ via `m.initialIdeal`.
- Subsection 2.1, Definition 1 (`\label{def:GB}`, lines 107–109): `IsPaperGroebnerBasis`.
- Subsection 2.1 (lines 111–118) & Theorem 1 (`\label{thm:Buchberger_criteria}`, lines 119–123).
- Subsection 2.3, Equation (1) (`\label{eq:normal_inequality}`, lines 255–258):
  $\mathrm{LM}(\overline{\mathrm{S}(f, g)}^F) \preceq \mathrm{LM}(\mathrm{S}(f, g))
    \preceq \mathrm{L}(f, g)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Monomial degrees, total degrees, and homogeneous components -/

section HomogeneousComponents

variable {σ R : Type*} [CommSemiring R]

private theorem finsupp_degree_eq_weight_one (α : σ →₀ ℕ) :
    α.degree = Finsupp.weight (1 : σ → ℕ) α := by
  rw [Finsupp.degree_eq_weight_one, Pi.one_def]

/-- Every multivariate polynomial is the sum of its homogeneous components up to its total
degree. -/
theorem sum_homogeneousComponent_eq (f : MvPolynomial σ R) :
    ∑ i ∈ Finset.range (f.totalDegree + 1), f.homogeneousComponent i = f :=
  MvPolynomial.sum_homogeneousComponent f
/-- Summing the homogeneous components of `f` up to any bound `N > f.totalDegree` recovers `f`. -/
theorem sum_homogeneousComponent_of_totalDegree_lt (f : MvPolynomial σ R) {N : ℕ}
    (hN : f.totalDegree < N) :
    ∑ i ∈ Finset.range N, f.homogeneousComponent i = f := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)), sum_homogeneousComponent_eq]
  intro i _ hi
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hi
  exact homogeneousComponent_eq_zero i f hi
/-- A polynomial `f` is homogeneous of degree `d` iff its `d`-th homogeneous component is `f`. -/
theorem isHomogeneous_iff_homogeneousComponent_eq_self (f : MvPolynomial σ R) (d : ℕ) :
    f.IsHomogeneous d ↔ f.homogeneousComponent d = f :=
  ⟨homogeneousComponent_eq_self, fun h ↦ h ▸ homogeneousComponent_isHomogeneous d f⟩
/-- A polynomial `f` is homogeneous of degree `d` if and only if every homogeneous component of
degree `m ≠ d` vanishes. -/
theorem isHomogeneous_iff_forall_ne_homogeneousComponent_eq_zero
    (f : MvPolynomial σ R) (d : ℕ) :
    f.IsHomogeneous d ↔ ∀ m ≠ d, f.homogeneousComponent m = 0 := by
  refine ⟨fun hf m hm ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [homogeneousComponent_of_mem hf, ite_eq_right_iff]; exact fun hmd ↦ absurd hmd hm
  · rw [← finsupp_degree_eq_weight_one]
    by_contra hne
    have hcoeff : (f.homogeneousComponent s.degree).coeff s = f.coeff s := by
      rw [coeff_homogeneousComponent, ite_eq_left_iff]; exact fun h' ↦ absurd rfl h'
    rw [h s.degree hne] at hcoeff; simp at hcoeff; exact hs hcoeff.symm
/-- For `f ≠ 0`, `f` is homogeneous of degree `d` iff its `d`-th homogeneous component is nonzero
and all other homogeneous components vanish. -/
theorem isHomogeneous_iff_homogeneousComponent_ne_zero_and_forall_ne
    {f : MvPolynomial σ R} (hf : f ≠ 0) (d : ℕ) :
    f.IsHomogeneous d ↔
      f.homogeneousComponent d ≠ 0 ∧ ∀ m ≠ d, f.homogeneousComponent m = 0 := by
  rw [isHomogeneous_iff_forall_ne_homogeneousComponent_eq_zero]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  have hhd := (isHomogeneous_iff_forall_ne_homogeneousComponent_eq_zero f d).2 h
  rwa [homogeneousComponent_eq_self hhd]
/-- A nonzero polynomial is homogeneous (of some degree) if and only if it has a unique nonzero
homogeneous component. -/
theorem exists_isHomogeneous_iff_existsUnique_homogeneousComponent_ne_zero
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    (∃ d, f.IsHomogeneous d) ↔ ∃! d, f.homogeneousComponent d ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, by dsimp only; rwa [homogeneousComponent_eq_self hd], fun m hm ↦ ?_⟩
    by_contra hne
    exact hm ((isHomogeneous_iff_forall_ne_homogeneousComponent_eq_zero f d).1 hd m hne)
  · rintro ⟨d, _, huniq⟩
    refine ⟨d, (isHomogeneous_iff_forall_ne_homogeneousComponent_eq_zero f d).2 fun m hm ↦ ?_⟩
    by_contra hne; exact hm (huniq m hne)
/-- The total degree of the leading exponent `m.degree f` is at most `f.totalDegree`. -/
theorem degree_degree_le_totalDegree (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    (m.degree f).degree ≤ f.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rw [Finsupp.degree_apply]; exact le_totalDegree (m.degree_mem_support hf)
/-- Every nonzero polynomial `f` that is homogeneous of degree `d` has total degree `d`. -/
theorem totalDegree_eq_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) : f.totalDegree = d :=
  hf.totalDegree hf0
/-- The leading exponent `m.degree f` of a nonzero polynomial homogeneous of degree `d` has total
degree `d`. -/
private theorem degree_degree_eq_of_isHomogeneous (m : MonomialOrder σ) {f : MvPolynomial σ R}
    {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) : (m.degree f).degree = d := by
  rw [finsupp_degree_eq_weight_one]; exact hf (m.coeff_degree_ne_zero_iff.2 hf0)
/-- For any monomial order `m` and any homogeneous polynomial `f` (including `f = 0`), the total
degree of the leading exponent `m.degree f` equals `f.totalDegree`. -/
theorem degree_degree_eq_totalDegree_of_isHomogeneous (m : MonomialOrder σ)
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    (m.degree f).degree = f.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  rw [degree_degree_eq_of_isHomogeneous m hf hf0, hf.totalDegree hf0]

end HomogeneousComponents

/-! ### 2. Leading monomial, leading coefficient, leading term, and initial ideal -/

section LeadingMonomialAndInitialIdeal

variable {σ R : Type*} [CommSemiring R]

/-- The monic leading monomial polynomial $\mathrm{LM}(f)$ of `f` with respect to a monomial order
`m`, guarded at `f = 0` so that `leadingMonomial m 0 = 0` and
`leadingMonomial m f = monomial (m.degree f) 1` for `f ≠ 0`. -/
noncomputable def leadingMonomial (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    MvPolynomial σ R :=
  @ite _ (f = 0) (Classical.propDecidable _) 0 (monomial (m.degree f) 1)
theorem leadingMonomial_def (m : MonomialOrder σ) (f : MvPolynomial σ R) [Decidable (f = 0)] :
    leadingMonomial m f = if f = 0 then 0 else monomial (m.degree f) 1 := by
  unfold leadingMonomial; split_ifs <;> rfl
@[simp, grind =]
theorem leadingMonomial_zero (m : MonomialOrder σ) :
    leadingMonomial m (0 : MvPolynomial σ R) = 0 := by
  classical simp [leadingMonomial_def]
theorem leadingMonomial_of_ne_zero (m : MonomialOrder σ) {f : MvPolynomial σ R} (hf : f ≠ 0) :
    leadingMonomial m f = monomial (m.degree f) 1 := by
  classical simp [leadingMonomial_def, hf]
@[simp, grind =]
theorem leadingMonomial_eq_zero_iff [Nontrivial R] (m : MonomialOrder σ)
    {f : MvPolynomial σ R} : leadingMonomial m f = 0 ↔ f = 0 := by
  classical by_cases hf : f = 0 <;> simp [leadingMonomial_def, hf]
theorem leadingMonomial_ne_zero_iff [Nontrivial R] (m : MonomialOrder σ)
    {f : MvPolynomial σ R} : leadingMonomial m f ≠ 0 ↔ f ≠ 0 :=
  (leadingMonomial_eq_zero_iff m).not
theorem support_leadingMonomial_of_ne_zero [Nontrivial R] (m : MonomialOrder σ)
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    (leadingMonomial m f).support = {m.degree f} := by
  classical simp [leadingMonomial_of_ne_zero m hf, support_monomial]
@[simp, grind =]
theorem degree_leadingMonomial (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    m.degree (leadingMonomial m f) = m.degree f := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim _ (0 : MvPolynomial σ R)]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp [leadingMonomial_of_ne_zero m hf, m.degree_monomial]
theorem degree_leadingMonomial_of_ne_zero (m : MonomialOrder σ) {f : MvPolynomial σ R}
    (_hf : f ≠ 0) : m.degree (leadingMonomial m f) = m.degree f :=
  degree_leadingMonomial m f
theorem monic_leadingMonomial_of_ne_zero (m : MonomialOrder σ) {f : MvPolynomial σ R}
    (hf : f ≠ 0) : m.Monic (leadingMonomial m f) := by
  rw [leadingMonomial_of_ne_zero m hf]; exact m.monic_monomial_one
/-- The leading term decomposes as $\mathrm{LT}(f) = \mathrm{LC}(f)\,\mathrm{LM}(f)$. -/
@[simp, grind =]
theorem C_leadingCoeff_mul_leadingMonomial (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    C (m.leadingCoeff f) * leadingMonomial m f = m.leadingTerm f := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rw [leadingMonomial_of_ne_zero m hf, m.C_mul_leadingCoeff_monomial_degree]
/-- The leading monomial of `f` is homogeneous of degree `(m.degree f).degree`. -/
theorem isHomogeneous_leadingMonomial (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    (leadingMonomial m f).IsHomogeneous (m.degree f).degree := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [leadingMonomial_zero]; exact isHomogeneous_zero σ R _
  · rw [leadingMonomial_of_ne_zero m hf]; exact isHomogeneous_monomial 1 rfl
end LeadingMonomialAndInitialIdeal

section InitialIdealField

variable {σ k : Type*} [Field k]

/-- Over a field, `leadingMonomial m f = C (m.leadingCoeff f)⁻¹ * m.leadingTerm f`. -/
theorem leadingMonomial_eq_C_inv_mul_leadingTerm (m : MonomialOrder σ) (f : MvPolynomial σ k) :
    leadingMonomial m f = C (m.leadingCoeff f)⁻¹ * m.leadingTerm f := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rw [leadingMonomial_of_ne_zero m hf, leadingTerm, C_mul_monomial,
    inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.2 hf)]
/-- Over a field, `leadingMonomial m f` equals `m.monicNormalize (m.leadingTerm f)`. -/
theorem leadingMonomial_eq_monicNormalize_leadingTerm (m : MonomialOrder σ)
    (f : MvPolynomial σ k) :
    leadingMonomial m f = m.monicNormalize (m.leadingTerm f) := by
  rw [m.monicNormalize_def, leadingCoeff_leadingTerm, leadingMonomial_eq_C_inv_mul_leadingTerm]
/-- Over a field, the ideal generated by the leading monomials of `S` equals the ideal generated by
the leading terms of `S`. -/
theorem span_image_leadingMonomial_eq_span_image_leadingTerm (m : MonomialOrder σ)
    (S : Set (MvPolynomial σ k)) :
    Ideal.span (leadingMonomial m '' S) = Ideal.span (m.leadingTerm '' S) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨f, hf, rfl⟩; rw [leadingMonomial_eq_C_inv_mul_leadingTerm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩; rw [← C_leadingCoeff_mul_leadingMonomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
/-- Over a field, the canonical initial ideal `m.initialIdeal I` coincides with
$\langle \mathrm{LM}(f) \mid f \in I \rangle$. -/
theorem initialIdeal_eq_span_leadingMonomial (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) :
    m.initialIdeal I = Ideal.span (leadingMonomial m '' (I : Set (MvPolynomial σ k))) := by
  rw [m.initialIdeal_def, span_image_leadingMonomial_eq_span_image_leadingTerm]
/-- Over a field, the leading monomial of any member of `I` lies in `m.initialIdeal I`. -/
theorem leadingMonomial_mem_initialIdeal (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    {f : MvPolynomial σ k} (hf : f ∈ I) : leadingMonomial m f ∈ m.initialIdeal I := by
  rw [initialIdeal_eq_span_leadingMonomial]; exact Ideal.subset_span ⟨f, hf, rfl⟩

end InitialIdealField

/-! ### 3. Gröbner basis definition via initial ideals -/

section PaperGroebnerBasisField

variable {σ k : Type*} [Field k]

/-- A set of polynomials `F` over a field `k` is a Gröbner basis for a fixed monomial order `m`
if $\langle \mathrm{LM}(f) \mid f \in F \rangle = \mathrm{in}(\langle F \rangle)$. -/
def IsPaperGroebnerBasis (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) : Prop :=
  Ideal.span (leadingMonomial m '' F) = m.initialIdeal (Ideal.span F)
theorem isPaperGroebnerBasis_def (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F =
      (Ideal.span (leadingMonomial m '' F) = m.initialIdeal (Ideal.span F)) := by
  unfold IsPaperGroebnerBasis; rfl
@[simp, grind =]
theorem isPaperGroebnerBasis_iff (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔
      Ideal.span (leadingMonomial m '' F) = m.initialIdeal (Ideal.span F) := by
  rw [isPaperGroebnerBasis_def]
/-- The ideal generated by `leadingMonomial m '' F` is contained in `m.initialIdeal (span F)`. -/
theorem span_leadingMonomial_le_initialIdeal_span (m : MonomialOrder σ)
    (F : Set (MvPolynomial σ k)) :
    Ideal.span (leadingMonomial m '' F) ≤ m.initialIdeal (Ideal.span F) := by
  rw [initialIdeal_eq_span_leadingMonomial]
  exact Ideal.span_mono (Set.image_mono Ideal.subset_span)
/-- `IsPaperGroebnerBasis m F` holds iff `m.initialIdeal (Ideal.span F)` is contained in the ideal
generated by `leadingMonomial m '' F`. -/
theorem isPaperGroebnerBasis_iff_initialIdeal_le (m : MonomialOrder σ)
    (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔
      m.initialIdeal (Ideal.span F) ≤ Ideal.span (leadingMonomial m '' F) :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (span_leadingMonomial_le_initialIdeal_span m F) h⟩
theorem isPaperGroebnerBasis_empty (m : MonomialOrder σ) :
    IsPaperGroebnerBasis m (∅ : Set (MvPolynomial σ k)) := by simp [IsPaperGroebnerBasis]
/-- Over a field, `IsPaperGroebnerBasis m F` is equivalent to
`m.IsGroebnerBasis F (Ideal.span F)`. -/
theorem isPaperGroebnerBasis_iff_isGroebnerBasis (m : MonomialOrder σ)
    (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔ m.IsGroebnerBasis F (Ideal.span F) := by
  rw [isPaperGroebnerBasis_iff, m.initialIdeal_def,
    span_image_leadingMonomial_eq_span_image_leadingTerm, isGroebnerBasis_iff, eq_comm]
  exact ⟨fun h ↦ ⟨Ideal.subset_span, h⟩, And.right⟩

end PaperGroebnerBasisField

/-! ### 4. Least common multiples of leading monomials and field-normalized S-polynomials -/

section LeadingLcm

variable {σ R : Type*} [CommSemiring R]

/-- The least common multiple exponent $\mathrm{L}(F) = \mathrm{lcm}(\mathrm{LM}(f), f \in F)$ of
the leading monomials of a finite set of polynomials `F`. -/
noncomputable def leadingLcm (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R)) : σ →₀ ℕ :=
  F.sup m.degree
/-- The least common multiple exponent $\mathrm{L}(f, g) = \mathrm{lcm}(\mathrm{LM}(f),
\mathrm{LM}(g))$ of the leading monomials of two polynomials `f` and `g`. -/
noncomputable def pairLcm (m : MonomialOrder σ) (f g : MvPolynomial σ R) : σ →₀ ℕ :=
  m.degree f ⊔ m.degree g
/-- The least common multiple exponent $\mathrm{L}(f, g, h) = \mathrm{lcm}(\mathrm{LM}(f),
\mathrm{LM}(g), \mathrm{LM}(h))$ of the leading monomials of three polynomials `f`, `g`, and `h`. -/
noncomputable def tripleLcm (m : MonomialOrder σ) (f g h : MvPolynomial σ R) : σ →₀ ℕ :=
  m.degree f ⊔ m.degree g ⊔ m.degree h
theorem leadingLcm_def (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R)) :
    leadingLcm m F = F.sup m.degree := by unfold leadingLcm; rfl
theorem pairLcm_def (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    pairLcm m f g = m.degree f ⊔ m.degree g := by unfold pairLcm; rfl
theorem tripleLcm_def (m : MonomialOrder σ) (f g h : MvPolynomial σ R) :
    tripleLcm m f g h = m.degree f ⊔ m.degree g ⊔ m.degree h := by unfold tripleLcm; rfl
@[simp, grind =]
theorem leadingLcm_empty (m : MonomialOrder σ) :
    leadingLcm m (∅ : Finset (MvPolynomial σ R)) = 0 := Finset.sup_empty
@[simp, grind =]
theorem leadingLcm_singleton (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    leadingLcm m ({f} : Finset (MvPolynomial σ R)) = m.degree f := Finset.sup_singleton
theorem leadingLcm_insert [DecidableEq (MvPolynomial σ R)] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) (F : Finset (MvPolynomial σ R)) :
    leadingLcm m (insert f F) = m.degree f ⊔ leadingLcm m F := Finset.sup_insert
theorem leadingLcm_union [DecidableEq (MvPolynomial σ R)] (m : MonomialOrder σ)
    (F₁ F₂ : Finset (MvPolynomial σ R)) :
    leadingLcm m (F₁ ∪ F₂) = leadingLcm m F₁ ⊔ leadingLcm m F₂ := Finset.sup_union
theorem degree_le_leadingLcm (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)}
    {f : MvPolynomial σ R} (hf : f ∈ F) : m.degree f ≤ leadingLcm m F := Finset.le_sup hf
@[simp]
theorem degree_le_pairLcm_left (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    m.degree f ≤ pairLcm m f g := le_sup_left
@[simp]
theorem degree_le_pairLcm_right (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    m.degree g ≤ pairLcm m f g := le_sup_right
theorem pairLcm_comm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    pairLcm m f g = pairLcm m g f := sup_comm _ _
@[simp, grind =]
theorem pairLcm_self (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    pairLcm m f f = m.degree f := sup_idem _
@[simp, grind =]
theorem pairLcm_zero_left (m : MonomialOrder σ) (g : MvPolynomial σ R) :
    pairLcm m 0 g = m.degree g := by simp [pairLcm_def]
@[simp, grind =]
theorem pairLcm_zero_right (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    pairLcm m f 0 = m.degree f := by simp [pairLcm_def]
theorem leadingLcm_pair [DecidableEq (MvPolynomial σ R)] (m : MonomialOrder σ)
    (f g : MvPolynomial σ R) :
    leadingLcm m ({f, g} : Finset (MvPolynomial σ R)) = pairLcm m f g := by
  rw [leadingLcm_insert, leadingLcm_singleton, pairLcm_def]
theorem leadingLcm_triple [DecidableEq (MvPolynomial σ R)] (m : MonomialOrder σ)
    (f g h : MvPolynomial σ R) :
    leadingLcm m ({f, g, h} : Finset (MvPolynomial σ R)) = tripleLcm m f g h := by
  rw [leadingLcm_insert, leadingLcm_pair, tripleLcm_def, pairLcm_def, sup_assoc]
theorem tripleLcm_eq_pairLcm_sup_degree (m : MonomialOrder σ) (f g h : MvPolynomial σ R) :
    tripleLcm m f g h = pairLcm m f g ⊔ m.degree h := by
  rw [tripleLcm_def, pairLcm_def]
@[simp]
theorem pairLcm_le_tripleLcm_left (m : MonomialOrder σ) (f g h : MvPolynomial σ R) :
    pairLcm m f g ≤ tripleLcm m f g h := le_sup_left
@[simp]
theorem degree_le_tripleLcm_right (m : MonomialOrder σ) (f g h : MvPolynomial σ R) :
    m.degree h ≤ tripleLcm m f g h := le_sup_right
/-- $\mathrm{L}(f, g, h) = \mathrm{L}(f, g)$ iff $\mathrm{LM}(h)$ divides $\mathrm{L}(f, g)$. -/
theorem tripleLcm_eq_pairLcm_iff (m : MonomialOrder σ) (f g h : MvPolynomial σ R) :
    tripleLcm m f g h = pairLcm m f g ↔ m.degree h ≤ pairLcm m f g := sup_eq_left
/-- $\mathrm{L}(f, g) = \mathrm{deg}(f) + \mathrm{deg}(g)$ iff the leading monomials of `f` and `g`
have disjoint variable supports (i.e., are coprime). -/
theorem pairLcm_eq_add_iff_disjoint_support (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    pairLcm m f g = m.degree f + m.degree g ↔
      Disjoint (m.degree f).support (m.degree g).support := by
  refine ⟨fun h ↦ Finset.disjoint_left.2 fun i hfi hgi ↦ ?_, fun hdisj ↦ ?_⟩
  · have hi := congrArg (fun d : σ →₀ ℕ ↦ d i) h
    simp only [pairLcm_def, Finsupp.sup_apply, Finsupp.add_apply] at hi
    have hfi0 : 0 < m.degree f i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hfi)
    have hgi0 : 0 < m.degree g i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hgi)
    omega
  · ext i; simp only [pairLcm_def, Finsupp.sup_apply, Finsupp.add_apply]
    by_cases hfi : i ∈ (m.degree f).support
    · simp [Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hfi)]
    · simp [Finsupp.notMem_support_iff.1 hfi]

end LeadingLcm

section FieldSPolynomial

variable {σ k : Type*} [Field k]

/-- The field-normalized S-polynomial
$\mathrm{S}(f, g) = \frac{\mathrm{L}(f, g)}{\mathrm{LT}(f)} f -
  \frac{\mathrm{L}(f, g)}{\mathrm{LT}(g)} g$ over a field `k`, guarded when `f = 0` or `g = 0`. -/
noncomputable def fieldSPolynomial (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    MvPolynomial σ k :=
  @ite _ (f = 0 ∨ g = 0) (Classical.propDecidable _) 0
    (monomial (pairLcm m f g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
      monomial (pairLcm m f g - m.degree g) (m.leadingCoeff g)⁻¹ * g)
theorem fieldSPolynomial_def (m : MonomialOrder σ) (f g : MvPolynomial σ k)
    [Decidable (f = 0 ∨ g = 0)] :
    fieldSPolynomial m f g =
      if f = 0 ∨ g = 0 then 0
      else
        monomial (pairLcm m f g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
          monomial (pairLcm m f g - m.degree g) (m.leadingCoeff g)⁻¹ * g := by
  unfold fieldSPolynomial; split_ifs <;> rfl
theorem fieldSPolynomial_of_ne_zero (m : MonomialOrder σ) {f g : MvPolynomial σ k}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    fieldSPolynomial m f g =
      monomial (pairLcm m f g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
        monomial (pairLcm m f g - m.degree g) (m.leadingCoeff g)⁻¹ * g := by
  classical simp [fieldSPolynomial_def, hf, hg]
@[simp, grind =]
theorem fieldSPolynomial_zero_left (m : MonomialOrder σ) (g : MvPolynomial σ k) :
    fieldSPolynomial m 0 g = 0 := by classical simp [fieldSPolynomial_def]
@[simp, grind =]
theorem fieldSPolynomial_zero_right (m : MonomialOrder σ) (f : MvPolynomial σ k) :
    fieldSPolynomial m f 0 = 0 := by classical simp [fieldSPolynomial_def]
@[simp, grind =]
theorem fieldSPolynomial_self (m : MonomialOrder σ) (f : MvPolynomial σ k) :
    fieldSPolynomial m f f = 0 := by classical simp [fieldSPolynomial_def]
theorem fieldSPolynomial_antisymm (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    fieldSPolynomial m f g = -fieldSPolynomial m g f := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  rw [fieldSPolynomial_of_ne_zero m hf hg, fieldSPolynomial_of_ne_zero m hg hf,
    pairLcm_comm m g f, neg_sub]
/-- **Unconditional scalar bridge from `m.sPolynomial` to `fieldSPolynomial`.** For all `f, g`,
`fieldSPolynomial m f g = C (m.leadingCoeff f * m.leadingCoeff g)⁻¹ * m.sPolynomial f g`. -/
theorem fieldSPolynomial_eq_C_inv_mul_sPolynomial (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) :
    fieldSPolynomial m f g =
      C (m.leadingCoeff f * m.leadingCoeff g)⁻¹ * m.sPolynomial f g := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  have hcf : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hf
  have hcg : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hg
  rw [fieldSPolynomial_of_ne_zero m hf hg, m.sPolynomial_def, ← pairLcm_def, mul_sub,
    ← mul_assoc, ← mul_assoc, C_mul_monomial, C_mul_monomial, mul_inv,
    mul_assoc (m.leadingCoeff f)⁻¹, inv_mul_cancel₀ hcg, mul_one,
    mul_right_comm (m.leadingCoeff f)⁻¹, inv_mul_cancel₀ hcf, one_mul]
/-- **Unconditional scalar bridge from `fieldSPolynomial` to `m.sPolynomial`.** For all `f, g`,
`m.sPolynomial f g = C (m.leadingCoeff f * m.leadingCoeff g) * fieldSPolynomial m f g`. -/
theorem sPolynomial_eq_C_mul_fieldSPolynomial (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) :
    m.sPolynomial f g =
      C (m.leadingCoeff f * m.leadingCoeff g) * fieldSPolynomial m f g := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  have hcfg : m.leadingCoeff f * m.leadingCoeff g ≠ 0 :=
    mul_ne_zero (m.leadingCoeff_ne_zero_iff.2 hf) (m.leadingCoeff_ne_zero_iff.2 hg)
  rw [fieldSPolynomial_eq_C_inv_mul_sPolynomial, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hcfg, C_1, one_mul]
private theorem support_C_mul_of_ne_zero {c : k} (hc : c ≠ 0) (p : MvPolynomial σ k) :
    (C c * p).support = p.support := by ext d; simp [mem_support_iff, coeff_C_mul, hc]
/-- The support of `fieldSPolynomial m f g` coincides with the support of `m.sPolynomial f g`. -/
@[simp, grind =]
theorem support_fieldSPolynomial (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    (fieldSPolynomial m f g).support = (m.sPolynomial f g).support := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  have hcfg : (m.leadingCoeff f * m.leadingCoeff g)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (m.leadingCoeff_ne_zero_iff.2 hf) (m.leadingCoeff_ne_zero_iff.2 hg))
  rw [fieldSPolynomial_eq_C_inv_mul_sPolynomial, support_C_mul_of_ne_zero hcfg]
/-- The field-normalized S-polynomial vanishes if and only if `m.sPolynomial f g` vanishes. -/
@[simp, grind =]
theorem fieldSPolynomial_eq_zero_iff (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    fieldSPolynomial m f g = 0 ↔ m.sPolynomial f g = 0 := by
  rw [← support_eq_empty, ← support_eq_empty, support_fieldSPolynomial]
/-- The leading exponent of `fieldSPolynomial m f g` equals that of `m.sPolynomial f g`. -/
@[simp, grind =]
theorem degree_fieldSPolynomial (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    m.degree (fieldSPolynomial m f g) = m.degree (m.sPolynomial f g) := by
  simp only [MonomialOrder.degree, support_fieldSPolynomial]
/-- The `WithBot` degree of `fieldSPolynomial m f g` equals that of `m.sPolynomial f g`. -/
@[simp, grind =]
theorem withBotDegree_fieldSPolynomial (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    m.withBotDegree (fieldSPolynomial m f g) = m.withBotDegree (m.sPolynomial f g) := by
  simp only [MonomialOrder.withBotDegree, support_fieldSPolynomial]
/-- The total degree of `fieldSPolynomial m f g` equals that of `m.sPolynomial f g`. -/
@[simp, grind =]
theorem totalDegree_fieldSPolynomial (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    (fieldSPolynomial m f g).totalDegree = (m.sPolynomial f g).totalDegree := by
  simp only [MvPolynomial.totalDegree, support_fieldSPolynomial]
/-- The coefficient of `pairLcm m f g` in `fieldSPolynomial m f g` vanishes. -/
@[simp, grind =]
theorem coeff_fieldSPolynomial_pairLcm_eq_zero (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) :
    (fieldSPolynomial m f g).coeff (pairLcm m f g) = 0 := by
  rw [fieldSPolynomial_eq_C_inv_mul_sPolynomial, coeff_C_mul, pairLcm_def,
    m.coeff_sPolynomial_sup_eq_zero, mul_zero]
/-- If `f` and `g` are homogeneous polynomials, then `m.sPolynomial f g` is homogeneous of degree
`(pairLcm m f g).degree`. -/
theorem isHomogeneous_sPolynomial {R : Type*} [CommRing R] (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} {df dg : ℕ}
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    (m.sPolynomial f g).IsHomogeneous (pairLcm m f g).degree := by
  rcases eq_or_ne f 0 with rfl | hf0; · simpa using isHomogeneous_zero σ R _
  rcases eq_or_ne g 0 with rfl | hg0; · simpa using isHomogeneous_zero σ R _
  have hdf : (m.degree f).degree = df := degree_degree_eq_of_isHomogeneous m hf hf0
  have hdg : (m.degree g).degree = dg := degree_degree_eq_of_isHomogeneous m hg hg0
  have hdeg_f : (pairLcm m f g - m.degree f).degree + df = (pairLcm m f g).degree := by
    rw [← hdf, ← map_add, tsub_add_cancel_of_le (degree_le_pairLcm_left m f g)]
  have hdeg_g : (pairLcm m f g - m.degree g).degree + dg = (pairLcm m f g).degree := by
    rw [← hdg, ← map_add, tsub_add_cancel_of_le (degree_le_pairLcm_right m f g)]
  rw [m.sPolynomial_def, ← pairLcm_def]
  refine IsHomogeneous.sub ?_ ?_
  · rw [← hdeg_f]; exact (isHomogeneous_monomial (m.leadingCoeff g) rfl).mul hf
  · rw [← hdeg_g]; exact (isHomogeneous_monomial (m.leadingCoeff f) rfl).mul hg
/-- If `f` and `g` are homogeneous polynomials over a field `k`, then `fieldSPolynomial m f g` is
homogeneous of degree `(pairLcm m f g).degree`. -/
theorem isHomogeneous_fieldSPolynomial (m : MonomialOrder σ)
    {f g : MvPolynomial σ k} {df dg : ℕ}
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    (fieldSPolynomial m f g).IsHomogeneous (pairLcm m f g).degree := by
  rw [fieldSPolynomial_eq_C_inv_mul_sPolynomial]
  exact (isHomogeneous_sPolynomial m hf hg).C_mul _
/-- Scaling a polynomial by a constant `C c` preserves having remainder `0` modulo `F`. -/
theorem IsRemainder.zero_C_mul (m : MonomialOrder σ) {p : MvPolynomial σ k}
    {F : Set (MvPolynomial σ k)} (c : k) (h : m.IsRemainder p F 0) :
    m.IsRemainder (C c * p) F 0 := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  obtain ⟨q, hpq, hdeg⟩ := h.exists_linearCombination; rw [add_zero] at hpq
  refine isRemainder_iff.2 ⟨⟨c • q, ?_, fun b ↦ ?_⟩, by simp⟩
  · rw [add_zero, LinearMap.map_smul_of_tower, smul_eq_C_mul, hpq]
  · have hdeg_p : m.withBotDegree (C c * p) = m.withBotDegree p := by
      simp only [MonomialOrder.withBotDegree, support_C_mul_of_ne_zero hc p]
    have hdeg_qb : m.withBotDegree ((c • q) b) = m.withBotDegree (q b) := by
      have hsupp_qb : ((c • q) b).support = (q b).support := by
        rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_C_mul]
        exact support_C_mul_of_ne_zero hc (q b)
      simp only [MonomialOrder.withBotDegree, hsupp_qb]
    rw [hdeg_p, hdeg_qb]; exact hdeg b
/-- Over a field, multiplying by a nonzero constant `C c` preserves `m.IsRemainder _ F 0`. -/
theorem isRemainder_C_mul_zero_iff (m : MonomialOrder σ) {p : MvPolynomial σ k}
    {F : Set (MvPolynomial σ k)} {c : k} (hc : c ≠ 0) :
    m.IsRemainder (C c * p) F 0 ↔ m.IsRemainder p F 0 := by
  refine ⟨fun h ↦ ?_, IsRemainder.zero_C_mul m c⟩
  have h' := IsRemainder.zero_C_mul m c⁻¹ h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h'
/-- Over a field, `fieldSPolynomial m f g` has remainder `0` modulo `F` if and only if
`m.sPolynomial f g` has remainder `0` modulo `F`. -/
@[simp, grind =]
theorem isRemainder_fieldSPolynomial_zero_iff (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) (F : Set (MvPolynomial σ k)) :
    m.IsRemainder (fieldSPolynomial m f g) F 0 ↔ m.IsRemainder (m.sPolynomial f g) F 0 := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  have hcfg : (m.leadingCoeff f * m.leadingCoeff g)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (m.leadingCoeff_ne_zero_iff.2 hf) (m.leadingCoeff_ne_zero_iff.2 hg))
  rw [fieldSPolynomial_eq_C_inv_mul_sPolynomial, isRemainder_C_mul_zero_iff m hcfg]
/-- Swapping the arguments of `fieldSPolynomial` preserves having remainder `0` modulo `F`. -/
theorem isRemainder_fieldSPolynomial_zero_comm (m : MonomialOrder σ)
    (f g : MvPolynomial σ k) (F : Set (MvPolynomial σ k)) :
    m.IsRemainder (fieldSPolynomial m f g) F 0 ↔ m.IsRemainder (fieldSPolynomial m g f) F 0 := by
  rw [isRemainder_fieldSPolynomial_zero_iff, isRemainder_fieldSPolynomial_zero_iff,
    m.isRemainder_sPolynomial_zero_comm]

end FieldSPolynomial

/-! ### 5. Reduced polynomials, Buchberger's criterion, and the normal-strategy inequality -/

section ReducedAndNormalInequality

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `f` is reduced with respect to a set `F` for a monomial order `m` if no monomial
in `f.support` is divisible by the leading monomial of any nonzero `b ∈ F`. -/
def IsReducedMod (m : MonomialOrder σ) (f : MvPolynomial σ R)
    (F : Set (MvPolynomial σ R)) : Prop :=
  ∀ c ∈ f.support, ∀ b ∈ F, b ≠ 0 → ¬ m.degree b ≤ c
theorem isReducedMod_def (m : MonomialOrder σ) (f : MvPolynomial σ R)
    (F : Set (MvPolynomial σ R)) :
    IsReducedMod m f F = (∀ c ∈ f.support, ∀ b ∈ F, b ≠ 0 → ¬ m.degree b ≤ c) := by
  unfold IsReducedMod; rfl
/-- A polynomial `f` is reduced modulo `F` iff `f` is a remainder of itself modulo `F`. -/
@[grind =]
theorem isReducedMod_iff_isRemainder_self (m : MonomialOrder σ) (f : MvPolynomial σ R)
    (F : Set (MvPolynomial σ R)) :
    IsReducedMod m f F ↔ m.IsRemainder f F f := m.isRemainder_self_iff.symm
/-- Every remainder `g` of a polynomial `f` on division by `F` is reduced with respect to `F`. -/
theorem IsRemainder.isReducedMod {m : MonomialOrder σ} {f g : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (h : m.IsRemainder f F g) :
    IsReducedMod m g F := (m.isRemainder_iff.1 h).2
@[simp]
theorem isReducedMod_zero (m : MonomialOrder σ) (F : Set (MvPolynomial σ R)) :
    IsReducedMod m (0 : MvPolynomial σ R) F := by simp [IsReducedMod]
@[simp]
theorem isReducedMod_empty (m : MonomialOrder σ) (f : MvPolynomial σ R) :
    IsReducedMod m f (∅ : Set (MvPolynomial σ R)) := by simp [IsReducedMod]
theorem IsReducedMod.antitone {m : MonomialOrder σ} {f : MvPolynomial σ R}
    {F G : Set (MvPolynomial σ R)} (h : IsReducedMod m f G) (hFG : F ⊆ G) :
    IsReducedMod m f F := fun c hc b hb ↦ h c hc b (hFG hb)
/-- **Remainder `WithBot`-degree bound.** If `r` is a remainder of `h` on division by `F`, then
$\mathrm{deg}_{\bot}(r) \preceq \mathrm{deg}_{\bot}(h)$. -/
theorem withBotDegree_le_of_isRemainder {m : MonomialOrder σ} {h r : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (hr : m.IsRemainder h F r) :
    m.withBotDegree r ≼'[m] m.withBotDegree h := by
  obtain ⟨g, hfg, hdeg⟩ := hr.exists_linearCombination
  set p := Finsupp.linearCombination _ (fun b : F ↦ (b : MvPolynomial σ R)) g
  have hp_le : m.toWithBotSyn (m.withBotDegree p) ≤ m.toWithBotSyn (m.withBotDegree h) := by
    dsimp only [p]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine m.withBotDegree_sum_le.trans (Finset.sup_le fun b _ ↦ ?_)
    rw [smul_eq_mul]
    exact (m.toWithBotSyn_withBotDegree_mul_le _ _).trans ((add_comm _ _).trans_le (hdeg b))
  by_contra! hlt
  have hadd : m.withBotDegree h = m.withBotDegree r := by
    rw [hfg, m.withBotDegree_add_of_right_lt (hp_le.trans_lt hlt)]
  exact hlt.ne (congrArg m.toWithBotSyn hadd)
/-- **Remainder leading-monomial bound.** If `r` is a remainder of `h` on division by `F`, then
$\mathrm{LM}(r) \preceq \mathrm{LM}(h)$. -/
theorem degree_le_of_isRemainder {m : MonomialOrder σ} {h r : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (hr : m.IsRemainder h F r) :
    m.degree r ≼[m] m.degree h :=
  ((m.withBotDegree_le_withBotDegree_iff r h).1 (withBotDegree_le_of_isRemainder hr)).1

end ReducedAndNormalInequality

section BuchbergerAndNormalInequalityRing

variable {σ R : Type*} [CommRing R]

/-- The leading exponent of `m.sPolynomial f g` is at most `pairLcm m f g`. -/
theorem degree_sPolynomial_le_pairLcm (m : MonomialOrder σ) (f g : MvPolynomial σ R) :
    m.degree (m.sPolynomial f g) ≼[m] pairLcm m f g := m.degree_sPolynomial_le f g
/-- When `m.sPolynomial f g ≠ 0`, its leading exponent is strictly below `pairLcm m f g`. -/
theorem degree_sPolynomial_lt_pairLcm (m : MonomialOrder σ) {f g : MvPolynomial σ R}
    (h : m.sPolynomial f g ≠ 0) :
    m.degree (m.sPolynomial f g) ≺[m] pairLcm m f g := m.degree_sPolynomial_lt_sup_degree h
/-- **Normal-strategy leading-monomial inequality chain for `m.sPolynomial`.** For any remainder
`r` of `m.sPolynomial f g` modulo `F`,
$\mathrm{LM}(r) \preceq \mathrm{LM}(\mathrm{S}(f, g)) \preceq \mathrm{L}(f, g)$. -/
theorem normal_inequality_sPolynomial (m : MonomialOrder σ) {f g r : MvPolynomial σ R}
    {F : Set (MvPolynomial σ R)} (h : m.IsRemainder (m.sPolynomial f g) F r) :
    m.degree r ≼[m] m.degree (m.sPolynomial f g) ∧
      m.degree (m.sPolynomial f g) ≼[m] pairLcm m f g :=
  ⟨degree_le_of_isRemainder h, degree_sPolynomial_le_pairLcm m f g⟩
/-- The leading exponent of any remainder `r` of `m.sPolynomial f g` is at most `pairLcm m f g`. -/
theorem degree_remainder_sPolynomial_le_pairLcm (m : MonomialOrder σ)
    {f g r : MvPolynomial σ R} {F : Set (MvPolynomial σ R)}
    (h : m.IsRemainder (m.sPolynomial f g) F r) :
    m.degree r ≼[m] pairLcm m f g :=
  (degree_le_of_isRemainder h).trans (degree_sPolynomial_le_pairLcm m f g)

end BuchbergerAndNormalInequalityRing

section BuchbergerAndNormalInequalityField

variable {σ k : Type*} [Field k]

/-- **Buchberger's criterion for `m.IsGroebnerBasis` using `fieldSPolynomial` (all pairs).** -/
theorem isGroebnerBasis_span_iff_forall_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    m.IsGroebnerBasis F (Ideal.span F) ↔
      ∀ f ∈ F, ∀ g ∈ F, m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [m.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero
    (fun _ _ ↦ m.isUnit_leadingCoeff.2)]
  simp only [isRemainder_fieldSPolynomial_zero_iff]
/-- **Buchberger's criterion for `m.IsGroebnerBasis` using `fieldSPolynomial` (distinct pairs).** -/
theorem isGroebnerBasis_span_iff_forall_ne_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    m.IsGroebnerBasis F (Ideal.span F) ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [isGroebnerBasis_span_iff_forall_isRemainder_fieldSPolynomial_zero]
  refine ⟨fun h f hf g hg _ ↦ h f hf g hg, fun h f hf g hg ↦ ?_⟩
  rcases eq_or_ne f g with rfl | hne; · simp
  exact h f hf g hg hne
/-- **Buchberger's criterion for `IsPaperGroebnerBasis` (all pairs).** -/
theorem isPaperGroebnerBasis_iff_forall_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔
      ∀ f ∈ F, ∀ g ∈ F, m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [isPaperGroebnerBasis_iff_isGroebnerBasis,
    isGroebnerBasis_span_iff_forall_isRemainder_fieldSPolynomial_zero]
/-- **Buchberger's criterion for `IsPaperGroebnerBasis` (distinct pairs).** -/
theorem isPaperGroebnerBasis_iff_forall_ne_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Set (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m F ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g → m.IsRemainder (fieldSPolynomial m f g) F 0 := by
  rw [isPaperGroebnerBasis_iff_isGroebnerBasis,
    isGroebnerBasis_span_iff_forall_ne_isRemainder_fieldSPolynomial_zero]
/-- **Buchberger's criterion for a `Finset` of generators.** -/
theorem isPaperGroebnerBasis_coe_finset_iff_forall_ne_isRemainder_fieldSPolynomial_zero
    (m : MonomialOrder σ) (F : Finset (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m (F : Set (MvPolynomial σ k)) ↔
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        m.IsRemainder (fieldSPolynomial m f g) (F : Set (MvPolynomial σ k)) 0 :=
  isPaperGroebnerBasis_iff_forall_ne_isRemainder_fieldSPolynomial_zero m
    (F : Set (MvPolynomial σ k))
/-- **Buchberger's criterion for an indexed family $F = \{f_1, \dots, f_r\}$.** -/
theorem isPaperGroebnerBasis_range_iff_forall_ne_isRemainder_fieldSPolynomial_zero
    {ι : Type*} (m : MonomialOrder σ) (f : ι → MvPolynomial σ k) :
    IsPaperGroebnerBasis m (Set.range f) ↔
      ∀ i j : ι, i ≠ j →
        m.IsRemainder (fieldSPolynomial m (f i) (f j)) (Set.range f) 0 := by
  rw [isPaperGroebnerBasis_iff_forall_ne_isRemainder_fieldSPolynomial_zero]
  refine ⟨fun h i j _ ↦ ?_, fun h g₁ hg₁ g₂ hg₂ hne ↦ ?_⟩
  · rcases eq_or_ne (f i) (f j) with heq | hne; · simp [heq]
    exact h (f i) (Set.mem_range_self i) (f j) (Set.mem_range_self j) hne
  · obtain ⟨i, rfl⟩ := hg₁; obtain ⟨j, rfl⟩ := hg₂
    exact h i j fun hij ↦ hne (congrArg f hij)
/-- The leading exponent of `fieldSPolynomial m f g` is at most `pairLcm m f g`. -/
theorem degree_fieldSPolynomial_le_pairLcm (m : MonomialOrder σ) (f g : MvPolynomial σ k) :
    m.degree (fieldSPolynomial m f g) ≼[m] pairLcm m f g := by
  rw [degree_fieldSPolynomial]; exact degree_sPolynomial_le_pairLcm m f g
/-- When `fieldSPolynomial m f g ≠ 0`, its leading exponent is strictly below `pairLcm m f g`. -/
theorem degree_fieldSPolynomial_lt_pairLcm (m : MonomialOrder σ) {f g : MvPolynomial σ k}
    (h : fieldSPolynomial m f g ≠ 0) :
    m.degree (fieldSPolynomial m f g) ≺[m] pairLcm m f g := by
  rw [degree_fieldSPolynomial]
  exact degree_sPolynomial_lt_pairLcm m ((fieldSPolynomial_eq_zero_iff m f g).not.1 h)
/-- **Normal-strategy leading-monomial inequality chain for `fieldSPolynomial`.** For any remainder
`r` of `fieldSPolynomial m f g` on division by `F`,
$\mathrm{LM}(r) \preceq \mathrm{LM}(\mathrm{S}(f, g)) \preceq \mathrm{L}(f, g)$. -/
theorem normal_inequality_fieldSPolynomial (m : MonomialOrder σ) {f g r : MvPolynomial σ k}
    {F : Set (MvPolynomial σ k)} (h : m.IsRemainder (fieldSPolynomial m f g) F r) :
    m.degree r ≼[m] m.degree (fieldSPolynomial m f g) ∧
      m.degree (fieldSPolynomial m f g) ≼[m] pairLcm m f g :=
  ⟨degree_le_of_isRemainder h, degree_fieldSPolynomial_le_pairLcm m f g⟩
/-- The leading exponent of any remainder `r` of `fieldSPolynomial m f g` modulo `F` is at most
`pairLcm m f g`. -/
theorem degree_remainder_fieldSPolynomial_le_pairLcm (m : MonomialOrder σ)
    {f g r : MvPolynomial σ k} {F : Set (MvPolynomial σ k)}
    (h : m.IsRemainder (fieldSPolynomial m f g) F r) :
    m.degree r ≼[m] pairLcm m f g :=
  (degree_le_of_isRemainder h).trans (degree_fieldSPolynomial_le_pairLcm m f g)
/-- When `fieldSPolynomial m f g ≠ 0`, the leading exponent of any remainder `r` of
`fieldSPolynomial m f g` modulo `F` is strictly smaller than `pairLcm m f g`. -/
theorem degree_remainder_fieldSPolynomial_lt_pairLcm (m : MonomialOrder σ)
    {f g r : MvPolynomial σ k} {F : Set (MvPolynomial σ k)}
    (h : m.IsRemainder (fieldSPolynomial m f g) F r) (hne : fieldSPolynomial m f g ≠ 0) :
    m.degree r ≺[m] pairLcm m f g :=
  (degree_le_of_isRemainder h).trans_lt (degree_fieldSPolynomial_lt_pairLcm m hne)

end BuchbergerAndNormalInequalityField

/-! ### 6. Concrete non-vacuity and benchmark witnesses over $\mathbb{Q}[x_0, x_1]$ -/

section ConcreteWitnesses

/-- The coordinate variables $x_0, x_1 \in \mathbb{Q}[x_0, x_1]$ form a Gröbner basis in the sense
of `IsPaperGroebnerBasis` for any monomial order `m` on `Fin 2`. -/
theorem isPaperGroebnerBasis_pair_X (m : MonomialOrder (Fin 2)) :
    IsPaperGroebnerBasis m ({X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
  rw [isPaperGroebnerBasis_iff_isGroebnerBasis]
  exact (m.isMinimalGroebnerBasis_witness_pair_X).isGroebnerBasis
/-- The coordinate variables $x_0, x_1 \in \mathbb{Q}[x_0, x_1]$ are nonzero homogeneous
polynomials of degree `1`, each having a unique nonzero homogeneous component, with monic leading
monomials `X 0` and `X 1` and vanishing `fieldSPolynomial` remainder modulo `{X 0, X 1}`. -/
theorem preliminaries_benchmark_witness_pair_X (m : MonomialOrder (Fin 2)) :
    (∃! d : ℕ, (X 0 : MvPolynomial (Fin 2) ℚ).homogeneousComponent d ≠ 0) ∧
      leadingMonomial m (X 0 : MvPolynomial (Fin 2) ℚ) = X 0 ∧
      leadingMonomial m (X 1 : MvPolynomial (Fin 2) ℚ) = X 1 ∧
      pairLcm m (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) =
        Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      m.IsRemainder (fieldSPolynomial m (X 0 : MvPolynomial (Fin 2) ℚ) (X 1))
        ({X 0, X 1} : Set (MvPolynomial (Fin 2) ℚ)) 0 := by
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (exists_isHomogeneous_iff_existsUnique_homogeneousComponent_ne_zero hX0_ne).1
      ⟨1, isHomogeneous_X ℚ 0⟩
  · rw [leadingMonomial_of_ne_zero m hX0_ne, m.degree_X, X]
  · rw [leadingMonomial_of_ne_zero m hX1_ne, m.degree_X, X]
  · have hdisj : Disjoint (m.degree (X 0 : MvPolynomial (Fin 2) ℚ)).support
        (m.degree (X 1 : MvPolynomial (Fin 2) ℚ)).support := by
      rw [m.degree_X, m.degree_X, Finsupp.support_single 0 one_ne_zero,
        Finsupp.support_single 1 one_ne_zero, Finset.disjoint_singleton]
      decide
    rw [(pairLcm_eq_add_iff_disjoint_support m _ _).2 hdisj, m.degree_X, m.degree_X]
  · have hgb := isPaperGroebnerBasis_pair_X m
    exact (isPaperGroebnerBasis_iff_forall_isRemainder_fieldSPolynomial_zero m _).1 hgb
      (X 0) (by simp) (X 1) (by simp)

end ConcreteWitnesses

end Papers.arxiv_2606_07321
