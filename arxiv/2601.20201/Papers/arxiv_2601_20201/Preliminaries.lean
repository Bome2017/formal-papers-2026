module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.Defs
public import PaperLib.RingTheory.HabiroRing.QMultinomial
public import PaperLib.Combinatorics.Enumerative.RectangularPartition

/-!
# Generating Polynomials, Bounded Partitions, Multiplicity Sums, and MacMahon's Formula

Algebraic and combinatorial preliminaries for the inductive equidistribution proofs on
multipermutations in Lean with standard axioms:

1. **Generating polynomials and equidistribution criteria**:
   `uniGenPoly`, `bivGenPoly`, `IsMahonian`, `IsREulerMahonian`, coefficient characterizations,
   arbitrary commutative-semiring specialization equivalences, and fiberwise univariate bridges
   converting between bivariate generating-polynomial identities and fiberwise generating
   polynomials.
2. **Bounded partitions $\mathcal{P}(s, t)$, Gaussian $q$-binomial identity, and diagonal
   uniqueness**:
   `partWeight`, `boundedPartitions`, the bridge to `IsRectPartition`, the partition generating
   function $\sum_{\lambda \in \mathcal{P}(s, t)} q^{|\lambda|} = \binom{s + t}{s}_q$,
   cardinality specialization, the diagonal threshold predicate `PartDiagCond`, and uniqueness of
   the diagonal index $t$.
3. **Prefix and suffix multiplicity sums $\delta_\ell$ and $\gamma_g$**:
   `deltaSum`, `gammaSum`, `Fin.snoc` last-multiplicity invariance, disjointness bounds against
   `multSum`, sorted-word index threshold characterizations on `sortedWord (Fin.snoc k' b)`, and
   evaluations on uniform multisets $M = \{1^c, \dots, n^c\}$.
4. **MacMahon's inversion $q$-multinomial identity**:
   `sum_pow_inv_eq_qMultinom` proving $\sum_{w \in \mathfrak{S}_M} q^{\mathrm{inv}(w)} =
   \binom{m}{k_1, \dots, k_n}_q$ over any commutative semiring, together with the induced product
   cardinality identities for `multiPerms (Fin.snoc k' a)` and
   `multiPerms (initMults k) × boundedPartitions (lastMult k) (multSum (initMults k))`.

## Main declarations

- `Papers.arxiv_2601_20201.uniGenPoly`, `Papers.arxiv_2601_20201.bivGenPoly`,
  `Papers.arxiv_2601_20201.IsMahonian`, `Papers.arxiv_2601_20201.IsREulerMahonian`:
  univariate and bivariate generating polynomials over `multiPerms k` and the Mahonian and
  $r$-Euler-Mahonian predicates.
- `Papers.arxiv_2601_20201.card_filter_pair_eq_of_fiber_poly_eq`,
  `Papers.arxiv_2601_20201.fiber_poly_eq_of_bivGenPoly_eq`,
  `Papers.arxiv_2601_20201.bivGenPoly_eq_iff_fiber_poly_eq`: bidirectional bridge between
  bivariate equidistribution and fiberwise univariate polynomial equality.
- `Papers.arxiv_2601_20201.partWeight`, `Papers.arxiv_2601_20201.boundedPartitions`,
  `Papers.arxiv_2601_20201.sum_pow_partWeight_eq_qBinom`,
  `Papers.arxiv_2601_20201.PartDiagCond`, `Papers.arxiv_2601_20201.partDiagCond_unique`:
  bounded partitions $\mathcal{P}(s, t)$, Gaussian polynomial identity, and diagonal threshold
  uniqueness.
- `Papers.arxiv_2601_20201.deltaSum`, `Papers.arxiv_2601_20201.gammaSum`,
  `Papers.arxiv_2601_20201.getElem_sortedWord_le_iff`,
  `Papers.arxiv_2601_20201.getElem_sortedWord_snoc_lt_iff_lt_deltaSum`,
  `Papers.arxiv_2601_20201.getElem_sortedWord_snoc_gt_sub_iff`,
  `Papers.arxiv_2601_20201.deltaSum_add_gammaSum_const_eq_r`: prefix and suffix multiplicity
  sums, sorted-word index cutoffs, and uniform-multiset evaluations.
- `Papers.arxiv_2601_20201.sum_pow_inv_eq_qMultinom`,
  `Papers.arxiv_2601_20201.card_multiPerms_snoc`,
  `Papers.arxiv_2601_20201.card_multiPerms_initMults_mul_card_boundedPartitions`: MacMahon's
  inversion $q$-multinomial identity and multipermutation product cardinalities.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 1 (lines
221–265) and Section 2 (lines 548–695):
- Section 1, lines 221–224: `uniGenPoly`, `uniGenPoly_def`, `coeff_uniGenPoly`,
  `uniGenPoly_eq_iff_card_filter`, `sum_pow_eq_of_uniGenPoly_eq`, `IsMahonian`, `isMahonian_def`,
  `isMahonian_iff_card_filter`, `IsMahonian.sum_pow_eq`, `isMahonian_of_forall_sum_pow`,
  `isMahonian_iff_forall_sum_pow`.
- Section 1, lines 254–265 (Definition 1.1) and Section 2, lines 645–693:
  `bivGenPoly`, `bivGenPoly_def`, `coeff_coeff_bivGenPoly`, `bivGenPoly_eq_iff_card_filter`,
  `IsREulerMahonian`, `isREulerMahonian_def`, `isREulerMahonian_iff_card_filter`,
  `sum_pow_mul_pow_eq_of_card_filter_eq`, `card_filter_eq_of_forall_sum_pow_mul_pow_eq`,
  `card_filter_eq_iff_forall_sum_pow_mul_pow_eq`, `sum_pow_mul_pow_eq_of_bivGenPoly_eq`,
  `IsREulerMahonian.sum_pow_mul_pow_eq`, `isREulerMahonian_of_forall_sum_pow_mul_pow`,
  `card_filter_pair_eq_of_fiber_poly_eq`, `sum_pow_mul_pow_eq_of_fiber_poly_eq`,
  `bivGenPoly_eq_of_fiber_poly_eq`, `fiber_poly_eq_of_bivGenPoly_eq`,
  `bivGenPoly_eq_iff_fiber_poly_eq`.
- Section 2, lines 557–565 and lines 587–603: `partWeight`, `partWeight_def`, `partWeight_zero`,
  `partWeight_cons`,
  `instDecidableAntitoneFin`, `boundedPartitions`, `boundedPartitions_def`,
  `mem_boundedPartitions_iff`, `mem_boundedPartitions_iff_isRectPartition`,
  `sum_pow_partWeight_eq_qBinom`, `card_boundedPartitions`, `PartDiagCond`, `partDiagCond_def`,
  `partDiagCond_iff`, `PartDiagCond.le`, `PartDiagCond.thresh_le`, `PartDiagCond.le_thresh`,
  `instDecidablePartDiagCond`, `partDiagCond_unique`, `eq_iff_partDiagCond`.
- Section 2, lines 567–576 and 676–693: `deltaSum`, `deltaSum_def`, `deltaSum_zero_right`,
  `deltaSum_one`, `gammaSum`, `gammaSum_def`, `gammaSum_zero_right`, `gammaSum_one`,
  `deltaSum_snoc_of_le`, `deltaSum_snoc_eq`, `gammaSum_snoc`, `gammaSum_snoc_eq`,
  `gammaSum_snoc_le_multSum`, `deltaSum_add_gammaSum_snoc_le_multSum`,
  `getElem_sortedWord_le_iff`, `getElem_sortedWord_snoc_le_init_iff`,
  `getElem_sortedWord_snoc_eq_top_iff`, `getElem_sortedWord_snoc_lt_iff_lt_deltaSum`,
  `getElem_sortedWord_snoc_gt_sub_iff`, `deltaSum_const`, `gammaSum_const`,
  `deltaSum_add_gammaSum_const`, `deltaSum_add_gammaSum_const_eq_r`.
- Section 2, lines 579–585 and 604–635:
  `sum_pow_inv_eq_qMultinom`, `card_multiPerms_snoc`,
  `card_multiPerms_initMults_mul_card_boundedPartitions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Generating Polynomials, `IsMahonian`, `IsREulerMahonian`, and Fiberwise Bridges -/

section GeneratingPolynomials

private lemma coeff_sum_X_pow {α : Type*} (s : Finset α) (g : α → ℕ) (d : ℕ) :
    (∑ w ∈ s, (Polynomial.X : Polynomial ℤ) ^ g w).coeff d =
      ((s.filter fun w ↦ g w = d).card : ℤ) := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hcongr : (∑ w ∈ s, if d = g w then (1 : ℤ) else 0) =
      ∑ w ∈ s, if g w = d then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by simp [eq_comm]
  rw [hcongr, Finset.sum_boole]

private lemma coeff_coeff_sum_C_X_pow_mul_X_pow {α : Type*} (s : Finset α) (f g : α → ℕ)
    (a b : ℕ) :
    ((∑ w ∈ s,
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ f w) * Polynomial.X ^ g w).coeff b).coeff a =
      ((s.filter fun w ↦ f w = a ∧ g w = b).card : ℤ) := by
  rw [← Polynomial.lcoeff_apply (R := Polynomial ℤ) b, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  have hcongr :
      (∑ w ∈ s, if b = g w then (Polynomial.X : Polynomial ℤ) ^ f w else 0) =
        ∑ w ∈ s.filter (fun w ↦ g w = b), (Polynomial.X : Polynomial ℤ) ^ f w := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [eq_comm]
  rw [hcongr, coeff_sum_X_pow, Finset.filter_filter]
  congr 2
  ext w
  simp [and_comm]

private lemma sum_pow_eq_of_card_filter_eq_aux {α : Type*} (s : Finset α) (f₁ f₂ : α → ℕ)
    (h : ∀ d : ℕ, (s.filter fun w ↦ f₁ w = d).card = (s.filter fun w ↦ f₂ w = d).card)
    {R : Type*} [CommSemiring R] (q : R) :
    (∑ w ∈ s, q ^ f₁ w) = ∑ w ∈ s, q ^ f₂ w := by
  let D : Finset ℕ := s.image f₁ ∪ s.image f₂
  have h1 : (∑ w ∈ s, q ^ f₁ w) = ∑ d ∈ D, (s.filter fun w ↦ f₁ w = d).card • q ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ hw))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hw).2
  have h2 : (∑ w ∈ s, q ^ f₂ w) = ∑ d ∈ D, (s.filter fun w ↦ f₂ w = d).card • q ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hw))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hw).2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [h d]

/-- Univariate generating polynomial $\sum_{w \in \mathfrak{S}_M} X^{\mathrm{st}(w)} \in
\mathbb{Z}[X]$ of a word statistic `st` over `multiPerms k`. -/
noncomputable def uniGenPoly {n : ℕ} (k : Fin n → ℕ) (st : List ℕ → ℕ) : Polynomial ℤ :=
  ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ st w

/-- Explicit unfolding of `uniGenPoly`. -/
theorem uniGenPoly_def {n : ℕ} (k : Fin n → ℕ) (st : List ℕ → ℕ) :
    uniGenPoly k st = ∑ w ∈ multiPerms k, (Polynomial.X : Polynomial ℤ) ^ st w := rfl

/-- The degree-`d` coefficient of `uniGenPoly k st` counts multipermutations `w ∈ multiPerms k`
with `st w = d`. -/
theorem coeff_uniGenPoly {n : ℕ} (k : Fin n → ℕ) (st : List ℕ → ℕ) (d : ℕ) :
    (uniGenPoly k st).coeff d = (((multiPerms k).filter fun w ↦ st w = d).card : ℤ) :=
  coeff_sum_X_pow (multiPerms k) st d

/-- Two statistics have equal `uniGenPoly` over `multiPerms k` if and only if all level sets have
equal cardinality. -/
theorem uniGenPoly_eq_iff_card_filter {n : ℕ} {k : Fin n → ℕ} {st₁ st₂ : List ℕ → ℕ} :
    uniGenPoly k st₁ = uniGenPoly k st₂ ↔
      ∀ d : ℕ,
        ((multiPerms k).filter fun w ↦ st₁ w = d).card =
          ((multiPerms k).filter fun w ↦ st₂ w = d).card := by
  constructor
  · intro h d
    have hc := congrArg (fun p ↦ p.coeff d) h
    simpa only [coeff_uniGenPoly, Nat.cast_inj] using hc
  · intro h
    ext d
    simpa only [coeff_uniGenPoly, Nat.cast_inj] using h d

/-- Equality of `uniGenPoly` implies equality of generating sums $\sum_{w \in \mathfrak{S}_M}
q^{\mathrm{st}(w)}$ in any commutative semiring `R`. -/
theorem sum_pow_eq_of_uniGenPoly_eq {n : ℕ} {k : Fin n → ℕ} {st₁ st₂ : List ℕ → ℕ}
    (h : uniGenPoly k st₁ = uniGenPoly k st₂) {R : Type*} [CommSemiring R] (q : R) :
    (∑ w ∈ multiPerms k, q ^ st₁ w) = ∑ w ∈ multiPerms k, q ^ st₂ w :=
  sum_pow_eq_of_card_filter_eq_aux (multiPerms k) st₁ st₂ (uniGenPoly_eq_iff_card_filter.mp h) q

/-- Bivariate generating polynomial $\sum_{w \in \mathfrak{S}_M} t^{\mathrm{st}_1(w)}
q^{\mathrm{st}_2(w)} \in (\mathbb{Z}[t])[q]$ of a pair of word statistics `(st₁, st₂)` over
`multiPerms k`, with inner indeterminate $t$ and outer indeterminate $q$. -/
noncomputable def bivGenPoly {n : ℕ} (k : Fin n → ℕ) (st₁ st₂ : List ℕ → ℕ) :
    Polynomial (Polynomial ℤ) :=
  ∑ w ∈ multiPerms k, Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ st₁ w) * Polynomial.X ^ st₂ w

/-- Explicit unfolding of `bivGenPoly`. -/
theorem bivGenPoly_def {n : ℕ} (k : Fin n → ℕ) (st₁ st₂ : List ℕ → ℕ) :
    bivGenPoly k st₁ st₂ =
      ∑ w ∈ multiPerms k,
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ st₁ w) * Polynomial.X ^ st₂ w := rfl

/-- A word statistic `st` is Mahonian over $\mathfrak{S}_M$ if it is equidistributed with the
inversion number `inv` on `multiPerms k`. -/
def IsMahonian {n : ℕ} (k : Fin n → ℕ) (st : List ℕ → ℕ) : Prop :=
  uniGenPoly k st = uniGenPoly k inv

/-- Explicit unfolding of `IsMahonian`. -/
theorem isMahonian_def {n : ℕ} (k : Fin n → ℕ) (st : List ℕ → ℕ) :
    IsMahonian k st = (uniGenPoly k st = uniGenPoly k inv) := rfl

/-- Level-set cardinality characterization of `IsMahonian k st`. -/
theorem isMahonian_iff_card_filter {n : ℕ} {k : Fin n → ℕ} {st : List ℕ → ℕ} :
    IsMahonian k st ↔
      ∀ d : ℕ,
        ((multiPerms k).filter fun w ↦ st w = d).card =
          ((multiPerms k).filter fun w ↦ inv w = d).card :=
  uniGenPoly_eq_iff_card_filter

/-- A Mahonian statistic has the same univariate power sum as `inv` at every element `q` of any
commutative semiring `R`. -/
theorem IsMahonian.sum_pow_eq {n : ℕ} {k : Fin n → ℕ} {st : List ℕ → ℕ} (h : IsMahonian k st)
    {R : Type*} [CommSemiring R] (q : R) :
    (∑ w ∈ multiPerms k, q ^ st w) = ∑ w ∈ multiPerms k, q ^ inv w :=
  sum_pow_eq_of_uniGenPoly_eq h q

/-- If $\sum_{w \in \mathfrak{S}_M} q^{\mathrm{st}(w)} = \sum_{w \in \mathfrak{S}_M}
q^{\mathrm{inv}(w)}$ holds for every element `q` in every commutative semiring, then `st` is
Mahonian on `multiPerms k`. -/
theorem isMahonian_of_forall_sum_pow {n : ℕ} {k : Fin n → ℕ} {st : List ℕ → ℕ}
    (h : ∀ {R : Type} [CommSemiring R] (q : R),
      (∑ w ∈ multiPerms k, q ^ st w) = ∑ w ∈ multiPerms k, q ^ inv w) :
    IsMahonian k st :=
  h (Polynomial.X : Polynomial ℤ)

/-- Equivalence between `IsMahonian k st` and universal commutative-semiring equidistribution with
`inv`. -/
theorem isMahonian_iff_forall_sum_pow {n : ℕ} {k : Fin n → ℕ} {st : List ℕ → ℕ} :
    IsMahonian k st ↔
      ∀ {R : Type} [CommSemiring R] (q : R),
        (∑ w ∈ multiPerms k, q ^ st w) = ∑ w ∈ multiPerms k, q ^ inv w :=
  ⟨fun h _ _ q ↦ h.sum_pow_eq q, isMahonian_of_forall_sum_pow⟩

/-- A pair `(st₁, st₂)` of word statistics is $r$-Euler-Mahonian over $\mathfrak{S}_M$ if its
bivariate generating polynomial over `multiPerms k` coincides with that of `(rDes r, rMaj r)`. -/
def IsREulerMahonian (r : ℕ) {n : ℕ} (k : Fin n → ℕ) (st₁ st₂ : List ℕ → ℕ) : Prop :=
  bivGenPoly k st₁ st₂ = bivGenPoly k (rDes r) (rMaj r)

/-- Explicit unfolding of `IsREulerMahonian`. -/
theorem isREulerMahonian_def (r : ℕ) {n : ℕ} (k : Fin n → ℕ) (st₁ st₂ : List ℕ → ℕ) :
    IsREulerMahonian r k st₁ st₂ = (bivGenPoly k st₁ st₂ = bivGenPoly k (rDes r) (rMaj r)) := rfl

/-- The `(a, b)` bidegree coefficient of `bivGenPoly k st₁ st₂` counts multipermutations
`w ∈ multiPerms k` with `st₁ w = a` and `st₂ w = b`. -/
theorem coeff_coeff_bivGenPoly {n : ℕ} (k : Fin n → ℕ) (st₁ st₂ : List ℕ → ℕ) (a b : ℕ) :
    ((bivGenPoly k st₁ st₂).coeff b).coeff a =
      (((multiPerms k).filter fun w ↦ st₁ w = a ∧ st₂ w = b).card : ℤ) :=
  coeff_coeff_sum_C_X_pow_mul_X_pow (multiPerms k) st₁ st₂ a b

/-- Two pairs of statistics have equal `bivGenPoly` over `multiPerms k` if and only if all joint
fibers have equal cardinality. -/
theorem bivGenPoly_eq_iff_card_filter {n : ℕ} {k : Fin n → ℕ}
    {st₁ st₂ st₃ st₄ : List ℕ → ℕ} :
    bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄ ↔
      ∀ a b : ℕ,
        ((multiPerms k).filter fun w ↦ st₁ w = a ∧ st₂ w = b).card =
          ((multiPerms k).filter fun w ↦ st₃ w = a ∧ st₄ w = b).card := by
  constructor
  · intro h a b
    have hc := congrArg (fun p ↦ (p.coeff b).coeff a) h
    simpa only [coeff_coeff_bivGenPoly, Nat.cast_inj] using hc
  · intro h
    ext b a
    simpa only [coeff_coeff_bivGenPoly, Nat.cast_inj] using h a b

/-- Joint-fiber cardinality characterization of `IsREulerMahonian r k st₁ st₂`. -/
theorem isREulerMahonian_iff_card_filter {r n : ℕ} {k : Fin n → ℕ} {st₁ st₂ : List ℕ → ℕ} :
    IsREulerMahonian r k st₁ st₂ ↔
      ∀ a b : ℕ,
        ((multiPerms k).filter fun w ↦ st₁ w = a ∧ st₂ w = b).card =
          ((multiPerms k).filter fun w ↦ rDes r w = a ∧ rMaj r w = b).card :=
  bivGenPoly_eq_iff_card_filter

/-- Joint fiber-cardinality equality over a finite set `s` implies equality of bivariate monomial
sums $\sum_{w \in s} t^{f(w)} q^{g(w)}$ in any commutative semiring `R`. -/
theorem sum_pow_mul_pow_eq_of_card_filter_eq {α : Type*} (s : Finset α) (f₁ g₁ f₂ g₂ : α → ℕ)
    (h : ∀ a b : ℕ,
      (s.filter fun w ↦ f₁ w = a ∧ g₁ w = b).card =
        (s.filter fun w ↦ f₂ w = a ∧ g₂ w = b).card)
    {R : Type*} [CommSemiring R] (t q : R) :
    (∑ w ∈ s, t ^ f₁ w * q ^ g₁ w) = ∑ w ∈ s, t ^ f₂ w * q ^ g₂ w := by
  let P : Finset (ℕ × ℕ) := s.image (fun w ↦ (f₁ w, g₁ w)) ∪ s.image (fun w ↦ (f₂ w, g₂ w))
  have h1 : (∑ w ∈ s, t ^ f₁ w * q ^ g₁ w) =
      ∑ p ∈ P, (s.filter fun w ↦ f₁ w = p.1 ∧ g₁ w = p.2).card • (t ^ p.1 * q ^ p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem (fun v ↦ (f₁ v, g₁ v)) hw))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hf : (s.filter fun w ↦ (f₁ w, g₁ w) = p) = s.filter fun w ↦ f₁ w = p.1 ∧ g₁ w = p.2 := by
      ext w; simp [Prod.ext_iff]
    rw [hf, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ by
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hw).2
      rw [ha, hb]
  have h2 : (∑ w ∈ s, t ^ f₂ w * q ^ g₂ w) =
      ∑ p ∈ P, (s.filter fun w ↦ f₂ w = p.1 ∧ g₂ w = p.2).card • (t ^ p.1 * q ^ p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v ↦ (f₂ v, g₂ v)) hw))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hf : (s.filter fun w ↦ (f₂ w, g₂ w) = p) = s.filter fun w ↦ f₂ w = p.1 ∧ g₂ w = p.2 := by
      ext w; simp [Prod.ext_iff]
    rw [hf, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ by
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hw).2
      rw [ha, hb]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h p.1 p.2]

/-- Universal commutative-semiring equality of bivariate sums recovers joint fiber-cardinality
equality by specializing to $R = (\mathbb{Z}[t])[q]$, $t = C(X)$, and $q = X$. -/
theorem card_filter_eq_of_forall_sum_pow_mul_pow_eq {α : Type*} (s : Finset α)
    (f₁ g₁ f₂ g₂ : α → ℕ)
    (h : ∀ {R : Type} [CommSemiring R] (t q : R),
      (∑ w ∈ s, t ^ f₁ w * q ^ g₁ w) = ∑ w ∈ s, t ^ f₂ w * q ^ g₂ w)
    (a b : ℕ) :
    (s.filter fun w ↦ f₁ w = a ∧ g₁ w = b).card =
      (s.filter fun w ↦ f₂ w = a ∧ g₂ w = b).card := by
  have hpoly :=
    h (Polynomial.C (Polynomial.X : Polynomial ℤ)) (Polynomial.X : Polynomial (Polynomial ℤ))
  simp only [← Polynomial.C_pow] at hpoly
  have hc := congrArg (fun p ↦ (p.coeff b).coeff a) hpoly
  simpa only [coeff_coeff_sum_C_X_pow_mul_X_pow, Nat.cast_inj] using hc

/-- Equivalence between joint fiber-cardinality equality on `s` and universal commutative-semiring
equality of bivariate monomial sums. -/
theorem card_filter_eq_iff_forall_sum_pow_mul_pow_eq {α : Type*} (s : Finset α)
    (f₁ g₁ f₂ g₂ : α → ℕ) :
    (∀ a b : ℕ,
        (s.filter fun w ↦ f₁ w = a ∧ g₁ w = b).card =
          (s.filter fun w ↦ f₂ w = a ∧ g₂ w = b).card) ↔
      ∀ {R : Type} [CommSemiring R] (t q : R),
        (∑ w ∈ s, t ^ f₁ w * q ^ g₁ w) = ∑ w ∈ s, t ^ f₂ w * q ^ g₂ w :=
  ⟨fun h _ _ t q ↦ sum_pow_mul_pow_eq_of_card_filter_eq s f₁ g₁ f₂ g₂ h t q,
   fun h a b ↦ card_filter_eq_of_forall_sum_pow_mul_pow_eq s f₁ g₁ f₂ g₂ h a b⟩

/-- Equality of `bivGenPoly` over `multiPerms k` implies equality of bivariate generating sums over
any commutative semiring `R`. -/
theorem sum_pow_mul_pow_eq_of_bivGenPoly_eq {n : ℕ} {k : Fin n → ℕ}
    {st₁ st₂ st₃ st₄ : List ℕ → ℕ}
    (h : bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄)
    {R : Type*} [CommSemiring R] (t q : R) :
    (∑ w ∈ multiPerms k, t ^ st₁ w * q ^ st₂ w) = ∑ w ∈ multiPerms k, t ^ st₃ w * q ^ st₄ w :=
  sum_pow_mul_pow_eq_of_card_filter_eq (multiPerms k) st₁ st₂ st₃ st₄
    (bivGenPoly_eq_iff_card_filter.mp h) t q

/-- An $r$-Euler-Mahonian pair has the same bivariate sum as `(rDes r, rMaj r)` at all `t, q` in
any commutative semiring `R`. -/
theorem IsREulerMahonian.sum_pow_mul_pow_eq {r n : ℕ} {k : Fin n → ℕ} {st₁ st₂ : List ℕ → ℕ}
    (h : IsREulerMahonian r k st₁ st₂) {R : Type*} [CommSemiring R] (t q : R) :
    (∑ w ∈ multiPerms k, t ^ st₁ w * q ^ st₂ w) =
      ∑ w ∈ multiPerms k, t ^ rDes r w * q ^ rMaj r w :=
  sum_pow_mul_pow_eq_of_bivGenPoly_eq h t q

/-- Universal commutative-semiring equality of bivariate sums with `(rDes r, rMaj r)` implies
`IsREulerMahonian r k st₁ st₂`. -/
theorem isREulerMahonian_of_forall_sum_pow_mul_pow {r n : ℕ} {k : Fin n → ℕ}
    {st₁ st₂ : List ℕ → ℕ}
    (h : ∀ {R : Type} [CommSemiring R] (t q : R),
      (∑ w ∈ multiPerms k, t ^ st₁ w * q ^ st₂ w) =
        ∑ w ∈ multiPerms k, t ^ rDes r w * q ^ rMaj r w) :
    IsREulerMahonian r k st₁ st₂ :=
  isREulerMahonian_iff_card_filter.mpr
    (card_filter_eq_of_forall_sum_pow_mul_pow_eq (multiPerms k) st₁ st₂ (rDes r) (rMaj r) h)

/-- Fiberwise univariate polynomial equality across all first-statistic fibers `f₁ w = a` vs.
`f₂ w = a` implies joint fiber-cardinality equality for all `(a, b)`. -/
theorem card_filter_pair_eq_of_fiber_poly_eq {α : Type*} (s : Finset α) (f₁ g₁ f₂ g₂ : α → ℕ)
    (h : ∀ a : ℕ,
      (∑ w ∈ s.filter (fun w ↦ f₁ w = a), (Polynomial.X : Polynomial ℤ) ^ g₁ w) =
        ∑ w ∈ s.filter (fun w ↦ f₂ w = a), (Polynomial.X : Polynomial ℤ) ^ g₂ w)
    (a b : ℕ) :
    (s.filter fun w ↦ f₁ w = a ∧ g₁ w = b).card =
      (s.filter fun w ↦ f₂ w = a ∧ g₂ w = b).card := by
  have hc := congrArg (fun p ↦ p.coeff b) (h a)
  simpa only [coeff_sum_X_pow, Finset.filter_filter, Nat.cast_inj] using hc

/-- Fiberwise univariate polynomial equality across all first-statistic fibers implies equality of
bivariate monomial sums over any commutative semiring `R`. -/
theorem sum_pow_mul_pow_eq_of_fiber_poly_eq {α : Type*} (s : Finset α) (f₁ g₁ f₂ g₂ : α → ℕ)
    (h : ∀ a : ℕ,
      (∑ w ∈ s.filter (fun w ↦ f₁ w = a), (Polynomial.X : Polynomial ℤ) ^ g₁ w) =
        ∑ w ∈ s.filter (fun w ↦ f₂ w = a), (Polynomial.X : Polynomial ℤ) ^ g₂ w)
    {R : Type*} [CommSemiring R] (t q : R) :
    (∑ w ∈ s, t ^ f₁ w * q ^ g₁ w) = ∑ w ∈ s, t ^ f₂ w * q ^ g₂ w :=
  sum_pow_mul_pow_eq_of_card_filter_eq s f₁ g₁ f₂ g₂
    (card_filter_pair_eq_of_fiber_poly_eq s f₁ g₁ f₂ g₂ h) t q

/-- Fiberwise univariate polynomial equality across all first-statistic fibers implies equality of
`bivGenPoly` on `multiPerms k`. -/
theorem bivGenPoly_eq_of_fiber_poly_eq {n : ℕ} {k : Fin n → ℕ} {st₁ st₂ st₃ st₄ : List ℕ → ℕ}
    (h : ∀ a : ℕ,
      (∑ w ∈ (multiPerms k).filter (fun w ↦ st₁ w = a), (Polynomial.X : Polynomial ℤ) ^ st₂ w) =
        ∑ w ∈ (multiPerms k).filter (fun w ↦ st₃ w = a), (Polynomial.X : Polynomial ℤ) ^ st₄ w) :
    bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄ :=
  bivGenPoly_eq_iff_card_filter.mpr
    (card_filter_pair_eq_of_fiber_poly_eq (multiPerms k) st₁ st₂ st₃ st₄ h)

/-- Converse fiberwise projection: equality of `bivGenPoly` over `multiPerms k` implies equality of
the univariate fiber generating polynomials on `st₁ w = a` vs. `st₃ w = a` for every `a : ℕ`. -/
theorem fiber_poly_eq_of_bivGenPoly_eq {n : ℕ} {k : Fin n → ℕ} {st₁ st₂ st₃ st₄ : List ℕ → ℕ}
    (h : bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄) (a : ℕ) :
    (∑ w ∈ (multiPerms k).filter (fun w ↦ st₁ w = a), (Polynomial.X : Polynomial ℤ) ^ st₂ w) =
      ∑ w ∈ (multiPerms k).filter (fun w ↦ st₃ w = a), (Polynomial.X : Polynomial ℤ) ^ st₄ w := by
  have hcard := bivGenPoly_eq_iff_card_filter.mp h
  ext b
  simpa only [coeff_sum_X_pow, Finset.filter_filter, Nat.cast_inj] using hcard a b

/-- Equivalence between `bivGenPoly` equality and fiberwise univariate polynomial equality for all
`a : ℕ`. -/
theorem bivGenPoly_eq_iff_fiber_poly_eq {n : ℕ} {k : Fin n → ℕ} {st₁ st₂ st₃ st₄ : List ℕ → ℕ} :
    bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄ ↔
      ∀ a : ℕ,
        (∑ w ∈ (multiPerms k).filter (fun w ↦ st₁ w = a),
            (Polynomial.X : Polynomial ℤ) ^ st₂ w) =
          ∑ w ∈ (multiPerms k).filter (fun w ↦ st₃ w = a),
            (Polynomial.X : Polynomial ℤ) ^ st₄ w :=
  ⟨fiber_poly_eq_of_bivGenPoly_eq, bivGenPoly_eq_of_fiber_poly_eq⟩

end GeneratingPolynomials

/-! ### 2. Bounded Partitions `\mathcal{P}(s, t)`, Gaussian Identity, and Diagonal Uniqueness -/

section BoundedPartitions

/-- Weight $|\lambda| = \sum_{i = 1}^s \lambda_i$ of an $s$-part sequence `lam : Fin s → ℕ`. -/
def partWeight {s : ℕ} (lam : Fin s → ℕ) : ℕ := ∑ i : Fin s, lam i

/-- Explicit unfolding of `partWeight`. -/
theorem partWeight_def {s : ℕ} (lam : Fin s → ℕ) : partWeight lam = ∑ i : Fin s, lam i := rfl

/-- Weight of the empty $0$-part sequence is `0`. -/
@[simp, grind =]
theorem partWeight_zero (lam : Fin 0 → ℕ) : partWeight lam = 0 := by simp [partWeight_def]

/-- Prepending a head part `x` via `Fin.cons` adds `x` to `partWeight`. -/
@[simp, grind =]
theorem partWeight_cons {s : ℕ} (x : ℕ) (lam : Fin s → ℕ) :
    partWeight (Fin.cons x lam) = x + partWeight lam := by
  simp [partWeight_def, Fin.sum_cons]

/-- Decidability of `Antitone` for sequences `Fin s → ℕ`. -/
scoped instance instDecidableAntitoneFin {s : ℕ} (lam : Fin s → ℕ) : Decidable (Antitone lam) :=
  decidable_of_iff (∀ a b : Fin s, a ≤ b → lam b ≤ lam a)
    ⟨fun h _ _ hab ↦ h _ _ hab, fun h _ _ hab ↦ h hab⟩

/-- The finite set $\mathcal{P}(s, t)$ of partitions with $s$ nonnegative parts (allowing trailing
zeros) bounded above by $t$. -/
def boundedPartitions (s t : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Iic t).filter fun lam ↦ Antitone lam

/-- Explicit unfolding of `boundedPartitions`. -/
theorem boundedPartitions_def (s t : ℕ) :
    boundedPartitions s t =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Iic t).filter fun lam ↦ Antitone lam := rfl

/-- Membership characterization for `boundedPartitions s t`. -/
@[simp, grind =]
theorem mem_boundedPartitions_iff {s t : ℕ} {lam : Fin s → ℕ} :
    lam ∈ boundedPartitions s t ↔ Antitone lam ∧ ∀ i : Fin s, lam i ≤ t := by
  simp only [boundedPartitions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact and_comm

/-- Bridge between `boundedPartitions s t` and `IsRectPartition s t (partWeight lam) lam`. -/
theorem mem_boundedPartitions_iff_isRectPartition {s t : ℕ} {lam : Fin s → ℕ} :
    lam ∈ boundedPartitions s t ↔ IsRectPartition s t (partWeight lam) lam := by
  rw [mem_boundedPartitions_iff, isRectPartition_iff, partWeight_def]
  simp

private lemma boundedPartitions_zero_left (t : ℕ) :
    boundedPartitions 0 t = {Fin.elim0} := by
  ext lam
  simp only [mem_boundedPartitions_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim lam Fin.elim0,
    fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

private lemma boundedPartitions_zero_right (s : ℕ) :
    boundedPartitions s 0 = {fun _ ↦ 0} := by
  ext lam
  simp only [mem_boundedPartitions_iff, Finset.mem_singleton, Nat.le_zero]
  exact ⟨fun ⟨_, h0⟩ ↦ funext h0, fun h ↦ h ▸ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ rfl⟩⟩

private lemma filter_le_boundedPartitions_succ (s t : ℕ) :
    ((boundedPartitions (s + 1) (t + 1)).filter fun lam ↦ lam 0 ≤ t) =
      boundedPartitions (s + 1) t := by
  ext lam
  simp only [Finset.mem_filter, mem_boundedPartitions_iff]
  refine ⟨fun ⟨⟨hanti, _⟩, h0⟩ ↦ ⟨hanti, fun i ↦ (hanti (Fin.zero_le i)).trans h0⟩,
    fun ⟨hanti, hle⟩ ↦ ⟨⟨hanti, fun i ↦ (hle i).trans (Nat.le_succ t)⟩, hle 0⟩⟩

private lemma filter_not_le_boundedPartitions_succ (s t : ℕ) :
    ((boundedPartitions (s + 1) (t + 1)).filter fun lam ↦ ¬ lam 0 ≤ t) =
      (boundedPartitions s (t + 1)).image (Fin.cons (t + 1)) := by
  ext lam
  simp only [Finset.mem_filter, mem_boundedPartitions_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hanti, hle⟩, hnot⟩
    have h0 : lam 0 = t + 1 := by have := hle 0; omega
    refine ⟨Fin.tail lam,
      ⟨fun a b hab ↦ hanti (Fin.succ_le_succ_iff.mpr hab), fun i ↦ hle i.succ⟩, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨mu, ⟨hanti, hle⟩, rfl⟩
    refine ⟨⟨fun a b hab ↦ ?_, fun i ↦ Fin.cases le_rfl hle i⟩, by simp⟩
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · simp
      · simpa using hle j
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · exact absurd hab (by simp)
      · simpa using hanti (Fin.succ_le_succ_iff.mp hab)

/-- Partition interpretation of the Gaussian $q$-binomial coefficient over any commutative semiring
`R`: $\sum_{\lambda \in \mathcal{P}(s, t)} q^{|\lambda|} = \binom{s + t}{s}_q$. -/
theorem sum_pow_partWeight_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (s t : ℕ) :
    (∑ lam ∈ boundedPartitions s t, q ^ partWeight lam) = QAnalogue.qBinom q (s + t) s := by
  induction s generalizing t with
  | zero =>
    rw [boundedPartitions_zero_left, Finset.sum_singleton, partWeight_zero, pow_zero,
      QAnalogue.qBinom_zero_right]
  | succ s ihs =>
    induction t with
    | zero =>
      rw [boundedPartitions_zero_right, Finset.sum_singleton, partWeight_def]
      simp
    | succ t iht =>
      rw [← Finset.sum_filter_add_sum_filter_not (boundedPartitions (s + 1) (t + 1))
        (fun lam ↦ lam 0 ≤ t),
        filter_le_boundedPartitions_succ, iht, filter_not_le_boundedPartitions_succ,
        Finset.sum_image fun a _ b _ h ↦ by
          simpa using congrArg Fin.tail h]
      have hcons :
          (∑ mu ∈ boundedPartitions s (t + 1), q ^ partWeight (Fin.cons (t + 1) mu)) =
            q ^ (t + 1) * ∑ mu ∈ boundedPartitions s (t + 1), q ^ partWeight mu := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun mu _ ↦ by rw [partWeight_cons, pow_add]
      rw [hcons, ihs (t + 1)]
      have h1 : s + 1 + t = s + t + 1 := by omega
      have h2 : s + (t + 1) = s + t + 1 := by omega
      have h3 : (s + 1) + (t + 1) = (s + t + 1) + 1 := by omega
      have h4 : (s + t + 1) - s = t + 1 := by omega
      rw [h1, h2, h3, QAnalogue.qBinom_succ_succ' q (s + t + 1) s, h4]

/-- Cardinality of `boundedPartitions s t`: $|\mathcal{P}(s, t)| = \binom{s + t}{s}$. -/
theorem card_boundedPartitions (s t : ℕ) :
    (boundedPartitions s t).card = (s + t).choose s := by
  simpa using sum_pow_partWeight_eq_qBinom (1 : ℕ) s t

/-- Diagonal threshold condition $\lambda_d \ge \mathrm{thresh} \ge \lambda_{d + 1}$ (in
$1$-indexed part notation, with boundary guards at $d = 0$ and $d = a$) for an $a$-part sequence
`lam : Fin a → ℕ`. -/
def PartDiagCond {a : ℕ} (lam : Fin a → ℕ) (d thresh : ℕ) : Prop :=
  ∃ (_ : d ≤ a), (∀ h1 : 1 ≤ d, thresh ≤ lam ⟨d - 1, by omega⟩) ∧
    (∀ h2 : d < a, lam ⟨d, h2⟩ ≤ thresh)

/-- Explicit unfolding of `PartDiagCond`. -/
theorem partDiagCond_def {a : ℕ} (lam : Fin a → ℕ) (d thresh : ℕ) :
    PartDiagCond lam d thresh =
      (∃ (_ : d ≤ a), (∀ h1 : 1 ≤ d, thresh ≤ lam ⟨d - 1, by omega⟩) ∧
        (∀ h2 : d < a, lam ⟨d, h2⟩ ≤ thresh)) := rfl

/-- Propositional characterization of `PartDiagCond`. -/
@[simp, grind =]
theorem partDiagCond_iff {a : ℕ} {lam : Fin a → ℕ} {d thresh : ℕ} :
    PartDiagCond lam d thresh ↔
      ∃ (_ : d ≤ a), (∀ h1 : 1 ≤ d, thresh ≤ lam ⟨d - 1, by omega⟩) ∧
        (∀ h2 : d < a, lam ⟨d, h2⟩ ≤ thresh) := Iff.rfl

/-- Index bound `d ≤ a` extracted from `PartDiagCond lam d thresh`. -/
theorem PartDiagCond.le {a : ℕ} {lam : Fin a → ℕ} {d thresh : ℕ}
    (h : PartDiagCond lam d thresh) : d ≤ a :=
  let ⟨hda, _⟩ := h; hda

/-- Lower bound `thresh ≤ lam ⟨d - 1, _⟩` when `1 ≤ d` from `PartDiagCond lam d thresh`. -/
theorem PartDiagCond.thresh_le {a : ℕ} {lam : Fin a → ℕ} {d thresh : ℕ}
    (h : PartDiagCond lam d thresh) (h1 : 1 ≤ d) :
    thresh ≤ lam ⟨d - 1, by have := h.le; omega⟩ := by
  obtain ⟨_, hlo, _⟩ := h
  exact hlo h1

/-- Upper bound `lam ⟨d, h2⟩ ≤ thresh` when `d < a` from `PartDiagCond lam d thresh`. -/
theorem PartDiagCond.le_thresh {a : ℕ} {lam : Fin a → ℕ} {d thresh : ℕ}
    (h : PartDiagCond lam d thresh) (h2 : d < a) :
    lam ⟨d, h2⟩ ≤ thresh := by
  obtain ⟨_, _, hup⟩ := h
  exact hup h2

/-- Decidability of `PartDiagCond lam d thresh`. -/
instance instDecidablePartDiagCond {a : ℕ} (lam : Fin a → ℕ) (d thresh : ℕ) :
    Decidable (PartDiagCond lam d thresh) :=
  decidable_of_iff
    (d ≤ a ∧ (if h1 : 1 ≤ d ∧ d ≤ a then thresh ≤ lam ⟨d - 1, by omega⟩ else True) ∧
      (if h2 : d < a then lam ⟨d, h2⟩ ≤ thresh else True))
    (by
      rw [partDiagCond_iff]
      refine ⟨fun ⟨hda, h1, h2⟩ ↦ ⟨hda, fun hd1 ↦ ?_, fun hda' ↦ ?_⟩,
        fun ⟨hda, h1, h2⟩ ↦ ⟨hda, ?_, ?_⟩⟩
      · rwa [dite_eq_left ⟨hd1, hda⟩] at h1
      · rwa [dite_eq_left hda'] at h2
      · split_ifs with hc
        exact h1 hc.1
      · split_ifs with hc
        exact h2 hc)

private lemma not_lt_of_partDiagCond {a s₀ t₁ t₂ κ : ℕ} {lam : Fin a → ℕ}
    (hanti : Antitone lam) (hs₁ : s₀ ≤ t₁)
    (hd₁ : PartDiagCond lam (t₁ - s₀) (t₁ + κ))
    (hd₂ : PartDiagCond lam (t₂ - s₀) (t₂ + κ)) :
    ¬ t₁ < t₂ := by
  intro hlt
  obtain ⟨_, _, hup₁⟩ := partDiagCond_iff.mp hd₁
  obtain ⟨hle₂, hlo₂, _⟩ := partDiagCond_iff.mp hd₂
  have hd2_pos : 1 ≤ t₂ - s₀ := by omega
  have hd1_lt : t₁ - s₀ < a := by omega
  have hidx_le : (⟨t₁ - s₀, hd1_lt⟩ : Fin a) ≤ ⟨t₂ - s₀ - 1, by omega⟩ := by
    simp [Fin.le_def]; omega
  have h1 := hlo₂ hd2_pos
  have h2 := hanti hidx_le
  have h3 := hup₁ hd1_lt
  omega

/-- Diagonal uniqueness: for an antitone sequence `lam : Fin a → ℕ` and fixed `s₀, κ : ℕ`, at most
one integer `t ≥ s₀` satisfies `PartDiagCond lam (t - s₀) (t + κ)`. -/
theorem partDiagCond_unique {a s₀ t₁ t₂ κ : ℕ} {lam : Fin a → ℕ}
    (hanti : Antitone lam) (hs₁ : s₀ ≤ t₁) (hs₂ : s₀ ≤ t₂)
    (hd₁ : PartDiagCond lam (t₁ - s₀) (t₁ + κ))
    (hd₂ : PartDiagCond lam (t₂ - s₀) (t₂ + κ)) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd hlt (not_lt_of_partDiagCond hanti hs₁ hd₁ hd₂)
  · rfl
  · exact absurd hgt (not_lt_of_partDiagCond hanti hs₂ hd₂ hd₁)

/-- Equivalence characterizing a known target value `t₀` by the diagonal threshold condition
`s₀ ≤ t ∧ PartDiagCond lam (t - s₀) (t + κ)`. -/
theorem eq_iff_partDiagCond {a s₀ t₀ κ : ℕ} {lam : Fin a → ℕ}
    (hanti : Antitone lam) (hs₀ : s₀ ≤ t₀)
    (hd₀ : PartDiagCond lam (t₀ - s₀) (t₀ + κ)) (t : ℕ) :
    t₀ = t ↔ s₀ ≤ t ∧ PartDiagCond lam (t - s₀) (t + κ) :=
  ⟨fun h ↦ h ▸ ⟨hs₀, hd₀⟩, fun ⟨hs, hd⟩ ↦ partDiagCond_unique hanti hs₀ hs hd₀ hd⟩

end BoundedPartitions

/-! ### 3. Prefix and Suffix Multiplicity Sums `\delta_\ell` and `\gamma_g` -/

section MultiplicitySums

/-- Prefix multiplicity sum $\delta_\ell = \sum_{1 \le i < \ell} k_i$ of a multiplicity tuple
`k : Fin n → ℕ`, with $\delta_0 = \delta_1 = 0$. -/
def deltaSum {n : ℕ} (k : Fin n → ℕ) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < l), k i

/-- Explicit unfolding of `deltaSum`. -/
theorem deltaSum_def {n : ℕ} (k : Fin n → ℕ) (l : ℕ) :
    deltaSum k l = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < l), k i := rfl

/-- Boundary evaluation $\delta_0 = 0$. -/
@[simp, grind =]
theorem deltaSum_zero_right {n : ℕ} (k : Fin n → ℕ) : deltaSum k 0 = 0 := by
  simp [deltaSum_def]

/-- Convention evaluation $\delta_1 = 0$. -/
@[simp, grind =]
theorem deltaSum_one {n : ℕ} (k : Fin n → ℕ) : deltaSum k 1 = 0 := by
  rw [deltaSum_def, Finset.sum_eq_zero]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- Suffix multiplicity sum $\gamma_g = \sum_{n - g + 1 \le i \le n - 1} k_i$ of a multiplicity
tuple `k : Fin n → ℕ`, with $\gamma_0 = \gamma_1 = 0$. -/
def gammaSum {n : ℕ} (k : Fin n → ℕ) (g : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n < (i : ℕ) + 1 + g ∧ (i : ℕ) + 1 < n), k i

/-- Explicit unfolding of `gammaSum`. -/
theorem gammaSum_def {n : ℕ} (k : Fin n → ℕ) (g : ℕ) :
    gammaSum k g =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n < (i : ℕ) + 1 + g ∧ (i : ℕ) + 1 < n), k i := rfl

/-- Boundary evaluation $\gamma_0 = 0$. -/
@[simp, grind =]
theorem gammaSum_zero_right {n : ℕ} (k : Fin n → ℕ) : gammaSum k 0 = 0 := by
  rw [gammaSum_def, Finset.sum_eq_zero]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- Convention evaluation $\gamma_1 = 0$. -/
@[simp, grind =]
theorem gammaSum_one {n : ℕ} (k : Fin n → ℕ) : gammaSum k 1 = 0 := by
  rw [gammaSum_def, Finset.sum_eq_zero]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- For `l ≤ n₀ + 1`, `deltaSum (Fin.snoc k' a) l` depends only on `k'` and is independent of the
top multiplicity `a`. -/
theorem deltaSum_snoc_of_le {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) {l : ℕ} (hl : l ≤ n₀ + 1) :
    deltaSum (Fin.snoc k' a) l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n₀ ↦ (i : ℕ) + 1 < l), k' i := by
  rw [deltaSum_def, Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
  rw [ite_eq_right (by omega : ¬ (n₀ + 1 < l)), add_zero]

/-- Invariance of `deltaSum (Fin.snoc k' a) l` under changing the last multiplicity when
`l ≤ n₀ + 1`. -/
theorem deltaSum_snoc_eq {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a b : ℕ) {l : ℕ} (hl : l ≤ n₀ + 1) :
    deltaSum (Fin.snoc k' a) l = deltaSum (Fin.snoc k' b) l := by
  rw [deltaSum_snoc_of_le k' a hl, deltaSum_snoc_of_le k' b hl]

/-- `gammaSum (Fin.snoc k' a) g` sums `k' i` over `n₀ < (i : ℕ) + g` and is independent of the top
multiplicity `a`. -/
theorem gammaSum_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a g : ℕ) :
    gammaSum (Fin.snoc k' a) g =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n₀ ↦ n₀ < (i : ℕ) + g), k' i := by
  rw [gammaSum_def, Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last, lt_self_iff_false,
    and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  have hcond : (n₀ + 1 < (i : ℕ) + 1 + g ∧ (i : ℕ) + 1 < n₀ + 1) ↔ n₀ < (i : ℕ) + g := by omega
  simp only [hcond]

/-- Invariance of `gammaSum (Fin.snoc k' a) g` under changing the last multiplicity. -/
theorem gammaSum_snoc_eq {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a b g : ℕ) :
    gammaSum (Fin.snoc k' a) g = gammaSum (Fin.snoc k' b) g := by
  rw [gammaSum_snoc, gammaSum_snoc]

/-- Upper bound `gammaSum (Fin.snoc k' a) g ≤ multSum k'`. -/
theorem gammaSum_snoc_le_multSum {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a g : ℕ) :
    gammaSum (Fin.snoc k' a) g ≤ multSum k' := by
  rw [gammaSum_snoc, multSum_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- When `g + l ≤ n₀ + 1`, the prefix and suffix filter sets of `k'` are disjoint, so
`deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g ≤ multSum k'`. -/
theorem deltaSum_add_gammaSum_snoc_le_multSum {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) {g l : ℕ}
    (hgl : g + l ≤ n₀ + 1) :
    deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g ≤ multSum k' := by
  rw [deltaSum_snoc_of_le k' a (by omega), gammaSum_snoc, multSum_def]
  have hdisj :
      Disjoint (Finset.univ.filter fun i : Fin n₀ ↦ (i : ℕ) + 1 < l)
        (Finset.univ.filter fun i : Fin n₀ ↦ n₀ < (i : ℕ) + g) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Prefix-count characterization of entries in `sortedWord k`: for `j < (sortedWord k).length`,
`(sortedWord k)[j] ≤ c` holds if and only if `j` is strictly smaller than the sum of multiplicities
of letters `≤ c`. -/
theorem getElem_sortedWord_le_iff {n : ℕ} (k : Fin n → ℕ) (c j : ℕ)
    (hj : j < (sortedWord k).length) :
    (sortedWord k)[j] ≤ c ↔
      j < ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ c), k i := by
  induction n with
  | zero =>
    rw [sortedWord_zero] at hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ n₀ ih =>
    set k' : Fin n₀ → ℕ := Fin.init k
    set a : ℕ := k (Fin.last n₀)
    have hsw : sortedWord k = sortedWord k' ++ List.replicate a (n₀ + 1) := by
      rw [← sortedWord_snoc k' a]
      exact congrArg sortedWord (Fin.snoc_init_self k).symm
    have hj_snoc : j < (sortedWord k' ++ List.replicate a (n₀ + 1)).length := hsw ▸ hj
    rw [List.getElem_of_eq hsw hj]
    conv_rhs => rw [← Fin.snoc_init_self k]
    have hsum_split :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n₀ + 1) ↦ (i : ℕ) + 1 ≤ c), Fin.snoc k' a i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ ↦ (i : ℕ) + 1 ≤ c), k' i) +
            if n₀ + 1 ≤ c then a else 0 := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      simp [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
    have hsum_le :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ ↦ (i : ℕ) + 1 ≤ c), k' i) ≤ multSum k' := by
      rw [multSum_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hsum_eq_of_le (hc : n₀ + 1 ≤ c) :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ ↦ (i : ℕ) + 1 ≤ c), k' i) = multSum k' := by
      rw [multSum_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := i.isLt
      omega
    rw [hsum_split]
    by_cases hj' : j < (sortedWord k').length
    · rw [List.getElem_append_left hj', ih k' hj']
      have hj_mult : j < multSum k' := by simpa [length_sortedWord] using hj'
      split_ifs with hc
      · rw [hsum_eq_of_le hc]
        omega
      · simp
    · have hj_ge : (sortedWord k').length ≤ j := Nat.le_of_not_lt hj'
      rw [List.getElem_append_right hj_ge, List.getElem_replicate]
      rw [List.length_append, length_sortedWord, List.length_replicate] at hj_snoc
      have hj_ge_mult : multSum k' ≤ j := by simpa [length_sortedWord] using hj_ge
      split_ifs with hc
      · rw [hsum_eq_of_le hc]
        exact ⟨fun _ ↦ hj_snoc, fun _ ↦ hc⟩
      · omega

/-- In `u = sortedWord (Fin.snoc k' b)`, `u[j] ≤ n₀` holds if and only if `j < multSum k'`. -/
theorem getElem_sortedWord_snoc_le_init_iff {n₀ : ℕ} (k' : Fin n₀ → ℕ) (b j : ℕ)
    (hj : j < (sortedWord (Fin.snoc k' b)).length) :
    (sortedWord (Fin.snoc k' b))[j] ≤ n₀ ↔ j < multSum k' := by
  rw [getElem_sortedWord_le_iff (Fin.snoc k' b) n₀ j hj, Finset.sum_filter, Fin.sum_univ_castSucc,
    multSum_def]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
  rw [ite_eq_right (by omega : ¬ (n₀ + 1 ≤ n₀)), add_zero]
  refine Iff.of_eq (congrArg (j < ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  have := i.isLt
  exact ite_eq_left (by omega : (i : ℕ) + 1 ≤ n₀)

/-- In `u = sortedWord (Fin.snoc k' b)`, `u[j] = n₀ + 1` holds if and only if `multSum k' ≤ j`. -/
theorem getElem_sortedWord_snoc_eq_top_iff {n₀ : ℕ} (k' : Fin n₀ → ℕ) (b j : ℕ)
    (hj : j < (sortedWord (Fin.snoc k' b)).length) :
    (sortedWord (Fin.snoc k' b))[j] = n₀ + 1 ↔ multSum k' ≤ j := by
  have hbnd := (mem_sortedWord_bounds (List.getElem_mem hj)).2
  have heq : (sortedWord (Fin.snoc k' b))[j] = n₀ + 1 ↔ ¬ (sortedWord (Fin.snoc k' b))[j] ≤ n₀ :=
    by omega
  rw [heq, getElem_sortedWord_snoc_le_init_iff k' b j hj, not_lt]

/-- In `u = sortedWord (Fin.snoc k' b)` with `l ≤ n₀ + 1`, `u[j] < l` holds if and only if
`j < deltaSum (Fin.snoc k' a) l`. -/
theorem getElem_sortedWord_snoc_lt_iff_lt_deltaSum {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a b : ℕ) {l j : ℕ}
    (hl : l ≤ n₀ + 1) (hj : j < (sortedWord (Fin.snoc k' b)).length) :
    (sortedWord (Fin.snoc k' b))[j] < l ↔ j < deltaSum (Fin.snoc k' a) l := by
  rw [← deltaSum_snoc_eq k' b a hl]
  rcases l with _ | c
  · simp
  · have hlt : (sortedWord (Fin.snoc k' b))[j] < c + 1 ↔ (sortedWord (Fin.snoc k' b))[j] ≤ c :=
      Nat.lt_succ_iff
    rw [hlt, getElem_sortedWord_le_iff (Fin.snoc k' b) c j hj, deltaSum_def]
    refine Iff.of_eq (congrArg (j < ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl))
    ext i
    simp

/-- For `j < multSum k'` and `u = sortedWord (Fin.snoc k' b)`, the gap threshold
`n₀ + 1 < u[j] + g` holds if and only if `multSum k' - gammaSum (Fin.snoc k' a) g ≤ j`. -/
theorem getElem_sortedWord_snoc_gt_sub_iff {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a b : ℕ) {g j : ℕ}
    (hj : j < multSum k') :
    n₀ + 1 < (sortedWord (Fin.snoc k' b))[j]'(by rw [length_sortedWord, multSum_snoc]; omega) + g ↔
      multSum k' - gammaSum (Fin.snoc k' a) g ≤ j := by
  have hj' : j < (sortedWord k').length := by rwa [length_sortedWord]
  have hget :
      (sortedWord (Fin.snoc k' b))[j]'(by rw [length_sortedWord, multSum_snoc]; omega) =
        (sortedWord k')[j] := by
    simp only [sortedWord_snoc, List.getElem_append_left hj']
  rw [hget]
  have hbnd := mem_sortedWord_bounds (List.getElem_mem hj')
  rcases g with _ | g₀
  · simp only [add_zero, gammaSum_zero_right, Nat.sub_zero]
    omega
  · have hiff : n₀ + 1 < (sortedWord k')[j] + (g₀ + 1) ↔ ¬ (sortedWord k')[j] ≤ n₀ + 1 - (g₀ + 1) :=
      by omega
    rw [hiff, getElem_sortedWord_le_iff k' (n₀ + 1 - (g₀ + 1)) j hj', not_lt]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n₀))
      (fun i : Fin n₀ ↦ (i : ℕ) + 1 ≤ n₀ + 1 - (g₀ + 1)) k'
    have hcompl :
        (Finset.univ.filter fun i : Fin n₀ ↦ ¬ (i : ℕ) + 1 ≤ n₀ + 1 - (g₀ + 1)) =
          Finset.univ.filter fun i : Fin n₀ ↦ n₀ < (i : ℕ) + (g₀ + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hcompl, ← gammaSum_snoc k' a (g₀ + 1), ← multSum_def] at hpart
    exact Iff.of_eq (congrArg (· ≤ j) (by omega))

/-- Evaluation of `deltaSum` on a constant multiplicity tuple `fun _ : Fin n ↦ c` for
`1 ≤ l ≤ n`. -/
theorem deltaSum_const {n : ℕ} (c : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ n) :
    deltaSum (fun _ : Fin n ↦ c) l = (l - 1) * c := by
  conv_lhs => rw [← Nat.sub_add_cancel hl1]
  rw [deltaSum_def, Finset.sum_const, smul_eq_mul]
  refine congrArg (· * c) ?_
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < l - 1 + 1) =
        (Finset.univ : Finset (Fin (l - 1))).image
          (Fin.castLE ((Nat.sub_le l 1).trans hl2)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Nat.add_lt_add_iff_right]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

/-- Evaluation of `gammaSum` on a constant multiplicity tuple `fun _ : Fin n ↦ c` for
`1 ≤ g ≤ n`. -/
theorem gammaSum_const {n : ℕ} (c : ℕ) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ n) :
    gammaSum (fun _ : Fin n ↦ c) g = (g - 1) * c := by
  conv_lhs => rw [← Nat.sub_add_cancel hg1]
  rw [gammaSum_def, Finset.sum_const, smul_eq_mul]
  refine congrArg (· * c) ?_
  let shift : Fin (g - 1) → Fin n := fun j ↦ ⟨n - g + j.1, by have := j.2; omega⟩
  have hinj : Function.Injective shift := fun a b h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [shift] at hv
    exact Fin.ext (by omega)
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦
          n < (i : ℕ) + 1 + (g - 1 + 1) ∧ (i : ℕ) + 1 < n) =
        (Finset.univ : Finset (Fin (g - 1))).image shift := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.1 - (n - g), by omega⟩, Fin.ext ?_⟩
      dsimp only [shift]
      omega
    · rintro ⟨j, rfl⟩
      have := j.2
      dsimp only [shift]
      omega
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Combined evaluation $\delta_\ell + \gamma_g = (g + \ell - 2) c$ on a uniform multiset
`fun _ : Fin n ↦ c` when `1 ≤ g`, `1 ≤ l`, and `g + l ≤ n`. -/
theorem deltaSum_add_gammaSum_const {n : ℕ} (c : ℕ) {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl : g + l ≤ n) :
    deltaSum (fun _ : Fin n ↦ c) l + gammaSum (fun _ : Fin n ↦ c) g = (g + l - 2) * c := by
  rw [deltaSum_const c hl (by omega), gammaSum_const c hg (by omega), ← Nat.add_mul]
  exact congrArg (· * c) (by omega)

/-- On a uniform multiset `fun _ : Fin n ↦ c`, $\delta_\ell + \gamma_g$ coincides with
$\delta_1 + \gamma_{g + \ell - 1}$ whenever `1 ≤ g`, `1 ≤ l`, and `g + l ≤ n`. -/
theorem deltaSum_add_gammaSum_const_eq_r {n : ℕ} (c : ℕ) {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl : g + l ≤ n) :
    deltaSum (fun _ : Fin n ↦ c) l + gammaSum (fun _ : Fin n ↦ c) g =
      deltaSum (fun _ : Fin n ↦ c) 1 + gammaSum (fun _ : Fin n ↦ c) (g + l - 1) := by
  rw [deltaSum_add_gammaSum_const c hg hl hgl, deltaSum_one, zero_add,
    gammaSum_const c (by omega) (by omega)]
  exact congrArg (· * c) (by omega)

end MultiplicitySums

/-! ### 4. MacMahon's Inversion `q`-Multinomial Identity & Product Cardinalities -/

section MacMahonInversion

private def interleaveMax (val : ℕ) : List ℕ → ℕ → Finset (List ℕ)
  | [], a => {List.replicate a val}
  | x :: w', 0 => {x :: w'}
  | x :: w', a + 1 =>
      (interleaveMax val w' (a + 1)).image (x :: ·) ∪
        (interleaveMax val (x :: w') a).image (val :: ·)
termination_by w' a => w'.length + a

private lemma mem_interleaveMax_iff (val : ℕ) :
    ∀ (w' : List ℕ) (a : ℕ), (∀ x ∈ w', x < val) →
      ∀ {u : List ℕ},
        u ∈ interleaveMax val w' a ↔ u.count val = a ∧ u.filter (· != val) = w'
  | [], a, _, u => by
      simp only [interleaveMax, Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨List.count_replicate_self, List.filter_eq_nil_iff.mpr fun y hy ↦ ?_⟩
        rw [(List.mem_replicate.mp hy).2]
        simp
      · rintro ⟨hcnt, hflt⟩
        have hall : ∀ y ∈ u, y = val := by
          intro y hy
          have hfalse := List.filter_eq_nil_iff.mp hflt y hy
          simpa using hfalse
        have hrep : u = List.replicate u.length val := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        have hlen : u.length = a := by
          have hc := congrArg (List.count val) hrep
          rw [hcnt, List.count_replicate_self] at hc
          exact hc.symm
        exact hlen ▸ hrep
  | x :: xs, 0, hw', u => by
      simp only [interleaveMax, Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨List.count_eq_zero.mpr fun hmem ↦ (lt_irrefl val) (hw' val hmem),
          List.filter_eq_self.mpr fun y hy ↦ ?_⟩
        simp [(hw' y hy).ne]
      · rintro ⟨hcnt, hflt⟩
        have hself : u.filter (· != val) = u := by
          refine List.filter_eq_self.mpr fun y hy ↦ ?_
          have hne : y ≠ val := fun h ↦ List.count_eq_zero.mp hcnt (h ▸ hy)
          simp [hne]
        exact hself ▸ hflt
  | x :: xs, a + 1, hw', u => by
      have hx : x < val := hw' x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y < val := fun y hy ↦ hw' y (List.mem_cons_of_mem x hy)
      have ih1 := fun {v : List ℕ} ↦ mem_interleaveMax_iff val xs (a + 1) hxs (u := v)
      have ih2 := fun {v : List ℕ} ↦ mem_interleaveMax_iff val (x :: xs) a hw' (u := v)
      simp only [interleaveMax, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · obtain ⟨hc, hf⟩ := ih1.mp hv
          simp [hx.ne, hc, hf]
        · obtain ⟨hc, hf⟩ := ih2.mp hv
          simp [hc, hf]
      · rintro ⟨hcnt, hflt⟩
        rcases u with _ | ⟨y, v⟩
        · simp at hcnt
        · by_cases hy : y = val
          · subst hy
            right
            refine ⟨v, ih2.mpr ?_, rfl⟩
            simp only [List.count_cons_self, Nat.add_right_cancel_iff] at hcnt
            simp only [List.filter_cons, bne_self_eq_false] at hflt
            exact ⟨hcnt, hflt⟩
          · left
            rw [List.count_cons_of_ne hy] at hcnt
            rw [List.filter_cons_of_pos (p := (· != val)) (bne_iff_ne.mpr hy)] at hflt
            obtain ⟨rfl, hflt'⟩ := List.cons.inj hflt
            exact ⟨v, ih1.mpr ⟨hcnt, hflt'⟩, rfl⟩
termination_by w' a => w'.length + a

private lemma perm_of_mem_interleaveMax {val a : ℕ} {w' u : List ℕ}
    (hw' : ∀ x ∈ w', x < val) (hu : u ∈ interleaveMax val w' a) :
    u.Perm (w' ++ List.replicate a val) := by
  obtain ⟨hcnt, hflt⟩ := (mem_interleaveMax_iff val w' a hw').mp hu
  rw [List.perm_iff_count]
  intro c
  rw [List.count_append]
  by_cases hc : c = val
  · subst hc
    have hw_zero : w'.count c = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ (lt_irrefl c) (hw' c hmem)
    rw [hcnt, hw_zero, zero_add, List.count_replicate_self]
  · have hrep_zero : (List.replicate a val).count c = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ hc (List.mem_replicate.mp hmem).2
    have hw_cnt : w'.count c = u.count c := by
      rw [← hflt, List.count_filter (by simp [hc])]
    rw [hrep_zero, add_zero, hw_cnt]

private lemma inv_replicate (a val : ℕ) : inv (List.replicate a val) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, inv_cons, ih, add_zero, List.countP_eq_zero]
    intro y hy
    simp [(List.mem_replicate.mp hy).2]

private lemma sum_pow_inv_interleaveMax {R : Type*} [CommSemiring R] (q : R) (val : ℕ) :
    ∀ (w' : List ℕ) (a : ℕ), (∀ x ∈ w', x < val) →
      (∑ u ∈ interleaveMax val w' a, q ^ inv u) =
        q ^ inv w' * QAnalogue.qBinom q (w'.length + a) a
  | [], a, _ => by
      simp [interleaveMax, inv_replicate]
  | x :: xs, 0, _ => by
      simp [interleaveMax]
  | x :: xs, a + 1, hw' => by
      have hx : x < val := hw' x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y < val := fun y hy ↦ hw' y (List.mem_cons_of_mem x hy)
      have hdisj :
          Disjoint ((interleaveMax val xs (a + 1)).image (x :: ·))
            ((interleaveMax val (x :: xs) a).image (val :: ·)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hu2
        exact hx.ne (List.cons.inj heq).1.symm
      rw [interleaveMax, Finset.sum_union hdisj,
        Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2,
        Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
      have hsum1 :
          (∑ v ∈ interleaveMax val xs (a + 1), q ^ inv (x :: v)) =
            q ^ inv (x :: xs) * QAnalogue.qBinom q (xs.length + (a + 1)) (a + 1) := by
        have hstep :
            (∑ v ∈ interleaveMax val xs (a + 1), q ^ inv (x :: v)) =
              q ^ xs.countP (· < x) * ∑ v ∈ interleaveMax val xs (a + 1), q ^ inv v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hp := perm_of_mem_interleaveMax hxs hv
          have hcnt : v.countP (· < x) = xs.countP (· < x) := by
            rw [hp.countP_eq, List.countP_append]
            have hrep : (List.replicate (a + 1) val).countP (· < x) = 0 :=
              List.countP_eq_zero.mpr fun y hy ↦ by
                have := (List.mem_replicate.mp hy).2; simp; omega
            rw [hrep, add_zero]
          rw [inv_cons, hcnt, pow_add]
        rw [hstep, sum_pow_inv_interleaveMax q val xs (a + 1) hxs, ← mul_assoc, ← pow_add,
          ← inv_cons]
      have hsum2 :
          (∑ v ∈ interleaveMax val (x :: xs) a, q ^ inv (val :: v)) =
            q ^ inv (x :: xs) *
              (q ^ (xs.length + 1) * QAnalogue.qBinom q ((x :: xs).length + a) a) := by
        have hstep :
            (∑ v ∈ interleaveMax val (x :: xs) a, q ^ inv (val :: v)) =
              q ^ (xs.length + 1) * ∑ v ∈ interleaveMax val (x :: xs) a, q ^ inv v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hp := perm_of_mem_interleaveMax hw' hv
          have hcnt : v.countP (· < val) = xs.length + 1 := by
            rw [hp.countP_eq, List.countP_append]
            have h1 : (x :: xs).countP (· < val) = (x :: xs).length :=
              List.countP_eq_length.mpr fun y hy ↦ by simp [hw' y hy]
            have h2 : (List.replicate a val).countP (· < val) = 0 :=
              List.countP_eq_zero.mpr fun y hy ↦ by simp [(List.mem_replicate.mp hy).2]
            rw [h1, h2, add_zero, List.length_cons]
          rw [inv_cons, hcnt, pow_add]
        rw [hstep, sum_pow_inv_interleaveMax q val (x :: xs) a hw', ← mul_assoc,
          mul_comm (q ^ (xs.length + 1)) (q ^ inv (x :: xs)), mul_assoc]
      rw [hsum1, hsum2, ← mul_add]
      refine congrArg (q ^ inv (x :: xs) * ·) ?_
      have hlen1 : xs.length + (a + 1) = xs.length + 1 + a := by omega
      have hlen2 : (x :: xs).length + a = xs.length + 1 + a := by simp [Nat.add_assoc]
      have hlen3 : (x :: xs).length + (a + 1) = (xs.length + 1 + a) + 1 := by
        simp; omega
      have hsub : (xs.length + 1 + a) - a = xs.length + 1 := by omega
      rw [hlen1, hlen2, hlen3, QAnalogue.qBinom_succ_succ', hsub]
termination_by w' a => w'.length + a

private lemma multiPerms_snoc_eq_biUnion {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    multiPerms (Fin.snoc k' a) =
      (multiPerms k').biUnion fun w' ↦ interleaveMax (n₀ + 1) w' a := by
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · intro hu
    let w' := u.filter (· != n₀ + 1)
    have hcnt_top : u.count (n₀ + 1) = a := by
      simpa using count_succ_of_mem_multiPerms hu (Fin.last n₀)
    have hw'_mem : w' ∈ multiPerms k' := by
      rw [mem_multiPerms_iff_count]
      refine ⟨fun i ↦ ?_, fun c hc ↦ ?_⟩
      · have hc_u : u.count ((i : ℕ) + 1) = k' i := by
          simpa using count_succ_of_mem_multiPerms hu i.castSucc
        rw [← hc_u, List.count_filter (by simp [i.isLt.ne])]
      · obtain ⟨hc_u, hc_ne⟩ := List.mem_filter.mp hc
        have hbnd := mem_of_mem_multiPerms hu hc_u
        have hne : c ≠ n₀ + 1 := by simpa using hc_ne
        exact ⟨hbnd.1, by omega⟩
    have hw'_lt : ∀ x ∈ w', x < n₀ + 1 := fun x hx ↦ by
      have hb := mem_of_mem_multiPerms hw'_mem hx; omega
    exact ⟨w', hw'_mem, (mem_interleaveMax_iff (n₀ + 1) w' a hw'_lt).mpr ⟨hcnt_top, rfl⟩⟩
  · rintro ⟨w', hw'_mem, hu_int⟩
    have hw'_lt : ∀ x ∈ w', x < n₀ + 1 := fun x hx ↦ by
      have hb := mem_of_mem_multiPerms hw'_mem hx; omega
    have hp_u := perm_of_mem_interleaveMax hw'_lt hu_int
    have hp_w' := mem_multiPerms_iff.mp hw'_mem
    rw [mem_multiPerms_iff, sortedWord_snoc]
    exact hp_u.trans (hp_w'.append_right _)

private lemma pairwiseDisjoint_interleaveMax {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    Set.PairwiseDisjoint (multiPerms k' : Set (List ℕ))
      (fun w' ↦ interleaveMax (n₀ + 1) w' a) := by
  intro w₁ hw₁ w₂ hw₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  have hw₁_lt : ∀ x ∈ w₁, x < n₀ + 1 := fun x hx ↦ by
    have := mem_of_mem_multiPerms hw₁ hx; omega
  have hw₂_lt : ∀ x ∈ w₂, x < n₀ + 1 := fun x hx ↦ by
    have := mem_of_mem_multiPerms hw₂ hx; omega
  have hf₁ := ((mem_interleaveMax_iff (n₀ + 1) w₁ a hw₁_lt).mp hu₁).2
  have hf₂ := ((mem_interleaveMax_iff (n₀ + 1) w₂ a hw₂_lt).mp hu₂).2
  exact hne (hf₁.symm.trans hf₂)

private lemma perm_ofFn_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc k' a)).Perm (a :: List.ofFn k') := by
  have hsnoc : List.ofFn (Fin.snoc k' a) = List.ofFn k' ++ [a] := by
    rw [List.ofFn_succ']
    simp
  rw [hsnoc]
  exact List.perm_append_singleton a (List.ofFn k')

/-- MacMahon's inversion $q$-multinomial identity over any commutative semiring `R`:
$\sum_{w \in \mathfrak{S}_M} q^{\mathrm{inv}(w)} = \binom{m}{k_1, \dots, k_n}_q$. -/
theorem sum_pow_inv_eq_qMultinom {R : Type*} [CommSemiring R] (q : R) {n : ℕ} (k : Fin n → ℕ) :
    (∑ w ∈ multiPerms k, q ^ inv w) = QAnalogue.qMultinom q (List.ofFn k) := by
  induction n with
  | zero =>
    have hm : multiPerms k = {[]} := by
      ext w
      simp [mem_multiPerms_iff]
    rw [hm, Finset.sum_singleton, inv_nil, pow_zero, List.ofFn_zero, QAnalogue.qMultinom_nil]
  | succ n₀ ih =>
    rw [← Fin.snoc_init_self k]
    set k' : Fin n₀ → ℕ := Fin.init k
    set a : ℕ := k (Fin.last n₀)
    rw [multiPerms_snoc_eq_biUnion k' a, Finset.sum_biUnion (pairwiseDisjoint_interleaveMax k' a)]
    have hstep :
        (∑ w' ∈ multiPerms k', ∑ u ∈ interleaveMax (n₀ + 1) w' a, q ^ inv u) =
          (∑ w' ∈ multiPerms k', q ^ inv w') * QAnalogue.qBinom q (a + (List.ofFn k').sum) a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' ↦ ?_
      have hw'_lt : ∀ x ∈ w', x < n₀ + 1 := fun x hx ↦ by
        have := mem_of_mem_multiPerms hw' hx; omega
      rw [sum_pow_inv_interleaveMax q (n₀ + 1) w' a hw'_lt, length_of_mem_multiPerms hw',
        sum_ofFn_eq_multSum, add_comm (multSum k') a]
    rw [hstep, ih k', mul_comm, ← QAnalogue.qMultinom_cons,
      QAnalogue.qMultinom_perm q (perm_ofFn_snoc k' a).symm]

/-- Recursive cardinality identity $|\mathfrak{S}_{M' \cup \{n^a\}}| =
|\mathfrak{S}_{M'}| \binom{a + m'}{a}$. -/
theorem card_multiPerms_snoc {n₀ : ℕ} (k' : Fin n₀ → ℕ) (a : ℕ) :
    (multiPerms (Fin.snoc k' a)).card = (multiPerms k').card * (a + multSum k').choose a := by
  have h1 : (multiPerms (Fin.snoc k' a)).card =
      QAnalogue.qMultinom (1 : ℕ) (List.ofFn (Fin.snoc k' a)) := by
    simpa using sum_pow_inv_eq_qMultinom (1 : ℕ) (Fin.snoc k' a)
  have h2 : (multiPerms k').card = QAnalogue.qMultinom (1 : ℕ) (List.ofFn k') := by
    simpa using sum_pow_inv_eq_qMultinom (1 : ℕ) k'
  rw [h1, QAnalogue.qMultinom_perm (1 : ℕ) (perm_ofFn_snoc k' a), QAnalogue.qMultinom_cons,
    QAnalogue.qBinom_one_left, sum_ofFn_eq_multSum, ← h2, Nat.cast_id, mul_comm]

/-- For `1 ≤ n`, $|\mathfrak{S}_{M'}| \cdot |\mathcal{P}(k_n, m')| = |\mathfrak{S}_M|$. -/
theorem card_multiPerms_initMults_mul_card_boundedPartitions {n : ℕ} (k : Fin n → ℕ)
    (hn : 1 ≤ n) :
    (multiPerms (initMults k)).card *
        (boundedPartitions (lastMult k) (multSum (initMults k))).card =
      (multiPerms k).card := by
  rw [← multiPerms_snoc_initMults k hn, card_multiPerms_snoc, card_boundedPartitions]

end MacMahonInversion

end Papers.arxiv_2601_20201
