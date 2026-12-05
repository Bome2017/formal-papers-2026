module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.CubicNormalForm
public import PaperLib.RingTheory.GradedAlgebra.FrobergKoszul
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import PaperLib.RingTheory.Groebner.ToricFiberProduct
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Quadratic Gröbner Bases for Cycle Cut Ideals and Koszulness

This module proves that the set $G_n$ of non-even-sorted quadratic parity-adjusted sorting
binomials generates the cycle cut ideal $I_{C_n}$ and forms a quadratic Gröbner basis with
respect to every weight-refined monomial order $\prec$ induced by $H$, and deduces that the
coordinate ring $K[q_A : A \in \mathcal{E}_n] / I_{C_n}$ is Koszul, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11512.cycleSortingBasis`: the quadratic sorting binomial set $G_n$.
* `Papers.arxiv_2609_11512.IsMultisetPairwiseEvenSorted`: predicate asserting that all pairs in
  the support of a monomial exponent are even-sorted.
* `Papers.arxiv_2609_11512.eq_of_isMultisetPairwiseEvenSorted_of_rho_eq`: uniqueness of a
  pairwise even-sorted monomial in each fiber of arbitrary degree.
* `Papers.arxiv_2609_11512.cycleCutIdeal_eq_span_cycleSortingBasis`: $G_n$ generates $I_{C_n}$.
* `Papers.arxiv_2609_11512.isGroebnerBasis_cycleSortingBasis`: $G_n$ is a Gröbner basis of
  $I_{C_n}$ with respect to `cycleMonomialOrder n m₀`.
* `Papers.arxiv_2609_11512.hasQuadraticGroebnerBasis_cycleCutIdeal`: $I_{C_n}$ admits a
  quadratic Gröbner basis for every $n \ge 3$ (and all $n \ge 1$).
* `Papers.arxiv_2609_11512.isKoszulQuotient_cycleCutIdeal`:
  $K[q_A : A \in \mathcal{E}_n] / I_{C_n}$ is a Koszul algebra for every $n \ge 3$ (and all
  $n \ge 1$).

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`thm:main`) and Section 5 (`lem:Ggenerates`, `thm:GB`,
  `cor:koszul`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11512

open Finset Finsupp MvPolynomial
open scoped MonomialOrder

/-! ### The quadratic sorting binomial set `G_n` -/

/-- The quadratic sorting binomial set
$G_n = \{g_{A, B} : A, B \in \mathcal{E}_n,\, \{A, B\} \text{ not even-sorted}\}$. -/
def cycleSortingBasis (K : Type*) [CommRing K] (n : ℕ) :
    Set (MvPolynomial (EvenSubset n) K) :=
  { f | ∃ (A B : EvenSubset n), ¬ IsEvenSorted A B ∧ f = sortingBinomial K A B }

theorem mem_cycleSortingBasis_iff {K : Type*} [CommRing K] {n : ℕ}
    {f : MvPolynomial (EvenSubset n) K} :
    f ∈ cycleSortingBasis K n ↔
      ∃ (A B : EvenSubset n), ¬ IsEvenSorted A B ∧ f = sortingBinomial K A B :=
  Iff.rfl

theorem cycleSortingBasis_subset_cycleCutIdeal (K : Type*) [CommRing K] (n : ℕ) :
    cycleSortingBasis K n ⊆ cycleCutIdeal K n := by
  rintro _ ⟨A, B, _, rfl⟩
  exact sortingBinomial_mem_cycleCutIdeal K A B

/-- Every element of `cycleSortingBasis K n` is homogeneous of total degree `2`. -/
theorem isHomogeneous_of_mem_cycleSortingBasis {K : Type*} [CommRing K] {n : ℕ}
    {g : MvPolynomial (EvenSubset n) K} (hg : g ∈ cycleSortingBasis K n) :
    g.IsHomogeneous 2 := by
  obtain ⟨A, B, _, rfl⟩ := hg
  rw [sortingBinomial_def]
  exact ((isHomogeneous_X (R := K) (A : EvenSubset n)).mul
      (isHomogeneous_X (R := K) (B : EvenSubset n))).sub
    ((isHomogeneous_X (R := K) ((evenSortPair A B).1 : EvenSubset n)).mul
      (isHomogeneous_X (R := K) ((evenSortPair A B).2 : EvenSubset n)))

/-- Every element of `cycleSortingBasis K n` has total degree at most `2`. -/
theorem totalDegree_le_two_of_mem_cycleSortingBasis {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} {g : MvPolynomial (EvenSubset n) K} (hg : g ∈ cycleSortingBasis K n) :
    g.totalDegree ≤ 2 := by
  obtain ⟨A, B, _, rfl⟩ := hg
  rw [sortingBinomial_def]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

private theorem leadingCoeff_sortingBinomial (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (m₀ : MonomialOrder (EvenSubset n)) {A B : EvenSubset n} (h : ¬ IsEvenSorted A B) :
    (cycleMonomialOrder n m₀).leadingCoeff (sortingBinomial K A B) = 1 := by
  classical
  let u : EvenSubset n →₀ ℕ := Finsupp.single A 1 + Finsupp.single B 1
  let v : EvenSubset n →₀ ℕ :=
    Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1
  have hwt : Finsupp.weight (subsetWeightH n) v < Finsupp.weight (subsetWeightH n) u := by
    simpa [u, v, Finsupp.weight_single] using evenSort_unique_minimizer_H h
  have hlt : v ≺[cycleMonomialOrder n m₀] u :=
    m₀.weightRefinement_lt_of_weight_lt (subsetWeightH n) hwt
  have huv_ne : u ≠ v := fun heq ↦ (lt_irrefl _) (heq ▸ hlt)
  rw [MonomialOrder.leadingCoeff, degree_sortingBinomial K m₀ h,
    sortingBinomial_eq_monomial_sub_monomial]
  simp only [u, v, coeff_sub, coeff_monomial, ↓reduceIte, huv_ne.symm, sub_zero]

private theorem sortingBinomial_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (m₀ : MonomialOrder (EvenSubset n)) {A B : EvenSubset n} (h : ¬ IsEvenSorted A B) :
    sortingBinomial K A B ≠ 0 := by
  intro h0
  have hc := leadingCoeff_sortingBinomial K m₀ h
  rw [h0, MonomialOrder.leadingCoeff_zero] at hc
  exact zero_ne_one hc

/-! ### Pairwise even-sorted monomials of arbitrary degree and generation of `I_{C_n}` -/

/-- A monomial exponent `u : EvenSubset n →₀ ℕ` is *pairwise even-sorted* if every pair of
elements in its support is even-sorted. -/
def IsMultisetPairwiseEvenSorted {n : ℕ} (u : EvenSubset n →₀ ℕ) : Prop :=
  ∀ A ∈ u.support, ∀ B ∈ u.support, IsEvenSorted A B

@[simp]
theorem isMultisetPairwiseEvenSorted_iff {n : ℕ} (u : EvenSubset n →₀ ℕ) :
    IsMultisetPairwiseEvenSorted u ↔
      ∀ A ∈ u.support, ∀ B ∈ u.support, IsEvenSorted A B :=
  Iff.rfl

private theorem prefixCount_comparable_of_isEvenSorted {n : ℕ} {U V : EvenSubset n}
    (h : IsEvenSorted U V) :
    (∀ k ≤ n, prefixCount V.1 k ≤ prefixCount U.1 k) ∨
      (∀ k ≤ n, prefixCount U.1 k ≤ prefixCount V.1 k) := by
  obtain ⟨U', V', hsym, hdom, _⟩ := exists_prefixCount_ge_of_isEvenSorted h
  rcases Sym2.eq_iff.mp hsym with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · rw [hU, hV] at hdom; exact Or.inl hdom
  · rw [hU, hV] at hdom; exact Or.inr hdom

private theorem shape_of_isEvenSorted_of_dom {n : ℕ} {U V : EvenSubset n}
    (hUV : IsEvenSorted U V) (hdom : ∀ k ≤ n, prefixCount V.1 k ≤ prefixCount U.1 k) :
    (U.1.card = V.1.card ∧
      ∀ k ≤ n, prefixCount U.1 k - prefixCount V.1 k ∈ ({0, 1} : Set ℕ)) ∨
    (U.1.card = V.1.card + 2 ∧
      (∀ k ≤ n, prefixCount U.1 k - prefixCount V.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
      ∀ k l, k ≤ l → l ≤ n →
        prefixCount U.1 k - prefixCount V.1 k = 2 →
        prefixCount U.1 l - prefixCount V.1 l = 2) := by
  obtain ⟨U', V', hsym, hdom', hshape⟩ := exists_prefixCount_ge_of_isEvenSorted hUV
  rcases Sym2.eq_iff.mp hsym with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · rw [hU, hV] at hshape; exact hshape
  · rw [hU, hV] at hdom' hshape
    rcases hshape with ⟨hcard, _⟩ | ⟨hcard2, _, _⟩
    · refine Or.inl ⟨hcard.symm, fun k hk ↦ ?_⟩
      have h1 := hdom k hk; have h2 := hdom' k hk
      have hsub : prefixCount U.1 k - prefixCount V.1 k = 0 := by omega
      simp [hsub]
    · have h1 := hdom n le_rfl; have h2 := hdom' n le_rfl
      rw [prefixCount_self, prefixCount_self] at h1 h2
      omega

private theorem eq_of_forall_prefixCount_eq {n : ℕ} {U U' : EvenSubset n}
    (hpre : ∀ k ≤ n, prefixCount U.1 k = prefixCount U'.1 k) :
    U = U' := by
  apply Subtype.ext; ext i
  have h1 := hpre i (le_of_lt i.isLt)
  have h2 := hpre ((i : ℕ) + 1) i.isLt
  rw [prefixCount_step, prefixCount_step, h1] at h2
  by_cases hi : i ∈ U.1 <;> by_cases hi' : i ∈ U'.1 <;> simp_all

private theorem exists_perm_antitone :
    ∀ {d : ℕ} (f : Fin d → ℕ), ∃ σ : Equiv.Perm (Fin d), ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)
  | 0, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | d + 1, f => by
    obtain ⟨j_max, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 j_max
    obtain ⟨σ', hσ'⟩ := exists_perm_antitone (fun k : Fin d ↦ f (τ k.succ))
    let σ'ext : Equiv.Perm (Fin (d + 1)) :=
      { toFun := Fin.cases 0 (fun k ↦ (σ' k).succ)
        invFun := Fin.cases 0 (fun k ↦ (σ'.symm k).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun k ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun k ↦ by simp) i }
    let σ : Equiv.Perm (Fin (d + 1)) := σ'ext.trans τ
    refine ⟨σ, fun i j ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · intro _
      change f (τ (σ'ext j)) ≤ f (τ (σ'ext 0))
      have h0 : σ'ext 0 = 0 := by simp [σ'ext]
      rw [h0, Equiv.swap_apply_left]
      exact hmax _ (Finset.mem_univ _)
    · refine Fin.cases (fun h0 ↦ absurd h0 (Nat.not_succ_le_zero _)) (fun j' hij' ↦ ?_) j
      change f (τ (σ'ext j'.succ)) ≤ f (τ (σ'ext i'.succ))
      have hs1 : σ'ext j'.succ = (σ' j').succ := by simp [σ'ext]
      have hs2 : σ'ext i'.succ = (σ' i').succ := by simp [σ'ext]
      rw [hs1, hs2]
      exact hσ' i' j' (Nat.succ_le_succ_iff.mp hij')

private theorem exists_tuple_prefixCount_mono {n : ℕ} (u : EvenSubset n →₀ ℕ)
    (hu : IsMultisetPairwiseEvenSorted u) :
    ∃ A : Fin (u.sum fun _ k ↦ k) → EvenSubset n,
      u = ∑ j, Finsupp.single (A j) 1 ∧
      (∀ i j, IsEvenSorted (A i) (A j)) ∧
      (∀ i j, i ≤ j → ∀ k ≤ n, prefixCount (A j).1 k ≤ prefixCount (A i).1 k) := by
  classical
  have hex₀ : ∀ w : EvenSubset n →₀ ℕ,
      ∃ A₀ : Fin (w.sum fun _ k ↦ k) → EvenSubset n, w = ∑ j, Finsupp.single (A₀ j) 1 := by
    intro w
    induction w using Finsupp.induction with
    | zero => exact ⟨Fin.elim0, (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j).symm⟩
    | single_add X c w₀ hX hc ih =>
      obtain ⟨A₀, hA₀⟩ := ih
      have hsum : (Finsupp.single X c + w₀).sum (fun _ k ↦ k) = c + w₀.sum (fun _ k ↦ k) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      let e : Fin ((Finsupp.single X c + w₀).sum fun _ k ↦ k) ≃
          Fin c ⊕ Fin (w₀.sum fun _ k ↦ k) :=
        (finCongr hsum).trans finSumFinEquiv.symm
      refine ⟨fun j ↦ Sum.elim (fun _ ↦ X) A₀ (e j), ?_⟩
      change Finsupp.single X c + w₀ = ∑ j, Finsupp.single (Sum.elim (fun _ ↦ X) A₀ (e j)) 1
      rw [Equiv.sum_comp e (fun z ↦ Finsupp.single (Sum.elim (fun _ ↦ X) A₀ z) 1),
        Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finsupp.smul_single, smul_eq_mul, mul_one, ← hA₀]
  obtain ⟨A₀, hA₀⟩ := hex₀ u
  have hmem₀ : ∀ j, A₀ j ∈ u.support := by
    intro j
    have hsum_apply (s : Finset (Fin (u.sum fun _ k ↦ k)))
        (f : Fin (u.sum fun _ k ↦ k) → EvenSubset n →₀ ℕ) (x : EvenSubset n) :
        (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hA₀, Finsupp.mem_support_iff, hsum_apply]
    have hpos : 0 < (Finsupp.single (A₀ j) 1) (A₀ j) := by simp
    have hle : (Finsupp.single (A₀ j) 1) (A₀ j) ≤
        ∑ i : Fin (u.sum fun _ k ↦ k), (Finsupp.single (A₀ i) 1) (A₀ j) :=
      Finset.single_le_sum
        (f := fun i : Fin (u.sum fun _ k ↦ k) ↦ (Finsupp.single (A₀ i) 1) (A₀ j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_antitone (fun j ↦ pathSum (A₀ j).1)
  let A : Fin (u.sum fun _ k ↦ k) → EvenSubset n := A₀ ∘ σ
  refine ⟨A, ?_, fun i j ↦ hu _ (hmem₀ (σ i)) _ (hmem₀ (σ j)), ?_⟩
  · conv_lhs => rw [hA₀]
    exact (Equiv.sum_comp σ fun j ↦ Finsupp.single (A₀ j) 1).symm
  · intro i j hij
    have hps : pathSum (A j).1 ≤ pathSum (A i).1 := hσ i j hij
    rcases prefixCount_comparable_of_isEvenSorted (hu _ (hmem₀ (σ i)) _ (hmem₀ (σ j))) with
      hdom | hdom
    · exact hdom
    · intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [prefixCount_def]
      · have hkIcc : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hkpos, hk⟩
        have heq_sum : ∑ l ∈ Finset.Icc 1 n, prefixCount (A i).1 l =
            ∑ l ∈ Finset.Icc 1 n, prefixCount (A j).1 l :=
          le_antisymm (Finset.sum_le_sum fun l hl ↦ hdom l (Finset.mem_Icc.mp hl).2) hps
        have heq_l : ∀ l ∈ Finset.Icc 1 n, prefixCount (A i).1 l = prefixCount (A j).1 l :=
          (Finset.sum_eq_sum_iff_of_le fun l hl ↦ hdom l (Finset.mem_Icc.mp hl).2).mp heq_sum
        exact (heq_l k hkIcc).ge

private theorem tuple_eq_of_isEvenSorted_of_prefixCount_mono {n d : ℕ} (hd : 1 ≤ d)
    {A B : Fin d → EvenSubset n}
    (hAsort : ∀ i j, IsEvenSorted (A i) (A j))
    (hBsort : ∀ i j, IsEvenSorted (B i) (B j))
    (hAmono : ∀ i j, i ≤ j → ∀ k ≤ n, prefixCount (A j).1 k ≤ prefixCount (A i).1 k)
    (hBmono : ∀ i j, i ≤ j → ∀ k ≤ n, prefixCount (B j).1 k ≤ prefixCount (B i).1 k)
    (hchar : ∑ j : Fin d, charVec (A j).1 = ∑ j : Fin d, charVec (B j).1) :
    ∀ j : Fin d, A j = B j := by
  let i₀ : Fin d := ⟨0, hd⟩
  let i₁ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hi₀_le : ∀ j : Fin d, i₀ ≤ j := fun _ ↦ Nat.zero_le _
  have hle_i₁ : ∀ j : Fin d, j ≤ i₁ := fun j ↦ Nat.le_sub_one_of_lt j.isLt
  have hcard_sum : ∑ j : Fin d, (A j).1.card = ∑ j : Fin d, (B j).1.card := by
    have hsum_fn (s : Finset (Fin d)) (f : Fin d → Fin n →₀ ℕ) (i : Fin n) :
        (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hsum_k (X : Fin d → EvenSubset n) :
        ∑ j : Fin d, (X j).1.card =
          ∑ i : Fin n, (∑ j : Fin d, charVec (X j).1) i := by
      simp only [hsum_fn, charVec_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_k A, hsum_k B, hchar]
  have hcard_n : ∀ j : Fin d, (A j).1.card = (B j).1.card := by
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hspA : (A i₀).1.card ≤ (A i₁).1.card + 2 := by
      rcases shape_of_isEvenSorted_of_dom (hAsort i₀ i₁) (hAmono i₀ i₁ (hi₀_le i₁)) with
        ⟨h1, _⟩ | ⟨h2, _, _⟩ <;> omega
    have hspB : (B i₀).1.card ≤ (B i₁).1.card + 2 := by
      rcases shape_of_isEvenSorted_of_dom (hBsort i₀ i₁) (hBmono i₀ i₁ (hi₀_le i₁)) with
        ⟨h1, _⟩ | ⟨h2, _, _⟩ <;> omega
    have hex1 : ∃ j₁ : Fin d, (B j₁).1.card < (A j₁).1.card := by
      by_contra hle; push Not at hle
      exact hj₀ ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hcard_sum j₀
        (Finset.mem_univ j₀))
    have hex2 : ∃ j₂ : Fin d, (A j₂).1.card < (B j₂).1.card := by
      by_contra hle; push Not at hle
      exact hj₀ ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hcard_sum.symm j₀
        (Finset.mem_univ j₀)).symm
    obtain ⟨j₁, hj₁⟩ := hex1
    obtain ⟨j₂, hj₂⟩ := hex2
    have hA_j₁_le : (A j₁).1.card ≤ (A i₀).1.card := by
      simpa [prefixCount_self] using hAmono i₀ j₁ (hi₀_le j₁) n le_rfl
    have hA_i₁_le : (A i₁).1.card ≤ (A j₂).1.card := by
      simpa [prefixCount_self] using hAmono j₂ i₁ (hle_i₁ j₂) n le_rfl
    have hB_j₂_le : (B j₂).1.card ≤ (B i₀).1.card := by
      simpa [prefixCount_self] using hBmono i₀ j₂ (hi₀_le j₂) n le_rfl
    have hB_i₁_le : (B i₁).1.card ≤ (B j₁).1.card := by
      simpa [prefixCount_self] using hBmono j₁ i₁ (hle_i₁ j₁) n le_rfl
    obtain ⟨mA, hmA⟩ := (A i₁).2
    obtain ⟨mB, hmB⟩ := (B i₁).2
    obtain ⟨mA₁, hmA₁⟩ := (A j₁).2
    obtain ⟨mB₁, hmB₁⟩ := (B j₁).2
    obtain ⟨mA₂, hmA₂⟩ := (A j₂).2
    obtain ⟨mB₂, hmB₂⟩ := (B j₂).2
    have hm_eq : mA = mB := by omega
    have hA1_eq : (A j₁).1.card = mA + mA + 2 := by omega
    have hB1_eq : (B j₁).1.card = mA + mA := by omega
    have hA2_eq : (A j₂).1.card = mA + mA := by omega
    have hB2_eq : (B j₂).1.card = mA + mA + 2 := by omega
    rcases le_total j₁ j₂ with h12 | h21
    · have hB12 : (B j₂).1.card ≤ (B j₁).1.card := by
        simpa [prefixCount_self] using hBmono j₁ j₂ h12 n le_rfl
      omega
    · have hA21 : (A j₁).1.card ≤ (A j₂).1.card := by
        simpa [prefixCount_self] using hAmono j₂ j₁ h21 n le_rfl
      omega
  have hdown : ∀ m ≤ n, ∀ j : Fin d,
      prefixCount (A j).1 (n - m) = prefixCount (B j).1 (n - m) := by
    intro m
    induction m with
    | zero =>
      intro _ j
      simpa only [Nat.sub_zero, prefixCount_self] using hcard_n j
    | succ m ih =>
      intro hm j
      have hsucc : n - m = (n - (m + 1)) + 1 := by omega
      have ih' : ∀ l : Fin d,
          prefixCount (A l).1 ((n - (m + 1)) + 1) = prefixCount (B l).1 ((n - (m + 1)) + 1) := by
        intro l; rw [← hsucc]; exact ih (Nat.le_of_succ_le hm) l
      let i : Fin n := ⟨n - (m + 1), by omega⟩
      let sA : Fin d → ℕ := fun l ↦ if i ∈ (A l).1 then 1 else 0
      let sB : Fin d → ℕ := fun l ↦ if i ∈ (B l).1 then 1 else 0
      have hs_sum : ∑ l : Fin d, sA l = ∑ l : Fin d, sB l := by
        have hsum_fn (s : Finset (Fin d)) (f : Fin d → Fin n →₀ ℕ) (idx : Fin n) :
            (∑ l ∈ s, f l) idx = ∑ l ∈ s, f l idx := by
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha _ => simp [Finset.sum_insert ha]
        have h1 := DFunLike.congr_fun hchar i
        simpa only [hsum_fn, charVec_apply, sA, sB] using h1
      have hstepA (l : Fin d) : prefixCount (A l).1 (n - (m + 1)) + sA l =
          prefixCount (A l).1 ((n - (m + 1)) + 1) := by
        simpa [i, sA] using (prefixCount_step (A l).1 i).symm
      have hstepB (l : Fin d) : prefixCount (B l).1 (n - (m + 1)) + sB l =
          prefixCount (B l).1 ((n - (m + 1)) + 1) := by
        simpa [i, sB] using (prefixCount_step (B l).1 i).symm
      have hs_eq : sA = sB := by
        by_contra hne
        have hex1 : ∃ j₁ : Fin d, sB j₁ < sA j₁ := by
          by_contra hle; push Not at hle
          exact hne (funext fun l ↦
            (Finset.sum_eq_sum_iff_of_le fun r _ ↦ hle r).mp hs_sum l (Finset.mem_univ l))
        have hex2 : ∃ j₂ : Fin d, sA j₂ < sB j₂ := by
          by_contra hle; push Not at hle
          exact hne (funext fun l ↦
            ((Finset.sum_eq_sum_iff_of_le fun r _ ↦ hle r).mp hs_sum.symm l
              (Finset.mem_univ l)).symm)
        obtain ⟨j₁, hj₁⟩ := hex1
        obtain ⟨j₂, hj₂⟩ := hex2
        have hsA1 : sA j₁ = 1 := by
          change (if i ∈ (A j₁).1 then 1 else 0) = 1
          change (if i ∈ (B j₁).1 then 1 else 0) < (if i ∈ (A j₁).1 then 1 else 0) at hj₁
          split_ifs at hj₁ ⊢ <;> omega
        have hsB1 : sB j₁ = 0 := by
          change (if i ∈ (B j₁).1 then 1 else 0) = 0
          change (if i ∈ (B j₁).1 then 1 else 0) < (if i ∈ (A j₁).1 then 1 else 0) at hj₁
          split_ifs at hj₁ ⊢ <;> omega
        have hsA2 : sA j₂ = 0 := by
          change (if i ∈ (A j₂).1 then 1 else 0) = 0
          change (if i ∈ (A j₂).1 then 1 else 0) < (if i ∈ (B j₂).1 then 1 else 0) at hj₂
          split_ifs at hj₂ ⊢ <;> omega
        have hsB2 : sB j₂ = 1 := by
          change (if i ∈ (B j₂).1 then 1 else 0) = 1
          change (if i ∈ (A j₂).1 then 1 else 0) < (if i ∈ (B j₂).1 then 1 else 0) at hj₂
          split_ifs at hj₂ ⊢ <;> omega
        rcases le_total j₁ j₂ with h12 | h21
        · have hA12 := hAmono j₁ j₂ h12 (n - (m + 1)) (by omega)
          have hstA1 := hstepA j₁; have hstA2 := hstepA j₂
          have hstB1 := hstepB j₁; have hstB2 := hstepB j₂
          have hV1 := ih' j₁; have hV2 := ih' j₂
          have hgap2 : prefixCount (B j₁).1 (n - (m + 1)) -
              prefixCount (B j₂).1 (n - (m + 1)) = 2 := by
            rcases shape_of_isEvenSorted_of_dom (hBsort j₁ j₂) (hBmono j₁ j₂ h12) with
              ⟨_, h01⟩ | ⟨_, h012, _⟩
            · have h0 := h01 (n - (m + 1)) (by omega)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
            · have h0 := h012 (n - (m + 1)) (by omega)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
          rcases shape_of_isEvenSorted_of_dom (hBsort j₁ j₂) (hBmono j₁ j₂ h12) with
            ⟨_, h01⟩ | ⟨_, _, hterm⟩
          · have h0 := h01 (n - (m + 1)) (by omega)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
          · have hnext := hterm (n - (m + 1)) ((n - (m + 1)) + 1) (Nat.le_succ _) (by omega) hgap2
            omega
        · have hB21 := hBmono j₂ j₁ h21 (n - (m + 1)) (by omega)
          have hstA1 := hstepA j₁; have hstA2 := hstepA j₂
          have hstB1 := hstepB j₁; have hstB2 := hstepB j₂
          have hV1 := ih' j₁; have hV2 := ih' j₂
          have hgap2 : prefixCount (A j₂).1 (n - (m + 1)) -
              prefixCount (A j₁).1 (n - (m + 1)) = 2 := by
            rcases shape_of_isEvenSorted_of_dom (hAsort j₂ j₁) (hAmono j₂ j₁ h21) with
              ⟨_, h01⟩ | ⟨_, h012, _⟩
            · have h0 := h01 (n - (m + 1)) (by omega)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
            · have h0 := h012 (n - (m + 1)) (by omega)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
          rcases shape_of_isEvenSorted_of_dom (hAsort j₂ j₁) (hAmono j₂ j₁ h21) with
            ⟨_, h01⟩ | ⟨_, _, hterm⟩
          · have h0 := h01 (n - (m + 1)) (by omega)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0; omega
          · have hnext := hterm (n - (m + 1)) ((n - (m + 1)) + 1) (Nat.le_succ _) (by omega) hgap2
            omega
      have hstA := hstepA j; have hstB := hstepB j; have hVj := ih' j
      have hsj : sA j = sB j := congrFun hs_eq j
      omega
  intro j
  refine eq_of_forall_prefixCount_eq fun k hk ↦ ?_
  have h1 := hdown (n - k) (by omega) j
  rwa [Nat.sub_sub_self hk] at h1

/-- Any two pairwise even-sorted monomial exponents in the same fiber of the cycle cut map are
equal. -/
theorem eq_of_isMultisetPairwiseEvenSorted_of_rho_eq {n : ℕ} {u v : EvenSubset n →₀ ℕ}
    (hu : IsMultisetPairwiseEvenSorted u) (hv : IsMultisetPairwiseEvenSorted v)
    (hrho : rho u = rho v)
    (hdeg : u.sum (fun _ k ↦ k) = v.sum (fun _ k ↦ k)) :
    u = v := by
  by_cases hd0 : u.sum (fun _ k ↦ k) = 0
  · have hu0 : u = 0 := by
      ext X; by_contra hX
      rw [Finsupp.zero_apply] at hX
      have hle : u X ≤ u.sum (fun _ k ↦ k) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hX)
      omega
    have hv0 : v = 0 := by
      ext X; by_contra hX
      rw [Finsupp.zero_apply] at hX
      have hle : v X ≤ v.sum (fun _ k ↦ k) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hX)
      omega
    exact hu0.trans hv0.symm
  · obtain ⟨A, hAu, hAsort, hAmono⟩ := exists_tuple_prefixCount_mono u hu
    obtain ⟨B, hBv, hBsort, hBmono⟩ := exists_tuple_prefixCount_mono v hv
    let eFin : Fin (v.sum fun _ k ↦ k) ≃ Fin (u.sum fun _ k ↦ k) := finCongr hdeg.symm
    let B' : Fin (u.sum fun _ k ↦ k) → EvenSubset n := B ∘ eFin.symm
    have hB'v : v = ∑ j, Finsupp.single (B' j) 1 := by
      rw [hBv]; exact (Equiv.sum_comp eFin.symm fun j ↦ Finsupp.single (B j) 1).symm
    have hB'mono : ∀ i j, i ≤ j → ∀ k ≤ n, prefixCount (B' j).1 k ≤ prefixCount (B' i).1 k :=
      fun i j hij ↦ hBmono (eFin.symm i) (eFin.symm j) hij
    have hrho_tuple (X : Fin (u.sum fun _ k ↦ k) → EvenSubset n) :
        rho (∑ j, Finsupp.single (X j) 1) = ∑ j, charVec (X j).1 := by
      rw [rho_def, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
    have hchar : ∑ j, charVec (A j).1 = ∑ j, charVec (B' j).1 := by
      rw [← hrho_tuple A, ← hrho_tuple B', ← hAu, ← hB'v, hrho]
    have hAB := tuple_eq_of_isEvenSorted_of_prefixCount_mono (Nat.one_le_iff_ne_zero.mpr hd0)
      hAsort (fun i j ↦ hBsort _ _) hAmono hB'mono hchar
    rw [hAu, hB'v]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [B']; rw [hAB j]

private theorem sorting_step_sub_eq_mul {K : Type*} [CommRing K] {n : ℕ}
    (r : EvenSubset n →₀ ℕ) (A B : EvenSubset n) :
    monomial (r + (Finsupp.single A 1 + Finsupp.single B 1)) (1 : K) -
      monomial (r + (Finsupp.single (evenSortPair A B).1 1 +
        Finsupp.single (evenSortPair A B).2 1)) 1 =
    monomial r 1 * sortingBinomial K A B := by
  rw [sortingBinomial_eq_monomial_sub_monomial, mul_sub, monomial_mul_monomial,
    monomial_mul_monomial, one_mul]

/-- Every monomial `monomial u 1` admits a chain of quadratic sorting reductions in
`cycleSortingBasis K n` to a pairwise even-sorted monomial `monomial u₀ 1` in the same fiber,
with every intermediate step bounded above by `u` in `cycleMonomialOrder n m₀`. -/
theorem exists_isMultisetPairwiseEvenSorted_standardRep (K : Type*) [CommRing K] [Nontrivial K]
    {n : ℕ} (m₀ : MonomialOrder (EvenSubset n)) (u : EvenSubset n →₀ ℕ) :
    ∃ (u₀ : EvenSubset n →₀ ℕ) (k : ℕ) (q g : Fin k → MvPolynomial (EvenSubset n) K),
      IsMultisetPairwiseEvenSorted u₀ ∧
      rho u₀ = rho u ∧
      u₀.sum (fun _ c ↦ c) = u.sum (fun _ c ↦ c) ∧
      (∀ i, g i ∈ cycleSortingBasis K n) ∧
      (monomial u (1 : K) - monomial u₀ 1 = ∑ i, q i * g i) ∧
      (∀ i, (cycleMonomialOrder n m₀).toWithBotSyn
          ((cycleMonomialOrder n m₀).withBotDegree (g i) +
            (cycleMonomialOrder n m₀).withBotDegree (q i)) ≤
        (cycleMonomialOrder n m₀).toWithBotSyn
          ((cycleMonomialOrder n m₀).withBotDegree (monomial u (1 : K)))) := by
  classical
  let m := cycleMonomialOrder n m₀
  induction hW : Finsupp.weight (subsetWeightH n) u
      using Nat.strong_induction_on generalizing u with
  | ind W ih =>
    by_cases hsorted : IsMultisetPairwiseEvenSorted u
    · exact ⟨u, 0, Fin.elim0, Fin.elim0, hsorted, rfl, rfl, fun i ↦ Fin.elim0 i, by simp,
        fun i ↦ Fin.elim0 i⟩
    · rw [isMultisetPairwiseEvenSorted_iff] at hsorted
      push Not at hsorted
      obtain ⟨A, hAu, B, hBu, hAB⟩ := hsorted
      have hne : A ≠ B := fun h ↦ hAB (h ▸ isEvenSorted_self A)
      have hle_u : Finsupp.single A 1 + Finsupp.single B 1 ≤ u := by
        intro X
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hXA : A = X
        · subst hXA; simp [Ne.symm hne, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hAu)]
        · by_cases hXB : B = X
          · subst hXB; simp [hXA, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hBu)]
          · simp [hXA, hXB]
      let r : EvenSubset n →₀ ℕ := u - (Finsupp.single A 1 + Finsupp.single B 1)
      have hu_eq : u = r + (Finsupp.single A 1 + Finsupp.single B 1) :=
        (tsub_add_cancel_of_le hle_u).symm
      let A' := (evenSortPair A B).1
      let B' := (evenSortPair A B).2
      let u' : EvenSubset n →₀ ℕ := r + (Finsupp.single A' 1 + Finsupp.single B' 1)
      have hwt_lt : Finsupp.weight (subsetWeightH n) u' < W := by
        rw [← hW, hu_eq]
        simp only [u', map_add, Finsupp.weight_single, one_smul]
        have hmin := evenSort_unique_minimizer_H hAB
        dsimp [A', B']
        omega
      obtain ⟨u₀, k, q', g', hs₀, hrho₀, hdeg₀, hg₀, hsum₀, hbound₀⟩ := ih _ hwt_lt u' rfl
      refine ⟨u₀, k + 1, Fin.cons (monomial r 1) q', Fin.cons (sortingBinomial K A B) g',
        hs₀, ?_, ?_, ?_, ?_, ?_⟩
      · refine hrho₀.trans ?_
        rw [hu_eq]
        simp only [u', rho_def, map_add, Finsupp.linearCombination_single, one_smul]
        rw [charVec_evenSortPair_add A B]
      · refine hdeg₀.trans ?_
        rw [hu_eq]
        dsimp only [u']
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp [Finsupp.sum_single_index]
      · intro i
        refine Fin.cases ?_ (fun j ↦ hg₀ j) i
        exact ⟨A, B, hAB, rfl⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← hsum₀]
        have hstep : monomial u (1 : K) - monomial u' 1 = monomial r 1 * sortingBinomial K A B := by
          rw [hu_eq]; exact sorting_step_sub_eq_mul r A B
        linear_combination hstep
      · have hu'_le_u : u' ≼[m] u :=
          (m₀.weightRefinement_lt_of_weight_lt (subsetWeightH n) (hW ▸ hwt_lt)).le
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          have hg_ne : sortingBinomial K A B ≠ 0 := sortingBinomial_ne_zero K m₀ hAB
          have hqr_ne : monomial r (1 : K) ≠ 0 := monomial_eq_zero.not.mpr one_ne_zero
          have hdeg_r : (cycleMonomialOrder n m₀).degree (monomial r (1 : K)) = r := by
            simp [MonomialOrder.degree_monomial]
          rw [((cycleMonomialOrder n m₀).withBotDegree_eq_coe_degree_iff
              (sortingBinomial K A B)).mpr hg_ne,
            ((cycleMonomialOrder n m₀).withBotDegree_eq_coe_degree_iff
              (monomial r (1 : K))).mpr hqr_ne]
          simp only [MonomialOrder.withBotDegree_monomial, one_ne_zero, ↓reduceIte]
          change (cycleMonomialOrder n m₀).toWithBotSyn
              (↑((cycleMonomialOrder n m₀).degree (sortingBinomial K A B)) +
                ↑((cycleMonomialOrder n m₀).degree (monomial r (1 : K)))) ≤
            (cycleMonomialOrder n m₀).toWithBotSyn ↑u
          rw [degree_sortingBinomial K m₀ hAB, hdeg_r, ← WithBot.coe_add,
            MonomialOrder.toWithBotSyn_apply_coe]
          exact WithBot.coe_le_coe.mpr (by rw [add_comm, ← hu_eq]; exact le_rfl)
        · simp only [Fin.cons_succ]
          refine (hbound₀ j).trans ?_
          simp only [MonomialOrder.withBotDegree_monomial, one_ne_zero, ↓reduceIte,
            MonomialOrder.toWithBotSyn_apply_coe]
          exact WithBot.coe_le_coe.mpr hu'_le_u

private noncomputable def finLexMonomialOrder (n : ℕ) : MonomialOrder (EvenSubset n) :=
  let e := Fintype.equivFin (EvenSubset n)
  let mLex := MonomialOrder.lex (σ := Fin (Fintype.card (EvenSubset n)))
  { syn := mLex.syn
    isOrderedAddMonoid_syn := mLex.isOrderedAddMonoid_syn
    toSyn := (Finsupp.domCongr e).trans mLex.toSyn
    toSyn_monotone := fun _ _ h ↦ mLex.toSyn_monotone (fun i ↦ h (e.symm i)) }

/-- The quadratic sorting binomial set `cycleSortingBasis K n` generates `cycleCutIdeal K n`
for every $n \ge 1$. -/
theorem cycleCutIdeal_eq_span_cycleSortingBasis (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    cycleCutIdeal K n = Ideal.span (cycleSortingBasis K n) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (cycleSortingBasis_subset_cycleCutIdeal K n))
  rw [cycleCutIdeal_eq_toricIdeal, TauCeti.toricIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨u, v, huv, rfl⟩
  let m₀ : MonomialOrder (EvenSubset n) := finLexMonomialOrder n
  obtain ⟨u₀, ku, qu, gu, hsu, hrhou, hdegu, hgu, hsumu, _⟩ :=
    exists_isMultisetPairwiseEvenSorted_standardRep K m₀ u
  obtain ⟨v₀, kv, qv, gv, hsv, hrhov, hdegv, hgv, hsumv, _⟩ :=
    exists_isMultisetPairwiseEvenSorted_standardRep K m₀ v
  have hrho_uv : rho u = rho v := by
    ext i
    have hi := DFunLike.congr_fun huv (Sum.inl i)
    have hproj (w : EvenSubset n →₀ ℕ) :
        (Finsupp.linearCombination ℕ (cycleCutExponent n) w) (Sum.inl i) = rho w i := by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb => simp [map_add, iha, ihb]
      | single A k => simp [Finsupp.linearCombination_single]
    rwa [← hproj u, ← hproj v]
  have hdeg_uv : u.sum (fun _ c ↦ c) = v.sum (fun _ c ↦ c) := by
    have h0 := DFunLike.congr_fun huv (Sum.inl ⟨0, by omega⟩)
    have h1 := DFunLike.congr_fun huv (Sum.inr ⟨0, by omega⟩)
    have hsd (w : EvenSubset n →₀ ℕ) :
        (Finsupp.linearCombination ℕ (cycleCutExponent n) w) (Sum.inl ⟨0, by omega⟩) +
          (Finsupp.linearCombination ℕ (cycleCutExponent n) w) (Sum.inr ⟨0, by omega⟩) =
          w.sum (fun _ c ↦ c) := by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb =>
        simp only [map_add, Finsupp.add_apply]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← iha, ← ihb]; omega
      | single A k =>
        simp only [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
          cycleCutExponent_apply_inl, cycleCutExponent_apply_inr, Finsupp.sum_single_index]
        split_ifs <;> omega
    rw [← hsd u, ← hsd v, h0, h1]
  have hu₀_eq_v₀ : u₀ = v₀ :=
    eq_of_isMultisetPairwiseEvenSorted_of_rho_eq hsu hsv
      (hrhou.trans (hrho_uv.trans hrhov.symm)) (hdegu.trans (hdeg_uv.trans hdegv.symm))
  have hmem_u : monomial u (1 : K) - monomial u₀ 1 ∈ Ideal.span (cycleSortingBasis K n) := by
    rw [hsumu]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hgu i))
  have hmem_v : monomial v (1 : K) - monomial v₀ 1 ∈ Ideal.span (cycleSortingBasis K n) := by
    rw [hsumv]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hgv i))
  have hdiff : monomial u (1 : K) - monomial v 1 =
      (monomial u (1 : K) - monomial u₀ 1) - (monomial v (1 : K) - monomial v₀ 1) := by
    rw [hu₀_eq_v₀]; ring
  rw [hdiff]
  exact Ideal.sub_mem _ hmem_u hmem_v

/-! ### Gröbner basis of `I_{C_n}`, main theorem, and Koszulness -/

private theorem exists_finsupp_of_fin_sum {K : Type*} [Field K] {n : ℕ}
    (m : MonomialOrder (EvenSubset n)) (bound : WithBot m.syn) :
    ∀ {k : ℕ} (q g : Fin k → MvPolynomial (EvenSubset n) K),
      (∀ i, g i ∈ cycleSortingBasis K n) →
      (∀ i, m.toWithBotSyn (m.withBotDegree (g i)) + m.toWithBotSyn (m.withBotDegree (q i)) ≤
        bound) →
      ∃ c : cycleSortingBasis K n →₀ MvPolynomial (EvenSubset n) K,
        Finsupp.linearCombination _
          (fun b : cycleSortingBasis K n ↦ (b : MvPolynomial (EvenSubset n) K)) c =
          ∑ i, q i * g i ∧
        ∀ b : cycleSortingBasis K n,
          m.toWithBotSyn (m.withBotDegree (b : MvPolynomial (EvenSubset n) K)) +
            m.toWithBotSyn (m.withBotDegree (c b)) ≤ bound
  | 0, _, _, _, _ => ⟨0, by simp, fun b ↦ by
      simp [MonomialOrder.withBotDegree_zero, MonomialOrder.toWithBotSyn_apply_bot]⟩
  | k + 1, q, g, hg, hb => by
    obtain ⟨c', hc'_sum, hc'_deg⟩ :=
      exists_finsupp_of_fin_sum m bound (fun i : Fin k ↦ q i.succ) (fun i : Fin k ↦ g i.succ)
        (fun i ↦ hg i.succ) (fun i ↦ hb i.succ)
    refine ⟨Finsupp.single ⟨g 0, hg 0⟩ (q 0) + c', ?_, ?_⟩
    · rw [map_add, Finsupp.linearCombination_single, smul_eq_mul, hc'_sum, Fin.sum_univ_succ]
    · intro b
      rw [Finsupp.add_apply]
      have hadd := add_le_add_right (m.withBotDegree_add_le
        (f := (Finsupp.single ⟨g 0, hg 0⟩ (q 0)) b) (g := c' b))
        (m.toWithBotSyn (m.withBotDegree (b : MvPolynomial (EvenSubset n) K)))
      refine hadd.trans ?_
      rcases le_total
          (m.toWithBotSyn (m.withBotDegree ((Finsupp.single ⟨g 0, hg 0⟩ (q 0)) b)))
          (m.toWithBotSyn (m.withBotDegree (c' b))) with hle | hle
      · rw [sup_of_le_right hle]
        exact hc'_deg b
      · rw [sup_of_le_left hle]
        by_cases hgb : (⟨g 0, hg 0⟩ : cycleSortingBasis K n) = b
        · have hgb1 : g 0 = b.1 := congrArg Subtype.val hgb
          simp only [hgb, Finsupp.single_eq_same]
          rw [← hgb1]
          exact hb 0
        · simp [Finsupp.single_eq_of_ne (Ne.symm hgb), MonomialOrder.withBotDegree_zero,
            MonomialOrder.toWithBotSyn_apply_bot]

private theorem isRemainder_monomial_sub_monomial_zero {K : Type*} [Field K] {n : ℕ}
    (m₀ : MonomialOrder (EvenSubset n)) {u v : EvenSubset n →₀ ℕ}
    (hrho : rho u = rho v) (hdeg : u.sum (fun _ c ↦ c) = v.sum (fun _ c ↦ c)) :
    (cycleMonomialOrder n m₀).IsRemainder
      (monomial u (1 : K) - monomial v 1) (cycleSortingBasis K n) 0 := by
  classical
  let m := cycleMonomialOrder n m₀
  by_cases huv : u = v
  · subst huv
    rw [sub_self, MonomialOrder.isRemainder_iff]
    refine ⟨⟨0, by simp, fun b ↦ ?_⟩, fun u hu ↦ absurd hu (by simp)⟩
    simp only [Finsupp.zero_apply, MonomialOrder.withBotDegree_zero,
      MonomialOrder.toWithBotSyn_apply_bot, WithBot.add_bot, le_refl]
  · obtain ⟨u₀, ku, qu, gu, hsu, hrhou, hdegu, hgu, hsumu, hboundu⟩ :=
      exists_isMultisetPairwiseEvenSorted_standardRep K m₀ u
    obtain ⟨v₀, kv, qv, gv, hsv, hrhov, hdegv, hgv, hsumv, hboundv⟩ :=
      exists_isMultisetPairwiseEvenSorted_standardRep K m₀ v
    have hu₀_eq_v₀ : u₀ = v₀ :=
      eq_of_isMultisetPairwiseEvenSorted_of_rho_eq hsu hsv
        (hrhou.trans (hrho.trans hrhov.symm)) (hdegu.trans (hdeg.trans hdegv.symm))
    have hcoeff_u : (monomial u (1 : K) - monomial v 1).coeff u = 1 := by
      simp [coeff_monomial, Ne.symm huv]
    have hcoeff_v : (monomial u (1 : K) - monomial v 1).coeff v = -1 := by
      simp [coeff_monomial, huv]
    have hdiff_ne : monomial u (1 : K) - monomial v 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ huv ((monomial_left_inj one_ne_zero).mp h)
    have hu_le : m.toWithBotSyn (m.withBotDegree (monomial u (1 : K))) ≤
        m.toWithBotSyn (m.withBotDegree (monomial u (1 : K) - monomial v 1)) := by
      have hwb : m.withBotDegree (monomial u (1 : K)) = (u : WithBot (EvenSubset n →₀ ℕ)) := by
        simp [m.withBotDegree_monomial]
      rw [hwb,
        (m.withBotDegree_eq_coe_degree_iff (monomial u (1 : K) - monomial v 1)).mpr hdiff_ne,
        MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
        WithBot.coe_le_coe]
      exact m.le_degree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_u]; exact one_ne_zero))
    have hv_le : m.toWithBotSyn (m.withBotDegree (monomial v (1 : K))) ≤
        m.toWithBotSyn (m.withBotDegree (monomial u (1 : K) - monomial v 1)) := by
      have hwb : m.withBotDegree (monomial v (1 : K)) = (v : WithBot (EvenSubset n →₀ ℕ)) := by
        simp [m.withBotDegree_monomial]
      rw [hwb,
        (m.withBotDegree_eq_coe_degree_iff (monomial u (1 : K) - monomial v 1)).mpr hdiff_ne,
        MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
        WithBot.coe_le_coe]
      exact m.le_degree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_v]; norm_num))
    dsimp only [m] at hu_le hv_le
    obtain ⟨cu, hcu_sum, hcu_deg⟩ := exists_finsupp_of_fin_sum (cycleMonomialOrder n m₀)
      ((cycleMonomialOrder n m₀).toWithBotSyn
        ((cycleMonomialOrder n m₀).withBotDegree (monomial u (1 : K) - monomial v 1)))
      qu gu hgu (fun i ↦ by
        have hbi := hboundu i
        rw [map_add] at hbi
        exact hbi.trans hu_le)
    obtain ⟨cv, hcv_sum, hcv_deg⟩ := exists_finsupp_of_fin_sum (cycleMonomialOrder n m₀)
      ((cycleMonomialOrder n m₀).toWithBotSyn
        ((cycleMonomialOrder n m₀).withBotDegree (monomial u (1 : K) - monomial v 1)))
      (fun j ↦ -qv j) gv hgv
      (fun j ↦ by
        have hbj := hboundv j
        rw [map_add] at hbj
        rw [MonomialOrder.withBotDegree_neg]
        exact hbj.trans hv_le)
    rw [MonomialOrder.isRemainder_iff]
    refine ⟨⟨cu + cv, ?_, ?_⟩, fun c hc ↦ absurd hc (by simp)⟩
    · rw [map_add, hcu_sum, hcv_sum, add_zero, ← hsumu]
      have hneg : ∑ j : Fin kv, (-qv j) * gv j = -∑ j : Fin kv, qv j * gv j := by
        simp [neg_mul, Finset.sum_neg_distrib]
      rw [hneg, ← hsumv, hu₀_eq_v₀]; ring
    · intro b
      rw [Finsupp.add_apply]
      have hadd := add_le_add_right
        ((cycleMonomialOrder n m₀).withBotDegree_add_le (f := cu b) (g := cv b))
        ((cycleMonomialOrder n m₀).toWithBotSyn
          ((cycleMonomialOrder n m₀).withBotDegree (b : MvPolynomial (EvenSubset n) K)))
      refine hadd.trans ?_
      rcases le_total
          ((cycleMonomialOrder n m₀).toWithBotSyn
            ((cycleMonomialOrder n m₀).withBotDegree (cu b)))
          ((cycleMonomialOrder n m₀).toWithBotSyn
            ((cycleMonomialOrder n m₀).withBotDegree (cv b))) with
        hle | hle
      · rw [sup_of_le_right hle]; exact hcv_deg b
      · rw [sup_of_le_left hle]; exact hcu_deg b

/-- The quadratic sorting binomial set `cycleSortingBasis K n` is a Gröbner basis of
`cycleCutIdeal K n` with respect to `cycleMonomialOrder n m₀` for every $n \ge 1$. -/
theorem isGroebnerBasis_cycleSortingBasis (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (m₀ : MonomialOrder (EvenSubset n)) :
    (cycleMonomialOrder n m₀).IsGroebnerBasis (cycleSortingBasis K n) (cycleCutIdeal K n) := by
  classical
  let m := cycleMonomialOrder n m₀
  rw [cycleCutIdeal_eq_span_cycleSortingBasis K hn]
  refine m.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_
  · rintro g ⟨A, B, hAB, rfl⟩ _
    rw [leadingCoeff_sortingBinomial K m₀ hAB]
    exact isUnit_one
  · rintro g₁ ⟨A₁, B₁, hAB₁, rfl⟩ g₂ ⟨A₂, B₂, hAB₂, rfl⟩
    let d₁ := m.degree (sortingBinomial K A₁ B₁)
    let d₂ := m.degree (sortingBinomial K A₂ B₂)
    have hd₁ : d₁ = Finsupp.single A₁ 1 + Finsupp.single B₁ 1 :=
      degree_sortingBinomial K m₀ hAB₁
    have hd₂ : d₂ = Finsupp.single A₂ 1 + Finsupp.single B₂ 1 :=
      degree_sortingBinomial K m₀ hAB₂
    have hlc₁ : m.leadingCoeff (sortingBinomial K A₁ B₁) = 1 :=
      leadingCoeff_sortingBinomial K m₀ hAB₁
    have hlc₂ : m.leadingCoeff (sortingBinomial K A₂ B₂) = 1 :=
      leadingCoeff_sortingBinomial K m₀ hAB₂
    by_cases hdisj : Disjoint d₁.support d₂.support
    · have hr0 := m.isRemainder_sPolynomial_zero_of_disjoint_support
        (fun _ ↦ hlc₁ ▸ isUnit_one) (fun _ ↦ hlc₂ ▸ isUnit_one) hdisj
      have hsub : ({sortingBinomial K A₁ B₁, sortingBinomial K A₂ B₂} :
          Set (MvPolynomial (EvenSubset n) K)) ⊆ cycleSortingBasis K n := by
        rintro _ (rfl | rfl)
        · exact ⟨A₁, B₁, hAB₁, rfl⟩
        · exact ⟨A₂, B₂, hAB₂, rfl⟩
      rw [m.isRemainder_iff] at hr0 ⊢
      obtain ⟨⟨c, hc_eq, hc_deg⟩, _⟩ := hr0
      refine ⟨⟨c.mapDomain (Set.inclusion hsub), ?_, ?_⟩, fun u hu ↦ absurd hu (by simp)⟩
      · rw [hc_eq, Finsupp.linearCombination_mapDomain]
        rfl
      · intro b
        by_cases hb : b ∈ (c.mapDomain (Set.inclusion hsub)).support
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
          have hmd : ∀ (v : ({sortingBinomial K A₁ B₁, sortingBinomial K A₂ B₂} :
              Set (MvPolynomial (EvenSubset n) K)) →₀ MvPolynomial (EvenSubset n) K),
              (v.mapDomain (Set.inclusion hsub)) (Set.inclusion hsub a) = v a := by
            intro v
            induction v using Finsupp.induction with
            | zero => simp
            | single_add x y w _ _ ih =>
              rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
                Finsupp.add_apply, ih, Finsupp.single_apply, Finsupp.single_apply]
              by_cases hxa : x = a <;> simp [hxa, (Set.inclusion_injective hsub).eq_iff]
          rw [hmd c]
          exact hc_deg a
        · rw [Finsupp.notMem_support_iff.mp hb]
          simp
    · have hsp : m.sPolynomial (sortingBinomial K A₁ B₁) (sortingBinomial K A₂ B₂) =
          monomial (d₁ ⊔ d₂ - d₁) 1 * sortingBinomial K A₁ B₁ -
          monomial (d₁ ⊔ d₂ - d₂) 1 * sortingBinomial K A₂ B₂ := by
        simp only [MonomialOrder.sPolynomial_def, hlc₁, hlc₂]
        rfl
      let u₁ := d₁ ⊔ d₂ - d₁ +
        (Finsupp.single (evenSortPair A₁ B₁).1 1 + Finsupp.single (evenSortPair A₁ B₁).2 1)
      let u₂ := d₁ ⊔ d₂ - d₂ +
        (Finsupp.single (evenSortPair A₂ B₂).1 1 + Finsupp.single (evenSortPair A₂ B₂).2 1)
      have hsp_binom : m.sPolynomial (sortingBinomial K A₁ B₁) (sortingBinomial K A₂ B₂) =
          monomial u₂ (1 : K) - monomial u₁ 1 := by
        rw [hsp]
        simp only [sortingBinomial_eq_monomial_sub_monomial, mul_sub, monomial_mul_monomial,
          mul_one, ← hd₁, ← hd₂, tsub_add_cancel_of_le le_sup_left,
          tsub_add_cancel_of_le le_sup_right, u₁, u₂]
        ring
      rw [hsp_binom]
      refine isRemainder_monomial_sub_monomial_zero m₀ ?_ ?_
      · have hrho_d (U V : EvenSubset n) :
            rho (Finsupp.single (evenSortPair U V).1 1 +
              Finsupp.single (evenSortPair U V).2 1) =
            rho (Finsupp.single U 1 + Finsupp.single V 1) := by
          simp only [rho_def, map_add, Finsupp.linearCombination_single, one_smul]
          exact charVec_evenSortPair_add U V
        have hrho_add (a b : EvenSubset n →₀ ℕ) : rho (a + b) = rho a + rho b :=
          map_add _ a b
        change rho (d₁ ⊔ d₂ - d₂ +
            (Finsupp.single (evenSortPair A₂ B₂).1 1 + Finsupp.single (evenSortPair A₂ B₂).2 1)) =
          rho (d₁ ⊔ d₂ - d₁ +
            (Finsupp.single (evenSortPair A₁ B₁).1 1 + Finsupp.single (evenSortPair A₁ B₁).2 1))
        rw [hrho_add (d₁ ⊔ d₂ - d₂), hrho_add (d₁ ⊔ d₂ - d₁), hrho_d A₂ B₂, hrho_d A₁ B₁,
          ← hd₁, ← hd₂, ← hrho_add (d₁ ⊔ d₂ - d₂), ← hrho_add (d₁ ⊔ d₂ - d₁),
          tsub_add_cancel_of_le le_sup_right, tsub_add_cancel_of_le le_sup_left]
      · have hdeg_d (U V : EvenSubset n) :
            (Finsupp.single (evenSortPair U V).1 1 +
              Finsupp.single (evenSortPair U V).2 1).sum (fun _ c ↦ c) =
            (Finsupp.single U 1 + Finsupp.single V 1).sum (fun _ c ↦ c) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          simp [Finsupp.sum_single_index]
        have hsum_add (a b : EvenSubset n →₀ ℕ) :
            (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        change (d₁ ⊔ d₂ - d₂ +
            (Finsupp.single (evenSortPair A₂ B₂).1 1 +
              Finsupp.single (evenSortPair A₂ B₂).2 1)).sum (fun _ c ↦ c) =
          (d₁ ⊔ d₂ - d₁ +
            (Finsupp.single (evenSortPair A₁ B₁).1 1 +
              Finsupp.single (evenSortPair A₁ B₁).2 1)).sum (fun _ c ↦ c)
        rw [hsum_add (d₁ ⊔ d₂ - d₂), hsum_add (d₁ ⊔ d₂ - d₁), hdeg_d A₂ B₂, hdeg_d A₁ B₁,
          ← hd₁, ← hd₂, ← hsum_add (d₁ ⊔ d₂ - d₂), ← hsum_add (d₁ ⊔ d₂ - d₁),
          tsub_add_cancel_of_le le_sup_right, tsub_add_cancel_of_le le_sup_left]

/-- For every $n \ge 3$ (and in fact every $n \ge 1$), the cycle cut ideal $I_{C_n}$ admits a
homogeneous quadratic Gröbner basis with respect to a weight order induced by $H$. -/
theorem hasQuadraticGroebnerBasis_cycleCutIdeal (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    MonomialOrder.HasQuadraticGroebnerBasis K (cycleCutIdeal K n) := by
  classical
  let m₀ : MonomialOrder (EvenSubset n) := finLexMonomialOrder n
  let Gfin : Finset (MvPolynomial (EvenSubset n) K) :=
    Finset.univ.biUnion fun p : EvenSubset n × EvenSubset n ↦
      if IsEvenSorted p.1 p.2 then ∅ else {sortingBinomial K p.1 p.2}
  have hGfin : (Gfin : Set (MvPolynomial (EvenSubset n) K)) = cycleSortingBasis K n := by
    ext g
    simp only [Gfin, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe, mem_cycleSortingBasis_iff, Prod.exists]
    constructor
    · rintro ⟨A, B, hg⟩
      split_ifs at hg with hAB
      · simp at hg
      · exact ⟨A, B, hAB, Finset.mem_singleton.mp hg⟩
    · rintro ⟨A, B, hAB, rfl⟩
      refine ⟨A, B, ?_⟩
      simp [hAB]
  refine ⟨cycleMonomialOrder n m₀, Gfin, ?_, fun g hg _ ↦
    isHomogeneous_of_mem_cycleSortingBasis (hGfin ▸ Finset.mem_coe.mpr hg)⟩
  rw [hGfin]
  exact isGroebnerBasis_cycleSortingBasis K hn m₀

/-- For every $n \ge 3$ (and every $n \ge 1$), the quotient ring
$K[q_A : A \in \mathcal{E}_n] / I_{C_n}$ is a Koszul algebra. -/
theorem isKoszulQuotient_cycleCutIdeal (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.IsKoszulQuotient K (cycleCutIdeal K n) := by
  classical
  let m₀ : MonomialOrder (EvenSubset n) := finLexMonomialOrder n
  exact MvPolynomial.IsKoszulQuotient.of_hasQuadraticGroebnerBasis
    (isGroebnerBasis_cycleSortingBasis K hn m₀)
    (fun g hg ↦ isHomogeneous_of_mem_cycleSortingBasis hg)

end Papers.arxiv_2609_11512
