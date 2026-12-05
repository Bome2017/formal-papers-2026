module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Papers.arxiv_2608_28083.GroebnerCriterion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reduced Gröbner Basis of $(\mathfrak{m}^{[k]}, J_G)$

This module formalizes Proposition 2.3 (`\label{pro:groeb}`) of `Preliminaries.tex`: for a simple
graph `G` on `[LinearOrder V] [WellFoundedGT V]`, a field `K`, and `2 ≤ k`, the unique reduced
Gröbner basis `G_red` of `varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K` with respect to
`binomLexOrder V` decomposes as `G_red = ℳ ∪ ℬ` where `ℬ = admissibleGroebnerSet G K` is the
reduced Gröbner basis of `binomialEdgeIdeal G K` and every `u ∈ ℳ` is a monic monomial
`MvPolynomial.monomial d 1` satisfying `k ≤ d.degree`, plus:
1. if `d.degree = k`, then `u ∈ varsBracketPow (V ⊕ V) K k` (`∃ z, d = Finsupp.single z k`);
2. if `k < d.degree`, then `(G.induce (monomialVerts d)).Connected` and there exist `i j : V`
   with `1 ≤ d (Sum.inl i)` and `1 ≤ d (Sum.inr j)`.

We also record the degenerate `k = 1` case (`varsBracketPow_one_sup_binomialEdgeIdeal`): when
`k = 1`, `varsBracketPow (V ⊕ V) K 1 ⊔ binomialEdgeIdeal G K = varsMaximalIdeal (V ⊕ V) K`.

## Main declarations

- `Papers.arxiv_2608_28083.admissibleGroebnerSet_subset_reducedGroebnerBasis_bracketSup`,
- `Papers.arxiv_2608_28083.isMonomial_of_mem_reducedGroebnerBasis_bracketSup_sdiff`,
- `Papers.arxiv_2608_28083.reducedGroebnerBasis_bracketSup_spec`,
- `Papers.arxiv_2608_28083.varsBracketPow_one_sup_binomialEdgeIdeal`.

## Source correspondence

- `Preliminaries.tex` (lines 87–104, `\label{pro:groeb}`):
  `admissibleGroebnerSet_subset_reducedGroebnerBasis_bracketSup`,
  `isMonomial_of_mem_reducedGroebnerBasis_bracketSup_sdiff`,
  `reducedGroebnerBasis_bracketSup_spec`.
-/

public section

namespace Papers.arxiv_2608_28083

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Column-Sum Multigrading and Homogeneity -/

section ColSumHomogeneity

/-- Total column-sum multidegree `V →₀ ℕ` assigning `d (Sum.inl v) + d (Sum.inr v)` to `v`. -/
noncomputable def colSumVec {V : Type*} (d : (V ⊕ V) →₀ ℕ) : V →₀ ℕ :=
  d.mapDomain (Sum.elim id id)

/-- Evaluation of `colSumVec d` at `v` equals `d (Sum.inl v) + d (Sum.inr v)`. -/
@[simp]
theorem colSumVec_apply {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    colSumVec d v = d (Sum.inl v) + d (Sum.inr v) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [colSumVec]
  | single_add z n d _ _ ih =>
    rw [colSumVec, Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.mapDomain_single]
    change (Finsupp.single (Sum.elim id id z) n) v + colSumVec d v = _
    rw [ih]
    rcases z with w | w <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Finsupp.add_apply,
      Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;>
      split_ifs <;> omega

/-- `colSumVec` is additive in `d`. -/
@[simp]
theorem colSumVec_add {V : Type*} (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    colSumVec (d₁ + d₂) = colSumVec d₁ + colSumVec d₂ := by
  rw [colSumVec, colSumVec, colSumVec, Finsupp.mapDomain_add]

/-- `colSumVec` is monotone with respect to exponent divisibility `≤`. -/
theorem colSumVec_mono {V : Type*} {d₁ d₂ : (V ⊕ V) →₀ ℕ} (h : d₁ ≤ d₂) :
    colSumVec d₁ ≤ colSumVec d₂ := fun v ↦ by
  simp only [colSumVec_apply]
  exact Nat.add_le_add (h (Sum.inl v)) (h (Sum.inr v))

/-- Every leading exponent in `admissibleGroebnerSet` has column sums at most `1`. -/
theorem IsAdmissiblePath.colSumVec_degree_le_one {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) (v : V) :
    colSumVec ((binomLexOrder V).degree (admissibleBinomial K i j π)) v ≤ 1 := by
  rw [hπ.degree_admissibleBinomial K, colSumVec_apply]
  simp only [Finsupp.add_apply, (hπ.admissibleAuxExp_apply v).1,
    (hπ.admissibleAuxExp_apply v).2, Finsupp.single_apply,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  have hij : i < j := hπ.lt
  by_cases hi : i = v
  · subst hi; simp [hij.ne', hij.not_gt]
  · by_cases hj : j = v
    · subst hj; simp [hij.ne, hij.not_gt]
    · by_cases hjv : j < v
      · have hvi : ¬ v < i := fun h ↦ (h.trans hij).not_gt hjv
        simp only [hi, hj, hjv, hvi, ↓reduceIte, and_true, and_false, add_zero]
        split_ifs <;> omega
      · simp only [hi, hj, hjv, ↓reduceIte, and_false, add_zero, zero_add]
        split_ifs <;> omega

/-- Every trailing exponent of `admissibleBinomial` has column sums at most `1`. -/
theorem IsAdmissiblePath.colSumVec_trailingExp_le_one {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {i j : V} {π : List V} (hπ : IsAdmissiblePath G i j π) (v : V) :
    colSumVec hπ.trailingExp_admissibleBinomial v ≤ 1 := by
  change colSumVec (admissibleAuxExp i j π + Finsupp.single (Sum.inl j) 1 +
    Finsupp.single (Sum.inr i) 1) v ≤ 1
  rw [colSumVec_apply]
  simp only [Finsupp.add_apply, (hπ.admissibleAuxExp_apply v).1,
    (hπ.admissibleAuxExp_apply v).2, Finsupp.single_apply,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  have hij : i < j := hπ.lt
  by_cases hi : i = v
  · subst hi; simp [hij.ne', hij.not_gt]
  · by_cases hj : j = v
    · subst hj; simp [hij.ne, hij.not_gt]
    · by_cases hjv : j < v
      · have hvi : ¬ v < i := fun h ↦ (h.trans hij).not_gt hjv
        simp only [hi, hj, hjv, hvi, ↓reduceIte, and_true, and_false, add_zero]
        split_ifs <;> omega
      · simp only [hi, hj, hjv, ↓reduceIte, and_false, add_zero, zero_add]
        split_ifs <;> omega

/-- Multihomogeneous `c`-component of `f : MvPolynomial (V ⊕ V) K` with respect to `colSumVec`. -/
noncomputable def colSumPart {V K : Type*} [CommSemiring K] (c : V →₀ ℕ)
    (f : MvPolynomial (V ⊕ V) K) : MvPolynomial (V ⊕ V) K := by
  classical
  exact ∑ d ∈ f.support, if colSumVec d = c then MvPolynomial.monomial d (f.coeff d) else 0

/-- Coefficient of `colSumPart c f` at `d`. -/
theorem coeff_colSumPart {V K : Type*} [CommSemiring K] (c : V →₀ ℕ)
    (f : MvPolynomial (V ⊕ V) K) (d : (V ⊕ V) →₀ ℕ) :
    (colSumPart c f).coeff d = by
      classical exact if colSumVec d = c then f.coeff d else 0 := by
  classical
  rw [colSumPart, MvPolynomial.coeff_sum]
  have hterm : ∀ x ∈ f.support,
      (if colSumVec x = c then MvPolynomial.monomial x (f.coeff x) else 0).coeff d =
        if x = d ∧ colSumVec d = c then f.coeff d else 0 := by
    intro x _
    by_cases hxc : colSumVec x = c
    · rw [ite_eq_left hxc, MvPolynomial.coeff_monomial]
      by_cases hxd : x = d
      · subst hxd; simp [hxc]
      · simp [hxd]
    · rw [ite_eq_right hxc]
      have hz : (0 : MvPolynomial (V ⊕ V) K).coeff d = 0 := rfl
      rw [hz]
      split_ifs with h
      · exact False.elim (hxc (h.1 ▸ h.2))
      · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hdc : colSumVec d = c
  · rw [ite_eq_left hdc]
    by_cases hsupp : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp [hdc]
      · intro x _ hxd; simp [hxd]
      · intro hn; exact False.elim (hn hsupp)
    · rw [MvPolynomial.notMem_support_iff.mp hsupp, Finset.sum_eq_zero]
      intro x _; split_ifs <;> rfl
  · rw [ite_eq_right hdc, Finset.sum_eq_zero]
    intro x _
    split_ifs with h
    · exact False.elim (hdc h.2)
    · rfl

/-- `colSumPart c` preserves `0`. -/
theorem colSumPart_zero {V K : Type*} [CommSemiring K] (c : V →₀ ℕ) :
    colSumPart c (0 : MvPolynomial (V ⊕ V) K) = 0 := by
  ext d; rw [coeff_colSumPart]; simp

/-- `colSumPart c` is additive. -/
theorem colSumPart_add {V K : Type*} [CommSemiring K] (c : V →₀ ℕ)
    (f g : MvPolynomial (V ⊕ V) K) :
    colSumPart c (f + g) = colSumPart c f + colSumPart c g := by
  classical
  ext d
  have h1 : (colSumPart c f + colSumPart c g).coeff d =
      (colSumPart c f).coeff d + (colSumPart c g).coeff d := rfl
  have h2 : (f + g).coeff d = f.coeff d + g.coeff d := rfl
  rw [h1, coeff_colSumPart, coeff_colSumPart, coeff_colSumPart, h2]
  split_ifs <;> simp

/-- `colSumPart c` of a monomial ideal element remains in `varsBracketPow`. -/
theorem colSumPart_mem_varsBracketPow {V K : Type*} [CommRing K] (c : V →₀ ℕ) {k : ℕ}
    {f : MvPolynomial (V ⊕ V) K} (hf : f ∈ varsBracketPow (V ⊕ V) K k) :
    colSumPart c f ∈ varsBracketPow (V ⊕ V) K k := by
  classical
  rw [colSumPart]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  split_ifs with hdc
  · obtain ⟨z, hz⟩ := mem_varsBracketPow_iff.mp hf d (MvPolynomial.mem_support_iff.mp hd)
    rw [← mul_one (f.coeff d), ← MvPolynomial.C_mul_monomial]
    exact Ideal.mul_mem_left _ _ (monomial_mem_varsBracketPow_of_le hz)
  · exact zero_mem _

/-- `colSumPart c₀ (monomial m a * p)` splits along `c₀ - colSumVec m`. -/
theorem colSumPart_monomial_mul {V K : Type*} [CommRing K] (c₀ : V →₀ ℕ)
    (m : (V ⊕ V) →₀ ℕ) (a : K) (p : MvPolynomial (V ⊕ V) K) :
    colSumPart c₀ (MvPolynomial.monomial m a * p) =
      by classical exact if colSumVec m ≤ c₀ then
        MvPolynomial.monomial m a * colSumPart (c₀ - colSumVec m) p
      else 0 := by
  classical
  have coeff_mon_mul : ∀ (q : MvPolynomial (V ⊕ V) K) (d : (V ⊕ V) →₀ ℕ),
      (MvPolynomial.monomial m a * q).coeff d = if m ≤ d then a * q.coeff (d - m) else 0 := by
    intro q d
    nth_rw 1 [← mul_one a]
    rw [← MvPolynomial.C_mul_monomial, mul_assoc]
    by_cases hmd : m ≤ d
    · rw [ite_eq_left hmd, MvPolynomial.coeff_C_mul]
      conv_lhs => rw [← add_tsub_cancel_of_le hmd]
      rw [MvPolynomial.coeff_monomial_mul, one_mul]
    · rw [ite_eq_right hmd, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul,
        Finset.sum_eq_zero, mul_zero]
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hmu
      · subst hmu
        exact False.elim (hmd (huv ▸ le_self_add))
      · rw [zero_mul]
  ext d
  rw [coeff_colSumPart]
  by_cases hle : colSumVec m ≤ c₀
  · rw [ite_eq_left hle, coeff_mon_mul, coeff_mon_mul]
    by_cases hmd : m ≤ d
    · rw [ite_eq_left hmd, ite_eq_left hmd, coeff_colSumPart]
      have hdiff : colSumVec d = c₀ ↔ colSumVec (d - m) = c₀ - colSumVec m := by
        have hsum_d : colSumVec d = colSumVec m + colSumVec (d - m) := by
          rw [← colSumVec_add, add_tsub_cancel_of_le hmd]
        constructor
        · intro hc
          ext v
          have h1 := DFunLike.congr_fun hsum_d v
          have h2 := DFunLike.congr_fun hc v
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 h2 ⊢
          omega
        · intro hc
          ext v
          have h1 := DFunLike.congr_fun hsum_d v
          have h2 := DFunLike.congr_fun hc v
          have hv := hle v
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 h2 hv ⊢
          omega
      by_cases hc : colSumVec d = c₀
      · rw [ite_eq_left hc, ite_eq_left (hdiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hdiff.mpr hc), mul_zero]
    · rw [ite_eq_right hmd, ite_eq_right hmd]; simp
  · rw [ite_eq_right hle, coeff_mon_mul]
    have hz : (0 : MvPolynomial (V ⊕ V) K).coeff d = 0 := rfl
    rw [hz]
    split_ifs with hdc hmd
    · exact False.elim (hle (hdc ▸ colSumVec_mono hmd))
    · rfl
    · rfl

/-- `colSumPart c` of an element of `binomialEdgeIdeal G K` remains in `binomialEdgeIdeal G K`. -/
theorem colSumPart_mem_binomialEdgeIdeal {V : Type*} {G : SimpleGraph V} {K : Type*} [CommRing K]
    (c : V →₀ ℕ) {f : MvPolynomial (V ⊕ V) K} (hf : f ∈ binomialEdgeIdeal G K) :
    colSumPart c f ∈ binomialEdgeIdeal G K := by
  classical
  suffices hforall : ∀ c₀ : V →₀ ℕ, colSumPart c₀ f ∈ binomialEdgeIdeal G K from hforall c
  induction hf using Submodule.span_induction with
  | mem p hp =>
    intro c₀
    rcases hp with ⟨i, j, hadj, rfl⟩
    by_cases hc : colSumVec (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) = c₀
    · have heq : colSumPart c₀ (binomEdgeGen K i j) = binomEdgeGen K i j := by
        ext d
        rw [coeff_colSumPart]
        split_ifs with hdc
        · rfl
        · symm
          by_contra hne
          change (MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) (1 : K) *
              MvPolynomial.monomial (Finsupp.single (Sum.inr j) 1) 1 -
            MvPolynomial.monomial (Finsupp.single (Sum.inl j) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) 1).coeff d ≠ 0 at hne
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial] at hne
          have h12 : colSumVec (Finsupp.single (Sum.inl i : V ⊕ V) 1 +
                Finsupp.single (Sum.inr j) 1) =
              colSumVec (Finsupp.single (Sum.inl j : V ⊕ V) 1 +
                Finsupp.single (Sum.inr i) 1) := by
            ext v
            simp only [colSumVec_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
            omega
          by_cases ha : Finsupp.single (Sum.inl i : V ⊕ V) 1 + Finsupp.single (Sum.inr j) 1 = d
          · exact hdc (ha ▸ hc)
          · by_cases hb : Finsupp.single (Sum.inl j : V ⊕ V) 1 + Finsupp.single (Sum.inr i) 1 = d
            · exact hdc (hb ▸ h12 ▸ hc)
            · simp [ha, hb] at hne
      rw [heq]
      exact binomEdgeGen_mem_binomialEdgeIdeal K hadj
    · have heq : colSumPart c₀ (binomEdgeGen K i j) = 0 := by
        ext d
        rw [coeff_colSumPart]
        have hz : (0 : MvPolynomial (V ⊕ V) K).coeff d = 0 := rfl
        rw [hz]
        split_ifs with hdc
        · by_contra hne
          change (MvPolynomial.monomial (Finsupp.single (Sum.inl i) 1) (1 : K) *
              MvPolynomial.monomial (Finsupp.single (Sum.inr j) 1) 1 -
            MvPolynomial.monomial (Finsupp.single (Sum.inl j) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (Sum.inr i) 1) 1).coeff d ≠ 0 at hne
          rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial] at hne
          have h12 : colSumVec (Finsupp.single (Sum.inl i : V ⊕ V) 1 +
                Finsupp.single (Sum.inr j) 1) =
              colSumVec (Finsupp.single (Sum.inl j : V ⊕ V) 1 +
                Finsupp.single (Sum.inr i) 1) := by
            ext v
            simp only [colSumVec_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
            omega
          by_cases ha : Finsupp.single (Sum.inl i : V ⊕ V) 1 + Finsupp.single (Sum.inr j) 1 = d
          · exact hc (ha.symm ▸ hdc)
          · by_cases hb : Finsupp.single (Sum.inl j : V ⊕ V) 1 + Finsupp.single (Sum.inr i) 1 = d
            · exact hc (h12.trans (hb.symm ▸ hdc))
            · simp [ha, hb] at hne
        · rfl
      rw [heq]
      exact zero_mem _
  | zero =>
    intro c₀
    rw [colSumPart_zero]; exact zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    intro c₀
    rw [colSumPart_add]; exact add_mem (ih₁ c₀) (ih₂ c₀)
  | smul g f _ ih =>
    intro c₀
    have hsum : g • f =
        ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) * f := by
      rw [smul_eq_mul, ← Finset.sum_mul, ← MvPolynomial.as_sum g]
    have hsum_part : ∀ (s : Finset ((V ⊕ V) →₀ ℕ))
        (F : ((V ⊕ V) →₀ ℕ) → MvPolynomial (V ⊕ V) K),
        colSumPart c₀ (∑ m ∈ s, F m) = ∑ m ∈ s, colSumPart c₀ (F m) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, colSumPart_zero]
      | @insert a s has ihs =>
        rw [Finset.sum_insert has, Finset.sum_insert has, colSumPart_add, ihs]
    rw [hsum, hsum_part]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [colSumPart_monomial_mul]
    split_ifs with hle
    · exact Ideal.mul_mem_left _ _ (ih (c₀ - colSumVec m))
    · exact zero_mem _

/-- If `f ∈ varsBracketPow (V ⊕ V) K k` (`2 ≤ k`) and `∀ v, c v ≤ 1`, then `colSumPart c f = 0`. -/
theorem colSumPart_eq_zero_of_mem_varsBracketPow {V K : Type*} [CommRing K] {k : ℕ}
    (hk : 2 ≤ k) {c : V →₀ ℕ} (hc : ∀ v : V, c v ≤ 1) {f : MvPolynomial (V ⊕ V) K}
    (hf : f ∈ varsBracketPow (V ⊕ V) K k) : colSumPart c f = 0 := by
  classical
  ext d
  rw [coeff_colSumPart]
  have hz : (0 : MvPolynomial (V ⊕ V) K).coeff d = 0 := rfl
  rw [hz]
  split_ifs with hdc
  · by_contra hne
    obtain ⟨z, hz'⟩ := mem_varsBracketPow_iff.mp hf d hne
    rcases z with v | v
    · have hv := DFunLike.congr_fun hdc v
      rw [colSumVec_apply] at hv
      have hcv := hc v
      omega
    · have hv := DFunLike.congr_fun hdc v
      rw [colSumVec_apply] at hv
      have hcv := hc v
      omega
  · rfl

/-- When `f ≠ 0`, `colSumPart (colSumVec (m.degree f)) f` is nonzero and has the same leading
exponent as `f`. -/
theorem degree_colSumPart_leading {V K : Type*} [CommRing K]
    (m : MonomialOrder (V ⊕ V)) {f : MvPolynomial (V ⊕ V) K} (hf : f ≠ 0) :
    colSumPart (colSumVec (m.degree f)) f ≠ 0 ∧
      m.degree (colSumPart (colSumVec (m.degree f)) f) = m.degree f := by
  classical
  let c₀ := colSumVec (m.degree f)
  have hmem_deg : m.degree f ∈ (colSumPart c₀ f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_colSumPart, ite_eq_left rfl]
    exact m.leadingCoeff_ne_zero_iff.mpr hf
  have hne : colSumPart c₀ f ≠ 0 := by
    intro h0
    simp [h0] at hmem_deg
  have hsupp_sub : (colSumPart c₀ f).support ⊆ f.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_colSumPart] at hd
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact False.elim (hd rfl)
  refine ⟨hne, m.toSyn.injective (le_antisymm ?_ ?_)⟩
  · exact m.degree_le_iff.mpr fun d hd ↦ m.le_degree (hsupp_sub hd)
  · exact m.le_degree hmem_deg

end ColSumHomogeneity

/-! ### 2. Monomial Reduction Modulo $\mathcal{B}(G)$ -/

section MonomialReductionModuloGB

/-- Reducing a monic monomial modulo `admissibleGroebnerSet G K` yields a monic monomial congruent
modulo `binomialEdgeIdeal G K`. -/
theorem exists_isRemainder_monomial_admissibleGroebnerSet {V : Type*} [LinearOrder V]
    [WellFoundedGT V] (G : SimpleGraph V) (K : Type*) [Field K] (d : (V ⊕ V) →₀ ℕ) :
    ∃ d' : (V ⊕ V) →₀ ℕ,
      (binomLexOrder V).IsRemainder (MvPolynomial.monomial d (1 : K))
        (admissibleGroebnerSet G K) (MvPolynomial.monomial d' 1) ∧
      MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial d' 1 ∈
        binomialEdgeIdeal G K := by
  classical
  let m := binomLexOrder V
  let B := admissibleGroebnerSet G K
  suffices h : ∀ s : m.syn, ∀ d : (V ⊕ V) →₀ ℕ, m.toSyn d = s →
      ∃ d' : (V ⊕ V) →₀ ℕ,
        m.IsRemainder (MvPolynomial.monomial d (1 : K)) B (MvPolynomial.monomial d' 1) ∧
        MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial d' 1 ∈
          binomialEdgeIdeal G K from h (m.toSyn d) d rfl
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro d rfl
    by_cases hred : ∀ b ∈ B, b ≠ 0 → ¬ m.degree b ≤ d
    · refine ⟨d, ?_, by rw [sub_self]; exact zero_mem _⟩
      rw [MonomialOrder.isRemainder_self_iff]
      intro c hc
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hc)]
      exact hred
    · push Not at hred
      obtain ⟨b, hbB, _, hble⟩ := hred
      rcases hbB with ⟨i, j, π, hπ, rfl⟩
      let dL := admissibleAuxExp i j π + Finsupp.single (Sum.inl i) 1 +
        Finsupp.single (Sum.inr j) 1
      let dT := admissibleAuxExp i j π + Finsupp.single (Sum.inl j) 1 +
        Finsupp.single (Sum.inr i) 1
      have hdL : m.degree (admissibleBinomial K i j π) = dL :=
        hπ.degree_admissibleBinomial K
      rw [hdL] at hble
      let qexp := d - dL
      let d₁ := qexp + dT
      have hdT_lt : dT ≺[m] dL := by
        rw [binomLexOrder_lt_iff_exists]
        refine ⟨toLex (Sum.inl i), fun z hz ↦ ?_, ?_⟩
        · rcases hz_eq : ofLex z with u | u
          · have hz' : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl i) := by
              simpa [← hz_eq] using hz
            have hui : u < i := Sum.Lex.inl_lt_inl_iff.mp hz'
            have huj : u ≠ j := (hui.trans hπ.lt).ne
            simp [dL, dT, hui.ne, huj]
          · have hz' : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl i) := by
              simpa [← hz_eq] using hz
            exact False.elim (Sum.Lex.not_inr_lt_inl hz')
        · have hij : i ≠ j := hπ.lt.ne
          simp [dL, dT, hij]
      have hd₁_lt : d₁ ≺[m] d := by
        have hadd := add_lt_add_of_lt_of_le (hdT_lt : m.toSyn dT < m.toSyn dL)
          (le_refl (m.toSyn qexp))
        rw [← map_add, ← map_add, add_comm dT qexp, add_comm dL qexp,
          tsub_add_cancel_of_le hble] at hadd
        exact hadd
      obtain ⟨d', hrem₁, hmem₁⟩ := ih (m.toSyn d₁) hd₁_lt d₁ rfl
      have hbin : MvPolynomial.monomial d (1 : K) =
          MvPolynomial.monomial qexp 1 * admissibleBinomial K i j π +
            MvPolynomial.monomial d₁ 1 := by
        rw [hπ.admissibleBinomial_eq_sub K]
        change MvPolynomial.monomial d 1 =
          MvPolynomial.monomial qexp 1 *
            (MvPolynomial.monomial dL 1 - MvPolynomial.monomial dT 1) +
          MvPolynomial.monomial d₁ 1
        rw [mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          mul_one, add_comm qexp dL, add_tsub_cancel_of_le hble]
        dsimp only [d₁]
        ring
      have hmem : MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial d' 1 ∈
          binomialEdgeIdeal G K := by
        have hdiff : MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial d' 1 =
            MvPolynomial.monomial qexp 1 * admissibleBinomial K i j π +
              (MvPolynomial.monomial d₁ 1 - MvPolynomial.monomial d' 1) := by
          rw [hbin]; ring
        rw [hdiff]
        exact add_mem (Ideal.mul_mem_left _ _ (hπ.admissibleBinomial_mem_binomialEdgeIdeal K))
          hmem₁
      refine ⟨d', ?_, hmem⟩
      rw [MonomialOrder.isRemainder_iff] at hrem₁ ⊢
      obtain ⟨⟨g, hg, hdeg_g⟩, hrem_tail⟩ := hrem₁
      let bMem : B := ⟨admissibleBinomial K i j π, ⟨i, j, π, hπ, rfl⟩⟩
      let g' : ↑B →₀ MvPolynomial (V ⊕ V) K :=
        g + Finsupp.single bMem (MvPolynomial.monomial qexp (1 : K))
      refine ⟨⟨g', ?_, fun b' ↦ ?_⟩, hrem_tail⟩
      · dsimp only [g']
        rw [map_add, Finsupp.linearCombination_single, smul_eq_mul, hbin, hg]
        ring
      · have hsum : m.toWithBotSyn (m.withBotDegree (g' b')) ≤
            max (m.toWithBotSyn (m.withBotDegree (g b')))
              (m.toWithBotSyn (m.withBotDegree
                (Finsupp.single bMem (MvPolynomial.monomial qexp (1 : K)) b'))) := by
          dsimp only [g']
          rw [Finsupp.add_apply]
          exact m.withBotDegree_add_le (g b') _
        have hmon_d1 : m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d₁ (1 : K))) ≤
            m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : K))) := by
          have h1 : (MvPolynomial.monomial d₁ (1 : K)) ≠ 0 := by simp
          have h2 : (MvPolynomial.monomial d (1 : K)) ≠ 0 := by simp
          rw [(m.withBotDegree_eq_coe_degree_iff _).mpr h1,
            (m.withBotDegree_eq_coe_degree_iff _).mpr h2,
            m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_le_coe,
            MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
            MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
          exact le_of_lt hd₁_lt
        have hle1 : m.toWithBotSyn (m.withBotDegree (b' : MvPolynomial (V ⊕ V) K)) +
            m.toWithBotSyn (m.withBotDegree (g b')) ≤
            m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : K))) :=
          (hdeg_g b').trans hmon_d1
        have hle2 : m.toWithBotSyn (m.withBotDegree (b' : MvPolynomial (V ⊕ V) K)) +
            m.toWithBotSyn (m.withBotDegree
              (Finsupp.single bMem (MvPolynomial.monomial qexp (1 : K)) b')) ≤
            m.toWithBotSyn (m.withBotDegree (MvPolynomial.monomial d (1 : K))) := by
          by_cases hbb : b' = bMem
          · subst hbb
            rw [Finsupp.single_eq_same]
            have hbne : (bMem : MvPolynomial (V ⊕ V) K) ≠ 0 := hπ.admissibleBinomial_ne_zero K
            have hqne : (MvPolynomial.monomial qexp (1 : K)) ≠ 0 := by simp
            have hdne : (MvPolynomial.monomial d (1 : K)) ≠ 0 := by simp
            rw [MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hbne hqne hdne,
              MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
              MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
              show (bMem : MvPolynomial (V ⊕ V) K) = admissibleBinomial K i j π from rfl, hdL]
            rw [← map_add, add_comm dL qexp, tsub_add_cancel_of_le hble]
          · rw [Finsupp.single_eq_of_ne hbb, m.withBotDegree_zero, m.toWithBotSyn_apply_bot]
            simp
        rcases le_total (m.toWithBotSyn (m.withBotDegree (g b')))
            (m.toWithBotSyn (m.withBotDegree
              (Finsupp.single bMem (MvPolynomial.monomial qexp (1 : K)) b'))) with h12 | h21
        · rw [max_eq_right h12] at hsum
          exact (add_le_add (le_refl _) hsum).trans hle2
        · rw [max_eq_left h21] at hsum
          exact (add_le_add (le_refl _) hsum).trans hle1

/-- If `f ∈ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K` (`f ≠ 0`) and its leading exponent
is not divisible by any element of `admissibleGroebnerSet G K`, then `monomial (degree f) 1` already
lies in `varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K`. -/
theorem monomial_degree_mem_of_not_degree_le {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (G : SimpleGraph V) (K : Type*) [Field K] {k : ℕ} {f : MvPolynomial (V ⊕ V) K}
    (hfI : f ∈ varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K) (hf0 : f ≠ 0)
    (hnot : ∀ b ∈ admissibleGroebnerSet G K, b ≠ 0 →
      ¬ (binomLexOrder V).degree b ≤ (binomLexOrder V).degree f) :
    MvPolynomial.monomial ((binomLexOrder V).degree f) (1 : K) ∈
      varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K := by
  classical
  let m := binomLexOrder V
  let B := admissibleGroebnerSet G K
  let J := binomialEdgeIdeal G K
  let I := varsBracketPow (V ⊕ V) K k ⊔ J
  have hGB := isGroebnerBasis_admissibleGroebnerSet G K
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.mp hfI
  choose red hrem_red hmem_red using
    fun d : (V ⊕ V) →₀ ℕ ↦ exists_isRemainder_monomial_admissibleGroebnerSet G K d
  let r₁ : MvPolynomial (V ⊕ V) K :=
    ∑ d ∈ h₁.support, h₁.coeff d • MvPolynomial.monomial (red d) (1 : K)
  have hr₁_rem : m.IsRemainder r₁ B r₁ := by
    rw [MonomialOrder.isRemainder_self_iff]
    intro c hc b hbB hb0
    have hsupp := MvPolynomial.support_sum (s := h₁.support)
      (f := fun d ↦ h₁.coeff d • MvPolynomial.monomial (red d) (1 : K))
    have hc' := hsupp hc
    rw [Finset.mem_biUnion] at hc'
    obtain ⟨d, _, hd_supp⟩ := hc'
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hd_supp
    have hcd := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd_supp)
    subst hcd
    exact (hrem_red d).not_degree_le (by simp) hbB hb0
  have hdiff_J : (h₁ + h₂) - r₁ ∈ J := by
    have hh₁_eq : h₁ - r₁ = ∑ d ∈ h₁.support,
        MvPolynomial.C (h₁.coeff d) *
          (MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial (red d) 1) := by
      conv_lhs => rw [MvPolynomial.as_sum h₁]
      dsimp only [r₁]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← MvPolynomial.smul_eq_C_mul, smul_sub, MvPolynomial.smul_monomial,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hh₁_mem : h₁ - r₁ ∈ J := by
      rw [hh₁_eq]
      exact Ideal.sum_mem _ fun d _ ↦ Ideal.mul_mem_left _ _ (hmem_red d)
    have hsplit : (h₁ + h₂) - r₁ = (h₁ - r₁) + h₂ := by ring
    exact hsplit ▸ add_mem hh₁_mem hh₂
  have hB_unit : ∀ b ∈ B, b ≠ 0 → IsUnit (m.leadingCoeff b) := by
    rintro b ⟨i, j, π, hπ, rfl⟩ _
    rw [(hπ.monic_admissibleBinomial K).leadingCoeff_eq_one]
    exact isUnit_one
  obtain ⟨r, hr⟩ := m.exists_isRemainder hB_unit (h₁ + h₂)
  have hr_eq : r = r₁ := by
    by_contra hne
    have hsub_ne : r - r₁ ≠ 0 := sub_ne_zero.mpr hne
    have hsub_J : r - r₁ ∈ J := by
      have h1 : (h₁ + h₂) - r ∈ J := by
        dsimp only [J]
        rw [← span_admissibleGroebnerSet G K]
        exact hr.sub_mem_span
      have h2 : r - r₁ = ((h₁ + h₂) - r₁) - ((h₁ + h₂) - r) := by ring
      exact h2 ▸ sub_mem hdiff_J h1
    obtain ⟨b, hbB, hb0, hble⟩ := hGB.exists_degree_le_degree hsub_J hsub_ne
    have hdeg_supp : m.degree (r - r₁) ∈ (r - r₁).support := m.degree_mem_support hsub_ne
    have hsupp_sub : (r - r₁).support ⊆ r.support ∪ r₁.support := by
      rw [sub_eq_add_neg]
      exact MvPolynomial.support_add.trans (by rw [MvPolynomial.support_neg])
    rcases Finset.mem_union.mp (hsupp_sub hdeg_supp) with hm1 | hm2
    · exact hr.not_degree_le hm1 hbB hb0 hble
    · exact hr₁_rem.not_degree_le hm2 hbB hb0 hble
  rw [hr_eq] at hr
  have hdeg_in_r : m.degree (h₁ + h₂) ∈ r₁.support := by
    by_contra hnot_r
    obtain ⟨g, hg, hdeg_g⟩ := hr.exists_linearCombination
    have hcoeff_sum : (h₁ + h₂).coeff (m.degree (h₁ + h₂)) =
        (Finsupp.linearCombination _ (fun b : B ↦ (b : MvPolynomial (V ⊕ V) K)) g).coeff
          (m.degree (h₁ + h₂)) := by
      nth_rw 1 [hg]
      have h1 : (Finsupp.linearCombination (MvPolynomial (V ⊕ V) K)
            (fun b : B ↦ (b : MvPolynomial (V ⊕ V) K)) g + r₁).coeff (m.degree (h₁ + h₂)) =
          (Finsupp.linearCombination (MvPolynomial (V ⊕ V) K)
            (fun b : B ↦ (b : MvPolynomial (V ⊕ V) K)) g).coeff (m.degree (h₁ + h₂)) +
          r₁.coeff (m.degree (h₁ + h₂)) := rfl
      rw [h1, MvPolynomial.notMem_support_iff.mp hnot_r, add_zero]
    have hne_lc : (Finsupp.linearCombination _ (fun b : B ↦ (b : MvPolynomial (V ⊕ V) K)) g).coeff
        (m.degree (h₁ + h₂)) ≠ 0 := by
      rw [← hcoeff_sum]
      exact m.leadingCoeff_ne_zero_iff.mpr hf0
    rw [Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum] at hne_lc
    obtain ⟨b, hb_supp, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_lc
    have hmem_prod : m.degree (h₁ + h₂) ∈ (g b • (b : MvPolynomial (V ⊕ V) K)).support :=
      MvPolynomial.mem_support_iff.mpr hb_ne
    have hgb_ne : g b ≠ 0 := by
      intro h0
      simp [h0] at hb_ne
    have hb_ne0 : (b : MvPolynomial (V ⊕ V) K) ≠ 0 := by
      rcases b.2 with ⟨i, j, π, hπ, hbeq⟩
      rw [hbeq]
      exact hπ.admissibleBinomial_ne_zero K
    have hle_syn : m.toSyn (m.degree (h₁ + h₂)) ≤
        m.toSyn (m.degree (g b) + m.degree (b : MvPolynomial (V ⊕ V) K)) := by
      rw [← m.degree_mul hgb_ne hb_ne0, ← smul_eq_mul]
      exact m.le_degree hmem_prod
    have hle_D : m.toWithBotSyn (m.withBotDegree (b : MvPolynomial (V ⊕ V) K)) +
        m.toWithBotSyn (m.withBotDegree (g b)) ≤
        m.toWithBotSyn (m.withBotDegree (h₁ + h₂)) := hdeg_g b
    rw [(m.withBotDegree_eq_coe_degree_iff _).mpr hb_ne0,
      (m.withBotDegree_eq_coe_degree_iff _).mpr hgb_ne,
      (m.withBotDegree_eq_coe_degree_iff _).mpr hf0,
      m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe] at hle_D
    have hle_syn' : m.toSyn (m.degree (b : MvPolynomial (V ⊕ V) K)) + m.toSyn (m.degree (g b)) ≤
        m.toSyn (m.degree (h₁ + h₂)) := by
      exact WithBot.coe_le_coe.mp hle_D
    have hsyn_eq : m.toSyn (m.degree (h₁ + h₂)) =
        m.toSyn (m.degree (b : MvPolynomial (V ⊕ V) K)) + m.toSyn (m.degree (g b)) :=
      le_antisymm (by simpa only [map_add, add_comm] using hle_syn) hle_syn'
    have hdeg_eq : m.degree (h₁ + h₂) =
        m.degree (b : MvPolynomial (V ⊕ V) K) + m.degree (g b) := by
      apply m.toSyn.injective
      rw [map_add]
      exact hsyn_eq
    exact hnot b b.2 hb_ne0 (hdeg_eq ▸ le_self_add)
  have hsupp_r : m.degree (h₁ + h₂) ∈ r₁.support →
      ∃ d ∈ h₁.support, m.degree (h₁ + h₂) = red d := by
    intro hmem
    have hsupp := MvPolynomial.support_sum (s := h₁.support)
      (f := fun d ↦ h₁.coeff d • MvPolynomial.monomial (red d) (1 : K))
    have hc' := hsupp hmem
    rw [Finset.mem_biUnion] at hc'
    obtain ⟨d, hd, hc_d⟩ := hc'
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hc_d
    exact ⟨d, hd, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hc_d)⟩
  obtain ⟨d, hd_supp, hd_eq⟩ := hsupp_r hdeg_in_r
  have hd_mem_I : MvPolynomial.monomial d (1 : K) ∈ I := by
    obtain ⟨z, hz⟩ := mem_varsBracketPow_iff.mp hh₁ d (MvPolynomial.mem_support_iff.mp hd_supp)
    exact Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le hz)
  have hsub_mem_I : MvPolynomial.monomial d (1 : K) - MvPolynomial.monomial (red d) 1 ∈ I :=
    Ideal.mem_sup_right (hmem_red d)
  have hred_mem : MvPolynomial.monomial (red d) (1 : K) ∈ I := by
    have heq : MvPolynomial.monomial (red d) (1 : K) =
        MvPolynomial.monomial d 1 -
          (MvPolynomial.monomial d 1 - MvPolynomial.monomial (red d) 1) := by
      ring
    exact heq ▸ sub_mem hd_mem_I hsub_mem_I
  rwa [hd_eq]

end MonomialReductionModuloGB

/-! ### 3. Proposition 2.3: Reduced Gröbner Basis of $(\mathfrak{m}^{[k]}, J_G)$ -/

section ReducedGroebnerBasisBracketSup

/-- For `2 ≤ k`, every element of the HHHKR reduced Gröbner basis `admissibleGroebnerSet G K`
of `binomialEdgeIdeal G K` belongs to any reduced Gröbner basis `G_red` of
`varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K`. -/
theorem admissibleGroebnerSet_subset_reducedGroebnerBasis_bracketSup {V : Type*} [LinearOrder V]
    [WellFoundedGT V] {G : SimpleGraph V} {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {G_red : Set (MvPolynomial (V ⊕ V) K)}
    (hRed : (binomLexOrder V).IsReducedGroebnerBasis G_red
      (varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K)) :
    admissibleGroebnerSet G K ⊆ G_red := by
  let m := binomLexOrder V
  let B := admissibleGroebnerSet G K
  let J := binomialEdgeIdeal G K
  let I := varsBracketPow (V ⊕ V) K k ⊔ J
  have hB_red := isReducedGroebnerBasis_admissibleGroebnerSet G K
  rintro b ⟨i, j, π, hπ, rfl⟩
  have hbI : admissibleBinomial K i j π ∈ I :=
    Ideal.mem_sup_right (hπ.admissibleBinomial_mem_binomialEdgeIdeal K)
  have hb0 : admissibleBinomial K i j π ≠ 0 := hπ.admissibleBinomial_ne_zero K
  obtain ⟨g, hgG, hg0, hgle⟩ := hRed.isGroebnerBasis.exists_degree_le_degree hbI hb0
  have hcol_le_one : ∀ f : MvPolynomial (V ⊕ V) K, f ∈ I → f ≠ 0 →
      (∀ v : V, colSumVec (m.degree f) v ≤ 1) → ∃ b' ∈ B, m.degree b' ≤ m.degree f := by
    intro f hfI hf0 hcv
    let c₀ := colSumVec (m.degree f)
    have hf_split : ∃ h₁ ∈ varsBracketPow (V ⊕ V) K k, ∃ h₂ ∈ J, f = h₁ + h₂ := by
      obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := Submodule.mem_sup.mp hfI
      exact ⟨h₁, hh₁, h₂, hh₂, heq.symm⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hf_split
    have hpart_eq : colSumPart c₀ (h₁ + h₂) = colSumPart c₀ h₂ := by
      rw [colSumPart_add, colSumPart_eq_zero_of_mem_varsBracketPow hk hcv hh₁, zero_add]
    have hpart_J : colSumPart c₀ (h₁ + h₂) ∈ J :=
      hpart_eq ▸ colSumPart_mem_binomialEdgeIdeal c₀ hh₂
    obtain ⟨hpart_ne, hpart_deg⟩ := degree_colSumPart_leading m hf0
    obtain ⟨b', hb'B, _, hb'le⟩ := hB_red.isGroebnerBasis.exists_degree_le_degree hpart_J hpart_ne
    exact ⟨b', hb'B, hpart_deg ▸ hb'le⟩
  have hg_col : ∀ v : V, colSumVec (m.degree g) v ≤ 1 := fun v ↦
    (colSumVec_mono hgle v).trans (hπ.colSumVec_degree_le_one K v)
  obtain ⟨b', hb'B, hb'le⟩ := hcol_le_one g (hRed.isGroebnerBasis.subset hgG) hg0 hg_col
  have hb'_eq : b' = admissibleBinomial K i j π :=
    hB_red.eq_of_degree_le ⟨i, j, π, hπ, rfl⟩ hb'B (hb'le.trans hgle)
  subst hb'_eq
  have hdeg_eq : m.degree g = m.degree (admissibleBinomial K i j π) := le_antisymm hgle hb'le
  have hsub_rem : m.IsRemainder (admissibleBinomial K i j π - g) G_red
      (admissibleBinomial K i j π - g) := by
    rw [MonomialOrder.isRemainder_self_iff]
    intro c hc h hhG hh0 hhle
    have hdeg_c : c ≠ m.degree (admissibleBinomial K i j π) := by
      intro hc_eq
      rw [hc_eq] at hc
      have hcoeff : (admissibleBinomial K i j π - g).coeff (m.degree (admissibleBinomial K i j π)) =
          0 := by
        rw [MvPolynomial.coeff_sub]
        have hlc1 : (admissibleBinomial K i j π).coeff (m.degree (admissibleBinomial K i j π)) =
            1 := (hπ.monic_admissibleBinomial K).leadingCoeff_eq_one
        have hlc2 : g.coeff (m.degree (admissibleBinomial K i j π)) = 1 := by
          rw [← hdeg_eq]
          exact (hRed.monic g hgG).leadingCoeff_eq_one
        rw [hlc1, hlc2, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hc) hcoeff
    have hc_mem : c ∈ (admissibleBinomial K i j π).support ∨ c ∈ g.support := by
      have hsub := MvPolynomial.support_add
        (p := admissibleBinomial K i j π) (q := -g)
      rw [← sub_eq_add_neg, MvPolynomial.support_neg] at hsub
      exact Finset.mem_union.mp (hsub hc)
    rcases hc_mem with hcB | hcG
    · have hsuppB := hπ.support_admissibleBinomial_subset K hcB
      rw [Finset.mem_insert, Finset.mem_singleton] at hsuppB
      rcases hsuppB with hcL | hcT
      · exact hdeg_c (hcL.trans (hπ.degree_admissibleBinomial K).symm)
      · have hh_col : ∀ v : V, colSumVec (m.degree h) v ≤ 1 := fun v ↦
          (colSumVec_mono hhle v).trans (hcT ▸ hπ.colSumVec_trailingExp_le_one v)
        obtain ⟨b'', hb''B, hb''le⟩ :=
          hcol_le_one h (hRed.isGroebnerBasis.subset hhG) hh0 hh_col
        have hb''_ne : b'' ≠ admissibleBinomial K i j π := by
          intro heq
          subst heq
          have hle_T := hb''le.trans hhle
          rw [hcT, hπ.degree_admissibleBinomial K] at hle_T
          have hl := hle_T (Sum.inl i)
          have hni : admissibleAuxExp i j π (Sum.inl i) = 0 := by
            simp [(hπ.admissibleAuxExp_apply i).1, hπ.lt.not_gt]
          simp [hni, hπ.lt.ne] at hl
        exact hB_red.not_degree_le (admissibleBinomial K i j π) ⟨i, j, π, hπ, rfl⟩
          c hcB b'' hb''B hb''_ne (hb''le.trans hhle)
    · have hh_ne : h ≠ g := by
        intro heq
        have hlt_c : c ≺[m] m.degree g :=
          lt_of_le_of_ne (m.le_degree hcG) fun hs ↦ hdeg_c (m.toSyn.injective hs |>.trans hdeg_eq)
        have hle_c : m.toSyn (m.degree g) ≤ m.toSyn c := by
          rw [← heq]
          exact m.toSyn_monotone hhle
        exact hlt_c.not_ge hle_c
      exact hRed.not_degree_le g hgG c hcG h hhG hh_ne hhle
  have hzero : admissibleBinomial K i j π - g = 0 :=
    (hRed.isGroebnerBasis.remainder_eq_zero_iff_mem hsub_rem).mpr
      (sub_mem hbI (hRed.isGroebnerBasis.subset hgG))
  exact (sub_eq_zero.mp hzero).symm ▸ hgG

/-- Every element of `G_red \ admissibleGroebnerSet G K` is a monic monomial
`MvPolynomial.monomial ((binomLexOrder V).degree u) 1`. -/
theorem isMonomial_of_mem_reducedGroebnerBasis_bracketSup_sdiff {V : Type*} [LinearOrder V]
    [WellFoundedGT V] {G : SimpleGraph V} {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {G_red : Set (MvPolynomial (V ⊕ V) K)}
    (hRed : (binomLexOrder V).IsReducedGroebnerBasis G_red
      (varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K))
    {u : MvPolynomial (V ⊕ V) K} (huG : u ∈ G_red) (huB : u ∉ admissibleGroebnerSet G K) :
    u = MvPolynomial.monomial ((binomLexOrder V).degree u) 1 := by
  let m := binomLexOrder V
  let B := admissibleGroebnerSet G K
  let I := varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K
  have hsub : B ⊆ G_red := admissibleGroebnerSet_subset_reducedGroebnerBasis_bracketSup hk hRed
  have hu0 : u ≠ 0 := hRed.ne_zero u huG
  have hnot : ∀ b ∈ B, b ≠ 0 → ¬ m.degree b ≤ m.degree u := by
    intro b hbB _
    have hbG : b ∈ G_red := hsub hbB
    have hbu : b ≠ u := fun h ↦ huB (h ▸ hbB)
    exact hRed.not_degree_le u huG (m.degree u) (m.degree_mem_support hu0) b hbG hbu
  have hmonI : MvPolynomial.monomial (m.degree u) (1 : K) ∈ I :=
    monomial_degree_mem_of_not_degree_le G K (hRed.isGroebnerBasis.subset huG) hu0 hnot
  have hrem_diff : m.IsRemainder (u - MvPolynomial.monomial (m.degree u) (1 : K)) G_red
      (u - MvPolynomial.monomial (m.degree u) (1 : K)) := by
    rw [MonomialOrder.isRemainder_self_iff]
    intro c hc h hhG _ hhle
    have hc_ne_deg : c ≠ m.degree u := by
      intro hc_eq
      rw [hc_eq] at hc
      have hcoeff : (u - MvPolynomial.monomial (m.degree u) (1 : K)).coeff (m.degree u) = 0 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        change m.leadingCoeff u - 1 = 0
        rw [(hRed.monic u huG).leadingCoeff_eq_one, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hc) hcoeff
    have hc_u : c ∈ u.support := by
      have hsub' := MvPolynomial.support_add
        (p := u) (q := -MvPolynomial.monomial (m.degree u) (1 : K))
      rw [← sub_eq_add_neg, MvPolynomial.support_neg] at hsub'
      rcases Finset.mem_union.mp (hsub' hc) with hcu | hcm
      · exact hcu
      · exact False.elim
          (hc_ne_deg (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hcm)))
    have hhu : h ≠ u := by
      intro heq
      subst heq
      have hlt_c : c ≺[m] m.degree h := lt_of_le_of_ne (m.le_degree hc_u) fun hs ↦
        hc_ne_deg (m.toSyn.injective hs)
      exact hlt_c.not_ge (m.toSyn_monotone hhle)
    exact hRed.not_degree_le u huG c hc_u h hhG hhu hhle
  have hdiff0 : u - MvPolynomial.monomial (m.degree u) (1 : K) = 0 :=
    (hRed.isGroebnerBasis.remainder_eq_zero_iff_mem hrem_diff).mpr
      (sub_mem (hRed.isGroebnerBasis.subset huG) hmonI)
  exact sub_eq_zero.mp hdiff0

private lemma binomEquiv_eq_of_xDegree_zero {V : Type*} {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (hx : xDegree d = 0) (h : BinomEquiv G d d') : d = d' := by
  have hx0 : ∀ c : (V ⊕ V) →₀ ℕ, xDegree c = 0 → ∀ i : V, c (Sum.inl i) = 0 := by
    intro c hcx i
    by_contra hne
    have hpos : 0 < xDegree c := by
      rw [xDegree_def, Finsupp.sum]
      have himem : Sum.inl i ∈ c.support := Finsupp.mem_support_iff.mpr hne
      have hle : c (Sum.inl i) ≤
          ∑ z ∈ c.support, Sum.casesOn z (fun _ ↦ c z) (fun _ ↦ 0) :=
        Finset.single_le_sum (f := fun z ↦ Sum.casesOn z (fun _ ↦ c z) (fun _ ↦ 0))
          (fun z _ ↦ Nat.zero_le _) himem
      change c (Sum.inl i) ≤ ∑ z ∈ c.support, Sum.casesOn z (fun _ ↦ c z) (fun _ ↦ 0) at hle
      omega
    omega
  induction h with
  | rel a b hab =>
    rcases hab with ⟨i, j, m, -, rfl, rfl⟩
    have h1 := hx0 _ hx i
    simp at h1
  | refl _ => rfl
  | symm a b hab ih => exact (ih ((BinomEquiv.xDegree_eq hab) ▸ hx)).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    have h1 := ih₁ hx
    exact h1.trans (ih₂ (h1 ▸ hx))

private lemma binomEquiv_eq_of_yDegree_zero {V : Type*} {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (hy : yDegree d = 0) (h : BinomEquiv G d d') : d = d' := by
  have hy0 : ∀ c : (V ⊕ V) →₀ ℕ, yDegree c = 0 → ∀ i : V, c (Sum.inr i) = 0 := by
    intro c hcy i
    by_contra hne
    have hpos : 0 < yDegree c := by
      rw [yDegree_def, Finsupp.sum]
      have himem : Sum.inr i ∈ c.support := Finsupp.mem_support_iff.mpr hne
      have hle : c (Sum.inr i) ≤
          ∑ z ∈ c.support, Sum.casesOn z (fun _ ↦ 0) (fun _ ↦ c z) :=
        Finset.single_le_sum (f := fun z ↦ Sum.casesOn z (fun _ ↦ 0) (fun _ ↦ c z))
          (fun z _ ↦ Nat.zero_le _) himem
      change c (Sum.inr i) ≤ ∑ z ∈ c.support, Sum.casesOn z (fun _ ↦ 0) (fun _ ↦ c z) at hle
      omega
    omega
  induction h with
  | rel a b hab =>
    rcases hab with ⟨i, j, m, -, rfl, rfl⟩
    have h1 := hy0 _ hy j
    simp at h1
  | refl _ => rfl
  | symm a b hab ih => exact (ih ((BinomEquiv.yDegree_eq hab) ▸ hy)).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    have h1 := ih₁ hy
    exact h1.trans (ih₂ (h1 ▸ hy))

private lemma binomStep_split_of_no_edge {V : Type*} {G : SimpleGraph V}
    (S₁ S₂ : Set V) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    ∀ {a b : (V ⊕ V) →₀ ℕ}, BinomStep G a b →
      ∀ d₁ d₂ : (V ⊕ V) →₀ ℕ, a = d₁ + d₂ →
        monomialVerts d₁ ⊆ S₁ → monomialVerts d₂ ⊆ S₂ →
        ∃ d₁' d₂' : (V ⊕ V) →₀ ℕ,
          b = d₁' + d₂' ∧ BinomEquiv G d₁ d₁' ∧ BinomEquiv G d₂ d₂' ∧
          monomialVerts d₁' ⊆ S₁ ∧ monomialVerts d₂' ⊆ S₂ := by
  classical
  have hmem_of_single : ∀ {c₁ c₂ : (V ⊕ V) →₀ ℕ} {z : V ⊕ V},
      Finsupp.single z 1 ≤ c₁ + c₂ →
      monomialVerts c₁ ⊆ S₁ → monomialVerts c₂ ⊆ S₂ →
      (z.elim id id ∈ S₁ → Finsupp.single z 1 ≤ c₁ ∧ c₂ z = 0) ∧
      (z.elim id id ∈ S₂ → Finsupp.single z 1 ≤ c₂ ∧ c₁ z = 0) := by
    intro c₁ c₂ z hle hs₁ hs₂
    have hpos : 0 < c₁ z + c₂ z := by
      have hz := hle z
      simp only [Finsupp.single_eq_same, Finsupp.add_apply] at hz
      omega
    have hv1 : 0 < c₁ z → z.elim id id ∈ S₁ := fun hc ↦ by
      apply hs₁
      rcases z with v | v
      · exact Or.inl hc
      · exact Or.inr hc
    have hv2 : 0 < c₂ z → z.elim id id ∈ S₂ := fun hc ↦ by
      apply hs₂
      rcases z with v | v
      · exact Or.inl hc
      · exact Or.inr hc
    refine ⟨fun hz1 ↦ ?_, fun hz2 ↦ ?_⟩
    · have hc2 : c₂ z = 0 := by
        by_contra hne
        exact hdisj.le_bot ⟨hz1, hv2 (Nat.pos_of_ne_zero hne)⟩
      refine ⟨fun w ↦ ?_, hc2⟩
      by_cases hw : w = z
      · subst hw; simp only [Finsupp.single_eq_same]; omega
      · simp [hw]
    · have hc1 : c₁ z = 0 := by
        by_contra hne
        exact hdisj.le_bot ⟨hv1 (Nat.pos_of_ne_zero hne), hz2⟩
      refine ⟨fun w ↦ ?_, hc1⟩
      by_cases hw : w = z
      · subst hw; simp only [Finsupp.single_eq_same]; omega
      · simp [hw]
  intro a b hab d₁ d₂ ha hs₁ hs₂
  rcases hab with ⟨i, j, m, hadj, ha', hb'⟩
  have hij_sum : a = m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := ha'
  have hi_mem : i ∈ S₁ ∪ S₂ := by
    have hi_a : i ∈ monomialVerts a := by
      rw [hij_sum, mem_monomialVerts_iff]; left; simp
    rw [ha, monomialVerts_add] at hi_a
    rcases hi_a with hi1 | hi2
    · exact Or.inl (hs₁ hi1)
    · exact Or.inr (hs₂ hi2)
  have hj_mem : j ∈ S₁ ∪ S₂ := by
    have hj_a : j ∈ monomialVerts a := by
      rw [hij_sum, mem_monomialVerts_iff]; right; simp
    rw [ha, monomialVerts_add] at hj_a
    rcases hj_a with hj1 | hj2
    · exact Or.inl (hs₁ hj1)
    · exact Or.inr (hs₂ hj2)
  rcases hi_mem with hi1 | hi2
  · have hj1 : j ∈ S₁ := by
      rcases hj_mem with hj1 | hj2
      · exact hj1
      · exact False.elim (hno i hi1 j hj2 hadj)
    let c_ij := Finsupp.single (Sum.inl i : V ⊕ V) 1 + Finsupp.single (Sum.inr j) 1
    have hle_i := hmem_of_single (z := Sum.inl i) (c₁ := d₁) (c₂ := d₂)
      (by rw [← ha, hij_sum]; intro w; simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega) hs₁ hs₂
    have hle_j := hmem_of_single (z := Sum.inr j) (c₁ := d₁) (c₂ := d₂)
      (by rw [← ha, hij_sum]; intro w; simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega) hs₁ hs₂
    have hcij_d1 : c_ij ≤ d₁ := fun w ↦ by
      rcases eq_or_ne w (Sum.inl i) with rfl | hwi
      · have := (hle_i.1 hi1).1 (Sum.inl i)
        simp only [c_ij, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
          add_zero] at this ⊢
        exact this
      · rcases eq_or_ne w (Sum.inr j) with rfl | hwj
        · have := (hle_j.1 hj1).1 (Sum.inr j)
          simp only [c_ij, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            zero_add] at this ⊢
          exact this
        · simp [c_ij, Ne.symm hwi, Ne.symm hwj]
    let m₁ := d₁ - c_ij
    have hd1_eq : d₁ = m₁ + c_ij := (tsub_add_cancel_of_le hcij_d1).symm
    have hm_split : m = m₁ + d₂ := by
      have heq : m + c_ij = m₁ + d₂ + c_ij := by
        calc m + c_ij = a := by rw [hij_sum, add_assoc]
          _ = d₁ + d₂ := ha
          _ = m₁ + c_ij + d₂ := by rw [← hd1_eq]
          _ = m₁ + d₂ + c_ij := by ac_rfl
      exact add_right_cancel heq
    let d₁' := m₁ + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1
    have hstep : BinomEquiv G d₁ d₁' := BinomStep.binomEquiv
      ⟨i, j, m₁, hadj, by dsimp only [c_ij] at hd1_eq; rw [hd1_eq]; ac_rfl, rfl⟩
    refine ⟨d₁', d₂, ?_, hstep, BinomEquiv.refl G d₂, ?_, hs₂⟩
    · rw [hb', hm_split]; dsimp only [d₁']; ac_rfl
    · rwa [← hstep.monomialVerts_eq]
  · have hj2 : j ∈ S₂ := by
      rcases hj_mem with hj1 | hj2
      · exact False.elim (hno j hj1 i hi2 hadj.symm)
      · exact hj2
    let c_ij := Finsupp.single (Sum.inl i : V ⊕ V) 1 + Finsupp.single (Sum.inr j) 1
    have hle_i := hmem_of_single (z := Sum.inl i) (c₁ := d₁) (c₂ := d₂)
      (by rw [← ha, hij_sum]; intro w; simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega) hs₁ hs₂
    have hle_j := hmem_of_single (z := Sum.inr j) (c₁ := d₁) (c₂ := d₂)
      (by rw [← ha, hij_sum]; intro w; simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega) hs₁ hs₂
    have hcij_d2 : c_ij ≤ d₂ := fun w ↦ by
      rcases eq_or_ne w (Sum.inl i) with rfl | hwi
      · have := (hle_i.2 hi2).1 (Sum.inl i)
        simp only [c_ij, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
          add_zero] at this ⊢
        exact this
      · rcases eq_or_ne w (Sum.inr j) with rfl | hwj
        · have := (hle_j.2 hj2).1 (Sum.inr j)
          simp only [c_ij, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            zero_add] at this ⊢
          exact this
        · simp [c_ij, Ne.symm hwi, Ne.symm hwj]
    let m₂ := d₂ - c_ij
    have hd2_eq : d₂ = m₂ + c_ij := (tsub_add_cancel_of_le hcij_d2).symm
    have hm_split : m = d₁ + m₂ := by
      have heq : m + c_ij = d₁ + m₂ + c_ij := by
        calc m + c_ij = a := by rw [hij_sum, add_assoc]
          _ = d₁ + d₂ := ha
          _ = d₁ + (m₂ + c_ij) := by rw [← hd2_eq]
          _ = d₁ + m₂ + c_ij := by ac_rfl
      exact add_right_cancel heq
    let d₂' := m₂ + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1
    have hstep : BinomEquiv G d₂ d₂' := BinomStep.binomEquiv
      ⟨i, j, m₂, hadj, by dsimp only [c_ij] at hd2_eq; rw [hd2_eq]; ac_rfl, rfl⟩
    refine ⟨d₁, d₂', ?_, BinomEquiv.refl G d₁, hstep, hs₁, ?_⟩
    · rw [hb', hm_split]; dsimp only [d₂']; ac_rfl
    · rwa [← hstep.monomialVerts_eq]

private lemma binomEquiv_to_reflTransGen {V : Type*} {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d') :
    Relation.ReflTransGen (BinomStep G) d d' := by
  induction h with
  | rel _ _ hab => exact Relation.ReflTransGen.single hab
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ hab ih =>
    clear hab
    induction ih with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih' => exact (Relation.ReflTransGen.single hstep.symm).trans ih'
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma binomEquiv_split_of_no_edge {V : Type*} {G : SimpleGraph V}
    (S₁ S₂ : Set V) (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    ∀ {d d' : (V ⊕ V) →₀ ℕ}, BinomEquiv G d d' →
      ∀ d₁ d₂ : (V ⊕ V) →₀ ℕ, d = d₁ + d₂ →
        monomialVerts d₁ ⊆ S₁ → monomialVerts d₂ ⊆ S₂ →
        ∃ d₁' d₂' : (V ⊕ V) →₀ ℕ,
          d' = d₁' + d₂' ∧ BinomEquiv G d₁ d₁' ∧ BinomEquiv G d₂ d₂' ∧
          monomialVerts d₁' ⊆ S₁ ∧ monomialVerts d₂' ⊆ S₂ := by
  intro d d' h
  have hrt := binomEquiv_to_reflTransGen h
  clear h
  induction hrt with
  | refl =>
    intro d₁ d₂ ha hs₁ hs₂
    exact ⟨d₁, d₂, ha, BinomEquiv.refl G d₁, BinomEquiv.refl G d₂, hs₁, hs₂⟩
  | tail _ hstep ih =>
    intro d₁ d₂ ha hs₁ hs₂
    obtain ⟨d₁', d₂', hb', h11, h12, hs1', hs2'⟩ := ih d₁ d₂ ha hs₁ hs₂
    obtain ⟨d₁'', d₂'', hc', h21, h22, hs1'', hs2''⟩ :=
      binomStep_split_of_no_edge S₁ S₂ hdisj hno hstep d₁' d₂' hb' hs1' hs2'
    exact ⟨d₁'', d₂'', hc', h11.trans h21, h12.trans h22, hs1'', hs2''⟩

/-- **Proposition 2.3 (`\label{pro:groeb}`)**: for `2 ≤ k` and a field `K`, any element `u` in
`G_red \ admissibleGroebnerSet G K` is a monic monomial `monomial d 1` with `k ≤ d.degree`,
satisfying:
1. if `d.degree = k`, then `u ∈ varsBracketPow (V ⊕ V) K k` (`∃ z, d = Finsupp.single z k`);
2. if `k < d.degree`, then `(G.induce (monomialVerts d)).Connected`, and there exist `i j : V`
   with `1 ≤ d (Sum.inl i)` and `1 ≤ d (Sum.inr j)`. -/
theorem reducedGroebnerBasis_bracketSup_spec {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {G_red : Set (MvPolynomial (V ⊕ V) K)}
    (hRed : (binomLexOrder V).IsReducedGroebnerBasis G_red
      (varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K))
    {u : MvPolynomial (V ⊕ V) K} (huG : u ∈ G_red) (huB : u ∉ admissibleGroebnerSet G K) :
    let d := (binomLexOrder V).degree u
    u = MvPolynomial.monomial d 1 ∧
      k ≤ d.degree ∧
      (d.degree = k → u ∈ varsBracketPow (V ⊕ V) K k) ∧
      (k < d.degree →
        (G.induce (monomialVerts d)).Connected ∧
          (∃ i : V, 1 ≤ d (Sum.inl i)) ∧ (∃ j : V, 1 ≤ d (Sum.inr j))) := by
  classical
  let d := (binomLexOrder V).degree u
  have hu_eq : u = MvPolynomial.monomial d 1 :=
    isMonomial_of_mem_reducedGroebnerBasis_bracketSup_sdiff hk hRed huG huB
  have hmemI : MvPolynomial.monomial d (1 : K) ∈
      varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K := by
    rw [← hu_eq]
    exact hRed.isGroebnerBasis.subset huG
  obtain ⟨d', hdd', z₀, hz₀⟩ :=
    (monomial_mem_sup_binomialEdgeIdeal_iff G K k d).mp hmemI
  have hdeg_ge : k ≤ d.degree := by
    rw [hdd'.degree_eq]
    exact hz₀.trans (Finsupp.le_degree z₀ d')
  refine ⟨hu_eq, hdeg_ge, ?_, ?_⟩
  · intro hdeg_k
    have hd'_deg : d'.degree = k := hdd'.degree_eq ▸ hdeg_k
    have hd'_eq : d' = Finsupp.single z₀ k := by
      have hle : Finsupp.single z₀ k ≤ d' := fun w ↦ by
        by_cases hw : w = z₀
        · subst hw; simpa using hz₀
        · simp [hw]
      have hsub_deg : (d' - Finsupp.single z₀ k).degree = 0 := by
        have h1 : d' = (d' - Finsupp.single z₀ k) + Finsupp.single z₀ k :=
          (tsub_add_cancel_of_le hle).symm
        have h2 : d'.degree = (d' - Finsupp.single z₀ k).degree + k := by
          conv_lhs => rw [h1, map_add, Finsupp.degree_single]
        omega
      have hsub0 : d' - Finsupp.single z₀ k = 0 :=
        Finsupp.ext fun w ↦ Nat.eq_zero_of_le_zero ((Finsupp.le_degree w _).trans_eq hsub_deg)
      exact le_antisymm (tsub_eq_zero_iff_le.mp hsub0) hle
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
    have hverts_d' : monomialVerts d' = {z₀.elim id id} := by
      ext v
      rw [hd'_eq, mem_monomialVerts_iff, Set.mem_singleton_iff]
      rcases z₀ with w | w <;> by_cases hvw : v = w
      · subst hvw; simp [hk_pos]
      · simp [hvw]
      · subst hvw; simp [hk_pos]
      · simp [hvw]
    have hiso : ∀ w ∈ monomialVerts d, ¬ G.Adj (z₀.elim id id) w := by
      rw [hdd'.monomialVerts_eq, hverts_d']
      rintro w rfl
      exact G.loopless.irrefl _
    have hd_eq : d = d' := by
      have heq := hdd'.apply_eq_of_isolated hiso
      ext (v | v)
      · by_cases hv : v = z₀.elim id id
        · rw [hv, heq.1]
        · have hv1 : v ∉ monomialVerts d := by rw [hdd'.monomialVerts_eq, hverts_d']; exact hv
          have hv2 : v ∉ monomialVerts d' := by rw [hverts_d']; exact hv
          rw [mem_monomialVerts_iff, not_or] at hv1 hv2
          omega
      · by_cases hv : v = z₀.elim id id
        · rw [hv, heq.2]
        · have hv1 : v ∉ monomialVerts d := by rw [hdd'.monomialVerts_eq, hverts_d']; exact hv
          have hv2 : v ∉ monomialVerts d' := by rw [hverts_d']; exact hv
          rw [mem_monomialVerts_iff, not_or] at hv1 hv2
          omega
    rw [hu_eq, hd_eq, hd'_eq]
    exact monomial_mem_varsBracketPow_of_le (z := z₀) (by simp)
  · intro hdeg_gt
    have hx_ex : ∃ i : V, 1 ≤ d (Sum.inl i) := by
      by_contra hno
      push Not at hno
      have hx0 : xDegree d = 0 := by
        rw [xDegree_def, Finsupp.sum]
        exact Finset.sum_eq_zero fun z _ ↦ by
          rcases z with i | i
          · have hi := hno i; dsimp only; omega
          · rfl
      have hdeq := binomEquiv_eq_of_xDegree_zero hx0 hdd'
      subst hdeq
      have hsingle_le : Finsupp.single z₀ k ≤ d := fun w ↦ by
        by_cases hw : w = z₀
        · subst hw; simpa using hz₀
        · simp [hw]
      have hsingle_mem : MvPolynomial.monomial (Finsupp.single z₀ k) (1 : K) ∈
          varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K :=
        Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le (z := z₀) (by simp))
      obtain ⟨h, hhG, hh0, hhle⟩ := hRed.isGroebnerBasis.exists_degree_le_degree hsingle_mem
        (by simp)
      have hne_hu : h ≠ u := by
        intro heq
        have h1 : ((binomLexOrder V).degree h).degree ≤ k := by
          have := Finsupp.degree_mono (hhle.trans (by
            rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]))
          simpa only [Finsupp.degree_single] using this
        rw [heq] at h1
        change d.degree ≤ k at h1
        change k < d.degree at hdeg_gt
        omega
      have hle_u : (binomLexOrder V).degree h ≤ (binomLexOrder V).degree u := by
        have h2 : (binomLexOrder V).degree (MvPolynomial.monomial (Finsupp.single z₀ k) (1 : K)) =
            Finsupp.single z₀ k := by
          rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
        exact hhle.trans (h2.symm ▸ hsingle_le)
      exact hRed.not_degree_le u huG ((binomLexOrder V).degree u)
        ((binomLexOrder V).degree_mem_support (hRed.ne_zero u huG)) h hhG hne_hu hle_u
    have hy_ex : ∃ j : V, 1 ≤ d (Sum.inr j) := by
      by_contra hno
      push Not at hno
      have hy0 : yDegree d = 0 := by
        rw [yDegree_def, Finsupp.sum]
        exact Finset.sum_eq_zero fun z _ ↦ by
          rcases z with i | i
          · rfl
          · have hi := hno i; dsimp only; omega
      have hdeq := binomEquiv_eq_of_yDegree_zero hy0 hdd'
      subst hdeq
      have hsingle_le : Finsupp.single z₀ k ≤ d := fun w ↦ by
        by_cases hw : w = z₀
        · subst hw; simpa using hz₀
        · simp [hw]
      have hsingle_mem : MvPolynomial.monomial (Finsupp.single z₀ k) (1 : K) ∈
          varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K :=
        Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le (z := z₀) (by simp))
      obtain ⟨h, hhG, hh0, hhle⟩ := hRed.isGroebnerBasis.exists_degree_le_degree hsingle_mem
        (by simp)
      have hne_hu : h ≠ u := by
        intro heq
        have h1 : ((binomLexOrder V).degree h).degree ≤ k := by
          have := Finsupp.degree_mono (hhle.trans (by
            rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]))
          simpa only [Finsupp.degree_single] using this
        rw [heq] at h1
        change d.degree ≤ k at h1
        change k < d.degree at hdeg_gt
        omega
      have hle_u : (binomLexOrder V).degree h ≤ (binomLexOrder V).degree u := by
        have h2 : (binomLexOrder V).degree (MvPolynomial.monomial (Finsupp.single z₀ k) (1 : K)) =
            Finsupp.single z₀ k := by
          rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
        exact hhle.trans (h2.symm ▸ hsingle_le)
      exact hRed.not_degree_le u huG ((binomLexOrder V).degree u)
        ((binomLexOrder V).degree_mem_support (hRed.ne_zero u huG)) h hhG hne_hu hle_u
    refine ⟨?_, hx_ex, hy_ex⟩
    obtain ⟨i₀, hi₀⟩ := hx_ex
    have hx₀ : i₀ ∈ monomialVerts d := Or.inl hi₀
    have hnonempty : Nonempty (monomialVerts d) := ⟨⟨i₀, hx₀⟩⟩
    by_contra hnot_conn
    have hnot_pre : ¬ (G.induce (monomialVerts d)).Preconnected := fun hpre ↦
      hnot_conn { preconnected := hpre, nonempty := hnonempty }
    rw [SimpleGraph.Preconnected] at hnot_pre
    push Not at hnot_pre
    obtain ⟨a, b, hnab⟩ := hnot_pre
    let S₁ : Set V :=
      {v : V | ∃ hv : v ∈ monomialVerts d, (G.induce (monomialVerts d)).Reachable a ⟨v, hv⟩}
    let S₂ : Set V := monomialVerts d \ S₁
    have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    have ha_mem : a.1 ∈ S₁ := ⟨a.2, SimpleGraph.Reachable.refl a⟩
    have hb_mem : b.1 ∈ S₂ := ⟨b.2, fun ⟨_, hr⟩ ↦ hnab hr⟩
    have hno_edge : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ G.Adj x y := by
      rintro x ⟨hx, hrx⟩ y ⟨hy, hny⟩ hadj
      exact hny ⟨hy, hrx.trans (SimpleGraph.Adj.reachable hadj)⟩
    let d₁ : (V ⊕ V) →₀ ℕ := d.filter (fun z ↦ z.elim id id ∈ S₁)
    let d₂ : (V ⊕ V) →₀ ℕ := d.filter (fun z ↦ ¬ z.elim id id ∈ S₁)
    have hd_split : d = d₁ + d₂ := by
      ext z
      simp only [d₁, d₂, Finsupp.add_apply, Finsupp.filter_apply]
      split_ifs <;> omega
    have hs₁ : monomialVerts d₁ ⊆ S₁ := by
      intro v hv
      rw [mem_monomialVerts_iff] at hv
      by_cases hvS : v ∈ S₁
      · exact hvS
      · simp [d₁, hvS] at hv
    have hs₂ : monomialVerts d₂ ⊆ S₂ := by
      intro v hv
      by_cases hvS : v ∈ S₁
      · rw [mem_monomialVerts_iff] at hv
        rcases hv with h | h
        · exfalso; simp [d₂, hvS] at h
        · exfalso; simp [d₂, hvS] at h
      · refine ⟨?_, hvS⟩
        rw [mem_monomialVerts_iff] at hv ⊢
        rcases hv with h | h
        · exact Or.inl (lt_of_lt_of_le h (by rw [hd_split]; exact le_add_self))
        · exact Or.inr (lt_of_lt_of_le h (by rw [hd_split]; exact le_add_self))
    obtain ⟨d₁', d₂', hd'_eq, hdd1', hdd2', hs1', hs2'⟩ :=
      binomEquiv_split_of_no_edge S₁ S₂ hdisj hno_edge hdd' d₁ d₂ hd_split hs₁ hs₂
    have hmem_I_of_le : ∀ {c : (V ⊕ V) →₀ ℕ}, c ≤ d → c ≠ d →
        MvPolynomial.monomial c (1 : K) ∈
          varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K → False := by
      intro c hcd hcne hcI
      obtain ⟨h, hhG, _, hhle⟩ := hRed.isGroebnerBasis.exists_degree_le_degree hcI (by simp)
      have hh_deg : (binomLexOrder V).degree h ≤ c := by
        have h2 : (binomLexOrder V).degree (MvPolynomial.monomial c (1 : K)) = c := by
          rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
        exact h2 ▸ hhle
      have hne_u : h ≠ u := by
        intro heq
        subst heq
        exact hcne (le_antisymm hcd hh_deg)
      exact hRed.not_degree_le u huG d ((binomLexOrder V).degree_mem_support (hRed.ne_zero u huG))
        h hhG hne_u (hh_deg.trans hcd)
    have hd1_lt : d₁ ≠ d := by
      intro heq
      let v : V := b.1
      have hb_supp : v ∈ monomialVerts d := b.2
      rw [← heq] at hb_supp
      exact hb_mem.2 (hs₁ hb_supp)
    have hd2_lt : d₂ ≠ d := by
      intro heq
      let v : V := a.1
      have ha_supp : v ∈ monomialVerts d := a.2
      rw [← heq] at ha_supp
      exact (hs₂ ha_supp).2 ha_mem
    rw [hd'_eq, Finsupp.add_apply] at hz₀
    by_cases hz_s1 : z₀.elim id id ∈ S₁
    · have hd2'_0 : d₂' z₀ = 0 := by
        by_contra hne
        have hmem2 : z₀.elim id id ∈ monomialVerts d₂' := by
          rcases z₀ with w | w
          · exact Or.inl (Nat.pos_of_ne_zero hne)
          · exact Or.inr (Nat.pos_of_ne_zero hne)
        exact (hs2' hmem2).2 hz_s1
      have hz1 : k ≤ d₁' z₀ := by omega
      have hcI : MvPolynomial.monomial d₁ (1 : K) ∈
          varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K :=
        (monomial_mem_sup_binomialEdgeIdeal_iff G K k d₁).mpr ⟨d₁', hdd1', z₀, hz1⟩
      exact hmem_I_of_le (hd_split ▸ le_self_add) hd1_lt hcI
    · have hd1'_0 : d₁' z₀ = 0 := by
        by_contra hne
        have hmem1 : z₀.elim id id ∈ monomialVerts d₁' := by
          rcases z₀ with w | w
          · exact Or.inl (Nat.pos_of_ne_zero hne)
          · exact Or.inr (Nat.pos_of_ne_zero hne)
        exact hz_s1 (hs1' hmem1)
      have hz2 : k ≤ d₂' z₀ := by omega
      have hcI : MvPolynomial.monomial d₂ (1 : K) ∈
          varsBracketPow (V ⊕ V) K k ⊔ binomialEdgeIdeal G K :=
        (monomial_mem_sup_binomialEdgeIdeal_iff G K k d₂).mpr ⟨d₂', hdd2', z₀, hz2⟩
      exact hmem_I_of_le (hd_split ▸ le_add_self) hd2_lt hcI

/-- At `k = 1`, `varsBracketPow (V ⊕ V) K 1 ⊔ binomialEdgeIdeal G K` equals
`varsMaximalIdeal (V ⊕ V) K` (clarifying why `2 ≤ k` is required in Proposition 2.3). -/
theorem varsBracketPow_one_sup_binomialEdgeIdeal {V : Type*} (G : SimpleGraph V) (K : Type*)
    [CommRing K] :
    varsBracketPow (V ⊕ V) K 1 ⊔ binomialEdgeIdeal G K = varsMaximalIdeal (V ⊕ V) K := by
  have h1 : varsBracketPow (V ⊕ V) K 1 = varsMaximalIdeal (V ⊕ V) K := by
    simp [varsBracketPow_def, varsMaximalIdeal_def]
  rw [h1, sup_eq_left]
  exact binomialEdgeIdeal_le_varsMaximalIdeal G K

end ReducedGroebnerBasisBracketSup

end Papers.arxiv_2608_28083
