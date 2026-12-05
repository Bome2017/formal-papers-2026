module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On Boolean polynomials and
   the Union-Closed Conjecture", arXiv:2606.26191, https://arxiv.org/abs/2606.26191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2606_26191.Polynomial

import Mathlib.Data.Finset.Powerset

/-!
# Expansions of $\mathrm{Member}(X, u)$ (`arXiv:2606.26191`, Section 3)

This module formalizes Section 3 of Mario DeFranco, *On Boolean polynomials and the Union-Closed
Conjecture* (`arXiv:2606.26191`):

- Symmetric-polynomial coefficients `fCoeff` (`F(W)`), `fPair` (`F(W, P)`), and `gPair`
  (`G(P)`), defined over any `[BooleanRing R]` using `Multiset.esymm` (`Finset.esymm_map_val`).
- Corrected Lemma 1 (`member_eq_expansion` over any `[BooleanRing R]`, and
  `member_boolVarMat_eq_expansion` inside `BoolPolyAlg`): expanding `member X u` over
  nonempty row subsets `I ⊆ Fin m` (the compiled TeX wrote `{[1, n] \choose k}` instead of
  `{[1, m] \choose k}`) and nonempty coordinate subsets `W : I → NonemptySubset n`.
- Corrected Lemma 2 (`member_interVec_mul_pairwiseDistinct_eq_expansion` over `[BooleanRing R]`,
  and `member_interVec_mul_pairwiseDistinct_boolPoly_eq_expansion` inside `BoolPolyAlg`):
  expanding `member X (interVec u v) * pairwiseDistinct u v` over nonempty `P ⊆ Fin n` and
  nonempty row subsets `I ⊆ Fin m`.
- Compiling Lean counterexamples (`counterexample_lemma1_fin_three_two`,
  `counterexample_lemma2_lhs_fin_two_two`, `counterexample_lemma2_F_fin_two_three`) witnessing the
  compiled statement discrepancies in `ICC.tex` Section 3.

## Main declarations

* `Papers.arxiv_2606_26191.fCoeff`
* `Papers.arxiv_2606_26191.fPair`
* `Papers.arxiv_2606_26191.gPair`
* `Papers.arxiv_2606_26191.member_eq_expansion`
* `Papers.arxiv_2606_26191.member_boolVarMat_eq_expansion`
* `Papers.arxiv_2606_26191.member_interVec_mul_pairwiseDistinct_eq_expansion`
* `Papers.arxiv_2606_26191.member_interVec_mul_pairwiseDistinct_boolPoly_eq_expansion`
* `Papers.arxiv_2606_26191.counterexample_lemma1_fin_three_two`
* `Papers.arxiv_2606_26191.counterexample_lemma2_lhs_fin_two_two`
* `Papers.arxiv_2606_26191.counterexample_lemma2_F_fin_two_three`

## Source correspondence

* `ICC.tex`, Section 3:
  - Definition 9 (`2^W`, `(2^W)'`, `{W \choose k}`, `W^c`, `e_r(V)`): `Finset.powerset`,
    `NonemptySubset`, `Finset.powersetCard`, `Finset.compl`, `Multiset.esymm`.
  - Lemma 1: `fCoeff`, `member_eq_expansion`,
    `member_boolVarMat_eq_expansion`.
  - Lemma 2: `fPair`, `gPair`, `member_interVec_mul_pairwiseDistinct_eq_expansion`,
    `member_interVec_mul_pairwiseDistinct_boolPoly_eq_expansion`.

## Formalization Notes

See `README.md#formalization-notes` for compiled statement discrepancies in Section 3 of
`ICC.tex` (with compiling counterexamples below):
1. Lemma 1 writes `{[1, n] \choose k}` rather than `{[1, m] \choose k}`
   (`counterexample_lemma1_fin_three_two`).
2. Lemma 2 writes `Member(X, u) PairwiseDistinct(u, v)` instead of
   `Member(X, u ∩ v) PairwiseDistinct(u, v)` (`counterexample_lemma2_lhs_fin_two_two`), omits outer
   parentheses for `∑_{P ∈ (2^{[1,n]})'} G(P)`, repeats `{[1, n] \choose k}`, and writes
   `∏_{j ∈ W^c ∩ P^c} (1 + u_j)` instead of `∏_{j ∈ W^c ∩ P^c} (1 + u_j v_j)` in `F(W, P)`
   (`counterexample_lemma2_F_fin_two_three`).
-/

@[expose] public section

namespace Papers.arxiv_2606_26191

section ExpansionCoefficients

/-- Nonempty subsets of `Fin n`. -/
abbrev NonemptySubset (n : ℕ) : Type := { s : Finset (Fin n) // s.Nonempty }

/-- The single-vector elementary symmetric coefficient
`(∏ j ∈ Wᶜ, (1 + u j)) * ∑ r ∈ Finset.Icc 1 W.card, (W.val.map u).esymm r`
in any Boolean ring `R`. -/
def fCoeff {n : ℕ} {R : Type*} [BooleanRing R] (u : Fin n → R) (W : Finset (Fin n)) : R :=
  (∏ j ∈ Wᶜ, (1 + u j)) * ∑ r ∈ Finset.Icc 1 W.card, (W.val.map u).esymm r

lemma fCoeff_def {n : ℕ} {R : Type*} [BooleanRing R] (u : Fin n → R) (W : Finset (Fin n)) :
    fCoeff u W =
      (∏ j ∈ Wᶜ, (1 + u j)) * ∑ r ∈ Finset.Icc 1 W.card, (W.val.map u).esymm r := rfl

/-- The two-vector elementary symmetric coefficient
`(∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j * v j)) * ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card,
  (((W ∩ Pᶜ).val.map (fun j ↦ u j * v j)).esymm r)`
in any Boolean ring `R`. -/
def fPair {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R)
    (W P : Finset (Fin n)) : R :=
  (∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j * v j)) *
    ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card, ((W ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r

lemma fPair_def {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R)
    (W P : Finset (Fin n)) :
    fPair u v W P =
      (∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j * v j)) *
        ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card, ((W ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r := rfl

/-- The difference-product coefficient `∏ j ∈ P, (u j + v j)` in any Boolean ring `R`. -/
def gPair {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R) (P : Finset (Fin n)) : R :=
  ∏ j ∈ P, (u j + v j)

lemma gPair_def {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R) (P : Finset (Fin n)) :
    gPair u v P = ∏ j ∈ P, (u j + v j) := rfl

end ExpansionCoefficients

section BooleanRingAlgebraicLemmas

private lemma bool_pow_eq_self {R : Type*} [BooleanRing R] {k : ℕ} (hk : 1 ≤ k) (a : R) :
    a ^ k = a := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ _ _ ih => rw [pow_succ, ih, BooleanRing.mul_self]

private lemma bool_prod_const_eq_self {α R : Type*} [BooleanRing R] {s : Finset α}
    (hs : s.Nonempty) (a : R) : ∏ _x ∈ s, a = a := by
  rw [Finset.prod_const]
  exact bool_pow_eq_self (Finset.card_pos.mpr hs) a

private lemma bool_two_eq_zero {R : Type*} [BooleanRing R] : (2 : R) = 0 := by
  have h := BooleanRing.add_self (1 : R)
  rwa [← two_mul, mul_one] at h

private lemma bool_add_cancel_self {R : Type*} [BooleanRing R] (a b : R) : a + b + b = a := by
  rw [add_assoc, BooleanRing.add_self, add_zero]

private lemma prod_one_add_eq_sum_powerset {ι R : Type*} [BooleanRing R]
    (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [one_add_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
        rw [Finset.prod_insert hat]
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
        have ht₂' : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
        exact Finset.erase_insert ht₁' ▸ Finset.erase_insert ht₂' ▸ congrArg (fun u ↦ u.erase a) heq
    · rw [Finset.disjoint_left]
      intro t ht htim
      rw [Finset.mem_image] at htim
      obtain ⟨t', _, rfl⟩ := htim
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

private lemma prod_add_eq_sum_powerset_compl {ι R : Type*} [BooleanRing R] [DecidableEq ι]
    (s : Finset ι) (f g : ι → R) :
    ∏ i ∈ s, (f i + g i) = ∑ t ∈ s.powerset, (∏ i ∈ t, f i) * ∏ i ∈ s \ t, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
          have hdiff : insert a s \ insert a t = s \ t := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hx | hx, hnx⟩
              · exfalso; exact hnx (Or.inl hx)
              · exact ⟨hx, fun hxt ↦ hnx (Or.inr hxt)⟩
            · rintro ⟨hxs, hnxt⟩
              exact ⟨Or.inr hxs, fun hx ↦ hx.elim (fun hxa ↦ ha (hxa ▸ hxs)) hnxt⟩
          rw [Finset.prod_insert hat, hdiff]
          ring
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
          have hdiff : insert a s \ t = insert a (s \ t) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hnt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxs, hnt⟩
            · rintro (rfl | ⟨hxs, hnt⟩)
              · exact ⟨Or.inl rfl, hat⟩
              · exact ⟨Or.inr hxs, hnt⟩
          have ha_not_diff : a ∉ s \ t := fun h ↦ ha (Finset.mem_sdiff.mp h).1
          rw [hdiff, Finset.prod_insert ha_not_diff]
          ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
        have ht₂' : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
        exact Finset.erase_insert ht₁' ▸ Finset.erase_insert ht₂' ▸ congrArg (fun u ↦ u.erase a) heq
    · rw [Finset.disjoint_left]
      intro t ht htim
      rw [Finset.mem_image] at htim
      obtain ⟨t', _, rfl⟩ := htim
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

private lemma powerset_eq_insert_filter_nonempty {α : Type*} [DecidableEq α] (s : Finset α) :
    s.powerset = insert ∅ (s.powerset.filter Finset.Nonempty) := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · intro hts
    by_cases ht0 : t = ∅
    · exact Or.inl ht0
    · exact Or.inr ⟨hts, ht0⟩
  · rintro (rfl | ⟨hts, _⟩)
    · exact Finset.empty_subset s
    · exact hts

private lemma one_add_prod_one_add_eq_sum_esymm {ι R : Type*} [BooleanRing R]
    (s : Finset ι) (u : ι → R) :
    1 + ∏ i ∈ s, (1 + u i) = ∑ r ∈ Finset.Icc 1 s.card, (s.val.map u).esymm r := by
  classical
  rw [prod_one_add_eq_sum_powerset]
  have hpart : s.powerset = insert ∅ (s.powerset.filter fun t ↦ 1 ≤ t.card) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset, Finset.one_le_card,
      Finset.nonempty_iff_ne_empty]
    constructor
    · intro hts
      by_cases ht0 : t = ∅
      · exact Or.inl ht0
      · exact Or.inr ⟨hts, ht0⟩
    · rintro (rfl | ⟨hts, _⟩)
      · exact Finset.empty_subset s
      · exact hts
  have h0_not : (∅ : Finset ι) ∉ s.powerset.filter fun t ↦ 1 ≤ t.card := by simp
  rw [hpart, Finset.sum_insert h0_not, Finset.prod_empty, ← add_assoc,
    BooleanRing.add_self, zero_add]
  have hfib : s.powerset.filter (fun t ↦ 1 ≤ t.card) =
      (Finset.Icc 1 s.card).biUnion fun r ↦ s.powersetCard r := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hts, h1⟩
      exact ⟨t.card, ⟨h1, Finset.card_le_card hts⟩, ⟨hts, rfl⟩⟩
    · rintro ⟨r, ⟨hr1, _⟩, ⟨hts, rfl⟩⟩
      exact ⟨hts, hr1⟩
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.esymm_map_val]
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_powersetCard] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)

private lemma fCoeff_eq_compl_add_univ {n : ℕ} {R : Type*} [BooleanRing R]
    (u : Fin n → R) (W : Finset (Fin n)) :
    fCoeff u W = (∏ j ∈ Wᶜ, (1 + u j)) + ∏ j : Fin n, (1 + u j) := by
  rw [fCoeff_def, ← one_add_prod_one_add_eq_sum_esymm W u, mul_one_add]
  have hsplit : (∏ j ∈ Wᶜ, (1 + u j)) * (∏ j ∈ W, (1 + u j)) = ∏ j : Fin n, (1 + u j) := by
    rw [← Finset.prod_union disjoint_compl_left, compl_sup_eq_top]
    rfl
  rw [hsplit]

private lemma sum_powerset_nonempty_one_eq {α R : Type*} [BooleanRing R] (s : Finset α) :
    (∑ _t ∈ s.powerset.filter Finset.Nonempty, (1 : R)) = if s.Nonempty then 1 else 0 := by
  classical
  by_cases hs : s.Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hcard : (s.powerset.filter Finset.Nonempty).card = 2 ^ s.card - 1 := by
      have hpart := powerset_eq_insert_filter_nonempty s
      have h0 : (∅ : Finset α) ∉ s.powerset.filter Finset.Nonempty := by simp
      have hc := congrArg Finset.card hpart
      rw [Finset.card_powerset, Finset.card_insert_of_notMem h0] at hc
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hpow0 : ((2 ^ s.card : ℕ) : R) = 0 := by
      rw [hm', pow_succ', Nat.cast_mul, Nat.cast_ofNat, bool_two_eq_zero, zero_mul]
    have h1le : 1 ≤ 2 ^ s.card := Nat.one_le_pow s.card 2 (by decide)
    have hcast : ((2 ^ s.card - 1 : ℕ) : R) + 1 = ((2 ^ s.card : ℕ) : R) := by
      have hsub := congrArg (fun k : ℕ ↦ (k : R)) (Nat.sub_add_cancel h1le)
      rw [Nat.cast_add, Nat.cast_one] at hsub
      exact hsub
    rw [hpow0] at hcast
    have hadd := congrArg (· + (1 : R)) hcast
    rwa [bool_add_cancel_self, zero_add] at hadd
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, Finset.not_nonempty_iff_eq_empty.mp hs]
    have hfilt : (({} : Finset α).powerset.filter Finset.Nonempty) = ∅ := by
      ext t
      simp
    rw [hfilt, Finset.sum_empty]

private lemma prod_compl_sup_eq_prod_inf_compl {n : ℕ} {R : Type*} [BooleanRing R]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (W : ι → Finset (Fin n))
    (u : Fin n → R) :
    (∏ i ∈ s, ∏ j ∈ (W i)ᶜ, (1 + u j)) =
      ∏ j ∈ (s.inf W)ᶜ, (1 + u j) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, ih, Finset.inf_cons]
    have hprod_split :
        (∏ j ∈ (W a)ᶜ, (1 + u j)) * (∏ j ∈ (t.inf W)ᶜ, (1 + u j)) =
          ((∏ j ∈ (W a)ᶜ \ (t.inf W)ᶜ, (1 + u j)) *
            (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j))) *
          ((∏ j ∈ (t.inf W)ᶜ \ (W a)ᶜ, (1 + u j)) *
            (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j))) := by
      have h1 : (W a)ᶜ = ((W a)ᶜ \ (t.inf W)ᶜ) ∪ ((W a)ᶜ ∩ (t.inf W)ᶜ) :=
        (Finset.sdiff_union_inter (W a)ᶜ (t.inf W)ᶜ).symm
      have h2 : (t.inf W)ᶜ = ((t.inf W)ᶜ \ (W a)ᶜ) ∪ ((W a)ᶜ ∩ (t.inf W)ᶜ) := by
        rw [Finset.inter_comm]
        exact (Finset.sdiff_union_inter (t.inf W)ᶜ (W a)ᶜ).symm
      conv_lhs =>
        lhs
        rw [h1, Finset.prod_union (Finset.disjoint_sdiff_inter _ _)]
      conv_lhs =>
        rhs
        rw [h2, Finset.prod_union (by
          rw [Finset.inter_comm]
          exact Finset.disjoint_sdiff_inter _ _)]
    rw [hprod_split]
    have hidem : (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j)) *
        (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j)) =
        ∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j) := BooleanRing.mul_self _
    have hrearr :
        ((∏ j ∈ (W a)ᶜ \ (t.inf W)ᶜ, (1 + u j)) *
          (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j))) *
        ((∏ j ∈ (t.inf W)ᶜ \ (W a)ᶜ, (1 + u j)) *
          (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j))) =
        (∏ j ∈ (W a)ᶜ \ (t.inf W)ᶜ, (1 + u j)) *
        ((∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j)) *
          (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j))) *
        (∏ j ∈ (t.inf W)ᶜ \ (W a)ᶜ, (1 + u j)) := by ring
    have hmerge : (∏ j ∈ (W a)ᶜ \ (t.inf W)ᶜ, (1 + u j)) *
        (∏ j ∈ (W a)ᶜ ∩ (t.inf W)ᶜ, (1 + u j)) =
        ∏ j ∈ (W a)ᶜ, (1 + u j) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hdisj_union_sdiff : Disjoint (W a)ᶜ ((t.inf W)ᶜ \ (W a)ᶜ) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 hj1
    rw [hrearr, hidem, hmerge, ← Finset.prod_union hdisj_union_sdiff,
      Finset.union_sdiff_self_eq_union, compl_inf]

end BooleanRingAlgebraicLemmas

section SectionThreeExpansions

private lemma prod_one_add_sub_eq_sum_powerset {n : ℕ} {R : Type*} [BooleanRing R]
    (u x : Fin n → R) :
    ∏ j : Fin n, (1 + u j + x j) =
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ j ∈ W, x j) * ∏ j ∈ Wᶜ, (1 + u j) := by
  have heq : (∏ j : Fin n, (1 + u j + x j)) = ∏ j ∈ (Finset.univ : Finset (Fin n)),
      (x j + (1 + u j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq, prod_add_eq_sum_powerset_compl]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.compl_eq_univ_sdiff]

private lemma prod_one_add_mul_prod_one_add_eq {m n : ℕ} {R : Type*} [BooleanRing R]
    (X : Fin m → Fin n → R) (u : Fin n → R) :
    (1 + ∏ i : Fin m, pairwiseDistinct u (X i)) =
      ∑ I ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
        ∏ i ∈ I, ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ j ∈ W, X i j) * ∏ j ∈ Wᶜ, (1 + u j) := by
  classical
  have hfac : ∀ i : Fin m, pairwiseDistinct u (X i) =
      1 + ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ W, X i j) * ∏ j ∈ Wᶜ, (1 + u j) := fun i ↦ by
    rw [pairwiseDistinct_def, prod_one_add_sub_eq_sum_powerset]
  simp_rw [hfac]
  have hpart := powerset_eq_insert_filter_nonempty (Finset.univ : Finset (Fin m))
  have h0_not : (∅ : Finset (Fin m)) ∉
      ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty) := by simp
  conv_lhs =>
    rhs
    rw [prod_one_add_eq_sum_powerset Finset.univ, hpart, Finset.sum_insert h0_not,
      Finset.prod_empty]
  rw [← add_assoc, BooleanRing.add_self, zero_add]

private lemma powerset_row_sum_split {m n : ℕ} {R : Type*} [BooleanRing R]
    (X : Fin m → Fin n → R) (u : Fin n → R) (i : Fin m) :
    (∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ W, X i j) * ∏ j ∈ Wᶜ, (1 + u j)) =
      (∏ j : Fin n, (1 + u j)) +
        ∑ W : NonemptySubset n, (∏ j ∈ W.1, X i j) * ∏ j ∈ W.1ᶜ, (1 + u j) := by
  classical
  have hpart := powerset_eq_insert_filter_nonempty (Finset.univ : Finset (Fin n))
  have h0_not : (∅ : Finset (Fin n)) ∉
      (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty := by simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_insert h0_not, Finset.prod_empty, Finset.compl_empty, one_mul]
  congr 1
  symm
  refine Finset.sum_bij (fun (W : NonemptySubset n) _ ↦ W.1) ?_ ?_ ?_ ?_
  · intro W _
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), W.2⟩
  · intro W₁ _ W₂ _ heq
    exact Subtype.ext heq
  · intro W hW
    exact ⟨⟨W, (Finset.mem_filter.mp hW).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma prod_row_nonempty_subsets {m n : ℕ} {R : Type*} [BooleanRing R]
    (X : Fin m → Fin n → R) (u : Fin n → R) {I : Finset (Fin m)} (hIne : I.Nonempty) :
    (∏ i ∈ I, ∑ W : NonemptySubset n, (∏ j ∈ W.1, X i j) * ∏ j ∈ W.1ᶜ, (1 + u j)) =
      ∑ W : (i : I) → NonemptySubset n,
        (∏ i : I, ∏ j ∈ (W i).1, X i.1 j) *
          ∏ j ∈ (Finset.univ.inf fun i : I ↦ (W i).1)ᶜ, (1 + u j) := by
  classical
  rw [← Finset.prod_coe_sort I]
  rw [Fintype.prod_sum (f := fun (i : I) (W : NonemptySubset n) ↦
    (∏ j ∈ W.1, X i.1 j) * ∏ j ∈ W.1ᶜ, (1 + u j))]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun W ↦ ?_
  simp only [Equiv.refl_apply, Finset.prod_mul_distrib]
  congr 1
  obtain ⟨i₀, hi₀⟩ := hIne
  have : Nonempty ↥I := ⟨⟨i₀, hi₀⟩⟩
  exact prod_compl_sup_eq_prod_inf_compl Finset.univ Finset.univ_nonempty
    (fun i : I ↦ (W i).1) u

private lemma sum_superset_const_bool {m : ℕ} {R : Type*} [BooleanRing R] (c : R)
    {I : Finset (Fin m)} (hIne : I.Nonempty) :
    let NE_m : Finset (Finset (Fin m)) :=
      (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty
    (∑ J ∈ NE_m.filter (I ⊆ ·), (∏ _i ∈ J \ I, c)) =
      if I.card = m then 1 else 1 + c := by
  classical
  intro NE_m
  have hbij : ∑ J ∈ NE_m.filter (I ⊆ ·), (∏ _i ∈ J \ I, c) =
      ∑ K ∈ Iᶜ.powerset, (∏ _i ∈ K, c) := by
    refine Finset.sum_bij (fun J _ ↦ J \ I) ?_ ?_ ?_ ?_
    · intro J _
      rw [Finset.mem_powerset]
      exact Finset.subset_compl_iff_disjoint_left.mpr disjoint_sdiff_self_right
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [Finset.mem_filter] at hJ₁ hJ₂
      rw [← Finset.union_sdiff_of_subset hJ₁.2, ← Finset.union_sdiff_of_subset hJ₂.2, heq]
    · intro K hK
      rw [Finset.mem_powerset] at hK
      have hdisj : Disjoint I K := Finset.disjoint_left.mpr fun x hxI hxK ↦
        (Finset.mem_compl.mp (hK hxK)) hxI
      refine ⟨I ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hIne.mono Finset.subset_union_left⟩,
        Finset.subset_union_left⟩, ?_⟩
      rw [Finset.union_sdiff_cancel_left hdisj]
    · intro _ _; rfl
  rw [hbij]
  have hpartK := powerset_eq_insert_filter_nonempty Iᶜ
  have h0K : (∅ : Finset (Fin m)) ∉ Iᶜ.powerset.filter Finset.Nonempty := by simp
  rw [hpartK, Finset.sum_insert h0K, Finset.prod_empty]
  have hconstK : ∀ K ∈ Iᶜ.powerset.filter Finset.Nonempty, (∏ _i ∈ K, c) = c :=
    fun K hK ↦ bool_prod_const_eq_self (Finset.mem_filter.mp hK).2 c
  rw [Finset.sum_congr rfl hconstK]
  have hsumK : (∑ _K ∈ Iᶜ.powerset.filter Finset.Nonempty, c) =
      (∑ _K ∈ Iᶜ.powerset.filter Finset.Nonempty, (1 : R)) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsumK, sum_powerset_nonempty_one_eq]
  by_cases hfull : I.card = m
  · have hIuniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (by simpa [Fintype.card_fin] using hfull)
    have hIc : Iᶜ = ∅ := by rw [hIuniv, Finset.compl_univ]
    have hnotne : ¬ Iᶜ.Nonempty := by simp [hIc]
    simp [hfull, hnotne]
  · have hIne_univ : I ≠ Finset.univ :=
      fun heq ↦ hfull (by rw [heq, Finset.card_univ, Fintype.card_fin])
    have hIc_ne : Iᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      apply hIne_univ
      have hcc := congrArg compl hc
      simpa using hcc
    simp [hfull, hIc_ne]

private lemma prod_compl_mul_one_add_univ_eq_fCoeff {n : ℕ} {R : Type*} [BooleanRing R]
    (u : Fin n → R) (S : Finset (Fin n)) :
    (∏ j ∈ Sᶜ, (1 + u j)) * (1 + ∏ j : Fin n, (1 + u j)) = fCoeff u S := by
  rw [mul_one_add, fCoeff_eq_compl_add_univ]
  congr 1
  have hsplit : (∏ j ∈ Sᶜ, (1 + u j)) * ∏ j : Fin n, (1 + u j) =
      (∏ j ∈ Sᶜ, (1 + u j)) * ((∏ j ∈ Sᶜ, (1 + u j)) * ∏ j ∈ S, (1 + u j)) := by
    congr 1
    rw [← Finset.prod_union disjoint_compl_left, compl_sup_eq_top]
    rfl
  rw [hsplit, ← mul_assoc, BooleanRing.mul_self, ← Finset.prod_union disjoint_compl_left,
    compl_sup_eq_top]
  rfl

private lemma prod_one_add_sum_powerset_eq {m n : ℕ} {R : Type*} [BooleanRing R]
    (hm : 1 ≤ m) (X : Fin m → Fin n → R) (u : Fin n → R) :
    (∑ J ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        ∏ i ∈ J, ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ j ∈ W, X i j) * ∏ j ∈ Wᶜ, (1 + u j)) =
      (∏ j : Fin n, (1 + u j)) +
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
          ∑ W : (i : I) → NonemptySubset n,
            ((if I.card = m then (∏ j ∈ (Finset.univ.inf fun i : I ↦ (W i).1)ᶜ, (1 + u j))
              else fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1)) *
              ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) := by
  classical
  let c : R := ∏ j : Fin n, (1 + u j)
  let t : Fin m → R := fun i ↦
    ∑ W : NonemptySubset n, (∏ j ∈ W.1, X i j) * ∏ j ∈ W.1ᶜ, (1 + u j)
  have hsplit_i : ∀ i : Fin m,
      (∑ W ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ W, X i j) * ∏ j ∈ Wᶜ, (1 + u j)) = c + t i :=
    powerset_row_sum_split X u
  simp_rw [hsplit_i]
  have hexpJ : ∀ J : Finset (Fin m),
      (∏ i ∈ J, (c + t i)) =
        ∑ I ∈ J.powerset, (∏ i ∈ I, t i) * ∏ _i ∈ J \ I, c := fun J ↦ by
    have heq : (∏ i ∈ J, (c + t i)) = ∏ i ∈ J, (t i + c) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm c (t i)
    rw [heq, prod_add_eq_sum_powerset_compl]
  simp_rw [hexpJ]
  let NE_m : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty
  have hswap : (∑ J ∈ NE_m, ∑ I ∈ J.powerset, (∏ i ∈ I, t i) * ∏ _i ∈ J \ I, c) =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ i ∈ I, t i) *
          ∑ J ∈ NE_m.filter (I ⊆ ·), (∏ _i ∈ J \ I, c) := by
    rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Fin m)).powerset)
      (s' := fun I ↦ NE_m.filter (I ⊆ ·))]
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
    · intro J I
      simp only [NE_m, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hJ, hIJ⟩ ↦ ⟨⟨hJ, hIJ⟩, trivial⟩, fun ⟨⟨hJ, hIJ⟩, _⟩ ↦ ⟨hJ, hIJ⟩⟩
  rw [hswap]
  have hpart_m : (Finset.univ : Finset (Fin m)).powerset = insert ∅ NE_m :=
    powerset_eq_insert_filter_nonempty Finset.univ
  have h0_m : (∅ : Finset (Fin m)) ∉ NE_m := by simp [NE_m]
  conv_lhs => rw [hpart_m]
  rw [Finset.sum_insert h0_m, Finset.prod_empty, one_mul]
  congr 1
  · have hfilt_empty : NE_m.filter ((∅ : Finset (Fin m)) ⊆ ·) = NE_m := by
      ext J
      simp [Finset.empty_subset]
    rw [hfilt_empty]
    have hterm_c : ∀ J ∈ NE_m, (∏ _i ∈ J \ (∅ : Finset (Fin m)), c) = c := fun J hJ ↦ by
      rw [Finset.sdiff_empty]
      exact bool_prod_const_eq_self (Finset.mem_filter.mp hJ).2 c
    rw [Finset.sum_congr rfl hterm_c]
    have hsum1 : (∑ _J ∈ NE_m, c) = (∑ _J ∈ NE_m, (1 : R)) * c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsum1, sum_powerset_nonempty_one_eq]
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd huniv_ne h, one_mul]
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
    rw [prod_row_nonempty_subsets X u hIne, sum_superset_const_bool c hIne, Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun W ↦ ?_
    by_cases hfull : I.card = m
    · simp only [hfull, ↓reduceIte, mul_one]
      exact mul_comm _ _
    · simp only [hfull, ↓reduceIte]
      let S : Finset (Fin n) := Finset.univ.inf fun i : I ↦ (W i).1
      calc ((∏ i : I, ∏ j ∈ (W i).1, X i.1 j) * ∏ j ∈ Sᶜ, (1 + u j)) * (1 + c)
          = (∏ j ∈ Sᶜ, (1 + u j)) * (1 + c) * ∏ i : I, ∏ j ∈ (W i).1, X i.1 j := by ring
        _ = fCoeff u S * ∏ i : I, ∏ j ∈ (W i).1, X i.1 j := by
            rw [prod_compl_mul_one_add_univ_eq_fCoeff u S]

/-- Polynomial expansion of `member X u` over nonempty subsets of rows `Fin m` and nonempty
coordinate subsets of `Fin n`, in any `[BooleanRing R]` (for `1 ≤ m`). -/
theorem member_eq_expansion {m n : ℕ} {R : Type*} [BooleanRing R] (hm : 1 ≤ m)
    (X : Fin m → Fin n → R) (u : Fin n → R) :
    member X u =
      (∏ j : Fin n, (1 + u j)) +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∑ W : (i : I) → NonemptySubset n,
              fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1) *
                ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
        ∑ W : (i : Fin m) → NonemptySubset n,
          (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ, (1 + u j)) *
            ∏ i : Fin m, ∏ j ∈ (W i).1, X i j := by
  classical
  rw [member_def, prod_one_add_mul_prod_one_add_eq, prod_one_add_sum_powerset_eq hm, add_assoc]
  congr 1
  let NE_m : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty
  have hpart_m : NE_m = insert Finset.univ (NE_m.filter fun I ↦ I.card ≠ m) := by
    ext I
    simp only [Finset.mem_insert, Finset.mem_filter, NE_m, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.nonempty_iff_ne_empty]
    constructor
    · intro hIne
      by_cases hfull : I.card = m
      · left; exact Finset.eq_univ_of_card I (by simpa [Fintype.card_fin] using hfull)
      · right; exact ⟨hIne, hfull⟩
    · rintro (rfl | ⟨hIne, _⟩)
      · exact Finset.Nonempty.ne_empty ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      · exact hIne
  have huniv_not : (Finset.univ : Finset (Fin m)) ∉ NE_m.filter fun I ↦ I.card ≠ m := by simp
  change (∑ I ∈ NE_m, _) = _
  rw [hpart_m, Finset.sum_insert huniv_not, add_comm]
  congr 1
  · have hfib : NE_m.filter (fun I ↦ I.card ≠ m) =
        (Finset.Icc 1 (m - 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k := by
      ext I
      simp only [Finset.mem_filter, NE_m, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.nonempty_iff_ne_empty]
      constructor
      · rintro ⟨hIne, hne⟩
        have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIne)
        have hle : I.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ I
        exact ⟨I.card, ⟨hpos, by omega⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkm⟩, hcard⟩
        have hpos : 0 < I.card := by omega
        exact ⟨(Finset.card_pos.mp hpos).ne_empty, by omega⟩
    rw [hfib, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      have hk_lt : k < m := (Finset.mem_Icc.mp hk).2.trans_lt (Nat.sub_lt hm (by decide))
      have hcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
      have hne_m : I.card ≠ m := by omega
      simp only [hne_m, ↓reduceIte]
    · intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro I hI₁ hI₂
      rw [Finset.mem_powersetCard] at hI₁ hI₂
      exact hne (hI₁.2.symm.trans hI₂.2)
  · have hfull : (Finset.univ : Finset (Fin m)).card = m := by simp
    simp only [hfull, ↓reduceIte]
    let eUniv : ↥(Finset.univ : Finset (Fin m)) ≃ Fin m :=
      { toFun := fun i ↦ i.1
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    let e : ((i : (Finset.univ : Finset (Fin m))) → NonemptySubset n) ≃
        ((i : Fin m) → NonemptySubset n) :=
      Equiv.piCongrLeft (fun _ ↦ NonemptySubset n) eUniv
    refine Fintype.sum_equiv e _ _ fun W ↦ ?_
    have he : ∀ i : Fin m, e W i = W ⟨i, Finset.mem_univ i⟩ := fun i ↦ rfl
    have hinf : (Finset.univ.inf fun i : (Finset.univ : Finset (Fin m)) ↦ (W i).1) =
        Finset.univ.inf fun i : Fin m ↦ (e W i).1 := by
      ext j
      simp only [Finset.mem_inf, Finset.mem_univ, forall_true_left, Subtype.forall]
      refine forall_congr' fun i ↦ ?_
      rw [he i]
    rw [hinf]
    congr 1
    exact Fintype.prod_equiv eUniv _ _ fun _ ↦ rfl

/-- Specialization of the `member` expansion to `BoolPolyAlg (Fin m × Fin n ⊕ Fin n)`. -/
theorem member_boolVarMat_eq_expansion {m n : ℕ} (hm : 1 ≤ m) :
    let X : Fin m → Fin n → BoolPolyAlg (Fin m × Fin n ⊕ Fin n) :=
      fun i j ↦ boolPolyVar _ (Sum.inl (i, j))
    let u : Fin n → BoolPolyAlg (Fin m × Fin n ⊕ Fin n) :=
      fun j ↦ boolPolyVar _ (Sum.inr j)
    member X u =
      (∏ j : Fin n, (1 + u j)) +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∑ W : (i : I) → NonemptySubset n,
              fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1) *
                ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
        ∑ W : (i : Fin m) → NonemptySubset n,
          (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ, (1 + u j)) *
            ∏ i : Fin m, ∏ j ∈ (W i).1, X i j :=
  member_eq_expansion hm _ _

private lemma prod_one_add_add_eq_sum_gPair {n : ℕ} {R : Type*} [BooleanRing R]
    (u v : Fin n → R) :
    pairwiseDistinct u v =
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty, gPair u v P := by
  classical
  rw [pairwiseDistinct_def]
  have heq : (∏ j : Fin n, (1 + u j + v j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)), (1 + (u j + v j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq, prod_one_add_eq_sum_powerset]
  have hpart := powerset_eq_insert_filter_nonempty (Finset.univ : Finset (Fin n))
  have h0_not : (∅ : Finset (Fin n)) ∉
      (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty := by simp
  conv_lhs => rhs; rw [hpart]
  rw [Finset.sum_insert h0_not, Finset.prod_empty, ← add_assoc,
    BooleanRing.add_self, zero_add]
  rfl

private lemma gPair_mul_prod_one_add_mul {n : ℕ} {R : Type*} [BooleanRing R]
    (u v : Fin n → R) (W P : Finset (Fin n)) :
    gPair u v P * (∏ j ∈ W, (1 + u j * v j)) =
      gPair u v P * (∏ j ∈ W ∩ Pᶜ, (1 + u j * v j)) := by
  classical
  have hzero : ∀ j ∈ P, (u j + v j) * (u j * v j) = 0 := fun j _ ↦ by
    calc (u j + v j) * (u j * v j)
        = (u j * u j) * v j + u j * (v j * v j) := by ring
      _ = u j * v j + u j * v j := by rw [BooleanRing.mul_self, BooleanRing.mul_self]
      _ = 0 := BooleanRing.add_self _
  have hmul_one_add : ∀ j ∈ P, gPair u v P * (1 + u j * v j) = gPair u v P := fun j hj ↦ by
    rw [gPair_def, ← Finset.mul_prod_erase P (fun k ↦ u k + v k) hj]
    calc (u j + v j) * (∏ x ∈ P.erase j, (u x + v x)) * (1 + u j * v j)
        = ((u j + v j) * (1 + u j * v j)) * (∏ x ∈ P.erase j, (u x + v x)) := by ring
      _ = ((u j + v j) + (u j + v j) * (u j * v j)) * (∏ x ∈ P.erase j, (u x + v x)) := by
          rw [mul_one_add]
      _ = (u j + v j) * (∏ x ∈ P.erase j, (u x + v x)) := by rw [hzero j hj, add_zero]
  have hsplit : W = (W ∩ Pᶜ) ∪ (W ∩ P) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hdisj : Disjoint (W ∩ Pᶜ) (W ∩ P) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_inter, Finset.mem_compl] at hj₁
    rw [Finset.mem_inter] at hj₂
    exact hj₁.2 hj₂.2
  conv_lhs => rw [hsplit, Finset.prod_union hdisj, ← mul_assoc, mul_comm (gPair u v P),
    mul_assoc, ← mul_assoc]
  have habsorb : ∀ S : Finset (Fin n), S ⊆ P →
      gPair u v P * (∏ j ∈ S, (1 + u j * v j)) = gPair u v P := by
    intro S hSP
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have haP : a ∈ P := hSP (Finset.mem_insert_self a S)
      have hSP' : S ⊆ P := fun x hx ↦ hSP (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert ha, ← mul_assoc, hmul_one_add a haP, ih hSP']
  have hW_sub : W ∩ P ⊆ P := Finset.inter_subset_right
  calc (∏ j ∈ W ∩ Pᶜ, (1 + u j * v j)) * gPair u v P * (∏ j ∈ W ∩ P, (1 + u j * v j))
      = (∏ j ∈ W ∩ Pᶜ, (1 + u j * v j)) * (gPair u v P * (∏ j ∈ W ∩ P, (1 + u j * v j))) := by
          ring
    _ = (∏ j ∈ W ∩ Pᶜ, (1 + u j * v j)) * gPair u v P := by rw [habsorb _ hW_sub]
    _ = gPair u v P * (∏ j ∈ W ∩ Pᶜ, (1 + u j * v j)) := mul_comm _ _

private lemma gPair_mul_sum_esymm {n : ℕ} {R : Type*} [BooleanRing R]
    (u v : Fin n → R) (W P : Finset (Fin n)) :
    gPair u v P * (∑ r ∈ Finset.Icc 1 W.card, (W.val.map fun j ↦ u j * v j).esymm r) =
      gPair u v P *
        ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card, ((W ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r := by
  rw [← one_add_prod_one_add_eq_sum_esymm W, ← one_add_prod_one_add_eq_sum_esymm (W ∩ Pᶜ),
    mul_one_add, mul_one_add, gPair_mul_prod_one_add_mul]

/-- Polynomial expansion of `member X (interVec u v) * pairwiseDistinct u v` over nonempty
coordinate subsets `P ⊆ Fin n` and nonempty row subsets `I ⊆ Fin m`, in any `[BooleanRing R]`
(for `1 ≤ m`). -/
theorem member_interVec_mul_pairwiseDistinct_eq_expansion {m n : ℕ} {R : Type*} [BooleanRing R]
    (hm : 1 ≤ m) (X : Fin m → Fin n → R) (u v : Fin n → R) :
    member X (interVec u v) * pairwiseDistinct u v =
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        gPair u v P *
          ((∏ j ∈ Pᶜ, (1 + u j * v j)) +
            (∑ k ∈ Finset.Icc 1 (m - 1),
              ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                ∑ W : (i : I) → NonemptySubset n,
                  fPair u v (Finset.univ.inf fun i : I ↦ (W i).1) P *
                    ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
            ∑ W : (i : Fin m) → NonemptySubset n,
              (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
                ∏ i : Fin m, ∏ j ∈ (W i).1, X i j) := by
  rw [member_eq_expansion hm X (interVec u v), prod_one_add_add_eq_sum_gPair u v,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [mul_comm]
  simp only [interVec_apply, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · change gPair u v P * (∏ j ∈ (Finset.univ : Finset (Fin n)), (1 + u j * v j)) = _
      rw [gPair_mul_prod_one_add_mul u v Finset.univ P, Finset.univ_inter]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun I _ ↦
        Fintype.sum_congr _ _ fun W ↦ ?_
      have hinter_eq : interVec u v = fun j : Fin n ↦ u j * v j := rfl
      rw [hinter_eq, fCoeff_def]
      set S : Finset (Fin n) := Finset.univ.inf fun i : I ↦ (W i).1
      calc gPair u v P *
            (((∏ j ∈ Sᶜ, (1 + u j * v j)) *
                ∑ r ∈ Finset.Icc 1 S.card, (S.val.map fun j ↦ u j * v j).esymm r) *
              ∏ i : I, ∏ j ∈ (W i).1, X i.1 j)
          = ((gPair u v P * ∏ j ∈ Sᶜ, (1 + u j * v j)) *
              ∑ r ∈ Finset.Icc 1 S.card, (S.val.map fun j ↦ u j * v j).esymm r) *
              ∏ i : I, ∏ j ∈ (W i).1, X i.1 j := by ring
        _ = ((∏ j ∈ Sᶜ ∩ Pᶜ, (1 + u j * v j)) *
              (gPair u v P *
                ∑ r ∈ Finset.Icc 1 S.card, (S.val.map fun j ↦ u j * v j).esymm r)) *
              ∏ i : I, ∏ j ∈ (W i).1, X i.1 j := by
            rw [gPair_mul_prod_one_add_mul u v Sᶜ P]; ring
        _ = gPair u v P * (fPair u v S P * ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) := by
            rw [gPair_mul_sum_esymm u v S P, fPair_def]; ring
  · refine Fintype.sum_congr _ _ fun W ↦ ?_
    rw [← mul_assoc, gPair_mul_prod_one_add_mul u v (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ P,
      mul_assoc]

/-- Specialization of the `member X (interVec u v) * pairwiseDistinct u v` expansion to
`BoolPolyAlg (Fin m × Fin n ⊕ Fin n ⊕ Fin n)`. -/
theorem member_interVec_mul_pairwiseDistinct_boolPoly_eq_expansion {m n : ℕ} (hm : 1 ≤ m) :
    let X : Fin m → Fin n → BoolPolyAlg (Fin m × Fin n ⊕ Fin n ⊕ Fin n) :=
      fun i j ↦ boolPolyVar _ (Sum.inl (i, j))
    let u : Fin n → BoolPolyAlg (Fin m × Fin n ⊕ Fin n ⊕ Fin n) :=
      fun j ↦ boolPolyVar _ (Sum.inr (Sum.inl j))
    let v : Fin n → BoolPolyAlg (Fin m × Fin n ⊕ Fin n ⊕ Fin n) :=
      fun j ↦ boolPolyVar _ (Sum.inr (Sum.inr j))
    member X (interVec u v) * pairwiseDistinct u v =
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        gPair u v P *
          ((∏ j ∈ Pᶜ, (1 + u j * v j)) +
            (∑ k ∈ Finset.Icc 1 (m - 1),
              ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                ∑ W : (i : I) → NonemptySubset n,
                  fPair u v (Finset.univ.inf fun i : I ↦ (W i).1) P *
                    ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
            ∑ W : (i : Fin m) → NonemptySubset n,
              (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
                ∏ i : Fin m, ∏ j ∈ (W i).1, X i j) :=
  member_interVec_mul_pairwiseDistinct_eq_expansion hm _ _ _

end SectionThreeExpansions

section ErrataCounterexamples

/-- Variant of the `member` expansion RHS indexing `I` over `powersetCard k` of `Fin n` (via
`Fin.castLE hnm` for `n ≤ m`) rather than `Fin m`. -/
def literalLemma1RHS {m n : ℕ} {R : Type*} [BooleanRing R] (hnm : n ≤ m)
    (X : Fin m → Fin n → R) (u : Fin n → R) : R :=
  (∏ j : Fin n, (1 + u j)) +
    (∑ k ∈ Finset.Icc 1 (m - 1),
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ W : (i : I) → NonemptySubset n,
          fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1) *
            ∏ i : I, ∏ j ∈ (W i).1, X (Fin.castLE hnm i.1) j) +
    ∑ W : (i : Fin m) → NonemptySubset n,
      (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ, (1 + u j)) *
        ∏ i : Fin m, ∏ j ∈ (W i).1, X i j

lemma literalLemma1RHS_def {m n : ℕ} {R : Type*} [BooleanRing R] (hnm : n ≤ m)
    (X : Fin m → Fin n → R) (u : Fin n → R) :
    literalLemma1RHS hnm X u =
      (∏ j : Fin n, (1 + u j)) +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ W : (i : I) → NonemptySubset n,
              fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1) *
                ∏ i : I, ∏ j ∈ (W i).1, X (Fin.castLE hnm i.1) j) +
        ∑ W : (i : Fin m) → NonemptySubset n,
          (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ, (1 + u j)) *
            ∏ i : Fin m, ∏ j ∈ (W i).1, X i j := rfl

/-- Counterexample showing `member X u` differs from `literalLemma1RHS` at `(m, n) = (3, 2)` when
`X_0 = X_1 = ∅`, `X_2 = {0}`, and `u = {0}`. -/
theorem counterexample_lemma1_fin_three_two :
    ∃ (X : Fin 3 → Fin 2 → ZMod 2) (u : Fin 2 → ZMod 2),
      member X u ≠ literalLemma1RHS (by decide : 2 ≤ 3) X u := by
  let X : Fin 3 → Fin 2 → ZMod 2 := fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0
  let u : Fin 2 → ZMod 2 := fun j ↦ if j = 0 then 1 else 0
  refine ⟨X, u, ?_⟩
  have hm1 : member X u = 1 := by
    rw [member_eq_one_iff]
    refine ⟨2, ?_⟩
    ext j
    fin_cases j <;> simp [X, u]
  have hrow0 : ∀ (I : Finset (Fin 2)), I ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1 ∨
      I ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 →
      ∀ (W : (i : I) → NonemptySubset 2),
        ∏ i : I, ∏ j ∈ (W i).1, X (Fin.castLE (by decide : 2 ≤ 3) i.1) j = 0 := by
    intro I hI W
    have hIne : I.Nonempty := by
      rcases hI with h1 | h2
      · rw [← Finset.card_pos, (Finset.mem_powersetCard.mp h1).2]; decide
      · rw [← Finset.card_pos, (Finset.mem_powersetCard.mp h2).2]; decide
    obtain ⟨i₀, hi₀⟩ := hIne
    have hWne := (W ⟨i₀, hi₀⟩).2
    obtain ⟨j₀, hj₀⟩ := hWne
    have hX0 : X (Fin.castLE (by decide : 2 ≤ 3) i₀) j₀ = 0 := by
      have hi2 : (Fin.castLE (by decide : 2 ≤ 3) i₀ : Fin 3) ≠ 2 := by
        fin_cases i₀ <;> decide
      simp [X, hi2]
    have hinner : ∏ j ∈ (W ⟨i₀, hi₀⟩).1, X (Fin.castLE (by decide : 2 ≤ 3) i₀) j = 0 :=
      Finset.prod_eq_zero hj₀ hX0
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : I)) hinner
  have hmid : (∑ k ∈ Finset.Icc 1 (3 - 1),
      ∑ I ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
        ∑ W : (i : I) → NonemptySubset 2,
          fCoeff u (Finset.univ.inf fun i : I ↦ (W i).1) *
            ∏ i : I, ∏ j ∈ (W i).1, X (Fin.castLE (by decide : 2 ≤ 3) i.1) j) = 0 := by
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    rw [hIcc]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun I hI ↦ Fintype.sum_eq_zero _
      fun W ↦ ?_
    have hI' : I ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1 ∨
        I ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 := by
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact Or.inl hI
      · rw [Finset.mem_singleton.mp hk2] at hI; exact Or.inr hI
    rw [hrow0 I hI' W, mul_zero]
  have htop : (∑ W : (i : Fin 3) → NonemptySubset 2,
      (∏ j ∈ (Finset.univ.inf fun i : Fin 3 ↦ (W i).1)ᶜ, (1 + u j)) *
        ∏ i : Fin 3, ∏ j ∈ (W i).1, X i j) = 0 := by
    refine Fintype.sum_eq_zero _ fun W ↦ ?_
    obtain ⟨j₀, hj₀⟩ := (W 0).2
    have hX0 : X 0 j₀ = 0 := by simp [X]
    have hinner : ∏ j ∈ (W 0).1, X 0 j = 0 := Finset.prod_eq_zero hj₀ hX0
    have hprod : ∏ i : Fin 3, ∏ j ∈ (W i).1, X i j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) hinner
    rw [hprod, mul_zero]
  have hhead : (∏ j : Fin 2, (1 + u j)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_
    have hu0 : u 0 = 1 := by simp [u]
    rw [hu0]
    decide
  rw [hm1, literalLemma1RHS_def, hhead, hmid, htop, add_zero, add_zero]
  decide

/-- Counterexample showing `member X u * pairwiseDistinct u v` differs from
`member X (interVec u v) * pairwiseDistinct u v` at `(m, n) = (2, 2)` when `X_0 = X_1 = ∅`,
`u = {1}`, and `v = ∅`. -/
theorem counterexample_lemma2_lhs_fin_two_two :
    ∃ (X : Fin 2 → Fin 2 → ZMod 2) (u v : Fin 2 → ZMod 2),
      member X u * pairwiseDistinct u v ≠ member X (interVec u v) * pairwiseDistinct u v := by
  let X : Fin 2 → Fin 2 → ZMod 2 := fun _ _ ↦ 0
  let u : Fin 2 → ZMod 2 := fun j ↦ if j = 1 then 1 else 0
  let v : Fin 2 → ZMod 2 := fun _ ↦ 0
  refine ⟨X, u, v, ?_⟩
  have hpd : pairwiseDistinct u v = 1 := by
    rw [pairwiseDistinct_eq_one_iff]
    intro heq
    have h1 := congrFun heq 1
    simp [u, v] at h1
  have hm_u : member X u = 0 := by
    by_contra hne
    have h1 : member X u = 1 := by
      have hz : member X u = 0 ∨ member X u = 1 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (member X u) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr h1
      exact hz.resolve_left hne
    rw [member_eq_one_iff] at h1
    obtain ⟨i, hi⟩ := h1
    have h11 := congrFun hi 1
    simp [X, u] at h11
  have hm_inter : member X (interVec u v) = 1 := by
    rw [member_eq_one_iff]
    refine ⟨0, ?_⟩
    ext j
    simp [interVec_apply, X, v]
  rw [hpd, hm_u, hm_inter, zero_mul, one_mul]
  decide

/-- Alternative two-vector coefficient using `∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j)` as its first factor
rather than `∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j * v j)`. -/
def literalFPair {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R)
    (W P : Finset (Fin n)) : R :=
  (∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j)) *
    ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card, ((W ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r

lemma literalFPair_def {n : ℕ} {R : Type*} [BooleanRing R] (u v : Fin n → R)
    (W P : Finset (Fin n)) :
    literalFPair u v W P =
      (∏ j ∈ Wᶜ ∩ Pᶜ, (1 + u j)) *
        ∑ r ∈ Finset.Icc 1 (W ∩ Pᶜ).card, ((W ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r := rfl

/-- Variant of the `member X (interVec u v) * pairwiseDistinct u v` expansion RHS substituting
`literalFPair` for `fPair` inside the middle sum. -/
def literalLemma2RHSWithLiteralF {m n : ℕ} {R : Type*} [BooleanRing R]
    (X : Fin m → Fin n → R) (u v : Fin n → R) : R :=
  ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
    gPair u v P *
      ((∏ j ∈ Pᶜ, (1 + u j * v j)) +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∑ W : (i : I) → NonemptySubset n,
              literalFPair u v (Finset.univ.inf fun i : I ↦ (W i).1) P *
                ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
        ∑ W : (i : Fin m) → NonemptySubset n,
          (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
            ∏ i : Fin m, ∏ j ∈ (W i).1, X i j)

lemma literalLemma2RHSWithLiteralF_def {m n : ℕ} {R : Type*} [BooleanRing R]
    (X : Fin m → Fin n → R) (u v : Fin n → R) :
    literalLemma2RHSWithLiteralF X u v =
      ∑ P ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        gPair u v P *
          ((∏ j ∈ Pᶜ, (1 + u j * v j)) +
            (∑ k ∈ Finset.Icc 1 (m - 1),
              ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                ∑ W : (i : I) → NonemptySubset n,
                  literalFPair u v (Finset.univ.inf fun i : I ↦ (W i).1) P *
                    ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
            ∑ W : (i : Fin m) → NonemptySubset n,
              (∏ j ∈ (Finset.univ.inf fun i : Fin m ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
                ∏ i : Fin m, ∏ j ∈ (W i).1, X i j) := rfl

private lemma counterexample_mid_sum_eq {g : Finset (Fin 3) → ZMod 2} :
    let X : Fin 2 → Fin 3 → ZMod 2 := fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
    (∑ k ∈ Finset.Icc 1 (2 - 1),
      ∑ I ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
        ∑ W : (i : I) → NonemptySubset 3,
          g (Finset.univ.inf fun i : I ↦ (W i).1) *
            ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) = g {2} := by
  intro X
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  have hcard1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  let i1 : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
  let W2 : (i : ({1} : Finset (Fin 2))) → NonemptySubset 3 :=
    fun _ ↦ ⟨{2}, ⟨2, Finset.mem_singleton_self 2⟩⟩
  have hinf_W2 : (Finset.univ.inf fun i : ({1} : Finset (Fin 2)) ↦ (W2 i).1) = {2} := by
    ext j; simp [W2]
  have hprod_W2 : (∏ i : ({1} : Finset (Fin 2)), ∏ j ∈ (W2 i).1, X i.1 j) = 1 := by
    have hu : (Finset.univ : Finset ({1} : Finset (Fin 2))) = {i1} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp hx)
    change ∏ i ∈ (Finset.univ : Finset ({1} : Finset (Fin 2))),
      ∏ j ∈ (W2 i).1, X i.1 j = 1
    rw [hu, Finset.prod_singleton]
    simp [W2, i1, X]
  have hI0_zero :
      (∑ W : (i : ({0} : Finset (Fin 2))) → NonemptySubset 3,
        g (Finset.univ.inf fun i ↦ (W i).1) *
          ∏ i : ({0} : Finset (Fin 2)), ∏ j ∈ (W i).1, X i.1 j) = 0 := by
    refine Fintype.sum_eq_zero _ fun W ↦ ?_
    let i0 : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
    obtain ⟨j₀, hj₀⟩ := (W i0).2
    have hX0 : X 0 j₀ = 0 := by simp [X]
    have hinner : ∏ j ∈ (W i0).1, X i0.1 j = 0 := Finset.prod_eq_zero hj₀ hX0
    have hprod : ∏ i : ({0} : Finset (Fin 2)), ∏ j ∈ (W i).1, X i.1 j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) hinner
    rw [hprod, mul_zero]
  have hW_other : ∀ (W : (i : ({1} : Finset (Fin 2))) → NonemptySubset 3), W ≠ W2 →
      g (Finset.univ.inf fun i ↦ (W i).1) *
        ∏ i : ({1} : Finset (Fin 2)), ∏ j ∈ (W i).1, X i.1 j = 0 := by
    intro W hWne
    have hnot2 : (W i1).1 ≠ {2} := by
      intro heq
      apply hWne
      funext i
      obtain ⟨iv, hiv⟩ := i
      rw [Finset.mem_singleton] at hiv
      subst hiv
      exact Subtype.ext heq
    have hex_ne2 : ∃ j ∈ (W i1).1, j ≠ 2 := by
      by_contra h
      push Not at h
      apply hnot2
      ext j
      constructor
      · intro hj; exact Finset.mem_singleton.mpr (h j hj)
      · intro hj
        rw [Finset.mem_singleton.mp hj]
        obtain ⟨j₀, hj₀⟩ := (W i1).2
        rwa [← h j₀ hj₀]
    obtain ⟨j₀, hj₀, hj₀ne⟩ := hex_ne2
    have hX0 : X 1 j₀ = 0 := by simp [X, hj₀ne]
    have hinner : ∏ j ∈ (W i1).1, X i1.1 j = 0 := Finset.prod_eq_zero hj₀ hX0
    have hprod : ∏ i : ({1} : Finset (Fin 2)), ∏ j ∈ (W i).1, X i.1 j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i1) hinner
    rw [hprod, mul_zero]
  rw [hIcc, Finset.sum_singleton, hcard1,
    Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
    hI0_zero, zero_add, Fintype.sum_eq_single W2 hW_other, hinf_W2, hprod_W2, mul_one]

private lemma counterexample_literalF_sum_eq :
    let u : Fin 3 → ZMod 2 := fun j ↦ if j = 1 ∨ j = 2 then 1 else 0
    let v : Fin 3 → ZMod 2 := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0
    (∑ P ∈ (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty,
      gPair u v P * literalFPair u v {2} P) = 0 := by
  intro u v
  have hG2 : ∀ P : Finset (Fin 3), (2 : Fin 3) ∈ P → gPair u v P = 0 := fun P h2 ↦ by
    rw [gPair_def]
    refine Finset.prod_eq_zero h2 ?_
    have hu2 : u 2 = 1 := by simp [u]
    have hv2 : v 2 = 1 := by simp [v]
    rw [hu2, hv2]; decide
  have hesy_2_val : ∀ (P : Finset (Fin 3)), (2 : Fin 3) ∉ P →
      ∑ r ∈ Finset.Icc 1 (({2} : Finset (Fin 3)) ∩ Pᶜ).card,
        ((({2} : Finset (Fin 3)) ∩ Pᶜ).val.map fun j ↦ u j * v j).esymm r = 1 := by
    intro P h2
    have hset : ({2} : Finset (Fin 3)) ∩ Pᶜ = {2} := by
      ext j; simp [Finset.mem_compl, h2]
    rw [hset, Finset.card_singleton, Finset.Icc_self, Finset.sum_singleton,
      Finset.esymm_map_val, Finset.powersetCard_one, Finset.sum_map,
      Finset.sum_singleton, Function.Embedding.coeFn_mk, Finset.prod_singleton]
    simp [u, v]
  have hsub_zero : ∀ P ∈ (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty,
      P ≠ {1} → P ≠ {0, 1} → gPair u v P * literalFPair u v {2} P = 0 := by
    intro P hP hne1 hne01
    by_cases h2 : (2 : Fin 3) ∈ P
    · rw [hG2 P h2, zero_mul]
    · have hsub01 : P ⊆ {0, 1} := fun j hj ↦ by
        fin_cases j
        · simp
        · simp
        · exact absurd hj h2
      have hPne : P.Nonempty := (Finset.mem_filter.mp hP).2
      have hP_lt : P ⊂ {0, 1} := ⟨hsub01, fun h ↦ hne01 (Finset.Subset.antisymm hsub01 h)⟩
      have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have hcard_lt : P.card < 2 := hcard01 ▸ Finset.card_lt_card hP_lt
      have hcard_pos : 0 < P.card := Finset.card_pos.mpr hPne
      have hcard1' : P.card = 1 := by omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1'
      have hj₀_mem : j₀ ∈ ({0, 1} : Finset (Fin 3)) :=
        hsub01 (hj₀ ▸ Finset.mem_singleton_self _)
      fin_cases j₀
      · have hP0 : P = {0} := hj₀
        subst hP0
        have h1 : ({2} : Finset (Fin 3))ᶜ ∩ ({0} : Finset (Fin 3))ᶜ = {1} := by decide
        rw [literalFPair_def, h1, Finset.prod_singleton]
        have hu1 : (1 + u 1 : ZMod 2) = 0 := by
          have h : u 1 = 1 := by simp [u]
          rw [h]; decide
        rw [hu1, zero_mul, mul_zero]
      · exact absurd hj₀ hne1
      · simp at hj₀_mem
  have hfilt_eq : ((Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty).filter
      (fun P ↦ P = {1} ∨ P = {0, 1}) = {{1}, {0, 1}} := by decide
  have hsplit_sum :
      (∑ P ∈ (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty,
        gPair u v P * literalFPair u v {2} P) =
      ∑ P ∈ {{1}, {0, 1}}, gPair u v P * literalFPair u v {2} P := by
    rw [← hfilt_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    exact hsub_zero P hP (hnot hP).1 (hnot hP).2
  rw [hsplit_sum, Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {0, 1})]
  have hv1 : gPair u v {1} * literalFPair u v {2} {1} = 1 := by
    have hG1 : gPair u v {1} = 1 := by rw [gPair_def, Finset.prod_singleton]; simp [u, v]
    have h1 : ({2} : Finset (Fin 3))ᶜ ∩ ({1} : Finset (Fin 3))ᶜ = {0} := by decide
    have hesy := hesy_2_val {1} (by decide)
    rw [hG1, literalFPair_def, h1, Finset.prod_singleton, hesy]; simp [u]
  have hv01 : gPair u v {0, 1} * literalFPair u v {2} {0, 1} = 1 := by
    have hG01 : gPair u v {0, 1} = 1 := by
      rw [gPair_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]; simp [u, v]
    have h1 : ({2} : Finset (Fin 3))ᶜ ∩ ({0, 1} : Finset (Fin 3))ᶜ = ∅ := by decide
    have hesy := hesy_2_val {0, 1} (by decide)
    rw [hG01, literalFPair_def, h1, Finset.prod_empty, hesy]; decide
  rw [hv1, hv01]; decide

/-- Counterexample showing `member X (interVec u v) * pairwiseDistinct u v` differs from
`literalLemma2RHSWithLiteralF X u v` at `(m, n) = (2, 3)` when `X_0 = ∅`, `X_1 = {2}`,
`u = {1, 2}`, and `v = {0, 2}`. -/
theorem counterexample_lemma2_F_fin_two_three :
    ∃ (X : Fin 2 → Fin 3 → ZMod 2) (u v : Fin 3 → ZMod 2),
      member X (interVec u v) * pairwiseDistinct u v ≠ literalLemma2RHSWithLiteralF X u v := by
  let X : Fin 2 → Fin 3 → ZMod 2 := fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
  let u : Fin 3 → ZMod 2 := fun j ↦ if j = 1 ∨ j = 2 then 1 else 0
  let v : Fin 3 → ZMod 2 := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0
  refine ⟨X, u, v, ?_⟩
  have htop_zero : ∀ P : Finset (Fin 3),
      (∑ W : (i : Fin 2) → NonemptySubset 3,
        (∏ j ∈ (Finset.univ.inf fun i : Fin 2 ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
          ∏ i : Fin 2, ∏ j ∈ (W i).1, X i j) = 0 := fun _ ↦ by
    refine Fintype.sum_eq_zero _ fun W ↦ ?_
    obtain ⟨j₀, hj₀⟩ := (W 0).2
    have hX0 : X 0 j₀ = 0 := by simp [X]
    have hinner : ∏ j ∈ (W 0).1, X 0 j = 0 := Finset.prod_eq_zero hj₀ hX0
    have hprod : ∏ i : Fin 2, ∏ j ∈ (W i).1, X i j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) hinner
    rw [hprod, mul_zero]
  have hP_head : ∀ P : Finset (Fin 3),
      gPair u v P * (∏ j ∈ Pᶜ, (1 + u j * v j)) = 0 := by
    intro P
    by_cases h2 : (2 : Fin 3) ∈ P
    · have hG2 : gPair u v P = 0 := by
        rw [gPair_def]
        refine Finset.prod_eq_zero h2 ?_
        have hu2 : u 2 = 1 := by simp [u]
        have hv2 : v 2 = 1 := by simp [v]
        rw [hu2, hv2]; decide
      rw [hG2, zero_mul]
    · have h2c : (2 : Fin 3) ∈ Pᶜ := Finset.mem_compl.mpr h2
      have hfac0 : (1 + u 2 * v 2 : ZMod 2) = 0 := by
        have hu2 : u 2 = 1 := by simp [u]
        have hv2 : v 2 = 1 := by simp [v]
        rw [hu2, hv2]; decide
      have hprod0 : ∏ j ∈ Pᶜ, (1 + u j * v j) = 0 := Finset.prod_eq_zero h2c hfac0
      rw [hprod0, mul_zero]
  have hlhs1 : member X (interVec u v) * pairwiseDistinct u v = 1 := by
    have hm1 : member X (interVec u v) = 1 := by
      rw [member_eq_one_iff]
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [interVec_apply, X, u, v]
    have hpd1 : pairwiseDistinct u v = 1 := by
      rw [pairwiseDistinct_eq_one_iff]
      intro heq
      have h0 := congrFun heq 0
      simp [u, v] at h0
    rw [hm1, hpd1, one_mul]
  have hrhs0 : literalLemma2RHSWithLiteralF X u v = 0 := by
    rw [literalLemma2RHSWithLiteralF_def]
    have hterm : ∀ P : Finset (Fin 3),
        gPair u v P *
          ((∏ j ∈ Pᶜ, (1 + u j * v j)) +
            (∑ k ∈ Finset.Icc 1 (2 - 1),
              ∑ I ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
                ∑ W : (i : I) → NonemptySubset 3,
                  literalFPair u v (Finset.univ.inf fun i : I ↦ (W i).1) P *
                    ∏ i : I, ∏ j ∈ (W i).1, X i.1 j) +
            ∑ W : (i : Fin 2) → NonemptySubset 3,
              (∏ j ∈ (Finset.univ.inf fun i : Fin 2 ↦ (W i).1)ᶜ ∩ Pᶜ, (1 + u j * v j)) *
                ∏ i : Fin 2, ∏ j ∈ (W i).1, X i j) =
        gPair u v P * literalFPair u v {2} P := fun P ↦ by
      rw [counterexample_mid_sum_eq (g := fun W ↦ literalFPair u v W P), htop_zero P, add_zero,
        mul_add, hP_head P, zero_add]
    exact (Finset.sum_congr rfl fun P _ ↦ hterm P).trans counterexample_literalF_sum_eq
  rw [hlhs1, hrhs0]
  decide

end ErrataCounterexamples

end Papers.arxiv_2606_26191
