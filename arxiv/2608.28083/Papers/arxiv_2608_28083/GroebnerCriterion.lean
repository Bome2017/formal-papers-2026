module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.28083/README.md.
-/

public import Papers.arxiv_2608_28083.PathReduction
public import Papers.arxiv_2608_28083.GroebnerBasis
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.List.Chain
import Mathlib.Order.Sum.Order

/-!
# HHHKR Buchberger Criterion and Reduced Gröbner Basis of $J_G$

This module completes the HHHKR Buchberger S-polynomial proof that `admissibleGroebnerSet G K` is
the reduced monic Gröbner basis of `binomialEdgeIdeal G K` with respect to `binomLexOrder V`
over any nontrivial commutative ring `K` and well-founded linear order `V`.

## Main declarations

- `Papers.«arxiv-2608.28083».isRemainder_sPolynomial_admissibleGroebnerSet_zero`,
- `Papers.«arxiv-2608.28083».isGroebnerBasis_admissibleGroebnerSet`,
- `Papers.«arxiv-2608.28083».isReducedGroebnerBasis_admissibleGroebnerSet`.

## Source correspondence

- `Preliminaries.tex` (lines 75–86): HHHKR Gröbner basis theorem.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_28083

open MvPolynomial
open scoped MonomialOrder

private theorem sPolynomial_admissibleBinomial_eq {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K]
    {i₁ j₁ i₂ j₂ : V} {π₁ π₂ : List V}
    (h₁ : IsAdmissiblePath G i₁ j₁ π₁) (h₂ : IsAdmissiblePath G i₂ j₂ π₂) :
    let d₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
      Finsupp.single (Sum.inr j₁) 1
    let d₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
      Finsupp.single (Sum.inr j₂) 1
    let t₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl j₁) 1 +
      Finsupp.single (Sum.inr i₁) 1
    let t₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl j₂) 1 +
      Finsupp.single (Sum.inr i₂) 1
    (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
        (admissibleBinomial K i₂ j₂ π₂) =
      MvPolynomial.monomial ((d₁ ⊔ d₂) - d₂ + t₂) 1 -
      MvPolynomial.monomial ((d₁ ⊔ d₂) - d₁ + t₁) 1 := by
  intro d₁ d₂ t₁ t₂
  rw [MonomialOrder.sPolynomial_def]
  have hm₁ := h₁.monic_admissibleBinomial K
  have hm₂ := h₂.monic_admissibleBinomial K
  have hd₁ : (binomLexOrder V).degree (admissibleBinomial K i₁ j₁ π₁) = d₁ :=
    h₁.degree_admissibleBinomial K
  have hd₂ : (binomLexOrder V).degree (admissibleBinomial K i₂ j₂ π₂) = d₂ :=
    h₂.degree_admissibleBinomial K
  rw [hm₁.leadingCoeff_eq_one, hm₂.leadingCoeff_eq_one, hd₁, hd₂,
    h₁.admissibleBinomial_eq_sub K, h₂.admissibleBinomial_eq_sub K]
  change (MvPolynomial.monomial ((d₁ ⊔ d₂) - d₁) (1 : K) *
        (MvPolynomial.monomial d₁ 1 - MvPolynomial.monomial t₁ 1) -
      MvPolynomial.monomial ((d₁ ⊔ d₂) - d₂) (1 : K) *
        (MvPolynomial.monomial d₂ 1 - MvPolynomial.monomial t₂ 1)) = _
  rw [mul_sub, mul_sub]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [tsub_add_cancel_of_le le_sup_left, tsub_add_cancel_of_le le_sup_right]
  ring

private lemma chain_reverse_symm {V : Type*} {G : SimpleGraph V} {p : List V}
    (hp : p.IsChain G.Adj) : p.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (hp.imp fun _ _ h ↦ h.symm)

/-- **HHHKR Fundamental S-polynomial Lemma**: for every pair of admissible paths `π₁` (from `i₁`
to `j₁`) and `π₂` (from `i₂` to `j₂`), the S-polynomial
`(binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁) (admissibleBinomial K i₂ j₂ π₂)`
has remainder `0` modulo `admissibleGroebnerSet G K`. -/
theorem isRemainder_sPolynomial_admissibleGroebnerSet_zero {V : Type*} [LinearOrder V]
    [WellFoundedGT V] {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K]
    {i₁ j₁ i₂ j₂ : V} {π₁ π₂ : List V}
    (h₁ : IsAdmissiblePath G i₁ j₁ π₁) (h₂ : IsAdmissiblePath G i₂ j₂ π₂) :
    (binomLexOrder V).IsRemainder
      ((binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
        (admissibleBinomial K i₂ j₂ π₂))
      (admissibleGroebnerSet G K) 0 := by
  classical
  -- First reduce WLOG to `i₁ ≤ i₂` via `sPolynomial_antisymm`.
  suffices hmain : ∀ {i₁ j₁ i₂ j₂ : V} {π₁ π₂ : List V},
      IsAdmissiblePath G i₁ j₁ π₁ → IsAdmissiblePath G i₂ j₂ π₂ → i₁ ≤ i₂ →
      (binomLexOrder V).IsRemainder
        ((binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
          (admissibleBinomial K i₂ j₂ π₂))
        (admissibleGroebnerSet G K) 0 by
    rcases le_total i₁ i₂ with hle | hle
    · exact hmain h₁ h₂ hle
    · have hs : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
          (admissibleBinomial K i₂ j₂ π₂) =
          -((binomLexOrder V).sPolynomial (admissibleBinomial K i₂ j₂ π₂)
            (admissibleBinomial K i₁ j₁ π₁)) := by
        rw [MonomialOrder.sPolynomial_antisymm]
      rw [hs]
      exact isRemainder_neg_zero (binomLexOrder V) (hmain h₂ h₁ hle)
  intro i₁ j₁ i₂ j₂ π₁ π₂ h₁ h₂ hi12
  -- First check whether `π₁` and `π₂` share a vertex!
  by_cases hshare : ∃ v : V, v ∈ π₁ ∧ v ∈ π₂
  · -- Shared-vertex case!
    obtain ⟨v, hv₁, hv₂⟩ := hshare
    obtain ⟨k₁, hk1, hpk1⟩ := List.mem_iff_getElem.mp hv₁
    obtain ⟨k₂, hk2, hpk2⟩ := List.mem_iff_getElem.mp hv₂
    have hpi1_ne : π₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpi2_ne : π₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    -- Construct path `p_i` from `i₁` to `i₂` in `π₁ ∪ π₂` and `p_j` from `j₂` to `j₁` in `π₁ ∪ π₂`:
    let p_i : List V := π₁.take (k₁ + 1) ++ (π₂.take k₂).reverse
    let p_j : List V := (π₂.drop k₂).reverse ++ π₁.drop (k₁ + 1)
    have hp_i_head : p_i.head? = some i₁ := by
      have hne : π₁.take (k₁ + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      rw [List.head?_append_of_ne_nil _ hne]
      rcases π₁ with _ | ⟨x, xs⟩
      · exact False.elim (hpi1_ne rfl)
      · have hx : x = i₁ := by simpa using h₁.head
        simp [List.take_succ_cons, hx]
    have hp_i_last : p_i.getLast? = some i₂ := by
      by_cases hk20 : k₂ = 0
      · subst hk20
        have hp_eq : p_i = π₁.take (k₁ + 1) := by simp [p_i]
        have hne : π₁.take (k₁ + 1) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
        rw [hp_eq, List.getLast?_eq_some_getLast hne, List.getLast_take]
        have hv_i2 : v = i₂ := by
          have := List.head_of_head?_eq_some h₂.head
          rw [List.head_eq_getElem hpi2_ne] at this
          exact hpk2.symm.trans this
        simp [List.getElem?_eq_getElem hk1, hpk1, hv_i2]
      · have hne : (π₂.take k₂).reverse ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_reverse, List.length_take]; omega
        rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_reverse]
        rcases π₂ with _ | ⟨y, ys⟩
        · exact False.elim (hpi2_ne rfl)
        · have hy : y = i₂ := by simpa using h₂.head
          rcases k₂ with _ | k₂'
          · exact False.elim (hk20 rfl)
          · simp [List.take_succ_cons, hy]
    have hp_i_chain : p_i.IsChain G.Adj := by
      have hc1 : (π₁.take (k₁ + 1)).IsChain G.Adj := h₁.chain.take (k₁ + 1)
      have hc2 : (π₂.take k₂).reverse.IsChain G.Adj := chain_reverse_symm (h₂.chain.take k₂)
      refine hc1.append hc2 fun x hx y hy ↦ ?_
      have hne1 : π₁.take (k₁ + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hx
      have hx' : x = v := by
        rw [← hx, List.getLast_take]; simp [List.getElem?_eq_getElem hk1, hpk1]
      have hk2_pos : 0 < k₂ := by
        by_contra h0
        have hk20 : k₂ = 0 := by omega
        subst hk20
        simp at hy
      have hne2 : π₂.take k₂ ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      have hhead_rev : (π₂.take k₂).reverse.head? = (π₂.take k₂).getLast? := List.head?_reverse
      rw [hhead_rev, List.getLast?_eq_some_getLast hne2, List.getLast_take,
        Option.mem_def, Option.some.injEq] at hy
      have hk2_lt : k₂ - 1 < π₂.length := by omega
      have hy' : y = π₂[k₂ - 1]'hk2_lt := by
        rw [← hy]; simp [List.getElem?_eq_getElem hk2_lt]
      rw [hx', hy', ← hpk2]
      have hch := h₂.chain
      rw [List.isChain_iff_getElem] at hch
      have hstep : G.Adj (π₂[k₂ - 1]'hk2_lt) (π₂[k₂]'hk2) := by
        have := hch (k₂ - 1) (by omega)
        simpa [Nat.sub_add_cancel hk2_pos] using this
      exact hstep.symm
    have hp_i_mem : ∀ w ∈ p_i, w ∈ π₁ ∨ w ∈ π₂ := by
      intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      · exact Or.inl ((List.take_sublist _ _).mem hw1)
      · exact Or.inr ((List.take_sublist _ _).mem (List.mem_reverse.mp hw2))
    have hp_j_head : p_j.head? = some j₂ := by
      have hne : (π₂.drop k₂).reverse ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_reverse, List.length_drop]; omega
      rw [List.head?_append_of_ne_nil _ hne, List.head?_reverse, List.getLast?_drop]
      have hnd : ¬ π₂.length ≤ k₂ := by omega
      simp [hnd, h₂.last]
    have hp_j_last : p_j.getLast? = some j₁ := by
      by_cases hk1_last : k₁ + 1 = π₁.length
      · have hnil : π₁.drop (k₁ + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hp_eq : p_j = (π₂.drop k₂).reverse := by simp [p_j, hnil]
        have hne : π₂.drop k₂ ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
        rw [hp_eq, List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem hk2, hpk2]
        have hv_j1 : v = j₁ := by
          have := List.getLast_of_getLast?_eq_some h₁.last
          rw [List.getLast_eq_getElem hpi1_ne] at this
          have hk1_eq : k₁ = π₁.length - 1 := by omega
          have hget : π₁[k₁]'hk1 = j₁ := by simpa [hk1_eq] using this
          exact hpk1.symm.trans hget
        simp [hv_j1]
      · have hne : π₁.drop (k₁ + 1) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
        rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_drop]
        have hnd : ¬ π₁.length ≤ k₁ + 1 := by omega
        simp [hnd, h₁.last]
    have hp_j_chain : p_j.IsChain G.Adj := by
      have hc2 : (π₂.drop k₂).reverse.IsChain G.Adj := chain_reverse_symm (h₂.chain.drop k₂)
      have hc1 : (π₁.drop (k₁ + 1)).IsChain G.Adj := h₁.chain.drop (k₁ + 1)
      refine hc2.append hc1 fun x hx y hy ↦ ?_
      have hne2 : π₂.drop k₂ ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      rw [List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem hk2,
        Option.mem_def, Option.some.injEq] at hx
      have hx' : x = v := hx.symm.trans hpk2
      have hk1_succ : k₁ + 1 < π₁.length := by
        by_contra hge
        have hnil : π₁.drop (k₁ + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hy
        simp at hy
      rw [List.head?_drop, List.getElem?_eq_getElem hk1_succ, Option.mem_def,
        Option.some.injEq] at hy
      have hy' : y = π₁[k₁ + 1]'hk1_succ := hy.symm
      rw [hx', hy', ← hpk1]
      have hch := h₁.chain
      rw [List.isChain_iff_getElem] at hch
      exact hch k₁ hk1_succ
    have hp_j_mem : ∀ w ∈ p_j, w ∈ π₁ ∨ w ∈ π₂ := by
      intro w hw
      rcases List.mem_append.mp hw with hw2 | hw1
      · exact Or.inr ((List.drop_sublist _ _).mem (List.mem_reverse.mp hw2))
      · exact Or.inl ((List.drop_sublist _ _).mem hw1)
    let d₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
      Finsupp.single (Sum.inr j₁) 1
    let d₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
      Finsupp.single (Sum.inr j₂) 1
    let t₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl j₁) 1 +
      Finsupp.single (Sum.inr i₁) 1
    let t₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl j₂) 1 +
      Finsupp.single (Sum.inr i₂) 1
    let M : (V ⊕ V) →₀ ℕ := d₁ ⊔ d₂
    let a₁ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inr j₁) 1
    let a₂ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr j₂) 1
    let b₁ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inr i₁) 1
    let b₂ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr i₂) 1
    let L : (V ⊕ V) →₀ ℕ := a₁ ⊔ a₂
    let E : (V ⊕ V) →₀ ℕ := M - L
    have ha1_le : a₁ ≤ M := by
      refine le_trans ?_ le_sup_left
      simp only [d₁, a₁, add_assoc]
      exact le_add_self
    have ha2_le : a₂ ≤ M := by
      refine le_trans ?_ le_sup_right
      simp only [d₂, a₂, add_assoc]
      exact le_add_self
    have hL_le : L ≤ M := sup_le ha1_le ha2_le
    have hS_eq : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
          (admissibleBinomial K i₂ j₂ π₂) =
        MvPolynomial.monomial E (1 : K) *
          (MvPolynomial.monomial (L - a₂ + b₂) 1 - MvPolynomial.monomial (L - a₁ + b₁) 1) := by
      rw [sPolynomial_admissibleBinomial_eq K h₁ h₂, mul_sub,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hterm2 : M - d₂ + t₂ = E + (L - a₂ + b₂) := by
        ext z
        have haux : admissibleAuxExp i₂ j₂ π₂ z + a₂ z = d₂ z := by
          simp [d₂, a₂, add_assoc]
        have hdM : d₂ z ≤ M z := (le_sup_right : d₂ ≤ M) z
        have haL : a₂ z ≤ L z := (le_sup_right : a₂ ≤ L) z
        have hLM : L z ≤ M z := hL_le z
        simp only [E, Finsupp.add_apply, Finsupp.tsub_apply, t₂, b₂, M] at haux hdM haL hLM ⊢
        omega
      have hterm1 : M - d₁ + t₁ = E + (L - a₁ + b₁) := by
        ext z
        have haux : admissibleAuxExp i₁ j₁ π₁ z + a₁ z = d₁ z := by
          simp [d₁, a₁, add_assoc]
        have hdM : d₁ z ≤ M z := (le_sup_left : d₁ ≤ M) z
        have haL : a₁ z ≤ L z := (le_sup_left : a₁ ≤ L) z
        have hLM : L z ≤ M z := hL_le z
        simp only [E, Finsupp.add_apply, Finsupp.tsub_apply, t₁, b₁, M] at haux hdM haL hLM ⊢
        omega
      rw [hterm2, hterm1]
    have hM_mem : ∀ w, (w ∈ π₁ ∨ w ∈ π₂) →
        w ≠ i₁ → w ≠ j₁ → w ≠ i₂ → w ≠ j₂ →
        1 ≤ E (Sum.inl w) + E (Sum.inr w) := by
      intro w hw hwi1 hwj1 hwi2 hwj2
      have hLw_l : L (Sum.inl w) = 0 := by
        simp [L, a₁, a₂, Finsupp.sup_apply, hwi1, hwi2]
      have hLw_r : L (Sum.inr w) = 0 := by
        simp [L, a₁, a₂, Finsupp.sup_apply, hwj1, hwj2]
      have hEw_l : E (Sum.inl w) = M (Sum.inl w) := by
        simp [E, hLw_l]
      have hEw_r : E (Sum.inr w) = M (Sum.inr w) := by
        simp [E, hLw_r]
      rw [hEw_l, hEw_r]
      rcases hw with hw1 | hw2
      · rcases h₁.internal_out w hw1 hwi1 hwj1 with hw_lt | hw_gt
        · have haux : admissibleAuxExp i₁ j₁ π₁ (Sum.inr w) = 1 := by
            rw [(h₁.admissibleAuxExp_apply w).2, ite_eq_left ⟨hw1, hw_lt⟩]
          have hd : 1 ≤ d₁ (Sum.inr w) := by simp [d₁, haux]
          have hm : 1 ≤ M (Sum.inr w) := hd.trans ((le_sup_left : d₁ ≤ M) (Sum.inr w))
          omega
        · have haux : admissibleAuxExp i₁ j₁ π₁ (Sum.inl w) = 1 := by
            rw [(h₁.admissibleAuxExp_apply w).1, ite_eq_left ⟨hw1, hw_gt⟩]
          have hd : 1 ≤ d₁ (Sum.inl w) := by simp [d₁, haux]
          have hm : 1 ≤ M (Sum.inl w) := hd.trans ((le_sup_left : d₁ ≤ M) (Sum.inl w))
          omega
      · rcases h₂.internal_out w hw2 hwi2 hwj2 with hw_lt | hw_gt
        · have haux : admissibleAuxExp i₂ j₂ π₂ (Sum.inr w) = 1 := by
            rw [(h₂.admissibleAuxExp_apply w).2, ite_eq_left ⟨hw2, hw_lt⟩]
          have hd : 1 ≤ d₂ (Sum.inr w) := by simp [d₂, haux]
          have hm : 1 ≤ M (Sum.inr w) := hd.trans ((le_sup_right : d₂ ≤ M) (Sum.inr w))
          omega
        · have haux : admissibleAuxExp i₂ j₂ π₂ (Sum.inl w) = 1 := by
            rw [(h₂.admissibleAuxExp_apply w).1, ite_eq_left ⟨hw2, hw_gt⟩]
          have hd : 1 ≤ d₂ (Sum.inl w) := by simp [d₂, haux]
          have hm : 1 ≤ M (Sum.inl w) := hd.trans ((le_sup_right : d₂ ≤ M) (Sum.inl w))
          omega
    rcases eq_or_lt_of_le hi12 with rfl | hi_lt
    · rcases eq_or_ne j₁ j₂ with rfl | hj_ne
      · have ha_eq : a₁ = a₂ := rfl
        have hb_eq : b₁ = b₂ := rfl
        rw [hS_eq, ha_eq, hb_eq, sub_self, mul_zero]
        simp
      · have hS_B : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
              (admissibleBinomial K i₁ j₂ π₂) =
            MvPolynomial.monomial (E + Finsupp.single (Sum.inr i₁) 1) (1 : K) *
              binomEdgeGen K j₂ j₁ := by
          rw [hS_eq]
          have hL_B : L = Finsupp.single (Sum.inl i₁) 1 +
              (Finsupp.single (Sum.inr j₁) 1 + Finsupp.single (Sum.inr j₂) 1) := by
            ext z
            rcases z with u | u
            · simp [L, a₁, a₂, Finsupp.sup_apply]
            · simp only [L, a₁, a₂, Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply]
              by_cases h1 : u = j₁
              · subst h1; simp [hj_ne.symm]
              · by_cases h2 : u = j₂
                · subst h2; simp [hj_ne]
                · simp [Ne.symm h1, Ne.symm h2]
          have h1 : L - a₂ + b₂ = Finsupp.single (Sum.inr i₁) 1 +
              (Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1) := by
            ext z
            rcases z with u | u
            · simp [hL_B, a₂, b₂, Finsupp.single_apply]
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, hL_B, a₂, b₂, Finsupp.single_apply]
              by_cases hu1 : i₁ = u <;> by_cases hu2 : j₁ = u <;> by_cases hu3 : j₂ = u <;>
                simp [hu1, hu2, hu3]
          have h2 : L - a₁ + b₁ = Finsupp.single (Sum.inr i₁) 1 +
              (Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inr j₂) 1) := by
            ext z
            rcases z with u | u
            · simp [hL_B, a₁, b₁, Finsupp.single_apply]
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, hL_B, a₁, b₁, Finsupp.single_apply]
              by_cases hu1 : i₁ = u <;> by_cases hu2 : j₁ = u <;> by_cases hu3 : j₂ = u <;>
                simp [hu1, hu2, hu3]
          rw [h1, h2]
          have hmul1 : MvPolynomial.monomial (E + Finsupp.single (Sum.inr i₁) 1) (1 : K) *
                (MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inr j₁)) =
              MvPolynomial.monomial E (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inr i₁) 1 +
                  (Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              mul_one, mul_one]
            congr 1; abel_nf
          have hmul2 : MvPolynomial.monomial (E + Finsupp.single (Sum.inr i₁) 1) (1 : K) *
                (MvPolynomial.X (Sum.inl j₁) * MvPolynomial.X (Sum.inr j₂)) =
              MvPolynomial.monomial E (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inr i₁) 1 +
                  (Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inr j₂) 1)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              mul_one, mul_one]
            congr 1; abel_nf
          simp only [binomEdgeGen_def, xVar_def, yVar_def, mul_sub]
          rw [hmul1, hmul2, ← mul_sub]
        rw [hS_B]
        refine isRemainder_monomial_mul_binomEdgeGen_of_path K p_j.length _ j₂ j₁ p_j le_rfl
          hj_ne.symm hp_j_head hp_j_last hp_j_chain ?_
        intro w hw hwj2 hwj1
        by_cases hwi1 : w = i₁
        · subst hwi1
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
          omega
        · have hmem := hM_mem w (hp_j_mem w hw) hwi1 hwj1 hwi1 hwj2
          have hne_inl : Sum.inr i₁ ≠ (Sum.inl w : V ⊕ V) := by simp
          have hne_inr : Sum.inr i₁ ≠ (Sum.inr w : V ⊕ V) := fun h ↦ hwi1 (Sum.inr.inj h).symm
          simp only [Finsupp.add_apply, Finsupp.single_apply, hne_inl, hne_inr, ↓reduceIte,
            add_zero] at hmem ⊢
          exact hmem
    · rcases eq_or_ne j₁ j₂ with rfl | hj_ne
      · have hS_C : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
              (admissibleBinomial K i₂ j₁ π₂) =
            MvPolynomial.monomial (E + Finsupp.single (Sum.inl j₁) 1) (1 : K) *
              binomEdgeGen K i₁ i₂ := by
          rw [hS_eq]
          have hL_C : L = Finsupp.single (Sum.inr j₁) 1 +
              (Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inl i₂) 1) := by
            ext z
            rcases z with u | u
            · simp only [L, a₁, a₂, Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply]
              by_cases h1 : u = i₁
              · subst h1; simp [hi_lt.ne.symm]
              · by_cases h2 : u = i₂
                · subst h2; simp [hi_lt.ne]
                · simp [Ne.symm h1, Ne.symm h2]
            · simp [L, a₁, a₂, Finsupp.sup_apply]
          have h1 : L - a₂ + b₂ = Finsupp.single (Sum.inl j₁) 1 +
              (Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inr i₂) 1) := by
            ext z
            rcases z with u | u
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, hL_C, a₂, b₂, Finsupp.single_apply]
              by_cases hu1 : i₁ = u <;> by_cases hu2 : i₂ = u <;> by_cases hu3 : j₁ = u <;>
                simp [hu1, hu2, hu3]
            · simp [hL_C, a₂, b₂, Finsupp.single_apply]
          have h2 : L - a₁ + b₁ = Finsupp.single (Sum.inl j₁) 1 +
              (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1) := by
            ext z
            rcases z with u | u
            · simp only [Finsupp.add_apply, Finsupp.tsub_apply, hL_C, a₁, b₁, Finsupp.single_apply]
              by_cases hu1 : i₁ = u <;> by_cases hu2 : i₂ = u <;> by_cases hu3 : j₁ = u <;>
                simp [hu1, hu2, hu3]
            · simp [hL_C, a₁, b₁, Finsupp.single_apply]
          rw [h1, h2]
          have hmul1 : MvPolynomial.monomial (E + Finsupp.single (Sum.inl j₁) 1) (1 : K) *
                (MvPolynomial.X (Sum.inl i₁) * MvPolynomial.X (Sum.inr i₂)) =
              MvPolynomial.monomial E (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inl j₁) 1 +
                  (Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inr i₂) 1)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              mul_one, mul_one]
            congr 1; abel_nf
          have hmul2 : MvPolynomial.monomial (E + Finsupp.single (Sum.inl j₁) 1) (1 : K) *
                (MvPolynomial.X (Sum.inl i₂) * MvPolynomial.X (Sum.inr i₁)) =
              MvPolynomial.monomial E (1 : K) *
                MvPolynomial.monomial (Finsupp.single (Sum.inl j₁) 1 +
                  (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              mul_one, mul_one]
            congr 1; abel_nf
          simp only [binomEdgeGen_def, xVar_def, yVar_def, mul_sub]
          rw [hmul1, hmul2, ← mul_sub]
        rw [hS_C]
        refine isRemainder_monomial_mul_binomEdgeGen_of_path K p_i.length _ i₁ i₂ p_i le_rfl
          hi_lt.ne hp_i_head hp_i_last hp_i_chain ?_
        intro w hw hwi1 hwi2
        by_cases hwj1 : w = j₁
        · subst hwj1
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
          omega
        · have hmem := hM_mem w (hp_i_mem w hw) hwi1 hwj1 hwi2 hwj1
          have hne_inl : Sum.inl j₁ ≠ (Sum.inl w : V ⊕ V) := fun h ↦ hwj1 (Sum.inl.inj h).symm
          have hne_inr : Sum.inl j₁ ≠ (Sum.inr w : V ⊕ V) := by simp
          simp only [Finsupp.add_apply, Finsupp.single_apply, hne_inl, hne_inr, ↓reduceIte,
            add_zero] at hmem ⊢
          exact hmem
      · have hL_D : L = a₁ + a₂ := by
          ext z
          rcases z with u | u
          · simp only [L, a₁, a₂, Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases h1 : i₁ = u <;> by_cases h2 : i₂ = u
            · exact False.elim (hi_lt.ne (h1.trans h2.symm))
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          · simp only [L, a₁, a₂, Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases h1 : j₁ = u <;> by_cases h2 : j₂ = u
            · exact False.elim (hj_ne (h1.trans h2.symm))
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
        have h1 : L - a₂ + b₂ = a₁ + b₂ := by
          rw [hL_D, add_tsub_cancel_right]
        have h2 : L - a₁ + b₁ = a₂ + b₁ := by
          rw [hL_D, add_tsub_cancel_left]
        let T₁ := MvPolynomial.monomial (E + Finsupp.single (Sum.inl j₂) 1 +
          Finsupp.single (Sum.inr j₁) 1) (1 : K) * binomEdgeGen K i₁ i₂
        let T₂ := MvPolynomial.monomial (E + Finsupp.single (Sum.inl i₂) 1 +
          Finsupp.single (Sum.inr i₁) 1) (1 : K) * binomEdgeGen K j₂ j₁
        have hS_D : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
            (admissibleBinomial K i₂ j₂ π₂) = T₁ + T₂ := by
          rw [hS_eq, h1, h2]
          have hlhs : MvPolynomial.monomial E (1 : K) *
                (MvPolynomial.monomial (a₁ + b₂) 1 - MvPolynomial.monomial (a₂ + b₁) 1) =
              MvPolynomial.monomial (E + (a₁ + b₂)) 1 -
                MvPolynomial.monomial (E + (a₂ + b₁)) 1 := by
            rw [mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              mul_one]
          rw [hlhs]
          have ht1_exp : T₁ = MvPolynomial.monomial (E + (Finsupp.single (Sum.inl j₂) 1 +
              Finsupp.single (Sum.inr j₁) 1)) (1 : K) *
              (MvPolynomial.X (Sum.inl i₁) * MvPolynomial.X (Sum.inr i₂) -
               MvPolynomial.X (Sum.inl i₂) * MvPolynomial.X (Sum.inr i₁)) := by
            simp only [T₁, binomEdgeGen_def, xVar_def, yVar_def, add_assoc]
          have ht2_exp : T₂ = MvPolynomial.monomial (E + (Finsupp.single (Sum.inl i₂) 1 +
              Finsupp.single (Sum.inr i₁) 1)) (1 : K) *
              (MvPolynomial.X (Sum.inl j₂) * MvPolynomial.X (Sum.inr j₁) -
               MvPolynomial.X (Sum.inl j₁) * MvPolynomial.X (Sum.inr j₂)) := by
            simp only [T₂, binomEdgeGen_def, xVar_def, yVar_def, add_assoc]
          rw [ht1_exp, ht2_exp, mul_sub, mul_sub]
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          have heq1 : E + (Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1) +
              (Finsupp.single (Sum.inl i₁) 1 + Finsupp.single (Sum.inr i₂) 1) =
              E + (a₁ + b₂) := by
            simp only [a₁, b₂]; abel
          have heq2 : E + (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1) +
              (Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inr j₂) 1) =
              E + (a₂ + b₁) := by
            simp only [a₂, b₁]; abel
          have heq_mid : E + (Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1) +
              (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1) =
              E + (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1) +
              (Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1) := by
            abel
          rw [heq1, heq_mid, heq2]
          ring
        have hrem1 : (binomLexOrder V).IsRemainder T₁ (admissibleGroebnerSet G K) 0 := by
          refine isRemainder_monomial_mul_binomEdgeGen_of_path K p_i.length _ i₁ i₂ p_i le_rfl
            hi_lt.ne hp_i_head hp_i_last hp_i_chain ?_
          intro w hw hwi1 hwi2
          by_cases hwj1 : w = j₁
          · subst hwj1
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
            omega
          · by_cases hwj2 : w = j₂
            · subst hwj2
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hmem := hM_mem w (hp_i_mem w hw) hwi1 hwj1 hwi2 hwj2
              have h1 : Sum.inl j₂ ≠ (Sum.inl w : V ⊕ V) := fun h ↦ hwj2 (Sum.inl.inj h).symm
              have h2 : Sum.inr j₁ ≠ (Sum.inl w : V ⊕ V) := by simp
              have h3 : Sum.inl j₂ ≠ (Sum.inr w : V ⊕ V) := by simp
              have h4 : Sum.inr j₁ ≠ (Sum.inr w : V ⊕ V) := fun h ↦ hwj1 (Sum.inr.inj h).symm
              simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2, h3, h4, ↓reduceIte,
                add_zero]
              exact hmem
        have hrem2 : (binomLexOrder V).IsRemainder T₂ (admissibleGroebnerSet G K) 0 := by
          refine isRemainder_monomial_mul_binomEdgeGen_of_path K p_j.length _ j₂ j₁ p_j le_rfl
            hj_ne.symm hp_j_head hp_j_last hp_j_chain ?_
          intro w hw hwj2 hwj1
          by_cases hwi1 : w = i₁
          · subst hwi1
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
            omega
          · by_cases hwi2 : w = i₂
            · subst hwi2
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hmem := hM_mem w (hp_j_mem w hw) hwi1 hwj1 hwi2 hwj2
              have h1 : Sum.inl i₂ ≠ (Sum.inl w : V ⊕ V) := fun h ↦ hwi2 (Sum.inl.inj h).symm
              have h2 : Sum.inr i₁ ≠ (Sum.inl w : V ⊕ V) := by simp
              have h3 : Sum.inl i₂ ≠ (Sum.inr w : V ⊕ V) := by simp
              have h4 : Sum.inr i₁ ≠ (Sum.inr w : V ⊕ V) := fun h ↦ hwi1 (Sum.inr.inj h).symm
              simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2, h3, h4, ↓reduceIte,
                add_zero]
              exact hmem
        have hT1_ne : T₁ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hi_lt.ne
        have hT2_ne : T₂ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hj_ne.symm
        have hdeg_T1 : (binomLexOrder V).degree T₁ = E + (a₁ + b₂) := by
          rw [degree_monomial_mul_binomEdgeGen_lt K _ hi_lt]
          simp only [a₁, b₂]; abel
        have hdeg_T2_lt_T1 : (binomLexOrder V).degree T₂ ≺[binomLexOrder V] E + (a₁ + b₂) := by
          have hdiff : ∀ (d_lo d_hi : (V ⊕ V) →₀ ℕ),
              d_lo ≺[binomLexOrder V] d_hi → E + d_lo ≺[binomLexOrder V] E + d_hi := by
            intro d_lo d_hi hd
            rw [map_add, map_add]
            exact add_lt_add_right hd _
          have hi1_j1 : i₁ < j₁ := h₁.lt
          have hi1_j2 : i₁ < j₂ := hi_lt.trans h₂.lt
          rcases lt_or_gt_of_ne hj_ne.symm with hj21 | hj12
          · have ht2 : (binomLexOrder V).degree T₂ = E +
                (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1 +
                  Finsupp.single (Sum.inl j₂) 1 + Finsupp.single (Sum.inr j₁) 1) := by
              rw [degree_monomial_mul_binomEdgeGen_lt K _ hj21]
              abel
            rw [ht2]
            refine hdiff _ _ ?_
            rw [binomLexOrder_lt_iff_exists]
            refine ⟨toLex (Sum.inl i₁), fun z hz ↦ ?_, ?_⟩
            · rcases hz_eq : ofLex z with u | u
              · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl i₁) := by
                  simpa [← hz_eq] using hz
                have hui1 : u < i₁ := Sum.Lex.inl_lt_inl_iff.mp hzu
                have hui2 : u ≠ i₂ := (hui1.trans hi_lt).ne
                have huj2 : u ≠ j₂ := (hui1.trans hi1_j2).ne
                simp [a₁, b₂, hui1.ne, hui2, huj2]
              · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl i₁) := by
                  simpa [← hz_eq] using hz
                exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
            · simp [a₁, b₂, hi_lt.ne.symm, hi1_j2.ne.symm]
          · have ht2 : (binomLexOrder V).degree T₂ = E +
                (Finsupp.single (Sum.inl i₂) 1 + Finsupp.single (Sum.inr i₁) 1 +
                  Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inr j₂) 1) := by
              rw [degree_monomial_mul_binomEdgeGen_gt K _ hj12]
              abel
            rw [ht2]
            refine hdiff _ _ ?_
            rw [binomLexOrder_lt_iff_exists]
            refine ⟨toLex (Sum.inl i₁), fun z hz ↦ ?_, ?_⟩
            · rcases hz_eq : ofLex z with u | u
              · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl i₁) := by
                  simpa [← hz_eq] using hz
                have hui1 : u < i₁ := Sum.Lex.inl_lt_inl_iff.mp hzu
                have hui2 : u ≠ i₂ := (hui1.trans hi_lt).ne
                have huj1 : u ≠ j₁ := (hui1.trans hi1_j1).ne
                have huj2 : u ≠ j₂ := (hui1.trans hi1_j2).ne
                simp [a₁, b₂, hui1.ne, hui2, huj1, huj2]
              · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl i₁) := by
                  simpa [← hz_eq] using hz
                exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
            · simp [a₁, b₂, hi_lt.ne.symm, hi1_j1.ne.symm, hi1_j2.ne.symm]
        have hdeg_T2_lt : (binomLexOrder V).degree T₂ ≺[binomLexOrder V]
            (binomLexOrder V).degree T₁ := by
          rw [hdeg_T1]; exact hdeg_T2_lt_T1
        have hLHS_ne : T₁ + T₂ ≠ 0 := by
          intro h0
          have heq : T₁ = -T₂ := eq_neg_of_add_eq_zero_left h0
          have hdeq : (binomLexOrder V).degree T₁ = (binomLexOrder V).degree T₂ := by
            rw [heq, MonomialOrder.degree_neg]
          rw [hdeq] at hdeg_T2_lt
          exact lt_irrefl _ hdeg_T2_lt
        have hdeg_LHS : (binomLexOrder V).degree (T₁ + T₂) = (binomLexOrder V).degree T₁ :=
          (binomLexOrder V).degree_add_of_lt hdeg_T2_lt
        have hle1 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₁) ≤
            (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
          rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₁).mpr hT1_ne,
            ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
            MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
            WithBot.coe_le_coe, hdeg_LHS]
        have hle2 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₂) ≤
            (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
          rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₂).mpr hT2_ne,
            ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
            MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
            WithBot.coe_le_coe, hdeg_LHS]
          exact le_of_lt hdeg_T2_lt
        rw [hS_D]
        exact isRemainder_add_of_zero (binomLexOrder V) hrem1 hrem2 hle1 hle2
  · have hdisj : ∀ v, ¬ (v ∈ π₁ ∧ v ∈ π₂) := fun v hv ↦ hshare ⟨v, hv⟩
    let d₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
      Finsupp.single (Sum.inr j₁) 1
    let d₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
      Finsupp.single (Sum.inr j₂) 1
    let t₁ := admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl j₁) 1 +
      Finsupp.single (Sum.inr i₁) 1
    let t₂ := admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl j₂) 1 +
      Finsupp.single (Sum.inr i₂) 1
    have h1_head_mem : i₁ ∈ π₁ := List.mem_of_head? h₁.head
    have h1_last_mem : j₁ ∈ π₁ := List.mem_of_getLast? h₁.last
    have h2_head_mem : i₂ ∈ π₂ := List.mem_of_head? h₂.head
    have h2_last_mem : j₂ ∈ π₂ := List.mem_of_getLast? h₂.last
    have hd1_supp : ∀ z, 0 < d₁ z → ∃ v ∈ π₁, z = Sum.inl v ∨ z = Sum.inr v := by
      intro z hz
      rcases z with v | v
      · have hmem : v = i₁ ∨ (v ∈ π₁ ∧ j₁ < v) := by
          by_contra hnot
          have h0 : d₁ (Sum.inl v) = 0 := by
            simp only [d₁, Finsupp.add_apply, (h₁.admissibleAuxExp_apply v).1,
              Finsupp.single_apply]
            have hvi : v ≠ i₁ := fun h ↦ hnot (Or.inl h)
            have hv2 : ¬ (v ∈ π₁ ∧ j₁ < v) := fun h ↦ hnot (Or.inr h)
            simp [hv2, Ne.symm hvi]
          omega
        rcases hmem with rfl | ⟨hv, _⟩
        · exact ⟨v, h1_head_mem, Or.inl rfl⟩
        · exact ⟨v, hv, Or.inl rfl⟩
      · have hmem : v = j₁ ∨ (v ∈ π₁ ∧ v < i₁) := by
          by_contra hnot
          have h0 : d₁ (Sum.inr v) = 0 := by
            simp only [d₁, Finsupp.add_apply, (h₁.admissibleAuxExp_apply v).2,
              Finsupp.single_apply]
            have hvj : v ≠ j₁ := fun h ↦ hnot (Or.inl h)
            have hv2 : ¬ (v ∈ π₁ ∧ v < i₁) := fun h ↦ hnot (Or.inr h)
            simp [hv2, Ne.symm hvj]
          omega
        rcases hmem with rfl | ⟨hv, _⟩
        · exact ⟨v, h1_last_mem, Or.inr rfl⟩
        · exact ⟨v, hv, Or.inr rfl⟩
    have hd2_supp : ∀ z, 0 < d₂ z → ∃ v ∈ π₂, z = Sum.inl v ∨ z = Sum.inr v := by
      intro z hz
      rcases z with v | v
      · have hmem : v = i₂ ∨ (v ∈ π₂ ∧ j₂ < v) := by
          by_contra hnot
          have h0 : d₂ (Sum.inl v) = 0 := by
            simp only [d₂, Finsupp.add_apply, (h₂.admissibleAuxExp_apply v).1,
              Finsupp.single_apply]
            have hvi : v ≠ i₂ := fun h ↦ hnot (Or.inl h)
            have hv2 : ¬ (v ∈ π₂ ∧ j₂ < v) := fun h ↦ hnot (Or.inr h)
            simp [hv2, Ne.symm hvi]
          omega
        rcases hmem with rfl | ⟨hv, _⟩
        · exact ⟨v, h2_head_mem, Or.inl rfl⟩
        · exact ⟨v, hv, Or.inl rfl⟩
      · have hmem : v = j₂ ∨ (v ∈ π₂ ∧ v < i₂) := by
          by_contra hnot
          have h0 : d₂ (Sum.inr v) = 0 := by
            simp only [d₂, Finsupp.add_apply, (h₂.admissibleAuxExp_apply v).2,
              Finsupp.single_apply]
            have hvj : v ≠ j₂ := fun h ↦ hnot (Or.inl h)
            have hv2 : ¬ (v ∈ π₂ ∧ v < i₂) := fun h ↦ hnot (Or.inr h)
            simp [hv2, Ne.symm hvj]
          omega
        rcases hmem with rfl | ⟨hv, _⟩
        · exact ⟨v, h2_last_mem, Or.inr rfl⟩
        · exact ⟨v, hv, Or.inr rfl⟩
    have hsup_eq : d₁ ⊔ d₂ = d₁ + d₂ := by
      ext z
      simp only [Finsupp.sup_apply, Finsupp.add_apply]
      rcases Nat.eq_zero_or_pos (d₁ z) with h0 | hpos1
      · simp [h0]
      · rcases Nat.eq_zero_or_pos (d₂ z) with h0' | hpos2
        · simp [h0']
        · exfalso
          obtain ⟨v₁, hv1, hz1⟩ := hd1_supp z hpos1
          obtain ⟨v₂, hv2, hz2⟩ := hd2_supp z hpos2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
          · exact hdisj v₁ ⟨hv1, (Sum.inl.inj h) ▸ hv2⟩
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · exact hdisj v₁ ⟨hv1, (Sum.inr.inj h) ▸ hv2⟩
    let T₁ : MvPolynomial (V ⊕ V) K :=
      MvPolynomial.monomial t₂ 1 * admissibleBinomial K i₁ j₁ π₁
    let T₂ : MvPolynomial (V ⊕ V) K :=
      -(MvPolynomial.monomial t₁ 1 * admissibleBinomial K i₂ j₂ π₂)
    have hS_disj : (binomLexOrder V).sPolynomial (admissibleBinomial K i₁ j₁ π₁)
        (admissibleBinomial K i₂ j₂ π₂) = T₁ + T₂ := by
      rw [sPolynomial_admissibleBinomial_eq K h₁ h₂, hsup_eq, add_tsub_cancel_right,
        add_tsub_cancel_left]
      simp only [T₁, T₂, h₁.admissibleBinomial_eq_sub K, h₂.admissibleBinomial_eq_sub K,
        mul_sub, MvPolynomial.monomial_mul_monomial, mul_one]
      change MvPolynomial.monomial (d₁ + t₂) 1 - MvPolynomial.monomial (d₂ + t₁) 1 =
        (MvPolynomial.monomial (t₂ + d₁) 1 - MvPolynomial.monomial (t₂ + t₁) 1) +
        -(MvPolynomial.monomial (t₁ + d₂) 1 - MvPolynomial.monomial (t₁ + t₂) 1)
      rw [add_comm t₂ d₁, add_comm t₁ d₂, add_comm t₂ t₁]
      ring
    have hrem1 : (binomLexOrder V).IsRemainder T₁ (admissibleGroebnerSet G K) 0 :=
      isRemainder_monomial_mul_mem (binomLexOrder V) (by exact ⟨i₁, j₁, π₁, h₁, rfl⟩)
        (h₁.monic_admissibleBinomial K) t₂
    have hrem2 : (binomLexOrder V).IsRemainder T₂ (admissibleGroebnerSet G K) 0 :=
      isRemainder_neg_zero (binomLexOrder V) <|
        isRemainder_monomial_mul_mem (binomLexOrder V) (by exact ⟨i₂, j₂, π₂, h₂, rfl⟩)
          (h₂.monic_admissibleBinomial K) t₁
    have hdeg_T1 : (binomLexOrder V).degree T₁ = d₁ + t₂ := by
      have hm : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial t₂ (1 : K)) *
          (binomLexOrder V).leadingCoeff (admissibleBinomial K i₁ j₁ π₁) ≠ 0 := by
        rw [MonomialOrder.leadingCoeff_monomial,
          (h₁.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one]
        exact one_ne_zero
      rw [(binomLexOrder V).degree_mul_of_mul_leadingCoeff_ne_zero hm,
        MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
        h₁.degree_admissibleBinomial K, add_comm]
    have hdeg_T2 : (binomLexOrder V).degree T₂ = d₂ + t₁ := by
      have hm : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial t₁ (1 : K)) *
          (binomLexOrder V).leadingCoeff (admissibleBinomial K i₂ j₂ π₂) ≠ 0 := by
        rw [MonomialOrder.leadingCoeff_monomial,
          (h₂.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one]
        exact one_ne_zero
      rw [MonomialOrder.degree_neg, (binomLexOrder V).degree_mul_of_mul_leadingCoeff_ne_zero hm,
        MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
        h₂.degree_admissibleBinomial K, add_comm]
    have hT1_ne : T₁ ≠ 0 := by
      intro h0
      have hlc : (binomLexOrder V).leadingCoeff T₁ =
          (binomLexOrder V).leadingCoeff (MvPolynomial.monomial t₂ (1 : K)) *
            (binomLexOrder V).leadingCoeff (admissibleBinomial K i₁ j₁ π₁) :=
        (binomLexOrder V).leadingCoeff_mul_of_mul_leadingCoeff_ne_zero (by
          rw [MonomialOrder.leadingCoeff_monomial,
            (h₁.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one]
          exact one_ne_zero)
      rw [h0, MonomialOrder.leadingCoeff_zero, MonomialOrder.leadingCoeff_monomial,
        (h₁.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one] at hlc
      exact zero_ne_one hlc
    have hT2_ne : T₂ ≠ 0 := by
      intro h0
      rw [neg_eq_zero] at h0
      have hlc : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial t₁ (1 : K) *
          admissibleBinomial K i₂ j₂ π₂) =
          (binomLexOrder V).leadingCoeff (MvPolynomial.monomial t₁ (1 : K)) *
            (binomLexOrder V).leadingCoeff (admissibleBinomial K i₂ j₂ π₂) :=
        (binomLexOrder V).leadingCoeff_mul_of_mul_leadingCoeff_ne_zero (by
          rw [MonomialOrder.leadingCoeff_monomial,
            (h₂.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one]
          exact one_ne_zero)
      rw [h0, MonomialOrder.leadingCoeff_zero, MonomialOrder.leadingCoeff_monomial,
        (h₂.monic_admissibleBinomial K).leadingCoeff_eq_one, mul_one] at hlc
      exact zero_ne_one hlc
    have hne_deg : (binomLexOrder V).degree T₁ ≠ (binomLexOrder V).degree T₂ := by
      rw [hdeg_T1, hdeg_T2]
      intro heq
      have hval := congrArg (fun f : (V ⊕ V) →₀ ℕ ↦ f (Sum.inl i₁)) heq
      have ht2_0 : t₂ (Sum.inl i₁) = 0 := by
        have hi1_n2 : i₁ ∉ π₂ := fun hi ↦ hdisj i₁ ⟨h1_head_mem, hi⟩
        have hji2 : j₂ ≠ i₁ := fun h ↦ hi1_n2 (h ▸ h2_last_mem)
        simp only [t₂, Finsupp.add_apply, (h₂.admissibleAuxExp_apply i₁).1, Finsupp.single_apply,
          hi1_n2, false_and, ↓reduceIte]
        simp [hji2]
      have hd2_0 : d₂ (Sum.inl i₁) = 0 := by
        have hi1_n2 : i₁ ∉ π₂ := fun hi ↦ hdisj i₁ ⟨h1_head_mem, hi⟩
        have hii2 : i₂ ≠ i₁ := fun h ↦ hi1_n2 (h ▸ h2_head_mem)
        simp only [d₂, Finsupp.add_apply, (h₂.admissibleAuxExp_apply i₁).1, Finsupp.single_apply,
          hi1_n2, false_and, ↓reduceIte]
        simp [hii2]
      have hd1_1 : d₁ (Sum.inl i₁) = 1 := by
        simp [d₁, (h₁.admissibleAuxExp_apply i₁).1, h₁.lt.not_gt]
      have ht1_0 : t₁ (Sum.inl i₁) = 0 := by
        simp [t₁, (h₁.admissibleAuxExp_apply i₁).1, h₁.lt.not_gt, h₁.lt.ne]
      simp only [Finsupp.add_apply, hd1_1, ht2_0, hd2_0, ht1_0] at hval
      omega
    have hLHS_ne : T₁ + T₂ ≠ 0 := by
      intro h0
      have heq : T₁ = -T₂ := eq_neg_of_add_eq_zero_left h0
      exact hne_deg (by rw [heq, MonomialOrder.degree_neg])
    have hsyn_ne : (binomLexOrder V).toSyn ((binomLexOrder V).degree T₁) ≠
        (binomLexOrder V).toSyn ((binomLexOrder V).degree T₂) :=
      fun h ↦ hne_deg ((binomLexOrder V).toSyn.injective h)
    have hle1 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₁) ≤
        (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
      rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₁).mpr hT1_ne,
        ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
        MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
        WithBot.coe_le_coe]
      rcases lt_or_gt_of_ne hsyn_ne with hlt | hgt
      · have hlt' : (binomLexOrder V).degree T₁ ≺[binomLexOrder V] (binomLexOrder V).degree T₂ :=
          hlt
        rw [add_comm T₁ T₂, (binomLexOrder V).degree_add_of_lt hlt']
        exact le_of_lt hlt'
      · have hgt' : (binomLexOrder V).degree T₂ ≺[binomLexOrder V] (binomLexOrder V).degree T₁ :=
          hgt
        rw [(binomLexOrder V).degree_add_of_lt hgt']
    have hle2 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₂) ≤
        (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
      rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₂).mpr hT2_ne,
        ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
        MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
        WithBot.coe_le_coe]
      rcases lt_or_gt_of_ne hsyn_ne with hlt | hgt
      · have hlt' : (binomLexOrder V).degree T₁ ≺[binomLexOrder V] (binomLexOrder V).degree T₂ :=
          hlt
        rw [add_comm T₁ T₂, (binomLexOrder V).degree_add_of_lt hlt']
      · have hgt' : (binomLexOrder V).degree T₂ ≺[binomLexOrder V] (binomLexOrder V).degree T₁ :=
          hgt
        rw [(binomLexOrder V).degree_add_of_lt hgt']
        exact le_of_lt hgt'
    rw [hS_disj]
    exact isRemainder_add_of_zero (binomLexOrder V) hrem1 hrem2 hle1 hle2

/-- **HHHKR Gröbner Basis Theorem**: the admissible binomials `admissibleGroebnerSet G K` form
a Gröbner basis of `binomialEdgeIdeal G K` with respect to `binomLexOrder V`. -/
theorem isGroebnerBasis_admissibleGroebnerSet {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] :
    (binomLexOrder V).IsGroebnerBasis (admissibleGroebnerSet G K) (binomialEdgeIdeal G K) := by
  have hspan_eq : Ideal.span (admissibleGroebnerSet G K) = binomialEdgeIdeal G K :=
    span_admissibleGroebnerSet G K
  rw [← hspan_eq]
  refine (binomLexOrder V).isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_
  · rintro g ⟨i, j, π, hπ, rfl⟩ _
    rw [(hπ.monic_admissibleBinomial K).leadingCoeff_eq_one]
    exact isUnit_one
  · rintro g₁ ⟨i₁, j₁, π₁, h₁, rfl⟩ g₂ ⟨i₂, j₂, π₂, h₂, rfl⟩
    exact isRemainder_sPolynomial_admissibleGroebnerSet_zero K h₁ h₂

/-- **HHHKR Reduced Gröbner Basis Theorem**: `admissibleGroebnerSet G K` is a reduced monic
Gröbner basis of `binomialEdgeIdeal G K` with respect to `binomLexOrder V`. -/
theorem isReducedGroebnerBasis_admissibleGroebnerSet {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] :
    (binomLexOrder V).IsReducedGroebnerBasis
      (admissibleGroebnerSet G K) (binomialEdgeIdeal G K) := by
  refine ⟨isGroebnerBasis_admissibleGroebnerSet G K, ?_, ?_, ?_⟩
  · rintro g ⟨i, j, π, hπ, rfl⟩
    exact hπ.admissibleBinomial_ne_zero K
  · rintro g ⟨i, j, π, hπ, rfl⟩
    exact hπ.monic_admissibleBinomial K
  · rintro g ⟨i₁, j₁, π₁, h₁, rfl⟩ c hc h ⟨i₂, j₂, π₂, h₂, rfl⟩ hne hle
    have hsupp := h₁.support_admissibleBinomial_subset K hc
    rw [h₂.degree_admissibleBinomial K] at hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsupp
    rcases hsupp with rfl | rfl
    · obtain ⟨rfl, rfl, rfl⟩ := h₂.eq_of_degree_le h₁ hle
      exact hne rfl
    · have h1 : i₂ = j₁ ∨ (i₂ ∈ π₁ ∧ j₁ < i₂) := by
        have hle_i2 := hle (Sum.inl i₂)
        have hd2_i2 : ((admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
            Finsupp.single (Sum.inr j₂) 1 : (V ⊕ V) →₀ ℕ) (Sum.inl i₂)) = 1 := by
          simp [(h₂.admissibleAuxExp_apply i₂).1, h₂.lt.not_gt]
        rw [hd2_i2] at hle_i2
        by_contra hnot
        have ht1_0 : ((admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl j₁) 1 +
            Finsupp.single (Sum.inr i₁) 1 : (V ⊕ V) →₀ ℕ) (Sum.inl i₂)) = 0 := by
          have hne1 : i₂ ≠ j₁ := fun h ↦ hnot (Or.inl h)
          have h2' : ¬ (i₂ ∈ π₁ ∧ j₁ < i₂) := fun h ↦ hnot (Or.inr h)
          simp [(h₁.admissibleAuxExp_apply i₂).1, h2', Ne.symm hne1]
        omega
      have h2 : j₂ = i₁ ∨ (j₂ ∈ π₁ ∧ j₂ < i₁) := by
        have hle_j2 := hle (Sum.inr j₂)
        have hd2_j2 : ((admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
            Finsupp.single (Sum.inr j₂) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr j₂)) = 1 := by
          simp [(h₂.admissibleAuxExp_apply j₂).2, h₂.lt.not_gt]
        rw [hd2_j2] at hle_j2
        by_contra hnot
        have ht1_0 : ((admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl j₁) 1 +
            Finsupp.single (Sum.inr i₁) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr j₂)) = 0 := by
          have hne1 : j₂ ≠ i₁ := fun h ↦ hnot (Or.inl h)
          have h2' : ¬ (j₂ ∈ π₁ ∧ j₂ < i₁) := fun h ↦ hnot (Or.inr h)
          simp [(h₁.admissibleAuxExp_apply j₂).2, h2', Ne.symm hne1]
        omega
      have hj1_i2 : j₁ ≤ i₂ := by
        rcases h1 with rfl | ⟨_, hgt⟩
        · exact le_rfl
        · exact le_of_lt hgt
      have hj2_i1 : j₂ ≤ i₁ := by
        rcases h2 with rfl | ⟨_, hlt⟩
        · exact le_rfl
        · exact le_of_lt hlt
      exact (lt_of_le_of_lt (hj1_i2.trans (le_of_lt h₂.lt)) (hj2_i1.trans_lt h₁.lt)).false

end Papers.arxiv_2608_28083
