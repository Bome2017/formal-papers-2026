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

public import Papers.arxiv_2608_28083.GroebnerBasis
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.List.Chain
import Mathlib.Order.Sum.Order

/-!
# Path Reduction Lemmas for Binomial Edge Ideals

This module provides the HHHKR path-reduction lemma: for any path `p` from `a` to `b` (`a ≠ b`)
and any exponent `e` containing at least one variable at every internal vertex of `p`, the multiple
`X^e f_{ab}` has remainder `0` modulo `admissibleGroebnerSet G K` under `binomLexOrder V`.

## Main declarations

- `Papers.«arxiv-2608.28083».isRemainder_add_of_zero`,
- `Papers.«arxiv-2608.28083».isRemainder_neg_zero`,
- `Papers.«arxiv-2608.28083».isRemainder_monomial_mul_mem`,
- `Papers.«arxiv-2608.28083».degree_monomial_mul_binomEdgeGen_lt`,
- `Papers.«arxiv-2608.28083».degree_monomial_mul_binomEdgeGen_gt`,
- `Papers.«arxiv-2608.28083».monomial_mul_binomEdgeGen_ne_zero`,
- `Papers.«arxiv-2608.28083».isRemainder_monomial_mul_binomEdgeGen_of_path`.

## Source correspondence

- `Preliminaries.tex` (lines 75–86): HHHKR Gröbner basis theorem.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_28083

open MvPolynomial
open scoped MonomialOrder

/-- Sum of two zero-remainder polynomials whose leading exponents are bounded by the sum's leading
exponent also has remainder `0`. -/
theorem isRemainder_add_of_zero {σ R : Type*} (m : MonomialOrder σ) [CommRing R]
    {B : Set (MvPolynomial σ R)} {f₁ f₂ : MvPolynomial σ R}
    (h₁ : m.IsRemainder f₁ B 0) (h₂ : m.IsRemainder f₂ B 0)
    (hle₁ : m.toWithBotSyn (m.withBotDegree f₁) ≤ m.toWithBotSyn (m.withBotDegree (f₁ + f₂)))
    (hle₂ : m.toWithBotSyn (m.withBotDegree f₂) ≤ m.toWithBotSyn (m.withBotDegree (f₁ + f₂))) :
    m.IsRemainder (f₁ + f₂) B 0 := by
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨?_, by simp⟩
  obtain ⟨g₁, hg₁, hdeg₁⟩ := h₁.exists_linearCombination
  obtain ⟨g₂, hg₂, hdeg₂⟩ := h₂.exists_linearCombination
  refine ⟨g₁ + g₂, ?_, fun b ↦ ?_⟩
  · rw [add_zero] at hg₁ hg₂ ⊢
    rw [map_add, hg₁, hg₂]
  · simp only [Finsupp.add_apply]
    have hsum : m.toWithBotSyn (m.withBotDegree (g₁ b + g₂ b : MvPolynomial σ R)) ≤
        max (m.toWithBotSyn (m.withBotDegree (g₁ b)))
          (m.toWithBotSyn (m.withBotDegree (g₂ b))) :=
      m.withBotDegree_add_le (f := g₁ b) (g := g₂ b)
    have hstep1 : m.toWithBotSyn (m.withBotDegree (b : MvPolynomial σ R)) +
        m.toWithBotSyn (m.withBotDegree (g₁ b)) ≤ m.toWithBotSyn (m.withBotDegree (f₁ + f₂)) :=
      (hdeg₁ b).trans hle₁
    have hstep2 : m.toWithBotSyn (m.withBotDegree (b : MvPolynomial σ R)) +
        m.toWithBotSyn (m.withBotDegree (g₂ b)) ≤ m.toWithBotSyn (m.withBotDegree (f₁ + f₂)) :=
      (hdeg₂ b).trans hle₂
    rcases le_total (m.toWithBotSyn (m.withBotDegree (g₁ b)))
        (m.toWithBotSyn (m.withBotDegree (g₂ b))) with h12 | h21
    · rw [max_eq_right h12] at hsum
      exact (add_le_add_right hsum _).trans hstep2
    · rw [max_eq_left h21] at hsum
      exact (add_le_add_right hsum _).trans hstep1

/-- Negation of a zero-remainder polynomial has remainder `0`. -/
theorem isRemainder_neg_zero {σ R : Type*} (m : MonomialOrder σ) [CommRing R]
    {B : Set (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (h : m.IsRemainder f B 0) : m.IsRemainder (-f) B 0 := by
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨?_, by simp⟩
  obtain ⟨g, hg, hdeg⟩ := h.exists_linearCombination
  refine ⟨-g, ?_, fun b ↦ ?_⟩
  · rw [add_zero] at hg ⊢
    rw [map_neg, hg]
  · simp only [Finsupp.neg_apply, MonomialOrder.withBotDegree_neg]
    exact hdeg b

/-- Any monomial multiple of a monic basis element has remainder `0`. -/
theorem isRemainder_monomial_mul_mem {σ R : Type*} (m : MonomialOrder σ) [CommRing R]
    [Nontrivial R] {B : Set (MvPolynomial σ R)} {b : MvPolynomial σ R} (hb : b ∈ B)
    (hb_monic : m.Monic b) (e : σ →₀ ℕ) :
    m.IsRemainder (MvPolynomial.monomial e (1 : R) * b) B 0 := by
  classical
  have hmul_lc : m.leadingCoeff (MvPolynomial.monomial e (1 : R)) * m.leadingCoeff b = 1 := by
    rw [MonomialOrder.leadingCoeff_monomial, hb_monic.leadingCoeff_eq_one, mul_one]
  have hmul_ne0 : m.leadingCoeff (MvPolynomial.monomial e (1 : R)) * m.leadingCoeff b ≠ 0 := by
    rw [hmul_lc]; exact one_ne_zero
  have hne : MvPolynomial.monomial e (1 : R) * b ≠ 0 := by
    intro h0
    have hlc : m.leadingCoeff (MvPolynomial.monomial e (1 : R) * b) = 0 := by simp [h0]
    have hdeg_mul : m.leadingCoeff (MvPolynomial.monomial e (1 : R) * b) =
        m.leadingCoeff (MvPolynomial.monomial e (1 : R)) * m.leadingCoeff b :=
      m.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne0
    rw [hlc, hmul_lc] at hdeg_mul
    exact zero_ne_one hdeg_mul
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨⟨Finsupp.single ⟨b, hb⟩ (MvPolynomial.monomial e (1 : R)), ?_, fun b' ↦ ?_⟩, by simp⟩
  · simp [Finsupp.linearCombination_single]
  · by_cases hbb' : b' = ⟨b, hb⟩
    · subst hbb'
      rw [Finsupp.single_eq_same]
      have hmon_ne : MvPolynomial.monomial e (1 : R) ≠ 0 := by
        intro h0
        have := congrArg (fun p : MvPolynomial σ R ↦ p.coeff e) h0
        simp at this
      have hb0 : b ≠ 0 := hb_monic.ne_zero
      rw [MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hmon_ne hne]
      rw [m.degree_mul_of_mul_leadingCoeff_ne_zero hmul_ne0, MonomialOrder.degree_monomial,
        ite_eq_right one_ne_zero, map_add, add_comm]
    · rw [Finsupp.single_eq_of_ne hbb']
      simp

private lemma isAdmissiblePath_of_minimal_sublist {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {a b : V} (hab : a < b) (p : List V)
    (hout : ∀ v ∈ p, v ≠ a → v ≠ b → v < a ∨ b < v)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (hchain : p.IsChain G.Adj) :
    ∃ π : List V, IsAdmissiblePath G a b π ∧ List.Sublist π p := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ q : List V, q.length = n ∧ List.Sublist q p ∧
      q.head? = some a ∧ q.getLast? = some b ∧ q.IsChain G.Adj
  have hEx : ∃ n, P n := ⟨p.length, p, rfl, List.Sublist.refl p, ha, hb, hchain⟩
  let n₀ := Nat.find hEx
  obtain ⟨π, hlen_eq, hsub_p, hhead_π, hlast_π, hchain_π⟩ := Nat.find_spec hEx
  have hmin : ∀ π' : List V, List.Sublist π' π → π'.length < π.length →
      π'.head? = some a → π'.getLast? = some b → ¬ π'.IsChain G.Adj := by
    intro π' hsub' hlen' hhead' hlast' hchain'
    have hlt : π'.length < n₀ := by omega
    exact Nat.find_min hEx hlt
      ⟨π', rfl, hsub'.trans hsub_p, hhead', hlast', hchain'⟩
  have hnodup : π.Nodup := by
    by_contra hdup
    have hpi_ne : π ≠ [] := by intro h; simp [h] at hhead_π
    obtain ⟨k₁, k₂, hk1, hk2, hlt, heq⟩ :
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ < π.length) (hk₂ : k₂ < π.length),
          k₁ < k₂ ∧ π[k₁]'hk₁ = π[k₂]'hk₂ := by
      have hnot_inj : ¬ Function.Injective (fun i : Fin π.length ↦ π[i.1]'i.2) := by
        intro hinj
        exact hdup (List.nodup_iff_injective_getElem.mpr hinj)
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨⟨k₁, hk1⟩, ⟨k₂, hk2⟩, heq, hne⟩ := hnot_inj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact ⟨k₁, k₂, hk1, hk2, hlt, heq⟩
      · exact ⟨k₂, k₁, hk2, hk1, hlt, heq.symm⟩
    let q := π.take (k₁ + 1) ++ π.drop (k₂ + 1)
    have hsub_q : List.Sublist q π := by
      have h1 : List.Sublist (π.take (k₁ + 1)) (π.take (k₂ + 1)) := by
        have hmin_eq : π.take (k₁ + 1) = (π.take (k₂ + 1)).take (k₁ + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hmin_eq]
        exact (List.take_prefix (k₁ + 1) (π.take (k₂ + 1))).sublist
      have h2 := h1.append (List.Sublist.refl (π.drop (k₂ + 1)))
      rwa [List.take_append_drop] at h2
    have hlen_q : q.length < π.length := by
      simp only [q, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : k₁ + 1 ≤ π.length)]
      omega
    have hhead_q : q.head? = some a := by
      have hne_take : π.take (k₁ + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      rw [List.head?_append_of_ne_nil _ hne_take]
      rcases π with _ | ⟨x, xs⟩
      · exact False.elim (hpi_ne rfl)
      · have hx : x = a := by simpa using hhead_π
        simp [List.take_succ_cons, hx]
    have hlast_q : q.getLast? = some b := by
      by_cases hdrop : π.drop (k₂ + 1) = []
      · have hk2_last : k₂ + 1 = π.length := by
          have hld := List.length_drop (i := k₂ + 1) (l := π)
          rw [hdrop, List.length_nil] at hld
          omega
        have hk2_eq : k₂ = π.length - 1 := by omega
        have hlast_val : π[k₂]'hk2 = b := by
          have := List.getLast_of_getLast?_eq_some hlast_π
          rw [List.getLast_eq_getElem hpi_ne] at this
          simpa [hk2_eq] using this
        have hk1_val : π[k₁]'hk1 = b := heq.trans hlast_val
        have htake_ne : π.take (k₁ + 1) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
        have hq_eq : q = π.take (k₁ + 1) := by simp [q, hdrop]
        rw [hq_eq, List.getLast?_eq_some_getLast htake_ne, List.getLast_take]
        simp [List.getElem?_eq_getElem hk1, hk1_val]
      · rw [List.getLast?_append_of_ne_nil _ hdrop, List.getLast?_drop]
        have hndrop : ¬ π.length ≤ k₂ + 1 := fun hle ↦ hdrop (List.drop_eq_nil_of_le hle)
        simp only [hndrop, ↓reduceIte]
        exact hlast_π
    have hchain_q : q.IsChain G.Adj := by
      have h1 : (π.take (k₁ + 1)).IsChain G.Adj := hchain_π.take (k₁ + 1)
      have h2 : (π.drop (k₂ + 1)).IsChain G.Adj := hchain_π.drop (k₂ + 1)
      refine h1.append h2 fun x hx y hy ↦ ?_
      have htake_ne : π.take (k₁ + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
      have hx' : x = π[k₁]'hk1 := by
        rw [← hx, List.getLast_take]
        simp [List.getElem?_eq_getElem hk1]
      have hk2_succ : k₂ + 1 < π.length := by
        by_contra hge
        have hnil : π.drop (k₂ + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hy
        simp at hy
      rw [List.head?_drop, List.getElem?_eq_getElem hk2_succ, Option.mem_def,
        Option.some.injEq] at hy
      have hy' : y = π[k₂ + 1]'hk2_succ := hy.symm
      rw [hx', heq, hy']
      have hc := hchain_π
      rw [List.isChain_iff_getElem] at hc
      exact hc k₂ hk2_succ
    exact hmin q hsub_q hlen_q hhead_q hlast_q hchain_q
  have hout_π : ∀ v ∈ π, v ≠ a → v ≠ b → v < a ∨ b < v :=
    fun v hv ↦ hout v (hsub_p.mem hv)
  exact ⟨π, ⟨hab, hhead_π, hlast_π, hchain_π, hnodup, hout_π, hmin⟩, hsub_p⟩

private lemma isRemainder_monomial_mul_binomEdgeGen_of_admissiblePath {V : Type*} [LinearOrder V]
    [WellFoundedGT V] {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K]
    (e : (V ⊕ V) →₀ ℕ) {i j : V} {π : List V} (hπ : IsAdmissiblePath G i j π)
    (he : admissibleAuxExp i j π ≤ e) :
    (binomLexOrder V).IsRemainder (MvPolynomial.monomial e (1 : K) * binomEdgeGen K i j)
      (admissibleGroebnerSet G K) 0 := by
  have hmem : admissibleBinomial K i j π ∈ admissibleGroebnerSet G K :=
    ⟨i, j, π, hπ, rfl⟩
  have hmonic := hπ.monic_admissibleBinomial K
  have hfact : MvPolynomial.monomial e (1 : K) * binomEdgeGen K i j =
      MvPolynomial.monomial (e - admissibleAuxExp i j π) 1 * admissibleBinomial K i j π := by
    rw [admissibleBinomial_def, admissibleAuxMonomial_def, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le he]
  rw [hfact]
  exact isRemainder_monomial_mul_mem (binomLexOrder V) hmem hmonic (e - admissibleAuxExp i j π)

/-- Leading exponent of `X^e * f_{ab}` when `a < b`. -/
theorem degree_monomial_mul_binomEdgeGen_lt {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (K : Type*) [CommRing K] [Nontrivial K] (e : (V ⊕ V) →₀ ℕ) {a b : V} (hab : a < b) :
    (binomLexOrder V).degree (MvPolynomial.monomial e (1 : K) * binomEdgeGen K a b) =
      e + Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1 := by
  classical
  have hmul : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K)) *
      (binomLexOrder V).leadingCoeff (binomEdgeGen K a b) ≠ 0 := by
    rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K hab).leadingCoeff_eq_one,
      mul_one]
    exact one_ne_zero
  rw [(binomLexOrder V).degree_mul_of_mul_leadingCoeff_ne_zero hmul, MonomialOrder.degree_monomial,
    ite_eq_right one_ne_zero, degree_binomEdgeGen_of_lt K hab, add_assoc]

/-- Leading exponent of `X^e * f_{ab}` when `b < a`. -/
theorem degree_monomial_mul_binomEdgeGen_gt {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (K : Type*) [CommRing K] [Nontrivial K] (e : (V ⊕ V) →₀ ℕ) {a b : V} (hba : b < a) :
    (binomLexOrder V).degree (MvPolynomial.monomial e (1 : K) * binomEdgeGen K a b) =
      e + Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr a) 1 := by
  have hneg : binomEdgeGen K a b = -binomEdgeGen K b a := by
    simp only [binomEdgeGen_def]; ring
  rw [hneg, mul_neg, MonomialOrder.degree_neg]
  exact degree_monomial_mul_binomEdgeGen_lt K e hba

/-- `X^e * f_{ab} ≠ 0` whenever `a ≠ b`. -/
theorem monomial_mul_binomEdgeGen_ne_zero {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (K : Type*) [CommRing K] [Nontrivial K] (e : (V ⊕ V) →₀ ℕ) {a b : V} (hab : a ≠ b) :
    MvPolynomial.monomial e (1 : K) * binomEdgeGen K a b ≠ 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · intro h0
    have hmul_ne : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K)) *
        (binomLexOrder V).leadingCoeff (binomEdgeGen K a b) ≠ 0 := by
      rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K h).leadingCoeff_eq_one,
        mul_one]
      exact one_ne_zero
    have hlc : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K) *
        binomEdgeGen K a b) =
        (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K)) *
          (binomLexOrder V).leadingCoeff (binomEdgeGen K a b) :=
      (binomLexOrder V).leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne
    rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K h).leadingCoeff_eq_one,
      mul_one, h0, MonomialOrder.leadingCoeff_zero] at hlc
    exact zero_ne_one hlc
  · have hneg : binomEdgeGen K a b = -binomEdgeGen K b a := by
      simp only [binomEdgeGen_def]; ring
    rw [hneg, mul_neg, neg_ne_zero]
    intro h0
    have hmul_ne : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K)) *
        (binomLexOrder V).leadingCoeff (binomEdgeGen K b a) ≠ 0 := by
      rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K h).leadingCoeff_eq_one,
        mul_one]
      exact one_ne_zero
    have hlc : (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K) *
        binomEdgeGen K b a) =
        (binomLexOrder V).leadingCoeff (MvPolynomial.monomial e (1 : K)) *
          (binomLexOrder V).leadingCoeff (binomEdgeGen K b a) :=
      (binomLexOrder V).leadingCoeff_mul_of_mul_leadingCoeff_ne_zero hmul_ne
    rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K h).leadingCoeff_eq_one,
      mul_one, h0, MonomialOrder.leadingCoeff_zero] at hlc
    exact zero_ne_one hlc

/-- Key recursive path-reduction lemma: if `p` is a path in `G` from `a` to `b` (`a ≠ b`) and
`e : (V ⊕ V) →₀ ℕ` satisfies `1 ≤ e (Sum.inl v) + e (Sum.inr v)` for every internal vertex `v` of
`p`, then `X^e * f_{ab}` has remainder `0` modulo `admissibleGroebnerSet G K`. -/
theorem isRemainder_monomial_mul_binomEdgeGen_of_path {V : Type*} [LinearOrder V]
    [WellFoundedGT V] {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K] :
    ∀ (n : ℕ) (e : (V ⊕ V) →₀ ℕ) (a b : V) (p : List V), p.length ≤ n →
      a ≠ b → p.head? = some a → p.getLast? = some b → p.IsChain G.Adj →
      (∀ v ∈ p, v ≠ a → v ≠ b → 1 ≤ e (Sum.inl v) + e (Sum.inr v)) →
      (binomLexOrder V).IsRemainder (MvPolynomial.monomial e (1 : K) * binomEdgeGen K a b)
        (admissibleGroebnerSet G K) 0 := by
  intro n
  induction n with
  | zero =>
    intro e a b p hp _ ha
    rcases p with _ | ⟨x, xs⟩
    · simp at ha
    · simp at hp
  | succ n ih =>
    intro e a b p hp hab ha hb hchain he
    have hlt_case : ∀ (e' : (V ⊕ V) →₀ ℕ) (a' b' : V) (p' : List V),
        p'.length ≤ n + 1 → a' < b' → p'.head? = some a' → p'.getLast? = some b' →
        p'.IsChain G.Adj →
        (∀ v ∈ p', v ≠ a' → v ≠ b' → 1 ≤ e' (Sum.inl v) + e' (Sum.inr v)) →
        (binomLexOrder V).IsRemainder (MvPolynomial.monomial e' (1 : K) * binomEdgeGen K a' b')
          (admissibleGroebnerSet G K) 0 := by
      intro e' a' b' p' hp' hab' ha' hb' hchain' he'
      by_cases hcov : ∀ v ∈ p', v ≠ a' → v ≠ b' →
          ((b' < v ∧ 1 ≤ e' (Sum.inl v)) ∨ (v < a' ∧ 1 ≤ e' (Sum.inr v)))
      · have hout' : ∀ v ∈ p', v ≠ a' → v ≠ b' → v < a' ∨ b' < v := by
          intro v hv hva hvb
          rcases hcov v hv hva hvb with ⟨hbv, _⟩ | ⟨hva', _⟩
          · exact Or.inr hbv
          · exact Or.inl hva'
        obtain ⟨π, hπ, hsub⟩ := isAdmissiblePath_of_minimal_sublist hab' p' hout' ha' hb' hchain'
        have haux_le : admissibleAuxExp a' b' π ≤ e' := by
          intro z
          rcases z with v | v
          · rw [(hπ.admissibleAuxExp_apply v).1]
            split_ifs with hv
            · have hv_mem : v ∈ p' := hsub.mem hv.1
              have hva : v ≠ a' := fun heq ↦ by subst heq; exact hab'.not_gt hv.2
              have hvb : v ≠ b' := fun heq ↦ by subst heq; exact lt_irrefl _ hv.2
              rcases hcov v hv_mem hva hvb with ⟨_, hev⟩ | ⟨hva', _⟩
              · exact hev
              · exact False.elim ((hva'.trans hab').not_gt hv.2)
            · exact Nat.zero_le _
          · rw [(hπ.admissibleAuxExp_apply v).2]
            split_ifs with hv
            · have hv_mem : v ∈ p' := hsub.mem hv.1
              have hva : v ≠ a' := fun heq ↦ by subst heq; exact lt_irrefl _ hv.2
              have hvb : v ≠ b' := fun heq ↦ by subst heq; exact hab'.not_gt hv.2
              rcases hcov v hv_mem hva hvb with ⟨hbv, _⟩ | ⟨_, hev⟩
              · exact False.elim ((hab'.trans hbv).not_gt hv.2)
              · exact hev
            · exact Nat.zero_le _
        exact isRemainder_monomial_mul_binomEdgeGen_of_admissiblePath K e' hπ haux_le
      · push Not at hcov
        obtain ⟨v, hv_mem, hva', hvb', hbad⟩ := hcov
        have hev := he' v hv_mem hva' hvb'
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hv_mem
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          have hpi_ne : p' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hhead_val : p'[0]'hk = a' := by
            have := List.head_of_head?_eq_some ha'
            rwa [List.head_eq_getElem hpi_ne] at this
          exact hva' (hpk.symm.trans hhead_val)
        have hk_lt_last : k + 1 < p'.length := by
          by_contra hk_ge
          have hk_eq : k = p'.length - 1 := by omega
          have hpi_ne : p' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_val : p'[k]'hk = b' := by
            have := List.getLast_of_getLast?_eq_some hb'
            rw [List.getLast_eq_getElem hpi_ne] at this
            simpa [hk_eq] using this
          exact hvb' (hpk.symm.trans hlast_val)
        let p₁ := p'.take (k + 1)
        let p₂ := p'.drop k
        have hp1_len : p₁.length ≤ n := by
          have hlt := List.length_take (i := k + 1) (l := p')
          change p₁.length ≤ n
          rw [show p₁.length = min (k + 1) p'.length from hlt]
          exact Nat.le_of_lt_succ (lt_of_le_of_lt (Nat.min_le_left _ _) (by omega))
        have hp2_len : p₂.length ≤ n := by
          have hld : p₂.length = p'.length - k := List.length_drop
          rw [hld]
          exact Nat.le_of_lt_succ (by omega)
        have hp1_head : p₁.head? = some a' := by
          rcases p' with _ | ⟨x, xs⟩
          · simp at ha'
          · have hx : x = a' := by simpa using ha'
            simp [p₁, List.take_succ_cons, hx]
        have hp1_last : p₁.getLast? = some v := by
          have hp1_ne : p₁ ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
          rw [List.getLast?_eq_some_getLast hp1_ne, List.getLast_take]
          simp [List.getElem?_eq_getElem hk, hpk]
        have hp2_head : p₂.head? = some v := by
          rw [List.head?_drop, List.getElem?_eq_getElem hk, hpk]
        have hp2_last : p₂.getLast? = some b' := by
          rw [List.getLast?_drop]
          have hnd : ¬ p'.length ≤ k := by omega
          simp [hnd, hb']
        have hp1_chain : p₁.IsChain G.Adj := hchain'.take (k + 1)
        have hp2_chain : p₂.IsChain G.Adj := hchain'.drop k
        have hp1_mem : ∀ w ∈ p₁, w ∈ p' := fun w hw ↦ (List.take_sublist _ _).mem hw
        have hp2_mem : ∀ w ∈ p₂, w ∈ p' := fun w hw ↦ (List.drop_sublist _ _).mem hw
        have hsub_cases : (¬ b' < v ∧ 1 ≤ e' (Sum.inl v)) ∨ (¬ v < a' ∧ 1 ≤ e' (Sum.inr v)) := by
          rcases lt_trichotomy v a' with hva | rfl | hav
          · have hnbv : ¬ b' < v := fun h ↦ (hva.trans hab').not_gt h
            have hninr : e' (Sum.inr v) = 0 := by
              by_contra hpos
              have h1le : 1 ≤ e' (Sum.inr v) := Nat.pos_of_ne_zero hpos
              exact absurd h1le (not_le_of_gt (hbad.2 hva))
            exact Or.inl ⟨hnbv, by omega⟩
          · exact False.elim (hva' rfl)
          · rcases lt_trichotomy v b' with hvb | rfl | hbv
            · have hnbv : ¬ b' < v := lt_asymm hvb
              have hnva : ¬ v < a' := lt_asymm hav
              rcases Nat.eq_zero_or_pos (e' (Sum.inl v)) with h0 | hpos
              · exact Or.inr ⟨hnva, by omega⟩
              · exact Or.inl ⟨hnbv, hpos⟩
            · exact False.elim (hvb' rfl)
            · have hnva : ¬ v < a' := fun h ↦ (hab'.trans hbv).not_gt h
              have hninl : e' (Sum.inl v) = 0 := by
                by_contra hpos
                have h1le : 1 ≤ e' (Sum.inl v) := Nat.pos_of_ne_zero hpos
                exact absurd h1le (not_le_of_gt (hbad.1 hbv))
              exact Or.inr ⟨hnva, by omega⟩
        rcases hsub_cases with ⟨hnbv, hev_l⟩ | ⟨hnva, hev_r⟩
        · have hvb_lt : v < b' := lt_of_le_of_ne (not_lt.mp hnbv) hvb'
          let e₀ := e' - Finsupp.single (Sum.inl v) 1
          have he0_add : e' = e₀ + Finsupp.single (Sum.inl v) 1 := by
            ext z
            simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            rcases eq_or_ne (Sum.inl v) z with hzv | hzv
            · subst hzv; simp; omega
            · simp [hzv]
          have hsplit : MvPolynomial.monomial e' (1 : K) * binomEdgeGen K a' b' =
              MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl b') 1) 1 *
                  binomEdgeGen K a' v +
              MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl a') 1) 1 *
                  binomEdgeGen K v b' := by
            have h1 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inl b') 1) 1 =
                MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl b') 1) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one]
            have h2 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inl a') 1) 1 =
                MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl a') 1) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one]
            have h0 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inl v) 1) 1 =
                MvPolynomial.monomial e' 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one, ← he0_add]
            rw [← h0, ← h1, ← h2, mul_assoc, mul_assoc, mul_assoc, ← mul_add]
            congr 1
            change MvPolynomial.X (Sum.inl v) * binomEdgeGen K a' b' =
              MvPolynomial.X (Sum.inl b') * binomEdgeGen K a' v +
              MvPolynomial.X (Sum.inl a') * binomEdgeGen K v b'
            simp only [binomEdgeGen_def, xVar_def, yVar_def]
            ring
          let T₁ := MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl b') 1) (1 : K) *
            binomEdgeGen K a' v
          let T₂ := MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inl a') 1) (1 : K) *
            binomEdgeGen K v b'
          have hrem1 : (binomLexOrder V).IsRemainder T₁ (admissibleGroebnerSet G K) 0 := by
            refine ih (e₀ + Finsupp.single (Sum.inl b') 1) a' v p₁ hp1_len
              hva'.symm hp1_head hp1_last hp1_chain ?_
            intro w hw hwa hwv
            have hwp' : w ∈ p' := hp1_mem w hw
            by_cases hwb' : w = b'
            · subst hwb'
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hew := he' w hwp' hwa hwb'
              have hne_inl : Sum.inl v ≠ (Sum.inl w : V ⊕ V) := fun h ↦ hwv (Sum.inl.inj h).symm
              have hne_inr : Sum.inl v ≠ (Sum.inr w : V ⊕ V) := by simp
              simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                hne_inl, hne_inr, ↓reduceIte, tsub_zero]
              omega
          have hrem2 : (binomLexOrder V).IsRemainder T₂ (admissibleGroebnerSet G K) 0 := by
            refine ih (e₀ + Finsupp.single (Sum.inl a') 1) v b' p₂ hp2_len
              hvb' hp2_head hp2_last hp2_chain ?_
            intro w hw hwv hwb'
            have hwp' : w ∈ p' := hp2_mem w hw
            by_cases hwa' : w = a'
            · subst hwa'
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hew := he' w hwp' hwa' hwb'
              have hne_inl : Sum.inl v ≠ (Sum.inl w : V ⊕ V) := fun h ↦ hwv (Sum.inl.inj h).symm
              have hne_inr : Sum.inl v ≠ (Sum.inr w : V ⊕ V) := by simp
              simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                hne_inl, hne_inr, ↓reduceIte, tsub_zero]
              omega
          rw [hsplit]
          have hLHS_ne : T₁ + T₂ ≠ 0 := by
            rw [← hsplit]
            exact monomial_mul_binomEdgeGen_ne_zero K e' hab'.ne
          have hT1_ne : T₁ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hva'.symm
          have hT2_ne : T₂ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hvb'
          have hdeg_T2 : (binomLexOrder V).degree T₂ =
              e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 := by
            rw [degree_monomial_mul_binomEdgeGen_lt K _ hvb_lt, he0_add]
            abel
          have hdeg_LHS : (binomLexOrder V).degree (T₁ + T₂) =
              e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 := by
            rw [← hsplit]
            exact degree_monomial_mul_binomEdgeGen_lt K e' hab'
          have hdeg_T1_lt : (binomLexOrder V).degree T₁ ≺[binomLexOrder V]
              (e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1) := by
            have hdiff : ∀ (d_lo d_hi : (V ⊕ V) →₀ ℕ),
                d_lo ≺[binomLexOrder V] d_hi → e₀ + d_lo ≺[binomLexOrder V] e₀ + d_hi := by
              intro d_lo d_hi hd
              rw [map_add, map_add]
              exact add_lt_add_right hd _
            have he_eq : e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 =
                e₀ + (Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inl a') 1 +
                  Finsupp.single (Sum.inr b') 1) := by
              rw [he0_add]; abel
            rw [he_eq]
            rcases lt_or_gt_of_ne hva'.symm with hav | hva
            · have ht1 : (binomLexOrder V).degree T₁ = e₀ +
                  (Finsupp.single (Sum.inl b') 1 + Finsupp.single (Sum.inl a') 1 +
                    Finsupp.single (Sum.inr v) 1) := by
                rw [degree_monomial_mul_binomEdgeGen_lt K _ hav]
                abel
              rw [ht1]
              refine hdiff _ _ ?_
              rw [binomLexOrder_lt_iff_exists]
              refine ⟨toLex (Sum.inl v), fun z hz ↦ ?_, ?_⟩
              · rcases hz_eq : ofLex z with u | u
                · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl v) := by
                    simpa [← hz_eq] using hz
                  have huv : u < v := Sum.Lex.inl_lt_inl_iff.mp hzu
                  have hub' : u ≠ b' := (huv.trans hvb_lt).ne
                  simp [Finsupp.single_apply, huv.ne, hub']
                · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl v) := by
                    simpa [← hz_eq] using hz
                  exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
              · have hv_ne_b : v ≠ b' := hvb_lt.ne
                have hv_ne_a : v ≠ a' := hva'
                simp [hv_ne_b, hv_ne_a]
            · have ht1 : (binomLexOrder V).degree T₁ = e₀ +
                  (Finsupp.single (Sum.inl b') 1 + Finsupp.single (Sum.inl v) 1 +
                    Finsupp.single (Sum.inr a') 1) := by
                rw [degree_monomial_mul_binomEdgeGen_gt K _ hva]
                abel
              rw [ht1]
              refine hdiff _ _ ?_
              rw [binomLexOrder_lt_iff_exists]
              refine ⟨toLex (Sum.inl a'), fun z hz ↦ ?_, ?_⟩
              · rcases hz_eq : ofLex z with u | u
                · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  have hua : u < a' := Sum.Lex.inl_lt_inl_iff.mp hzu
                  have hub' : u ≠ b' := (hua.trans hab').ne
                  simp [Finsupp.single_apply, hua.ne, hub']
                · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
              · simp [hab'.ne, hva.ne]
          have hle1 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₁) ≤
              (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
            rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₁).mpr hT1_ne,
              ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
              MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
              WithBot.coe_le_coe, hdeg_LHS]
            exact le_of_lt hdeg_T1_lt
          have hle2 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₂) ≤
              (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
            rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₂).mpr hT2_ne,
              ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
              MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
              WithBot.coe_le_coe, hdeg_LHS, hdeg_T2]
          exact isRemainder_add_of_zero (binomLexOrder V) hrem1 hrem2 hle1 hle2
        · have hav_lt : a' < v := lt_of_le_of_ne (not_lt.mp hnva) hva'.symm
          let e₀ := e' - Finsupp.single (Sum.inr v) 1
          have he0_add : e' = e₀ + Finsupp.single (Sum.inr v) 1 := by
            ext z
            simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            rcases eq_or_ne (Sum.inr v) z with hzv | hzv
            · subst hzv; simp; omega
            · simp [hzv]
          have hsplit : MvPolynomial.monomial e' (1 : K) * binomEdgeGen K a' b' =
              MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr b') 1) 1 *
                  binomEdgeGen K a' v +
              MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr a') 1) 1 *
                  binomEdgeGen K v b' := by
            have h1 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr b') 1) 1 =
                MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr b') 1) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one]
            have h2 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr a') 1) 1 =
                MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr a') 1) 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one]
            have h0 : MvPolynomial.monomial e₀ (1 : K) *
                  MvPolynomial.monomial (Finsupp.single (Sum.inr v) 1) 1 =
                MvPolynomial.monomial e' 1 := by
              rw [MvPolynomial.monomial_mul_monomial, mul_one, ← he0_add]
            rw [← h0, ← h1, ← h2, mul_assoc, mul_assoc, mul_assoc, ← mul_add]
            congr 1
            change MvPolynomial.X (Sum.inr v) * binomEdgeGen K a' b' =
              MvPolynomial.X (Sum.inr b') * binomEdgeGen K a' v +
              MvPolynomial.X (Sum.inr a') * binomEdgeGen K v b'
            simp only [binomEdgeGen_def, xVar_def, yVar_def]
            ring
          let T₁ := MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr b') 1) (1 : K) *
            binomEdgeGen K a' v
          let T₂ := MvPolynomial.monomial (e₀ + Finsupp.single (Sum.inr a') 1) (1 : K) *
            binomEdgeGen K v b'
          have hrem1 : (binomLexOrder V).IsRemainder T₁ (admissibleGroebnerSet G K) 0 := by
            refine ih (e₀ + Finsupp.single (Sum.inr b') 1) a' v p₁ hp1_len
              hva'.symm hp1_head hp1_last hp1_chain ?_
            intro w hw hwa hwv
            have hwp' : w ∈ p' := hp1_mem w hw
            by_cases hwb' : w = b'
            · subst hwb'
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hew := he' w hwp' hwa hwb'
              have hne_inl : Sum.inr v ≠ (Sum.inl w : V ⊕ V) := by simp
              have hne_inr : Sum.inr v ≠ (Sum.inr w : V ⊕ V) := fun h ↦ hwv (Sum.inr.inj h).symm
              simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                hne_inl, hne_inr, ↓reduceIte, tsub_zero]
              omega
          have hrem2 : (binomLexOrder V).IsRemainder T₂ (admissibleGroebnerSet G K) 0 := by
            refine ih (e₀ + Finsupp.single (Sum.inr a') 1) v b' p₂ hp2_len
              hvb' hp2_head hp2_last hp2_chain ?_
            intro w hw hwv hwb'
            have hwp' : w ∈ p' := hp2_mem w hw
            by_cases hwa' : w = a'
            · subst hwa'
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              omega
            · have hew := he' w hwp' hwa' hwb'
              have hne_inl : Sum.inr v ≠ (Sum.inl w : V ⊕ V) := by simp
              have hne_inr : Sum.inr v ≠ (Sum.inr w : V ⊕ V) := fun h ↦ hwv (Sum.inr.inj h).symm
              simp only [e₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                hne_inl, hne_inr, ↓reduceIte, tsub_zero]
              omega
          rw [hsplit]
          have hLHS_ne : T₁ + T₂ ≠ 0 := by
            rw [← hsplit]
            exact monomial_mul_binomEdgeGen_ne_zero K e' hab'.ne
          have hT1_ne : T₁ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hva'.symm
          have hT2_ne : T₂ ≠ 0 := monomial_mul_binomEdgeGen_ne_zero K _ hvb'
          have hdeg_T1 : (binomLexOrder V).degree T₁ =
              e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 := by
            rw [degree_monomial_mul_binomEdgeGen_lt K _ hav_lt, he0_add]
            abel
          have hdeg_LHS : (binomLexOrder V).degree (T₁ + T₂) =
              e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 := by
            rw [← hsplit]
            exact degree_monomial_mul_binomEdgeGen_lt K e' hab'
          have hdeg_T2_lt : (binomLexOrder V).degree T₂ ≺[binomLexOrder V]
              (e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1) := by
            have hdiff : ∀ (d_lo d_hi : (V ⊕ V) →₀ ℕ),
                d_lo ≺[binomLexOrder V] d_hi → e₀ + d_lo ≺[binomLexOrder V] e₀ + d_hi := by
              intro d_lo d_hi hd
              rw [map_add, map_add]
              exact add_lt_add_right hd _
            have he_eq : e' + Finsupp.single (Sum.inl a') 1 + Finsupp.single (Sum.inr b') 1 =
                e₀ + (Finsupp.single (Sum.inr v) 1 + Finsupp.single (Sum.inl a') 1 +
                  Finsupp.single (Sum.inr b') 1) := by
              rw [he0_add]; abel
            rw [he_eq]
            rcases lt_or_gt_of_ne hvb' with hvb | hbv
            · have ht2 : (binomLexOrder V).degree T₂ = e₀ +
                  (Finsupp.single (Sum.inr a') 1 + Finsupp.single (Sum.inl v) 1 +
                    Finsupp.single (Sum.inr b') 1) := by
                rw [degree_monomial_mul_binomEdgeGen_lt K _ hvb]
                abel
              rw [ht2]
              refine hdiff _ _ ?_
              rw [binomLexOrder_lt_iff_exists]
              refine ⟨toLex (Sum.inl a'), fun z hz ↦ ?_, ?_⟩
              · rcases hz_eq : ofLex z with u | u
                · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  have hua : u < a' := Sum.Lex.inl_lt_inl_iff.mp hzu
                  have huv : u ≠ v := (hua.trans hav_lt).ne
                  simp [hua.ne, huv]
                · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
              · simp [hav_lt.ne]
            · have ht2 : (binomLexOrder V).degree T₂ = e₀ +
                  (Finsupp.single (Sum.inr a') 1 + Finsupp.single (Sum.inl b') 1 +
                    Finsupp.single (Sum.inr v) 1) := by
                rw [degree_monomial_mul_binomEdgeGen_gt K _ hbv]
                abel
              rw [ht2]
              refine hdiff _ _ ?_
              rw [binomLexOrder_lt_iff_exists]
              refine ⟨toLex (Sum.inl a'), fun z hz ↦ ?_, ?_⟩
              · rcases hz_eq : ofLex z with u | u
                · have hzu : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  have hua : u < a' := Sum.Lex.inl_lt_inl_iff.mp hzu
                  have hub' : u ≠ b' := (hua.trans hab').ne
                  simp [hua.ne, hub']
                · have hzu : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl a') := by
                    simpa [← hz_eq] using hz
                  exact False.elim (Sum.Lex.not_inr_lt_inl hzu)
              · simp [hab'.ne]
          have hle1 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₁) ≤
              (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
            rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₁).mpr hT1_ne,
              ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
              MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
              WithBot.coe_le_coe, hdeg_LHS, hdeg_T1]
          have hle2 : (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree T₂) ≤
              (binomLexOrder V).toWithBotSyn ((binomLexOrder V).withBotDegree (T₁ + T₂)) := by
            rw [((binomLexOrder V).withBotDegree_eq_coe_degree_iff T₂).mpr hT2_ne,
              ((binomLexOrder V).withBotDegree_eq_coe_degree_iff (T₁ + T₂)).mpr hLHS_ne,
              MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
              WithBot.coe_le_coe, hdeg_LHS]
            exact le_of_lt hdeg_T2_lt
          exact isRemainder_add_of_zero (binomLexOrder V) hrem1 hrem2 hle1 hle2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_case e a b p hp hlt ha hb hchain he
    · have hneg : MvPolynomial.monomial e (1 : K) * binomEdgeGen K a b =
          -(MvPolynomial.monomial e (1 : K) * binomEdgeGen K b a) := by
        simp only [binomEdgeGen_def]; ring
      rw [hneg]
      refine isRemainder_neg_zero (binomLexOrder V) ?_
      refine hlt_case e b a p.reverse (by simpa using hp) hgt ?_ ?_ ?_ ?_
      · rwa [List.head?_reverse]
      · rwa [List.getLast?_reverse]
      · exact (List.isChain_reverse.mpr (hchain.imp fun _ _ h ↦ h.symm))
      · intro v hv hvb hva
        exact he v (List.mem_reverse.mp hv) hva hvb

end Papers.arxiv_2608_28083
