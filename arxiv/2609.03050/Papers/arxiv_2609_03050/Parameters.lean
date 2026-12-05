module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Parameter Arithmetic and Rational Function Field Utilities

This module establishes the parameter arithmetic in Section 2 of Zhuang's paper (including
Remark 2.1), root-counting results for binomial polynomials over algebraically closed fields,
the classification of places and `{0, ∞}`-preserving Möbius automorphisms of `RatFunc k`, and
an extension criterion for automorphisms along a radical generator.

## Main declarations

- `Papers.arxiv_2609_03050.even_succ_of_coprime`: from `2 * i + 2 = m` and `Nat.Coprime i m`,
  `n = i + 1` is even.
- `Papers.arxiv_2609_03050.six_le_succ_of_prime_pow`: from `q = p ^ h > 7`, `2 * m = q + 1`,
  `2 * i + 2 = m`, and `Nat.Coprime i m`, we have `6 ≤ i + 1`.
- `Papers.arxiv_2609_03050.not_dvd_two_mul_succ`: the prime `p` does not divide `2 * (i + 1)`.
- `Papers.arxiv_2609_03050.coprime_sub_one_two_mul_iff_even` and
  `Papers.arxiv_2609_03050.q_mod_eight_eq_seven`: Remark 2.1 characterizing the exceptional
  parameters as odd prime powers `q > 7` with `q ≡ 7 (mod 8)`.
- `Papers.arxiv_2609_03050.ncard_setOf_pow_eq`: cardinality `N` of `{a : k | a ^ N = c}` over an
  algebraically closed field `k` when `(N : k) ≠ 0` and `c ≠ 0`.
- `Papers.arxiv_2609_03050.ratFuncPlaceEquiv`: canonical bijection
  `Option k ≃ Place k (RatFunc k)` when `IsAlgClosed k`.
- `Papers.arxiv_2609_03050.finite_and_card_subgroup_ratFunc_aut_le_four_mul`: bound
  `Nat.card Γ ≤ 4 * n` for a subgroup `Γ ≤ (RatFunc k ≃ₐ[k] RatFunc k)` preserving `{0, ∞}` and
  `{r | r ^ (2 * n) = 4}`.
- `Papers.arxiv_2609_03050.exists_unique_algEquiv_extend_radical`: lifting an intermediate-field
  automorphism along a radical generator `y` with minimal polynomial `X ^ d - C a`.

## Source correspondence

- Section 2, paragraph 1 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:85-86`):
  `even_succ_of_coprime`, `six_le_succ_of_prime_pow`, `not_dvd_two_mul_succ`.
- Section 2, Remark 2.1 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:87-89`):
  `coprime_sub_one_two_mul_iff_even`, `q_mod_eight_eq_seven`.
- Section 4, branch-point and Möbius transformation count
  (`an_upper_bound_for_an_exceptional_automorphism_group.tex:212`):
  `ncard_setOf_pow_eq`, `ratFuncPlaceEquiv`, `finite_and_card_subgroup_ratFunc_aut_le_four_mul`.
-/

public section

open Polynomial

open scoped IntermediateField Pointwise

namespace Papers.arxiv_2609_03050

/-! ### Parameter Arithmetic (Section 2 & Remark 2.1) -/

section Parameters

/-- Under `2 * i + 2 = m` and `Nat.Coprime i m`, the integer `n = i + 1` is even. -/
theorem even_succ_of_coprime {i m : ℕ} (hi : 2 * i + 2 = m) (hcop1 : Nat.Coprime i m) :
    Even (i + 1) := by
  rw [Nat.even_iff]
  by_contra hmod
  have hodd : (i + 1) % 2 = 1 := by omega
  have h2i : 2 ∣ i := by omega
  have h2m : 2 ∣ m := by omega
  have hdvd : 2 ∣ Nat.gcd i m := Nat.dvd_gcd h2i h2m
  rw [hcop1.gcd_eq_one] at hdvd
  omega

/-- If `q = p ^ h > 7` with `p` prime, `2 * m = q + 1`, `2 * i + 2 = m`, and `Nat.Coprime i m`,
then `n = i + 1` satisfies `6 ≤ i + 1` (since `n = 2` gives `q = 7` and `n = 4` gives `q = 15`,
neither of which is a prime power greater than `7`). -/
theorem six_le_succ_of_prime_pow {p h q m i : ℕ} (hp : p.Prime) (hq : q = p ^ h) (hq7 : 7 < q)
    (hm : 2 * m = q + 1) (hi : 2 * i + 2 = m) (hcop1 : Nat.Coprime i m) : 6 ≤ i + 1 := by
  have heven : Even (i + 1) := even_succ_of_coprime hi hcop1
  have hmod : (i + 1) % 2 = 0 := Nat.even_iff.mp heven
  have hq4 : q + 1 = 4 * (i + 1) := by omega
  have h4le : 4 ≤ i + 1 := by omega
  by_contra hlt
  have hn4 : i + 1 = 4 := by omega
  have hq15 : p ^ h = 15 := by omega
  have hh0 : h ≠ 0 := by
    rintro rfl
    norm_num at hq15
  have hpdvd : p ∣ 15 := hq15 ▸ dvd_pow_self p hh0
  have hple : p ≤ 15 := Nat.le_of_dvd (by decide) hpdvd
  have hp_cases : p = 3 ∨ p = 5 := by
    have h2 : 2 ≤ p := hp.two_le
    interval_cases p
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (exfalso; exact absurd hp (by decide))
      | (exfalso; norm_num at hpdvd)
  rcases hp_cases with rfl | rfl
  · by_cases hh2 : h ≤ 2
    · interval_cases h <;> norm_num at hq15
    · have : 3 ^ 3 ≤ 3 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · by_cases hh1 : h ≤ 1
    · interval_cases h <;> norm_num at hq15
    · have : 5 ^ 2 ≤ 5 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- If `q = p ^ h > 7` is odd, then `p` is odd (and in particular `3 ≤ p`). -/
theorem odd_of_pow_odd {p h q : ℕ} (hq : q = p ^ h) (hq7 : 7 < q)
    (hq_odd : Odd q) : Odd p := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [hq, pow_zero] at hq7
    omega
  have h2q : 2 ∣ q := hq ▸ dvd_trans (even_iff_two_dvd.mp heven) (dvd_pow_self p hh0)
  obtain ⟨k, hk⟩ := hq_odd
  omega

/-- Under `q = p ^ h > 7` with `p` prime, `2 * m = q + 1`, and `2 * i + 2 = m`, the prime `p`
does not divide `2 * (i + 1)`. -/
theorem not_dvd_two_mul_succ {p h q m i : ℕ} (hp : p.Prime) (hq : q = p ^ h) (hq7 : 7 < q)
    (hm : 2 * m = q + 1) (hi : 2 * i + 2 = m) : ¬ p ∣ 2 * (i + 1) := by
  intro hdvd
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [hq, pow_zero] at hq7
    omega
  have hpq : p ∣ q := hq ▸ dvd_pow_self p hh0
  have hpq1 : p ∣ q + 1 := by
    have h4 : 2 * (i + 1) ∣ q + 1 := ⟨2, by omega⟩
    exact dvd_trans hdvd h4
  have hp1 : p ∣ 1 := by
    have h1 : q + 1 - q = 1 := by omega
    rw [← h1]
    exact Nat.dvd_sub hpq1 hpq
  exact hp.not_dvd_one hp1

/-- Remark 2.1 (converse coprimality): for `2 ≤ n`, `Nat.Coprime (n - 1) (2 * n)` and
`Nat.Coprime (n + 1) (2 * n)` hold if and only if `n` is even. -/
theorem coprime_sub_one_two_mul_iff_even {n : ℕ} (hn : 2 ≤ n) :
    Nat.Coprime (n - 1) (2 * n) ∧ Nat.Coprime (n + 1) (2 * n) ↔ Even n := by
  constructor
  · rintro ⟨h1, -⟩
    rw [Nat.even_iff]
    by_contra hmod
    have h2a : 2 ∣ n - 1 := by omega
    have h2b : 2 ∣ 2 * n := dvd_mul_right 2 n
    have hdvd : 2 ∣ Nat.gcd (n - 1) (2 * n) := Nat.dvd_gcd h2a h2b
    rw [h1.gcd_eq_one] at hdvd
    omega
  · intro heven
    have hmod : n % 2 = 0 := Nat.even_iff.mp heven
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd (n - 1) (2 * n)
      have hd1 : d ∣ n - 1 := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ 2 * n := Nat.gcd_dvd_right _ _
      have hd_two : d ∣ 2 := by
        have hsub : 2 * n - 2 * (n - 1) = 2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hd2 (dvd_mul_of_dvd_right hd1 2)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ n - 1 := h2 ▸ hd1
        omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd (n + 1) (2 * n)
      have hd1 : d ∣ n + 1 := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ 2 * n := Nat.gcd_dvd_right _ _
      have hd_two : d ∣ 2 := by
        have hsub : 2 * (n + 1) - 2 * n = 2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ n + 1 := h2 ▸ hd1
        omega

/-- Remark 2.1 (congruence mod 8): under `2 * m = q + 1`, `2 * i + 2 = m`, and `Even (i + 1)`,
we have `q % 8 = 7`. -/
theorem q_mod_eight_eq_seven {q m i : ℕ} (hm : 2 * m = q + 1) (hi : 2 * i + 2 = m)
    (heven : Even (i + 1)) : q % 8 = 7 := by
  obtain ⟨k, hk⟩ := heven
  omega

end Parameters

/-! ### Root Counting over Algebraically Closed Fields -/

section Roots

/-- Over an algebraically closed field `k`, the set `{a : k | a ^ N = c}` is finite and has
cardinality `N` whenever `(N : k) ≠ 0` and `c ≠ 0`. -/
theorem finite_and_ncard_setOf_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (hN : (N : k) ≠ 0) {c : k} (hc : c ≠ 0) :
    {a : k | a ^ N = c}.Finite ∧ Set.ncard {a : k | a ^ N = c} = N := by
  classical
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h ↦ hN (by simp [h])
  let f : k[X] := X ^ N - C c
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hNpos c
  have hf_deg : f.natDegree = N := Polynomial.natDegree_X_pow_sub_C c
  have hf_sep : f.Separable := Polynomial.separable_X_pow_sub_C c hN hc
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hset : {a : k | a ^ N = c} = (f.roots.toFinset : Set k) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne,
      Polynomial.IsRoot.def, f, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep),
    Polynomial.splits_iff_card_roots.mp hf_splits, hf_deg]

/-- Over an algebraically closed field `k`, `{a : k | a ^ N = c}` has `ncard = N` when
`(N : k) ≠ 0` and `c ≠ 0`. -/
theorem ncard_setOf_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (hN : (N : k) ≠ 0) {c : k} (hc : c ≠ 0) :
    Set.ncard {a : k | a ^ N = c} = N :=
  (finite_and_ncard_setOf_pow_eq hN hc).2

/-- Over an algebraically closed field `k`, every `c : k` has an `N`-th root when `(N : k) ≠ 0`. -/
theorem exists_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}
    (hN : (N : k) ≠ 0) (c : k) : ∃ a : k, a ^ N = c := by
  by_cases hc : c = 0
  · subst hc
    have hN0 : N ≠ 0 := fun h ↦ hN (by simp [h])
    exact ⟨0, zero_pow hN0⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero fun h ↦ hN (by simp [h])
    have hcard : 0 < Set.ncard {a : k | a ^ N = c} := by
      rw [ncard_setOf_pow_eq hN hc]
      exact hNpos
    exact Set.nonempty_of_ncard_ne_zero hcard.ne'

/-- Over any field `k`, `{b : k | b ^ 2 = a}` is finite of cardinality at most `2`. -/
theorem finite_and_ncard_setOf_sq_eq_le_two {k : Type*} [Field k] (a : k) :
    {b : k | b ^ 2 = a}.Finite ∧ Set.ncard {b : k | b ^ 2 = a} ≤ 2 := by
  classical
  let f : k[X] := X ^ 2 - C a
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero two_pos a
  have hsub : {b : k | b ^ 2 = a} ⊆ (f.roots.toFinset : Set k) := by
    intro b hb
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne,
      Polynomial.IsRoot.def, f, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb ⊢
    exact hb
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Multiset.toFinset_card_le _).trans ?_
  exact (Polynomial.card_roots' f).trans_eq (Polynomial.natDegree_X_pow_sub_C a)

end Roots

/-! ### Places and Möbius Automorphisms of `RatFunc k` -/

section RatFuncPlaces

open TauCeti

/-- Over an algebraically closed field `k`, every finite place of `RatFunc k` has the form
`Place.adicOfIrreducible (irreducible_X_sub_C a)` for a unique `a : k`. -/
theorem exists_unique_eq_adicOfIrreducible_X_sub_C {k : Type*} [Field k] [IsAlgClosed k]
    {q : k[X]} (hq : Irreducible q) :
    ∃! a : k, Place.adicOfIrreducible hq = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
  let q₁ : k[X] := q * C q.leadingCoeff⁻¹
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
  have hassoc : Associated q q₁ :=
    associated_mul_unit_right q _ (Polynomial.isUnit_C.mpr (inv_ne_zero hlc).isUnit)
  have hq₁_irr : Irreducible q₁ := hassoc.irreducible hq
  have hq₁_monic : q₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hq.ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q₁ (Polynomial.degree_pos_of_irreducible hq₁_irr).ne'
  have hdvd : X - C a ∣ q₁ := Polynomial.dvd_iff_isRoot.mpr ha
  have hlin_irr : Irreducible (X - C a) := irreducible_X_sub_C a
  have hlin_monic : (X - C a).Monic := Polynomial.monic_X_sub_C a
  have heq_poly : X - C a = q₁ :=
    Polynomial.eq_of_monic_of_associated hlin_monic hq₁_monic
      (hlin_irr.associated_of_dvd hq₁_irr hdvd)
  have hassoc_lin : Associated q (X - C a) :=
    hassoc.trans (Associated.symm (by rw [heq_poly]))
  refine ⟨a, ?_, fun b hb ↦ ?_⟩
  · exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hlin_irr).mpr hassoc_lin
  · exact Place.adicOfIrreducible_X_sub_C_injective
      (hb.symm.trans
        ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hlin_irr).mpr hassoc_lin))

/-- Canonical bijection `Option k ≃ Place k (RatFunc k)` over an algebraically closed field `k`,
sending `none` to `Place.infty k` and `some a` to
`Place.adicOfIrreducible (irreducible_X_sub_C a)`. -/
noncomputable def ratFuncPlaceEquiv {k : Type*} [Field k] [IsAlgClosed k] :
    Option k ≃ Place k (RatFunc k) :=
  Equiv.ofBijective
    (fun o ↦ match o with
      | none => Place.infty k
      | some a => Place.adicOfIrreducible (irreducible_X_sub_C a))
    ⟨by
      rintro (a | a) (b | b) h
      · rfl
      · exact absurd h.symm (Place.adicOfIrreducible_ne_infty _)
      · exact absurd h (Place.adicOfIrreducible_ne_infty _)
      · exact congrArg some (Place.adicOfIrreducible_X_sub_C_injective h),
     by
      intro P
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨a, ha, -⟩ := exists_unique_eq_adicOfIrreducible_X_sub_C hq
        exact ⟨some a, ha.symm⟩⟩

@[simp]
theorem ratFuncPlaceEquiv_none {k : Type*} [Field k] [IsAlgClosed k] :
    ratFuncPlaceEquiv none = Place.infty k := by
  unfold ratFuncPlaceEquiv
  rfl

@[simp]
theorem ratFuncPlaceEquiv_some {k : Type*} [Field k] [IsAlgClosed k] (a : k) :
    ratFuncPlaceEquiv (some a) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
  unfold ratFuncPlaceEquiv
  rfl

private theorem ratFunc_C_ne_zero {k : Type*} [Field k] {a : k} (ha : a ≠ 0) :
    (RatFunc.C a : RatFunc k) ≠ 0 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (_root_.map_ne_zero _).mpr ha

/-- Helper: order of `RatFunc.C a * RatFunc.X + RatFunc.C b` at the place `X = 0`. -/
private theorem ord_adicZero_linear {k : Type*} [Field k] {a b : k} :
    (b = 0 → a ≠ 0 →
      (Place.adicOfIrreducible (irreducible_X (R := k))).ord
        (RatFunc.C a * RatFunc.X + RatFunc.C b) = 1) ∧
    (b ≠ 0 →
      (Place.adicOfIrreducible (irreducible_X (R := k))).ord
        (RatFunc.C a * RatFunc.X + RatFunc.C b) = 0) := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  constructor
  · rintro rfl ha
    simp only [map_zero, add_zero]
    rw [P₀.ord_mul (ratFunc_C_ne_zero ha) RatFunc.X_ne_zero,
      ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap, zero_add]
    exact Place.ord_adicOfIrreducible_X_self
  · intro hb
    have hmap : RatFunc.C a * RatFunc.X + RatFunc.C b =
        algebraMap k[X] (RatFunc k) (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      simp [RatFunc.algebraMap_X]
    rw [hmap, Place.ord_adicOfIrreducible_algebraMap]
    norm_cast
    rw [multiplicity_eq_zero_of_not_dvd]
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (eval 0) hq
    simp [hb] at hev

/-- Helper: order of `RatFunc.C a * RatFunc.X + RatFunc.C b` at `Place.infty k`. -/
private theorem ord_infty_linear {k : Type*} [Field k] {a b : k} :
    (a ≠ 0 → (Place.infty k).ord (RatFunc.C a * RatFunc.X + RatFunc.C b) = -1) ∧
    (a = 0 → b ≠ 0 → (Place.infty k).ord (RatFunc.C a * RatFunc.X + RatFunc.C b) = 0) := by
  constructor
  · intro ha
    have hmap : RatFunc.C a * RatFunc.X + RatFunc.C b =
        algebraMap k[X] (RatFunc k) (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      simp [RatFunc.algebraMap_X]
    rw [hmap, Place.ord_infty, RatFunc.intDegree_polynomial]
    have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X a ha]
    omega
  · rintro rfl hb
    simp only [map_zero, zero_mul, zero_add, ← RatFunc.algebraMap_eq_C]
    exact Place.ord_algebraMap (Place.infty k) b

/-- Any automorphism `γ : RatFunc k ≃ₐ[k] RatFunc k` that preserves the pair `{0, ∞}` of places
maps `RatFunc.X` either to `RatFunc.C c * RatFunc.X` or to `RatFunc.C c / RatFunc.X` for some
nonzero `c : k`. -/
theorem exists_mul_or_div_X_of_preserves_zero_infty {k : Type*} [Field k]
    (γ : RatFunc k ≃ₐ[k] RatFunc k)
    (hpres : ∀ P ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))),
      γ • P ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k)))) :
    (∃ c : k, c ≠ 0 ∧ γ RatFunc.X = RatFunc.C c * RatFunc.X) ∨
      (∃ c : k, c ≠ 0 ∧ γ RatFunc.X = RatFunc.C c / RatFunc.X) := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  let Pinf := Place.infty k
  have hP0_ne : P₀ ≠ Pinf := Place.adicOfIrreducible_ne_infty _
  have hinv_pres : ∀ P ∈ ({Pinf, P₀} : Set (Place k (RatFunc k))),
      γ⁻¹ • P ∈ ({Pinf, P₀} : Set (Place k (RatFunc k))) := by
    intro P hP
    have h1 : γ • P₀ ∈ ({Pinf, P₀} : Set (Place k (RatFunc k))) := hpres P₀ (by simp [P₀])
    have h2 : γ • Pinf ∈ ({Pinf, P₀} : Set (Place k (RatFunc k))) := hpres Pinf (by simp [Pinf])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso
      exact hP0_ne (MulAction.injective γ (h1.trans h2.symm))
    · rcases hP with rfl | rfl
      · right; exact inv_smul_eq_iff.mpr h1.symm
      · left; exact inv_smul_eq_iff.mpr h2.symm
    · rcases hP with rfl | rfl
      · left; exact inv_smul_eq_iff.mpr h2.symm
      · right; exact inv_smul_eq_iff.mpr h1.symm
    · exfalso
      exact hP0_ne (MulAction.injective γ (h1.trans h2.symm))
  obtain ⟨a, b, c, d, hdet, hγ⟩ :=
    RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top (RatFunc.adjoin_apply_X_eq_top γ)
  have hden_ne : RatFunc.C c * RatFunc.X + RatFunc.C d ≠ 0 :=
    RatFunc.mobiusOf_den_ne_zero hdet
  have hnum_ne : RatFunc.C a * RatFunc.X + RatFunc.C b ≠ 0 := by
    refine RatFunc.C_mul_X_add_C_ne_zero ?_
    by_contra hab
    simp only [not_or, not_not] at hab
    exact hdet (by rw [hab.1, hab.2]; ring)
  have hγX : γ RatFunc.X =
      (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C d) := by
    rw [← hγ, RatFunc.mobiusOf_def]
  have hord_inv (Q : Place k (RatFunc k)) :
      (γ⁻¹ • Q).ord RatFunc.X = Q.ord (γ RatFunc.X) := by
    rw [Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
  have hbd_not_both : b = 0 ∨ d = 0 := by
    by_contra hbd
    simp only [not_or] at hbd
    have h0 := hinv_pres P₀ (by simp)
    have hord0 : P₀.ord (γ RatFunc.X) = 0 := by
      rw [hγX, P₀.ord_div hnum_ne hden_ne, ord_adicZero_linear.2 hbd.1,
        ord_adicZero_linear.2 hbd.2, sub_self]
    rw [← hord_inv P₀] at hord0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h0 | h0
    · rw [h0, Place.ord_infty, RatFunc.intDegree_X] at hord0
      omega
    · rw [h0, Place.ord_adicOfIrreducible_X_self] at hord0
      omega
  have hac_not_both : a = 0 ∨ c = 0 := by
    by_contra hac
    simp only [not_or] at hac
    have hinf := hinv_pres Pinf (by simp)
    have hordinf : Pinf.ord (γ RatFunc.X) = 0 := by
      rw [hγX, Pinf.ord_div hnum_ne hden_ne,
        ord_infty_linear.1 hac.1, ord_infty_linear.1 hac.2, sub_self]
    rw [← hord_inv Pinf] at hordinf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hinf
    rcases hinf with hinf | hinf
    · rw [hinf, Place.ord_infty, RatFunc.intDegree_X] at hordinf
      omega
    · rw [hinf, Place.ord_adicOfIrreducible_X_self] at hordinf
      omega
  rcases hbd_not_both with rfl | rfl
  · have had : a ≠ 0 ∧ d ≠ 0 := by
      constructor <;> (intro h; subst h; simp at hdet)
    have hc0 : c = 0 := hac_not_both.resolve_left had.1
    subst hc0
    left
    refine ⟨a / d, div_ne_zero had.1 had.2, ?_⟩
    rw [hγX]
    simp only [map_zero, add_zero, zero_mul, zero_add, map_div₀]
    ring
  · have hbc : b ≠ 0 ∧ c ≠ 0 := by
      constructor <;> (intro h; subst h; simp at hdet)
    have ha0 : a = 0 := hac_not_both.resolve_right hbc.2
    subst ha0
    right
    refine ⟨b / c, div_ne_zero hbc.1 hbc.2, ?_⟩
    rw [hγX]
    simp only [map_zero, zero_mul, zero_add, add_zero, map_div₀]
    ring

/-- If `γ : RatFunc k ≃ₐ[k] RatFunc k` sends `X ↦ c * X` (`c ≠ 0`), then `γ • P_r = P_{c⁻¹ * r}`. -/
theorem smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_mul {k : Type*} [Field k]
    (γ : RatFunc k ≃ₐ[k] RatFunc k) {c : k} (hc : c ≠ 0)
    (hγ : γ RatFunc.X = RatFunc.C c * RatFunc.X) (r : k) :
    γ • Place.adicOfIrreducible (irreducible_X_sub_C r) =
      Place.adicOfIrreducible (irreducible_X_sub_C (c⁻¹ * r)) := by
  rw [← Place.ord_X_sub_C_pos_iff, Place.ord_smul]
  have hinvX : γ.symm RatFunc.X = RatFunc.C c⁻¹ * RatFunc.X := by
    apply γ.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
      RatFunc.algebraMap_eq_C, hγ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have hγC (a : k) : γ.symm (RatFunc.C a) = RatFunc.C a := by
    rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
  rw [map_sub, hinvX, hγC]
  have hfact : RatFunc.C c⁻¹ * RatFunc.X - RatFunc.C (c⁻¹ * r) =
      RatFunc.C c⁻¹ * (RatFunc.X - RatFunc.C r) := by
    rw [mul_sub, ← map_mul]
  rw [hfact, Place.ord_mul _ (ratFunc_C_ne_zero (inv_ne_zero hc)) (RatFunc.X_sub_C_ne_zero r),
    ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap, zero_add, RatFunc.algebraMap_eq_C,
    Place.ord_adicOfIrreducible_X_sub_C_self]
  exact zero_lt_one

/-- If `γ : RatFunc k ≃ₐ[k] RatFunc k` sends `X ↦ c / X` (`c ≠ 0`), then for `r ≠ 0`,
`γ • P_r = P_{c / r}`. -/
theorem smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_div {k : Type*} [Field k]
    (γ : RatFunc k ≃ₐ[k] RatFunc k) {c : k} (hc : c ≠ 0)
    (hγ : γ RatFunc.X = RatFunc.C c / RatFunc.X) {r : k} (hr : r ≠ 0) :
    γ • Place.adicOfIrreducible (irreducible_X_sub_C r) =
      Place.adicOfIrreducible (irreducible_X_sub_C (c / r)) := by
  rw [← Place.ord_X_sub_C_pos_iff, Place.ord_smul]
  have hinvX : γ.symm RatFunc.X = RatFunc.C c / RatFunc.X := by
    apply γ.injective
    rw [AlgEquiv.apply_symm_apply, map_div₀, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
      RatFunc.algebraMap_eq_C, hγ, div_div_cancel₀ (ratFunc_C_ne_zero hc)]
  have hγC (a : k) : γ.symm (RatFunc.C a) = RatFunc.C a := by
    rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
  rw [map_sub, hinvX, hγC]
  have hfact : RatFunc.C c / RatFunc.X - RatFunc.C (c / r) =
      (RatFunc.C (-c / r) * (RatFunc.X - RatFunc.C r)) / RatFunc.X := by
    have hrC : (RatFunc.C r : RatFunc k) ≠ 0 := ratFunc_C_ne_zero hr
    simp only [map_neg, map_div₀]
    field_simp [RatFunc.X_ne_zero, hrC]
    ring
  have hcr : -c / r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hr
  let Pr := Place.adicOfIrreducible (irreducible_X_sub_C r)
  have hnum : RatFunc.C (-c / r) * (RatFunc.X - RatFunc.C r) ≠ 0 :=
    mul_ne_zero (ratFunc_C_ne_zero hcr) (RatFunc.X_sub_C_ne_zero r)
  have hXord : Pr.ord RatFunc.X = 0 := by
    have hnot : ¬Associated (X - C r : k[X]) X := fun h ↦ by
      have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r)
        Polynomial.monic_X h)
      simp [hr] at this
    exact Place.ord_adicOfIrreducible_X_of_not_associated _ hnot
  rw [hfact, Pr.ord_div hnum RatFunc.X_ne_zero,
    Pr.ord_mul (ratFunc_C_ne_zero hcr) (RatFunc.X_sub_C_ne_zero r),
    ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap, RatFunc.algebraMap_eq_C,
    Place.ord_adicOfIrreducible_X_sub_C_self, hXord]
  norm_num

/-- Bound on a subgroup `Γ ≤ (RatFunc k ≃ₐ[k] RatFunc k)` preserving `{0, ∞}` and the branch
points `{P_r | r ^ (2 * n) = 4}`: when `IsAlgClosed k`, `(2 * n : k) ≠ 0`, `(2 : k) ≠ 0`, and
`1 ≤ n`, `Γ` is finite of cardinality at most `4 * n`. -/
theorem finite_and_card_subgroup_ratFunc_aut_le_four_mul {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} (hn1 : 1 ≤ n) (h2n : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0)
    (Γ : Subgroup (RatFunc k ≃ₐ[k] RatFunc k))
    (h0inf : ∀ γ ∈ Γ, ∀ P ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))),
      γ • P ∈ ({Place.infty k,
        Place.adicOfIrreducible (irreducible_X (R := k))} : Set (Place k (RatFunc k))))
    (hR : ∀ γ ∈ Γ, ∀ r : k, r ^ (2 * n) = 4 →
      ∃ r' : k, r' ^ (2 * n) = 4 ∧
        γ • Place.adicOfIrreducible (irreducible_X_sub_C r) =
          Place.adicOfIrreducible (irreducible_X_sub_C r')) :
    Finite Γ ∧ Nat.card Γ ≤ 4 * n := by
  classical
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h16 : (16 : k) ≠ 0 := by
    have : (16 : k) = 4 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h4 h4
  obtain ⟨r₀, hr₀⟩ := exists_pow_eq h2n (4 : k)
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    have h2n0 : 2 * n ≠ 0 := by omega
    rw [h0, zero_pow h2n0] at hr₀
    exact h4 hr₀.symm
  let S₁ : Set k := {c : k | c ^ (2 * n) = 1}
  let S₂ : Set k := {c : k | c ^ (2 * n) = 16}
  have hS₁ := finite_and_ncard_setOf_pow_eq h2n (one_ne_zero : (1 : k) ≠ 0)
  have hS₂ := finite_and_ncard_setOf_pow_eq h2n h16
  let T : Set (RatFunc k) :=
    (fun c : k ↦ RatFunc.C c * RatFunc.X) '' S₁ ∪
      (fun c : k ↦ RatFunc.C c / RatFunc.X) '' S₂
  have hT_fin : T.Finite := (hS₁.1.image _).union (hS₂.1.image _)
  have hT_card : Set.ncard T ≤ 4 * n := by
    refine (Set.ncard_union_le _ _).trans ?_
    have hle1 : Set.ncard ((fun c : k ↦ RatFunc.C c * RatFunc.X) '' S₁) ≤ 2 * n :=
      (Set.ncard_image_le hS₁.1).trans_eq hS₁.2
    have hle2 : Set.ncard ((fun c : k ↦ RatFunc.C c / RatFunc.X) '' S₂) ≤ 2 * n :=
      (Set.ncard_image_le hS₂.1).trans_eq hS₂.2
    omega
  have himg : ∀ γ : Γ, γ.1 RatFunc.X ∈ T := by
    intro ⟨γ, hγ⟩
    rcases exists_mul_or_div_X_of_preserves_zero_infty γ (h0inf γ hγ) with
      ⟨c, hc, hγX⟩ | ⟨c, hc, hγX⟩
    · left
      refine ⟨c, ?_, hγX.symm⟩
      obtain ⟨r', hr', heq⟩ := hR γ hγ r₀ hr₀
      rw [smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_mul γ hc hγX r₀] at heq
      have hrr' : c⁻¹ * r₀ = r' := Place.adicOfIrreducible_X_sub_C_injective heq
      have hc4 : (c⁻¹ * r₀) ^ (2 * n) = 4 := hrr' ▸ hr'
      rw [mul_pow, hr₀] at hc4
      have hcinv : (c⁻¹) ^ (2 * n) = 1 := mul_right_cancel₀ h4 (by simpa using hc4)
      calc
        c ^ (2 * n) = ((c⁻¹) ^ (2 * n))⁻¹ := by rw [inv_pow, inv_inv]
        _ = 1 := by rw [hcinv, inv_one]
    · right
      refine ⟨c, ?_, hγX.symm⟩
      obtain ⟨r', hr', heq⟩ := hR γ hγ r₀ hr₀
      rw [smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_div γ hc hγX hr₀_ne] at heq
      have hrr' : c / r₀ = r' := Place.adicOfIrreducible_X_sub_C_injective heq
      have hc4 : (c / r₀) ^ (2 * n) = 4 := hrr' ▸ hr'
      rw [div_pow, hr₀, div_eq_iff h4] at hc4
      exact hc4.trans (by norm_num)
  let f : Γ → T := fun γ ↦ ⟨γ.1 RatFunc.X, himg γ⟩
  have hf_inj : Function.Injective f := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    apply RatFunc.algEquiv_ext
    exact congrArg Subtype.val h
  have hfinT : Finite T := hT_fin.to_subtype
  have hfinΓ : Finite Γ := Finite.of_injective f hf_inj
  refine ⟨hfinΓ, ?_⟩
  have hcard_le := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_coe_set_eq] at hcard_le
  exact hcard_le.trans hT_card

end RatFuncPlaces

/-! ### Extending Intermediate-Field Automorphisms along a Radical Generator -/

section RadicalLift

/-- Given an intermediate field `E` of `K / k` with `FiniteDimensional E K`, a generator `y` of
`K` over `E` whose minimal polynomial is `X ^ d - C a`, an automorphism `ψ : E ≃ₐ[k] E`, and
`y' : K` with `y' ^ d = algebraMap E K (ψ a)`, there exists a unique `σ : K ≃ₐ[k] K` extending
`ψ` and sending `y ↦ y'`. -/
private theorem exists_algHom_extend_radical {k K : Type*} [Field k] [Field K] [Algebra k K]
    (E : IntermediateField k K) [FiniteDimensional E K] {y : K} (hgen : E⟮y⟯ = ⊤)
    {d : ℕ} {a : E} (hmin : minpoly E y = X ^ d - C a)
    (ψ : E ≃ₐ[k] E) {y' : K} (hy' : y' ^ d = algebraMap E K (ψ a)) :
    ∃ φ : K →ₐ[k] K, (∀ z : E, φ z = ψ z) ∧ φ y = y' := by
  have hy_int : IsIntegral E y := Algebra.IsIntegral.isIntegral y
  let pb : PowerBasis E K := PowerBasis.ofAdjoinSimpleEqTop hy_int hgen
  have hdim_eq : pb.dim = d := by
    rw [PowerBasis.ofAdjoinSimpleEqTop_dim, hmin, Polynomial.natDegree_X_pow_sub_C]
  have hd_pos : 0 < d := by
    rw [← hdim_eq, PowerBasis.ofAdjoinSimpleEqTop_dim]
    exact minpoly.natDegree_pos hy_int
  have hyd : y ^ d = algebraMap E K a := by
    have h0 := minpoly.aeval E y
    rw [hmin, map_sub, aeval_X_pow, aeval_C, sub_eq_zero] at h0
    exact h0
  let φ_fun : K → K :=
    fun w ↦ ∑ i : Fin pb.dim, algebraMap E K (ψ (pb.basis.repr w i)) * y' ^ (i : ℕ)
  have hφ_add : ∀ w₁ w₂ : K, φ_fun (w₁ + w₂) = φ_fun w₁ + φ_fun w₂ := by
    intro w₁ w₂
    simp only [φ_fun, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  let φ_addHom : K →+ K :=
    { toFun := φ_fun
      map_zero' := by simp [φ_fun]
      map_add' := hφ_add }
  have hφ_smul : ∀ (z : E) (w : K),
      φ_fun (algebraMap E K z * w) = algebraMap E K (ψ z) * φ_fun w := by
    intro z w
    have hzw : algebraMap E K z * w = z • w := (Algebra.smul_def z w).symm
    simp only [φ_fun, hzw, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hφ_pow_lt : ∀ m : ℕ, m < pb.dim → φ_fun (y ^ m) = y' ^ m := by
    intro m hm
    let idx : Fin pb.dim := ⟨m, hm⟩
    have hym : y ^ m = pb.basis idx := by
      rw [pb.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen]
    have hrepr : pb.basis.repr (y ^ m) = Finsupp.single idx 1 := by
      rw [hym, pb.basis.repr_self]
    simp only [φ_fun, hrepr, Finsupp.single_apply]
    rw [Finset.sum_eq_single idx]
    · simp [idx]
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ idx) hmem
  have hφ_one : φ_fun 1 = 1 := by
    simpa using hφ_pow_lt 0 (hdim_eq.symm ▸ hd_pos)
  have hφ_E_aux : ∀ z : E, φ_fun (algebraMap E K z) = algebraMap E K (ψ z) := by
    intro z
    have h := hφ_smul z 1
    simpa [hφ_one] using h
  have hφ_pow : ∀ m : ℕ, φ_fun (y ^ m) = y' ^ m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < d
      · exact hφ_pow_lt m (hdim_eq.symm ▸ hm)
      · have hmd : d ≤ m := Nat.le_of_not_lt hm
        have hsub : m - d < m := Nat.sub_lt (hd_pos.trans_le hmd) hd_pos
        have hdecomp : m = d + (m - d) := (Nat.add_sub_of_le hmd).symm
        rw [hdecomp, pow_add, hyd, hφ_smul, ih (m - d) hsub, ← hy', ← pow_add]
  have hφ_mul : ∀ w₁ w₂ : K, φ_fun (w₁ * w₂) = φ_fun w₁ * φ_fun w₂ := by
    intro w₁ w₂
    have hw₁ : w₁ = ∑ i : Fin pb.dim, algebraMap E K (pb.basis.repr w₁ i) * y ^ (i : ℕ) := by
      conv_lhs => rw [← pb.basis.sum_repr w₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pb.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen, Algebra.smul_def]
    have hw₂ : w₂ = ∑ j : Fin pb.dim, algebraMap E K (pb.basis.repr w₂ j) * y ^ (j : ℕ) := by
      conv_lhs => rw [← pb.basis.sum_repr w₂]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pb.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen, Algebra.smul_def]
    have hprod : w₁ * w₂ = ∑ i : Fin pb.dim, ∑ j : Fin pb.dim,
        algebraMap E K (pb.basis.repr w₁ i * pb.basis.repr w₂ j) * y ^ ((i : ℕ) + (j : ℕ)) := by
      conv_lhs => rw [hw₁, hw₂]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, pow_add]
      ring
    change φ_addHom (w₁ * w₂) = φ_fun w₁ * φ_fun w₂
    rw [hprod, map_sum]
    simp_rw [map_sum]
    change ∑ i : Fin pb.dim, ∑ j : Fin pb.dim,
        φ_fun (algebraMap E K (pb.basis.repr w₁ i * pb.basis.repr w₂ j) *
          y ^ ((i : ℕ) + (j : ℕ))) = φ_fun w₁ * φ_fun w₂
    simp_rw [hφ_smul, hφ_pow, map_mul, pow_add]
    simp only [φ_fun, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨
    { toFun := φ_fun
      map_one' := hφ_one
      map_mul' := hφ_mul
      map_zero' := by simp [φ_fun]
      map_add' := hφ_add
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k E K c, hφ_E_aux, ψ.commutes c] },
    fun z ↦ hφ_E_aux z, ?_⟩
  have h1 := hφ_pow 1
  simpa using h1

/-- Given an intermediate field `E` of `K / k` with `FiniteDimensional E K`, a generator `y` of
`K` over `E` whose minimal polynomial is `X ^ d - C a`, an automorphism `ψ : E ≃ₐ[k] E`, and
`y' : K` with `y' ^ d = algebraMap E K (ψ a)`, there exists a unique `σ : K ≃ₐ[k] K` extending
`ψ` and sending `y ↦ y'`. -/
theorem exists_unique_algEquiv_extend_radical {k K : Type*} [Field k] [Field K] [Algebra k K]
    (E : IntermediateField k K) [FiniteDimensional E K] {y : K} (hgen : E⟮y⟯ = ⊤)
    {d : ℕ} {a : E} (hmin : minpoly E y = X ^ d - C a)
    (ψ : E ≃ₐ[k] E) {y' : K} (hy' : y' ^ d = algebraMap E K (ψ a)) :
    ∃! σ : K ≃ₐ[k] K, (∀ z : E, σ z = ψ z) ∧ σ y = y' := by
  obtain ⟨φ, hφ_E, hφ_y⟩ := exists_algHom_extend_radical E hgen hmin ψ hy'
  have hφ_surj : Function.Surjective φ := by
    let b := Module.finBasis E K
    have hli : LinearIndependent E (fun i ↦ φ (b i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : φ (∑ i, ψ.symm (c i) • b i) = 0 := by
        rw [map_sum]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
        change φ ((ψ.symm (c i) : K) * b i) = (c i : K) * φ (b i)
        rw [map_mul, hφ_E (ψ.symm (c i)), AlgEquiv.apply_symm_apply]
      have h0 : ∑ i, ψ.symm (c i) • b i = 0 :=
        φ.injective (hsum.trans (map_zero φ).symm)
      intro i
      have hi0 :=
        Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ ψ.symm (c j)) h0 i
      exact ψ.symm.injective (hi0.trans (map_zero ψ.symm).symm)
    have hspan : Submodule.span E (Set.range (fun i ↦ φ (b i))) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    intro w
    have hw : w ∈ Submodule.span E (Set.range (fun i ↦ φ (b i))) := by
      rw [hspan]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ⟨0, map_zero φ⟩ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
    · rintro _ _ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, map_add φ u₁ u₂⟩
    · rintro c _ _ ⟨u, rfl⟩
      refine ⟨(ψ.symm c : K) * u, ?_⟩
      rw [map_mul, hφ_E, AlgEquiv.apply_symm_apply]
      exact (Algebra.smul_def c (φ u)).symm
  let σ : K ≃ₐ[k] K := AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  refine ⟨σ, ⟨fun z ↦ ?_, ?_⟩, fun τ ⟨hτE, hτy⟩ ↦ ?_⟩
  · simp only [σ]
    exact hφ_E z
  · simp only [σ]
    exact hφ_y
  · let M : IntermediateField E K :=
      { carrier := {w : K | τ w = φ w}
        mul_mem' := fun hu hv ↦ by
          simp only [Set.mem_ofPred_eq] at hu hv ⊢
          rw [map_mul, map_mul, hu, hv]
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
        add_mem' := fun hu hv ↦ by
          simp only [Set.mem_ofPred_eq] at hu hv ⊢
          rw [map_add, map_add, hu, hv]
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
        algebraMap_mem' := fun z ↦ (hτE z).trans (hφ_E z).symm
        inv_mem' := fun _ hu ↦ by
          simp only [Set.mem_ofPred_eq] at hu ⊢
          rw [map_inv₀, map_inv₀, hu] }
    have hle : E⟮y⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.mpr (hτy.trans hφ_y.symm)
    apply AlgEquiv.ext
    intro w
    simp only [σ]
    exact hle (hgen ▸ IntermediateField.mem_top)

end RadicalLift

end Papers.arxiv_2609_03050
