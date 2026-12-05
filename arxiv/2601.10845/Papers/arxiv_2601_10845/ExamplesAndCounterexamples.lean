module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.FiniteFieldCase
public import Papers.arxiv_2601_10845.GraphMetrics
public import Papers.arxiv_2601_10845.DomainConnectivity
public import Papers.arxiv_2601_10845.ComplementDiameter
public import Papers.arxiv_2601_10845.PrescribedDiameter
public import Papers.arxiv_2601_10845.ProductAndGirth

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Concrete Examples for the $n$-Total Graph

Formalization of 22 examples and 2 TikZ figure checks (Sections 2–2.1) of M. AbiHabib and
A. Badawi, *The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`), standard axioms.

## Main declarations

All 24 declarations live in `Papers.arxiv_2601_10845`:
* Finite fields: `nTotalGraph_induce_compl_zero_ff9_figure_discrepancy`,
  `nTotalGraph_galoisField_two_two_three_iso`, `nTotalGraph_induce_compl_zero_zmod_seven_three_iso`,
  `nTotalGraph_induce_compl_zero_galoisField_two_two_five_eq_bot`,
  `nTotalGraph_induce_compl_zero_galoisField_three_two_five_iso`,
  `nTotalGraph_induce_compl_zero_zmod_seven_three_ediam_egirth`,
  `nTotalGraph_induce_compl_zero_galoisField_three_two_five_ediam_egirth`,
  `nTotalGraph_induce_compl_zero_galoisField_two_two_five_ediam_egirth`.
* Domains & products: `nTotalGraph_int_two_primes_connected_and_ediam_eq_two`,
  `not_connected_nTotalGraph_mvPolynomial_two_int`, `nTotalGraph_zmod_two_prod_three_two_connected`,
  `nTotalGraph_polynomial_int_two_three_X_ediam_eq_two`,
  `nTotalGraph_polynomial_zmod_five_connected_and_ediam_eq_two`,
  `nTotalGraph_zmod_two_prod_two_three_connected_and_ediam_eq_two`,
  `nTotalGraph_zmod_two_prod_three_two_figure_discrepancy`,
  `nTotalGraph_galoisField_three_two_prod_five_two_connected`,
  `nTotalGraph_zmod_five_prod_five_connected_iff`, `nTotalGraph_zmod_seven_prod_int_three_and_two`,
  `nTotalGraph_galoisField_three_two_prod_poly_int_connected`,
  `nTotalGraph_induce_mem_zmod_two_prod_three_two_egirth`,
  `nTotalGraph_induce_compl_zmod_two_prod_three_two_egirth`,
  `nTotalGraph_mvPolynomial_three_zmod_two_connected_and_ediam`,
  `nTotalGraph_induce_compl_zmod_three_egirth`,
  `not_connected_nTotalGraph_zmod_three_prod_seven_two`.

## Source correspondence

`Myriam-Ayman-Article.tex` (`arXiv:2601.10845v1`): Ex. 2.4 (`114`),
2.5 (`139`), 2.7 (`163`), 2.8 & Fig. `fig:F6graph` (`196`, `202`), 2.11 (`257`), 2.18–2.19 (`319`,
`325`), 2.26–2.27 (`388`, `392`), 2.31 (`422`), 2.32 & Fig. `f9` (`426`, `449`), 2.33 & Sec. 1
(`474`, `89`), 2.34–2.37 (`478`–`491`), 2.39 (`515`), 2.41 (`531`).

## Formalization notes

* Sec. 1 (`89`): `D` in `ZMod 3 × ZMod 7` is not an ideal, yet no edge joins `D` to `R \ D`.
* Ex. 2.11(2) (`260`), Fig. `fig:F6graph` (`202`), Ex. 2.26 (`388`): `ediam (5-TG(𝔽₉ \ {0})) ≠ 1`;
  `{1, x}`, `{2, 2x}` nonadj., `{1, 2}`, `{x, 2x}` adj.; `(2, X), (3, X)` give `ediam = 2 ≠ 3`.
* Fig. `f9` (`449`), Ex. 2.35 (`482`), Ex. 2.39 (`515`): `(0, 1)-(1, 1)`, `(0, 2)-(1, 2)`,
  `(1, 0)-(0, 2)` nonadj., `(0, 0)-(0, 2)`, `(1, 0)-(1, 2)` adj., `2-TG(R \ D) ≠ ⊥`,
  and `n-TG(𝔽₅ × 𝔽₅)` connected iff `¬ 4 ∣ n`. See `Papers/arxiv_2601_10845/README.md`.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

/-! ### 1. Finite-Field Examples -/

section FiniteFieldExamples

private lemma card_galoisField (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) [Fintype (GaloisField p k)] :
    Fintype.card (GaloisField p k) = p ^ k :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk)

private def isoSigmaSumFinCast {α α' d d' : ℕ} (hα : α = α') (hd : d = d')
    {V : ℕ → Type*} (K : ∀ n, SimpleGraph (V n)) :
    sigmaSum (fun _ : Fin α ↦ K d) ≃g sigmaSum (fun _ : Fin α' ↦ K d') := by
  subst hα; subst hd; exact { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }

/-- Over `𝔽₄ = GaloisField 2 2` with `D = {0}`, `3-TG(𝔽₄)` is isomorphic to `K₃ ⊕ K₁`. -/
theorem nTotalGraph_galoisField_two_two_three_iso :
    Nonempty (nTotalGraph (GaloisField 2 2) {0} 3 ≃g
      (sigmaSum (fun _ : Fin 1 ↦ completeGraph (Fin 3)) ⊕g completeGraph (Fin 1))) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := card_galoisField 2 2 (by decide)
  obtain ⟨e⟩ := nTotalGraph_iso_of_ringChar_eq_two (GaloisField 2 2) hchar (by omega : 1 ≤ 3)
  have hα :
      (Fintype.card (GaloisField 2 2) - 1) / Nat.gcd 3 (Fintype.card (GaloisField 2 2) - 1) = 1 :=
    by rw [hcard]; decide
  have hd : Nat.gcd 3 (Fintype.card (GaloisField 2 2) - 1) = 3 := by rw [hcard]; decide
  exact ⟨e.trans (Iso.sumCongr (isoSigmaSumFinCast hα hd (fun k ↦ completeGraph (Fin k)))
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl })⟩

/-- Over `𝔽₄ = GaloisField 2 2` with `D = {0}`, the induced subgraph `5-TG(𝔽₄ \ {0})` is
edgeless. -/
theorem nTotalGraph_induce_compl_zero_galoisField_two_two_five_eq_bot :
    (nTotalGraph (GaloisField 2 2) {0} 5).induce ({0} : Set (GaloisField 2 2))ᶜ = ⊥ := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := card_galoisField 2 2 (by decide)
  obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two (GaloisField 2 2) hchar 5
  have hgcd : Nat.gcd 5 (Fintype.card (GaloisField 2 2) - 1) = 1 := by rw [hcard]; decide
  have hsub : Subsingleton (Fin (Nat.gcd 5 (Fintype.card (GaloisField 2 2) - 1))) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin, hgcd])
  ext x y; simp only [bot_adj, iff_false]; intro hadj
  have hadj' := e.map_rel_iff.mpr hadj; rw [sigmaSum_adj] at hadj'
  exact hadj'.2.ne (Subsingleton.elim _ _)

/-- Over `ZMod 7` with `D = {0}`, the induced subgraph `3-TG(ZMod 7 \ {0})` is isomorphic to a
single copy of `K_{3,3}` and is connected. -/
theorem nTotalGraph_induce_compl_zero_zmod_seven_three_iso :
    Nonempty (((nTotalGraph (ZMod 7) {0} 3).induce ({0} : Set (ZMod 7))ᶜ) ≃g
      sigmaSum (fun _ : Fin 1 ↦ completeBipartiteGraph (Fin 3) (Fin 3))) ∧
      ((nTotalGraph (ZMod 7) {0} 3).induce ({0} : Set (ZMod 7))ᶜ).Connected := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hne : ringChar (ZMod 7) ≠ 2 := by rw [ringChar.eq (ZMod 7) 7]; decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have heven : Even ((Fintype.card (ZMod 7) - 1) / Nat.gcd 3 (Fintype.card (ZMod 7) - 1)) := by
    rw [hcard]; decide
  obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_iso_of_even (ZMod 7) hne (by omega : 1 ≤ 3) heven
  have hα :
      (Fintype.card (ZMod 7) - 1) / Nat.gcd 3 (Fintype.card (ZMod 7) - 1) / 2 = 1 := by
    rw [hcard]; decide
  have hd : Nat.gcd 3 (Fintype.card (ZMod 7) - 1) = 3 := by rw [hcard]; decide
  refine ⟨⟨e.trans (isoSigmaSumFinCast hα hd (fun k ↦ completeBipartiteGraph (Fin k) (Fin k)))⟩,
    (nTotalGraph_induce_compl_zero_connected_iff (ZMod 7) hne (by omega : 1 ≤ 3)).mpr
      (by rw [hcard]; decide)⟩

/-- Over `𝔽₉ = GaloisField 3 2` with `D = {0}`, the induced subgraph `5-TG(𝔽₉ \ {0})` is
isomorphic to four disjoint copies of `K_{1,1}`. -/
theorem nTotalGraph_induce_compl_zero_galoisField_three_two_five_iso :
    Nonempty (((nTotalGraph (GaloisField 3 2) {0} 5).induce ({0} : Set (GaloisField 3 2))ᶜ) ≃g
      sigmaSum (fun _ : Fin 4 ↦ completeBipartiteGraph (Fin 1) (Fin 1))) := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hne : ringChar (GaloisField 3 2) ≠ 2 := by rw [ringChar.eq (GaloisField 3 2) 3]; decide
  have hcard : Fintype.card (GaloisField 3 2) = 9 := card_galoisField 3 2 (by decide)
  have heven : Even ((Fintype.card (GaloisField 3 2) - 1) /
      Nat.gcd 5 (Fintype.card (GaloisField 3 2) - 1)) := by rw [hcard]; decide
  obtain ⟨e⟩ :=
    nTotalGraph_induce_compl_zero_iso_of_even (GaloisField 3 2) hne (by omega : 1 ≤ 5) heven
  have hα : (Fintype.card (GaloisField 3 2) - 1) /
      Nat.gcd 5 (Fintype.card (GaloisField 3 2) - 1) / 2 = 4 := by rw [hcard]; decide
  have hd : Nat.gcd 5 (Fintype.card (GaloisField 3 2) - 1) = 1 := by rw [hcard]; decide
  exact ⟨e.trans (isoSigmaSumFinCast hα hd (fun k ↦ completeBipartiteGraph (Fin k) (Fin k)))⟩

/-- In `5-TG(𝔽₉)` (`𝔽₉ = AdjoinRoot (X² + 1)` over `ZMod 3`, `x = AdjoinRoot.root (X² + 1)`),
`1, x, 2, 2 * x ≠ 0`, `¬ Adj 1 x`, `¬ Adj 2 (2 * x)`, `Adj 1 2`, and `Adj x (2 * x)`. -/
theorem nTotalGraph_induce_compl_zero_ff9_figure_discrepancy :
    let F := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))
    let x : F := AdjoinRoot.root (Polynomial.X ^ 2 + 1)
    ¬ (nTotalGraph F {0} 5).Adj 1 x ∧ ¬ (nTotalGraph F {0} 5).Adj 2 (2 * x) ∧
      (nTotalGraph F {0} 5).Adj 1 2 ∧ (nTotalGraph F {0} 5).Adj x (2 * x) ∧
      (1 : F) ≠ 0 ∧ x ≠ 0 ∧ (2 : F) ≠ 0 ∧ 2 * x ≠ 0 := by
  intro F x
  let f : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  have hlin : ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 → AdjoinRoot.of f a + AdjoinRoot.of f b * x ≠ 0 :=
    fun a b hab ↦ by
      let g := Polynomial.C a + Polynomial.C b * Polynomial.X
      have hg0 : g ≠ 0 := fun h ↦ hab.elim
        (fun ha ↦ ha (by simpa [g, Polynomial.coeff_C_mul_X] using congrArg (·.coeff 0) h))
        (fun hb ↦ hb (by simpa [g, Polynomial.coeff_C_mul_X] using congrArg (·.coeff 1) h))
      simpa [g, x, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using AdjoinRoot.mk_ne_zero_of_natDegree_lt
        (by simpa [f] using Polynomial.monic_X_pow_add_C (a := (1 : ZMod 3)) (by decide)) hg0
        (by rw [show f.natDegree = 2 from by simp [f], Order.lt_two_iff]
            exact Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_C a).trans_le
              (by decide)) ((Polynomial.natDegree_C_mul_le b _).trans Polynomial.natDegree_X_le))
  have h10 : (1 : F) ≠ 0 := by simpa using hlin 1 0 (Or.inl (by decide))
  have hx0 : x ≠ 0 := by simpa using hlin 0 1 (Or.inr (by decide))
  have h := AdjoinRoot.eval₂_root f
  have hx2 : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [f, x] using h)
  have hx5 : x ^ 5 = x := by rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, hx2]; ring
  have h3 : (3 : F) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of f) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  have h25 : (2 : F) ^ 5 = 2 := by rw [show (2 : F) ^ 5 = 3 * 10 + 2 by norm_num, h3]; ring
  refine ⟨fun ⟨_, h⟩ ↦ hlin 1 1 (Or.inl (by decide)) (by simpa [one_pow, hx5] using h),
    fun ⟨_, h⟩ ↦ hlin 2 2 (Or.inl (by decide)) (by simpa [mul_pow, h25, hx5, map_ofNat] using h),
    ⟨fun h ↦ h10 (by rw [show (1 : F) = 2 - 1 by norm_num, ← h, sub_self]),
      show (1 : F) ^ 5 + 2 ^ 5 = 0 from by rw [one_pow, h25, show (1 : F) + 2 = 3 by norm_num, h3]⟩,
    ⟨fun h ↦ hx0 (by rw [show x = 2 * x - x by ring, ← h, sub_self]), show x ^ 5 + (2 * x) ^ 5 = 0
      from by rw [mul_pow, h25, hx5, show x + 2 * x = 3 * x by ring, h3, zero_mul]⟩,
    h10, hx0, by simpa [map_ofNat] using hlin 2 0 (Or.inl (by decide)),
    by simpa [map_ofNat] using hlin 0 2 (Or.inr (by decide))⟩

/-- Over `ZMod 7` with `D = {0}`, `3-TG(ZMod 7 \ {0})` has extended diameter `2` and extended
girth `4`. -/
theorem nTotalGraph_induce_compl_zero_zmod_seven_three_ediam_egirth :
    ((nTotalGraph (ZMod 7) {0} 3).induce ({0} : Set (ZMod 7))ᶜ).ediam = 2 ∧
      ((nTotalGraph (ZMod 7) {0} 3).induce ({0} : Set (ZMod 7))ᶜ).egirth = 4 := by
  obtain ⟨⟨e⟩, _⟩ := nTotalGraph_induce_compl_zero_zmod_seven_three_iso
  exact ⟨by rw [iso_ediam_eq e, ediam_sigmaSum_of_unique]
            exact ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance),
    by rw [e.egirth_eq, egirth_sigmaSum, iInf_const]; exact egirth_completeBipartiteGraph_eq_four⟩

/-- Over `𝔽₉ = GaloisField 3 2` with `D = {0}`, `5-TG(𝔽₉ \ {0})` has extended diameter `⊤` (so in
particular `ediam ≠ 1`) and extended girth `⊤`. -/
theorem nTotalGraph_induce_compl_zero_galoisField_three_two_five_ediam_egirth :
    ((nTotalGraph (GaloisField 3 2) {0} 5).induce ({0} : Set (GaloisField 3 2))ᶜ).ediam = ⊤ ∧
      ((nTotalGraph (GaloisField 3 2) {0} 5).induce ({0} : Set (GaloisField 3 2))ᶜ).egirth = ⊤ ∧
      ((nTotalGraph (GaloisField 3 2) {0} 5).induce ({0} : Set (GaloisField 3 2))ᶜ).ediam ≠ 1 := by
  obtain ⟨e⟩ := nTotalGraph_induce_compl_zero_galoisField_three_two_five_iso
  have hdiam :
      ((nTotalGraph (GaloisField 3 2) {0} 5).induce ({0} : Set (GaloisField 3 2))ᶜ).ediam = ⊤ := by
    rw [iso_ediam_eq e]
    exact ediam_sigmaSum_eq_top (fun _ : Fin 4 ↦ completeBipartiteGraph (Fin 1) (Fin 1))
  exact ⟨hdiam, by rw [e.egirth_eq, egirth_sigmaSum, iInf_const]
                   exact egirth_completeBipartiteGraph_eq_top (Or.inl inferInstance),
    by rw [hdiam]; decide⟩

/-- Over `𝔽₄ = GaloisField 2 2` with `D = {0}`, `5-TG(𝔽₄ \ {0})` has extended diameter `⊤` and
extended girth `⊤`. -/
theorem nTotalGraph_induce_compl_zero_galoisField_two_two_five_ediam_egirth :
    ((nTotalGraph (GaloisField 2 2) {0} 5).induce ({0} : Set (GaloisField 2 2))ᶜ).ediam = ⊤ ∧
      ((nTotalGraph (GaloisField 2 2) {0} 5).induce ({0} : Set (GaloisField 2 2))ᶜ).egirth = ⊤ := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := card_galoisField 2 2 (by decide)
  have hbot := nTotalGraph_induce_compl_zero_galoisField_two_two_five_eq_bot
  obtain ⟨x, hx⟩ : ∃ x : GaloisField 2 2, x ∉ ({0, 1} : Finset (GaloisField 2 2)) := by
    by_contra! hall
    have hle : Fintype.card (GaloisField 2 2) ≤ 2 := by
      rw [← Finset.card_univ, ← Finset.eq_univ_iff_forall.mpr hall]; exact Finset.card_le_two
    omega
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  have hx1 : x ≠ 1 := fun h ↦ hx (by simp [h])
  let U : Set (GaloisField 2 2) := ({0} : Set (GaloisField 2 2))ᶜ
  have hntriv : Nontrivial U :=
    ⟨⟨⟨1, one_ne_zero⟩, ⟨x, hx0⟩, fun h ↦ hx1 (congrArg Subtype.val h).symm⟩⟩
  exact ⟨by rw [hbot, ediam_bot], by rw [hbot, egirth_bot]⟩

end FiniteFieldExamples

/-! ### 2. Integral-Domain and Product Examples -/

section IntegralDomainAndProductExamples

/-- Local `Fact (Nat.Prime 5)` instance enabling `GaloisField 5 2` in this section without
exporting a global instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma two_ideal_union_eq {R : Type*} [Semiring R] (P₀ P₁ : Ideal R) :
    (⋃ j : Fin 2, ((if j = 0 then P₀ else P₁ : Ideal R) : Set R)) = (P₀ : Set R) ∪ P₁ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union, SetLike.mem_coe]
  exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact Or.inl hj; exact Or.inr hj],
    fun h ↦ by rcases h with h0 | h1 <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩]⟩

private lemma nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_pow_eq_neg_one
    {R : Type*} [CommRing R] (P₀ P₁ : Ideal R) (hP₀ : P₀.IsPrime) (hP₁ : P₁.IsPrime)
    (hcop : IsCoprime P₀ P₁) {n : ℕ} (hn : 1 ≤ n) (hu : ∃ u : R, u ^ n = -1) :
    (nTotalGraph R ((P₀ : Set R) ∪ P₁) n).Connected ∧
      (nTotalGraph R ((P₀ : Set R) ∪ P₁) n).ediam = 2 := by
  let P : Fin 2 → Ideal R := fun j ↦ if j = 0 then P₀ else P₁
  have hP : ∀ j, (P j).IsPrime := fun j ↦ by fin_cases j <;> [exact hP₀; exact hP₁]
  have hres := nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one
    P hP hn hu ⟨0, 1, by decide, hcop⟩
  rwa [two_ideal_union_eq] at hres

private lemma nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_odd
    {R : Type*} [CommRing R] (P₀ P₁ : Ideal R) (hP₀ : P₀.IsPrime) (hP₁ : P₁.IsPrime)
    (hcop : IsCoprime P₀ P₁) {n : ℕ} (hn : Odd n) :
    (nTotalGraph R ((P₀ : Set R) ∪ P₁) n).Connected ∧
      (nTotalGraph R ((P₀ : Set R) ∪ P₁) n).ediam = 2 :=
  nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_pow_eq_neg_one
    P₀ P₁ hP₀ hP₁ hcop (by obtain ⟨k, rfl⟩ := hn; omega) ⟨-1, hn.neg_one_pow⟩

private lemma prod_ideal_union_eq {A B : Type*} [CommRing A] [CommRing B]
    (P₀ : Ideal A) (P₁ : Ideal B) :
    ((Ideal.comap (RingHom.fst A B) P₀ : Ideal (A × B)) : Set (A × B)) ∪
        (Ideal.comap (RingHom.snd A B) P₁ : Ideal (A × B)) =
      ((P₀ : Set A) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P₁ : Set B)) := by ext x; simp

private lemma nTotalGraph_prod_connected_and_ediam_eq_two_of_pow_eq_neg_one
    {A B : Type*} [CommRing A] [CommRing B] (P₀ : Ideal A) (P₁ : Ideal B)
    (hP₀ : P₀.IsPrime) (hP₁ : P₁.IsPrime) {n : ℕ} (hn : 1 ≤ n)
    (hu : ∃ u : A × B, u ^ n = -1) :
    (nTotalGraph (A × B) (((P₀ : Set A) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P₁ : Set B))) n).Connected ∧
      (nTotalGraph (A × B) (((P₀ : Set A) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P₁ : Set B))) n).ediam =
        2 := by
  let Q₀ : Ideal (A × B) := Ideal.comap (RingHom.fst A B) P₀
  let Q₁ : Ideal (A × B) := Ideal.comap (RingHom.snd A B) P₁
  have hcop : IsCoprime Q₀ Q₁ := Ideal.isCoprime_iff_exists.mpr
    ⟨(0, 1), by simp [Q₀, Ideal.mem_comap], (1, 0), by simp [Q₁, Ideal.mem_comap], by ext <;> simp⟩
  have hres := nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_pow_eq_neg_one
    Q₀ Q₁ (hP₀.comap _) (hP₁.comap _) hcop hn hu
  rwa [prod_ideal_union_eq] at hres

private lemma nTotalGraph_prod_connected_and_ediam_eq_two_of_odd
    {A B : Type*} [CommRing A] [CommRing B] (P₀ : Ideal A) (P₁ : Ideal B)
    (hP₀ : P₀.IsPrime) (hP₁ : P₁.IsPrime) {n : ℕ} (hn : Odd n) :
    (nTotalGraph (A × B) (((P₀ : Set A) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P₁ : Set B))) n).Connected ∧
      (nTotalGraph (A × B) (((P₀ : Set A) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P₁ : Set B))) n).ediam =
        2 :=
  nTotalGraph_prod_connected_and_ediam_eq_two_of_pow_eq_neg_one
    P₀ P₁ hP₀ hP₁ (by obtain ⟨k, rfl⟩ := hn; omega) ⟨-1, hn.neg_one_pow⟩

private lemma int_span_prime_isPrime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

private lemma ideal_span_int_prime_X_eq_ker (q : ℕ) [Fact q.Prime] :
    Ideal.span {(q : Polynomial ℤ), Polynomial.X} =
      RingHom.ker (Polynomial.eval₂RingHom (Int.castRingHom (ZMod q)) 0) := by
  let φ := Polynomial.eval₂RingHom (Int.castRingHom (ZMod q)) (0 : ZMod q)
  refine le_antisymm ?_ fun p hp ↦ ?_
  · rw [Ideal.span_le]; intro f hf; rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · change φ (q : Polynomial ℤ) = 0; rw [map_natCast, CharP.cast_eq_zero]
    · rw [Set.mem_singleton_iff] at hf; subst hf
      change φ Polynomial.X = 0; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  · rw [RingHom.mem_ker] at hp
    have hcoeff : ((p.coeff 0 : ℤ) : ZMod q) = 0 := by
      simpa [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C] using
        (congrArg φ (Polynomial.divX_mul_X_add p)).trans hp
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
    let I : Ideal (Polynomial ℤ) := Ideal.span {(q : Polynomial ℤ), Polynomial.X}
    have hq_mem : Polynomial.C (p.coeff 0) ∈ I := by
      rw [hk, map_mul,
        map_natCast]; exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
    have hX_mem : Polynomial.divX p * Polynomial.X ∈ I :=
      I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa only [Polynomial.divX_mul_X_add] using I.add_mem hX_mem hq_mem

private lemma egirth_induce_zmod_two_prod_three_compl (n : ℕ) :
    ((nTotalGraph (ZMod 2 × ZMod 3)
      ((({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))) n).induce
      ((({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3))))ᶜ).egirth =
      ⊤ := by
  classical
  let D : Set (ZMod 2 × ZMod 3) :=
    (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
  have hmem : ∀ x : ZMod 2 × ZMod 3, x ∈ Dᶜ → x = (1, 1) ∨ x = (1, 2) := by
    rintro ⟨a, b⟩ h
    have ha : a ≠ 0 := fun ha0 ↦ h (Or.inl ⟨ha0, Set.mem_univ _⟩)
    have hb : b ≠ 0 := fun hb0 ↦ h (Or.inr ⟨Set.mem_univ _, hb0⟩)
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact Or.inl rfl | exact Or.inr rfl
  have hcard : Fintype.card ↑Dᶜ ≤ 2 := by
    have hinj : Function.Injective (fun x : ↑Dᶜ ↦ decide (x.1.2 = 1)) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl <;> simp_all
    exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
  have htop : (completeGraph ↑Dᶜ).egirth = ⊤ := egirth_completeGraph_of_card_le_two hcard
  rw [completeGraph_eq_top] at htop; exact top_le_iff.mp (htop.symm.trans_le (egirth_anti le_top))

/-- For distinct primes `p₁, p₂` and odd `n`, `n-TG(ℤ)` over `p₁ℤ ∪ p₂ℤ` is connected with
extended diameter `2`. -/
theorem nTotalGraph_int_two_primes_connected_and_ediam_eq_two {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) {n : ℕ} (hn : Odd n) :
    (nTotalGraph ℤ ((Ideal.span {(p₁ : ℤ)} : Set ℤ) ∪ Ideal.span {(p₂ : ℤ)}) n).Connected ∧
      (nTotalGraph ℤ ((Ideal.span {(p₁ : ℤ)} : Set ℤ) ∪ Ideal.span {(p₂ : ℤ)}) n).ediam = 2 := by
  have hcop_nat : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hbez := Nat.gcd_eq_gcd_ab p₁ p₂; rw [hcop_nat.gcd_eq_one, Nat.cast_one] at hbez
  have hcop : IsCoprime (Ideal.span {(p₁ : ℤ)}) (Ideal.span {(p₂ : ℤ)}) :=
    Ideal.isCoprime_iff_exists.mpr
      ⟨(p₁ : ℤ) * Nat.gcdA p₁ p₂, Ideal.mem_span_singleton.mpr ⟨Nat.gcdA p₁ p₂, rfl⟩,
        (p₂ : ℤ) * Nat.gcdB p₁ p₂, Ideal.mem_span_singleton.mpr ⟨Nat.gcdB p₁ p₂, rfl⟩, hbez.symm⟩
  exact nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_odd
    (Ideal.span {(p₁ : ℤ)}) (Ideal.span {(p₂ : ℤ)})
    (int_span_prime_isPrime hp₁) (int_span_prime_isPrime hp₂) hcop hn

/-- Over `ℤ[X, Y] = MvPolynomial (Fin 2) ℤ` with `D = (X) ∪ (Y)`, the graph `n-TG(ℤ[X, Y])` is
disconnected for every `n ≥ 1`. -/
theorem not_connected_nTotalGraph_mvPolynomial_two_int {n : ℕ} (hn : 1 ≤ n) :
    ¬ (nTotalGraph (MvPolynomial (Fin 2) ℤ)
        ((Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)} :
            Set (MvPolynomial (Fin 2) ℤ)) ∪
          (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)} :
            Set (MvPolynomial (Fin 2) ℤ))) n).Connected := by
  let R := MvPolynomial (Fin 2) ℤ
  let P : Fin 2 → Ideal R := fun j ↦
    if j = 0 then Ideal.span {MvPolynomial.X 0} else Ideal.span {MvPolynomial.X 1}
  have hUnion : (⋃ j, (P j : Set R)) =
      (Ideal.span {(MvPolynomial.X 0 : R)} : Set R) ∪ Ideal.span {(MvPolynomial.X 1 : R)} :=
    two_ideal_union_eq (Ideal.span {MvPolynomial.X 0}) (Ideal.span {MvPolynomial.X 1})
  intro hconn; rw [← hUnion] at hconn
  obtain ⟨m, x, hxD, hxsum⟩ := idealUnion_sum_one_of_connected P hn hconn
  have heval : ∀ r : Fin m, MvPolynomial.eval (0 : Fin 2 → ℤ) (x r) = 0 := fun r ↦ by
    rcases (hUnion ▸ hxD r) with h0 | h0 <;>
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h0 <;>
      obtain ⟨q, hq⟩ := h0 <;> rw [hq, map_mul, MvPolynomial.eval_X] <;> simp
  have h10 : MvPolynomial.eval (0 : Fin 2 → ℤ) (∑ r, x r) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun r _ ↦ heval r
  rw [hxsum, map_one] at h10; exact one_ne_zero h10

/-- Over `ℤ[X]` with `P₀ = (2, X)`, `P₁ = (3, X)`, `D = P₀ ∪ P₁`, and odd `n`: both ideals are
prime and incomparable, `n-TG(ℤ[X])` is connected with extended diameter `2` (and hence `≠ 3`),
and the complement induced subgraph has extended diameter at least `1`. -/
theorem nTotalGraph_polynomial_int_two_three_X_ediam_eq_two {n : ℕ} (hn : Odd n) :
    let P₀ : Ideal (Polynomial ℤ) := Ideal.span {2, Polynomial.X}
    let P₁ : Ideal (Polynomial ℤ) := Ideal.span {3, Polynomial.X}
    let D : Set (Polynomial ℤ) := (P₀ : Set (Polynomial ℤ)) ∪ P₁
    P₀.IsPrime ∧ P₁.IsPrime ∧ ¬ P₀ ≤ P₁ ∧ ¬ P₁ ≤ P₀ ∧
      (nTotalGraph (Polynomial ℤ) D n).Connected ∧ (nTotalGraph (Polynomial ℤ) D n).ediam = 2 ∧
      (nTotalGraph (Polynomial ℤ) D n).ediam ≠ 3 ∧
      1 ≤ ((nTotalGraph (Polynomial ℤ) D n).induce Dᶜ).ediam := by
  intro P₀ P₁ D
  have hP0_eq : P₀ = RingHom.ker (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 0) :=
    by simpa [P₀] using ideal_span_int_prime_X_eq_ker 2
  have hP1_eq : P₁ = RingHom.ker (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 3)) 0) :=
    by simpa [P₁] using ideal_span_int_prime_X_eq_ker 3
  have hP0 : P₀.IsPrime := hP0_eq ▸ RingHom.ker_isPrime _
  have hP1 : P₁.IsPrime := hP1_eq ▸ RingHom.ker_isPrime _
  have hnot01 : ¬ P₀ ≤ P₁ := fun h ↦ by
    have h2 : (2 : Polynomial ℤ) ∈ P₁ := h (Ideal.subset_span (Set.mem_insert _ _))
    rw [hP1_eq, RingHom.mem_ker, map_ofNat] at h2; exact absurd h2 (by decide)
  have hnot10 : ¬ P₁ ≤ P₀ := fun h ↦ by
    have h3 : (3 : Polynomial ℤ) ∈ P₀ := h (Ideal.subset_span (Set.mem_insert _ _))
    rw [hP0_eq, RingHom.mem_ker, map_ofNat] at h3; exact absurd h3 (by decide)
  have hcop : IsCoprime P₀ P₁ := Ideal.isCoprime_iff_exists.mpr
    ⟨-2, P₀.neg_mem (Ideal.subset_span (Set.mem_insert _ _)),
      3, Ideal.subset_span (Set.mem_insert _ _), by norm_num⟩
  obtain ⟨hconn, hdiam⟩ :=
    nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_odd P₀ P₁ hP0 hP1 hcop hn
  have hnot_D : ∀ c : ℤ, ((c : ZMod 2) ≠ 0) → ((c : ZMod 3) ≠ 0) →
      (Polynomial.C c : Polynomial ℤ) ∈ Dᶜ := fun c hc2 hc3 ↦ by
    rintro (h0 | h1)
    · rw [SetLike.mem_coe, hP0_eq, RingHom.mem_ker, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at h0; exact hc2 (by simpa using h0)
    · rw [SetLike.mem_coe, hP1_eq, RingHom.mem_ker, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at h1; exact hc3 (by simpa using h1)
  have h15_ne : (⟨(1 : Polynomial ℤ), hnot_D 1 (by decide) (by decide)⟩ : ↑Dᶜ) ≠
      ⟨(5 : Polynomial ℤ), hnot_D 5 (by decide) (by decide)⟩ := fun h ↦ by
    have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) (congrArg Subtype.val h); norm_num at h0
  have hcdiam : 1 ≤ ((nTotalGraph (Polynomial ℤ) D n).induce Dᶜ).ediam := by
    by_contra! hlt
    exact h15_ne (@Subsingleton.elim ↑Dᶜ
      (ediam_eq_zero_iff_subsingleton.mp (Order.lt_one_iff.mp hlt)) _ _)
  exact ⟨hP0, hP1, hnot01, hnot10, hconn, hdiam, by rw [hdiam]; decide, hcdiam⟩

/-- Over `(ZMod 5)[X]` with `D = (X) ∪ (X - 1)` and odd `n`, `n-TG((ZMod 5)[X])` is connected with
extended diameter `2`. -/
theorem nTotalGraph_polynomial_zmod_five_connected_and_ediam_eq_two {n : ℕ} (hn : Odd n) :
    (nTotalGraph (Polynomial (ZMod 5))
      ((Ideal.span {(Polynomial.X : Polynomial (ZMod 5))} : Set (Polynomial (ZMod 5))) ∪
        (Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) - 1} :
          Set (Polynomial (ZMod 5)))) n).Connected ∧
      (nTotalGraph (Polynomial (ZMod 5))
        ((Ideal.span {(Polynomial.X : Polynomial (ZMod 5))} : Set (Polynomial (ZMod 5))) ∪
          (Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) - 1} :
            Set (Polynomial (ZMod 5)))) n).ediam = 2 := by
  let P₀ : Ideal (Polynomial (ZMod 5)) := Ideal.span {Polynomial.X}
  let P₁ : Ideal (Polynomial (ZMod 5)) := Ideal.span {Polynomial.X - 1}
  have hker0 : P₀ = RingHom.ker (Polynomial.evalRingHom (0 : ZMod 5)) := by
    ext p; rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hker1 : P₁ = RingHom.ker (Polynomial.evalRingHom (1 : ZMod 5)) := by
    ext p; rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      show Polynomial.X - (1 : Polynomial (ZMod 5)) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hcop : IsCoprime P₀ P₁ := Ideal.isCoprime_iff_exists.mpr
    ⟨Polynomial.X, Ideal.subset_span rfl, -(Polynomial.X - 1),
      P₁.neg_mem (Ideal.subset_span rfl), by ring⟩
  exact nTotalGraph_two_ideal_connected_and_ediam_eq_two_of_odd
    P₀ P₁ (hker0 ▸ RingHom.ker_isPrime _) (hker1 ▸ RingHom.ker_isPrime _) hcop hn

/-- Over `ZMod 2 × ZMod 2` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `3-TG(R)` is
connected with extended diameter `2`, and `(0, 0) - (1, 0) - (1, 1) - (0, 1) - (0, 0)` forms a
4-cycle. -/
theorem nTotalGraph_zmod_two_prod_two_three_connected_and_ediam_eq_two :
    let D : Set (ZMod 2 × ZMod 2) :=
      (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 2)))
    (nTotalGraph (ZMod 2 × ZMod 2) D 3).Connected ∧
      (nTotalGraph (ZMod 2 × ZMod 2) D 3).ediam = 2 ∧
      ∃ w : (nTotalGraph (ZMod 2 × ZMod 2) D 3).Walk (0, 0) (0, 0),
        w.IsCycle ∧ w.support = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)] := by
  intro D
  obtain ⟨hconn, hdiam⟩ := nTotalGraph_prod_connected_and_ediam_eq_two_of_odd
    (⊥ : Ideal (ZMod 2)) (⊥ : Ideal (ZMod 2)) Ideal.isPrime_bot Ideal.isPrime_bot
    (by decide : Odd 3)
  let G := nTotalGraph (ZMod 2 × ZMod 2) D 3
  have hab : G.Adj (0, 0) (1, 0) := (nTotalGraph_adj _ _ _).mpr
    ⟨by decide, Or.inr ⟨Set.mem_univ _, show (0 : ZMod 2) ^ 3 + 0 ^ 3 = 0 from by decide⟩⟩
  have hbc : G.Adj (1, 0) (1, 1) := (nTotalGraph_adj _ _ _).mpr
    ⟨by decide, Or.inl ⟨show (1 : ZMod 2) ^ 3 + 1 ^ 3 = 0 from by decide, Set.mem_univ _⟩⟩
  have hcd : G.Adj (1, 1) (0, 1) := (nTotalGraph_adj _ _ _).mpr
    ⟨by decide, Or.inr ⟨Set.mem_univ _, show (1 : ZMod 2) ^ 3 + 1 ^ 3 = 0 from by decide⟩⟩
  have hda : G.Adj (0, 1) (0, 0) := (nTotalGraph_adj _ _ _).mpr
    ⟨by decide, Or.inl ⟨show (0 : ZMod 2) ^ 3 + 0 ^ 3 = 0 from by decide, Set.mem_univ _⟩⟩
  refine ⟨by simpa using hconn, by simpa using hdiam,
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil))),
    isCycle_of_four hab hbc hcd hda (by decide) (by decide), rfl⟩

/-- Over `ZMod 2 × ZMod 3` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `2-TG(R)` is
connected. -/
theorem nTotalGraph_zmod_two_prod_three_two_connected :
    (nTotalGraph (ZMod 2 × ZMod 3)
      ((({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))) 2).Connected := by
  let D : Set (ZMod 2 × ZMod 3) :=
    (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
  let G := nTotalGraph (ZMod 2 × ZMod 3) D 2
  have hadj0 : ∀ v : ZMod 2 × ZMod 3, v ∈ D → v ≠ (0, 0) → G.Adj (0, 0) v := by
    rintro ⟨a, b⟩ hv hne; rw [nTotalGraph_adj]; refine ⟨hne.symm, ?_⟩
    rcases hv with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨show (0 : ZMod 2) ^ 2 + 0 ^ 2 = 0 from by decide, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, show (0 : ZMod 3) ^ 2 + 0 ^ 2 = 0 from by decide⟩
  have h10 : G.Adj (0, 0) (1, 0) := hadj0 (1, 0) (Or.inr ⟨Set.mem_univ _, rfl⟩) (by decide)
  have h1 : ∀ b : ZMod 3, b ≠ 0 → G.Adj (1, 0) (1, b) := fun b hb ↦ (nTotalGraph_adj _ _ _).mpr
    ⟨fun h ↦ hb (congrArg Prod.snd h).symm,
      Or.inl ⟨show (1 : ZMod 2) ^ 2 + 1 ^ 2 = 0 from by decide, Set.mem_univ _⟩⟩
  rw [connected_iff_exists_forall_reachable]; refine ⟨(0, 0), fun ⟨a, b⟩ ↦ ?_⟩
  fin_cases a <;> fin_cases b
  · exact Reachable.rfl
  · exact (hadj0 (0, 1) (Or.inl ⟨rfl, Set.mem_univ _⟩) (by decide)).reachable
  · exact (hadj0 (0, 2) (Or.inl ⟨rfl, Set.mem_univ _⟩) (by decide)).reachable
  · exact h10.reachable
  · exact h10.reachable.trans (h1 1 (by decide)).reachable
  · exact h10.reachable.trans (h1 2 (by decide)).reachable

/-- In `2-TG(ZMod 2 × ZMod 3)` (`D = ({0} × Set.univ) ∪ (Set.univ × {0})`), `(0, 1) ≁ (1, 1)`
and `(0, 2) ≁ (1, 2)`, whereas `(0, 0) ~ (0, 2)` and `(1, 0) ~ (1, 2)`. -/
theorem nTotalGraph_zmod_two_prod_three_two_figure_discrepancy :
    let D : Set (ZMod 2 × ZMod 3) :=
      (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
    let G := nTotalGraph (ZMod 2 × ZMod 3) D 2
    ¬ G.Adj (0, 1) (1, 1) ∧ ¬ G.Adj (0, 2) (1, 2) ∧ G.Adj (0, 0) (0, 2) ∧ G.Adj (1, 0) (1, 2) := by
  intro D G
  have hnot : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 ≠ 0 → ¬ G.Adj (0, a) (1, b) := fun a b hne ⟨_, h⟩ ↦
    h.elim (fun ⟨h1, _⟩ ↦ absurd h1 (show (0 : ZMod 2) ^ 2 + 1 ^ 2 ≠ 0 from by decide)) (hne ·.2)
  exact ⟨hnot 1 1 (by decide), hnot 2 2 (by decide),
    (nTotalGraph_adj _ _ _).mpr ⟨by decide, Or.inl ⟨by decide, Set.mem_univ _⟩⟩,
    (nTotalGraph_adj _ _ _).mpr ⟨by decide, Or.inl ⟨by decide, Set.mem_univ _⟩⟩⟩

/-- Over `ZMod 3 × ZMod 7` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`: `D` is not an ideal,
no edge of `2-TG(R)` crosses between `D` and `R \ D`, and `2-TG(R)` is disconnected. -/
theorem not_connected_nTotalGraph_zmod_three_prod_seven_two :
    let D : Set (ZMod 3 × ZMod 7) :=
      (({0} : Set (ZMod 3)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 7)))
    ¬ (nTotalGraph (ZMod 3 × ZMod 7) D 2).Connected ∧
      (∀ x ∈ D, ∀ y ∉ D, ¬ (nTotalGraph (ZMod 3 × ZMod 7) D 2).Adj x y) ∧
      ¬ ∃ I : Ideal (ZMod 3 × ZMod 7), (I : Set (ZMod 3 × ZMod 7)) = D := by
  intro D
  have hno3 : ∀ a b : ZMod 3, b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0 := by decide
  have hno7 : ∀ a b : ZMod 7, b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0 := by decide
  have hno_cross : ∀ x ∈ D, ∀ y ∉ D, ¬ (nTotalGraph (ZMod 3 × ZMod 7) D 2).Adj x y := by
    rintro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ hy hadj
    have hy' : y₁ ≠ 0 ∧ y₂ ≠ 0 := by simpa [D] using hy
    rw [nTotalGraph_adj] at hadj
    rcases hadj.2 with ⟨hx1, _⟩ | ⟨_, hx2⟩
    · exact hno3 x₁ y₁ hy'.1 (by simpa using hx1)
    · exact hno7 x₂ y₂ hy'.2 (by simpa using hx2)
  have hwalk_mem : ∀ {x y : ZMod 3 × ZMod 7},
      (nTotalGraph (ZMod 3 × ZMod 7) D 2).Walk x y → x ∈ D → y ∈ D := fun w ↦ by
    induction w with
    | nil => exact fun hx ↦ hx
    | @cons _ z _ hadj _ ih =>
      exact fun hx ↦ ih (not_not.mp fun hnz ↦ hno_cross _ hx _ hnz hadj)
  have hnconn : ¬ (nTotalGraph (ZMod 3 × ZMod 7) D 2).Connected := fun hc ↦ by
    obtain ⟨w⟩ := hc (0, 0) (1, 1)
    rcases hwalk_mem w (Or.inl ⟨rfl, Set.mem_univ _⟩) with ⟨h1, _⟩ | ⟨_, h1⟩ <;>
      exact absurd h1 (by decide)
  refine ⟨hnconn, hno_cross, ?_⟩
  rintro ⟨I, hI⟩
  have h10 : ((1 : ZMod 3), (0 : ZMod 7)) ∈ I := by rw [← SetLike.mem_coe, hI]; right; simp
  have h01 : ((0 : ZMod 3), (1 : ZMod 7)) ∈ I := by rw [← SetLike.mem_coe, hI]; left; simp
  have h11 : ((1 : ZMod 3), (1 : ZMod 7)) ∈ D := by
    rw [← hI, SetLike.mem_coe]; simpa using I.add_mem h10 h01
  rcases h11 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact absurd h1 (by decide)

/-- Over `𝔽₉ × 𝔽₂₅ = GaloisField 3 2 × GaloisField 5 2` with
`D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `2-TG(R)` is connected with extended diameter `2`. -/
theorem nTotalGraph_galoisField_three_two_prod_five_two_connected :
    let D : Set (GaloisField 3 2 × GaloisField 5 2) :=
      (({0} : Set (GaloisField 3 2)) ×ˢ Set.univ) ∪
        (Set.univ ×ˢ ({0} : Set (GaloisField 5 2)))
    (nTotalGraph (GaloisField 3 2 × GaloisField 5 2) D 2).Connected ∧
      (nTotalGraph (GaloisField 3 2 × GaloisField 5 2) D 2).ediam = 2 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  have hord : orderOf g = 8 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg,
    Nat.card_units, GaloisField.card 3 2 (by decide)]; decide
  have hg4_ne : g ^ 4 ≠ 1 := fun h1 ↦ by
    have : 8 ∣ 4 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1; omega
  have hg4_sq : ((g ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2 = 1 := by
    simpa using congrArg Units.val (by
      rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hord, pow_orderOf_eq_one] : (g ^ 4) ^ 2 = 1)
  have hu3 : ((g ^ 2 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2 = -1 := by
    have hneg := (sq_eq_one_iff.mp hg4_sq).resolve_left fun h1 ↦ hg4_ne (Units.ext h1)
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 2 * 2 = 4 from rfl, hneg]
  have hu5 : (2 : GaloisField 5 2) ^ 2 = -1 := by
    have h5 : (5 : GaloisField 5 2) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 5 2) 5
    rw [show (2 : GaloisField 5 2) ^ 2 = (5 : GaloisField 5 2) - 1 by norm_num, h5, zero_sub]
  have hu : (((g ^ 2 : (GaloisField 3 2)ˣ) : GaloisField 3 2), (2 : GaloisField 5 2)) ^ 2 = -1 :=
    by ext <;> [exact hu3; exact hu5]
  simpa using nTotalGraph_prod_connected_and_ediam_eq_two_of_pow_eq_neg_one
    (⊥ : Ideal (GaloisField 3 2)) (⊥ : Ideal (GaloisField 5 2))
    Ideal.isPrime_bot Ideal.isPrime_bot (by omega : 1 ≤ 2) ⟨_, hu⟩

/-- Over `ZMod 5 × ZMod 5` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `4-TG(R)` is
disconnected, and for every `n ≥ 1`, `n-TG(R)` is connected iff `¬ 4 ∣ n`. -/
theorem nTotalGraph_zmod_five_prod_five_connected_iff :
    let D : Set (ZMod 5 × ZMod 5) :=
      (({0} : Set (ZMod 5)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 5)))
    ¬ (nTotalGraph (ZMod 5 × ZMod 5) D 4).Connected ∧
      ∀ n : ℕ, 1 ≤ n → ((nTotalGraph (ZMod 5 × ZMod 5) D n).Connected ↔ ¬ 4 ∣ n) := by
  intro D
  have hpow4 : ∀ x : ZMod 5, x ^ 4 = 0 ∨ x ^ 4 = 1 := by decide
  have hiff : ∀ n : ℕ, 1 ≤ n → ((nTotalGraph (ZMod 5 × ZMod 5) D n).Connected ↔ ¬ 4 ∣ n) := by
    intro n hn; constructor
    · rintro hconn ⟨k, hk⟩; subst hk; have hk0 : k ≠ 0 := by omega
      have h1ne0 : ∀ z : ZMod 5, (1 : ZMod 5) + z ^ (4 * k) ≠ 0 := fun z ↦ by
        rw [pow_mul]; rcases hpow4 z with h0 | h1
        · rw [h0, zero_pow hk0, add_zero]; decide
        · rw [h1, one_pow]; decide
      obtain ⟨w⟩ := hconn (1, 1) (0, 0); cases w with
      | @cons _ y _ hadj _ =>
        rw [nTotalGraph_adj] at hadj; rcases hadj.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1ne0 y.1 (by simpa using h1)
        · exact h1ne0 y.2 (by simpa using h2)
    · intro hndvd
      have h2pow : ∀ m : ℕ, (2 : ZMod 5) ^ (4 * m + 2) = -1 := fun m ↦ by
        rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 from by decide, one_pow, one_mul]; decide
      by_cases hmod2 : n % 4 = 2
      · have hu : ((2 : ZMod 5), (2 : ZMod 5)) ^ n = -1 := by
          rw [show n = 4 * (n / 4) + 2 by omega]; ext <;> exact h2pow (n / 4)
        simpa [D] using (nTotalGraph_prod_connected_and_ediam_eq_two_of_pow_eq_neg_one
          (⊥ : Ideal (ZMod 5)) (⊥ : Ideal (ZMod 5)) Ideal.isPrime_bot Ideal.isPrime_bot
          hn ⟨_, hu⟩).1
      · simpa [D] using (nTotalGraph_prod_connected_and_ediam_eq_two_of_odd
          (⊥ : Ideal (ZMod 5)) (⊥ : Ideal (ZMod 5)) Ideal.isPrime_bot Ideal.isPrime_bot
          (Nat.odd_iff.mpr (by omega))).1
  exact ⟨(hiff 4 (by omega)).not.mpr (by decide), hiff⟩

/-- Over `ZMod 7 × ℤ` with `D = ({0} × Set.univ) ∪ (Set.univ × 3ℤ)`, `3-TG(R)` is connected
whereas `2-TG(R)` is disconnected. -/
theorem nTotalGraph_zmod_seven_prod_int_three_and_two :
    let D : Set (ZMod 7 × ℤ) :=
      (({0} : Set (ZMod 7)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Ideal.span {(3 : ℤ)} : Set ℤ))
    (nTotalGraph (ZMod 7 × ℤ) D 3).Connected ∧ ¬ (nTotalGraph (ZMod 7 × ℤ) D 2).Connected := by
  have hno7 : ∀ z : ZMod 7, (1 : ZMod 7) ^ 2 + z ^ 2 ≠ 0 := by decide
  have hno3 : ∀ z : ZMod 3, (1 : ZMod 3) ^ 2 + z ^ 2 ≠ 0 := by decide
  intro D
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hconn3 : (nTotalGraph (ZMod 7 × ℤ) D 3).Connected := by
    simpa [D] using (nTotalGraph_prod_connected_and_ediam_eq_two_of_odd (⊥ : Ideal (ZMod 7))
      (Ideal.span {(3 : ℤ)}) Ideal.isPrime_bot (int_span_prime_isPrime (by decide))
      (by decide : Odd 3)).1
  have hnconn2 : ¬ (nTotalGraph (ZMod 7 × ℤ) D 2).Connected := fun hconn ↦ by
    obtain ⟨w⟩ := hconn (1, 1) (0, 0); cases w with
    | @cons _ y _ hadj _ =>
      rw [nTotalGraph_adj] at hadj; rcases hadj.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hno7 y.1 (by simpa using h1)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h2
        have hz : ((1 : ℤ) ^ 2 + y.2 ^ 2 : ZMod 3) = 0 := by
          rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using h2
        exact hno3 (y.2 : ZMod 3) (by simpa using hz)
  exact ⟨hconn3, hnconn2⟩

/-- Over `𝔽₉ × ℤ[X]` with `D = ({0} × Set.univ) ∪ (Set.univ × P)` for any prime ideal `P` of
`ℤ[X]`, `n-TG(R)` is connected for every odd `n`. -/
theorem nTotalGraph_galoisField_three_two_prod_poly_int_connected
    (P : Ideal (Polynomial ℤ)) (hP : P.IsPrime) {n : ℕ} (hn : Odd n) :
    (nTotalGraph (GaloisField 3 2 × Polynomial ℤ)
      ((({0} : Set (GaloisField 3 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (P : Set (Polynomial ℤ))))
      n).Connected :=
  (nTotalGraph_prod_connected_and_ediam_eq_two_of_odd
    (⊥ : Ideal (GaloisField 3 2)) P Ideal.isPrime_bot hP hn).1

/-- Over `ZMod 2 × ZMod 3` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `2-TG(D)` has extended
girth `3`, while `(1, 0)` and `(0, 2)` are not adjacent in `2-TG(R)`. -/
theorem nTotalGraph_induce_mem_zmod_two_prod_three_two_egirth :
    let D : Set (ZMod 2 × ZMod 3) :=
      (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
    ((nTotalGraph (ZMod 2 × ZMod 3) D 2).induce D).egirth = 3 ∧
      ¬ (nTotalGraph (ZMod 2 × ZMod 3) D 2).Adj (1, 0) (0, 2) := by
  intro D
  let H := (nTotalGraph (ZMod 2 × ZMod 3) D 2).induce D
  have hD : ∀ b : ZMod 3, ((0 : ZMod 2), b) ∈ D := fun _ ↦ Or.inl ⟨rfl, Set.mem_univ _⟩
  have hadj : ∀ {a b : ZMod 3}, a ≠ b → H.Adj ⟨(0, a), hD a⟩ ⟨(0, b), hD b⟩ := fun hab ↦
    nTotalGraph_induce_adj.mpr ⟨fun h ↦ hab (congrArg Prod.snd h),
      Or.inl ⟨show (0 : ZMod 2) ^ 2 + 0 ^ 2 = 0 from by decide, Set.mem_univ _⟩⟩
  have hc := isCycle_of_three (hadj (by decide : (0 : ZMod 3) ≠ 1))
    (hadj (by decide : (1 : ZMod 3) ≠ 2)) (hadj (by decide : (2 : ZMod 3) ≠ 0))
  have hnadj : ¬ (nTotalGraph (ZMod 2 × ZMod 3) D 2).Adj (1, 0) (0, 2) := fun ⟨_, hmem⟩ ↦ by
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (show (1 : ZMod 2) ^ 2 + 0 ^ 2 ≠ 0 from by decide)
    · exact absurd h2 (show (0 : ZMod 3) ^ 2 + 2 ^ 2 ≠ 0 from by decide)
  exact ⟨le_antisymm (by simpa using hc.egirth_le_length) H.three_le_egirth, hnadj⟩

/-- Over `ZMod 2 × ZMod 3` with `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `2-TG(R \ D)` has
extended girth `⊤` yet is not edgeless. -/
theorem nTotalGraph_induce_compl_zmod_two_prod_three_two_egirth :
    let D : Set (ZMod 2 × ZMod 3) :=
      (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
    ((nTotalGraph (ZMod 2 × ZMod 3) D 2).induce Dᶜ).egirth = ⊤ ∧
      (nTotalGraph (ZMod 2 × ZMod 3) D 2).induce Dᶜ ≠ ⊥ := by
  intro D
  have hD : ∀ b : ZMod 3, b ≠ 0 → ((1 : ZMod 2), b) ∈ Dᶜ := fun b hb h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (show (1 : ZMod 2) ≠ 0 from by decide) h1
    · exact hb h2
  have hadj : ((nTotalGraph (ZMod 2 × ZMod 3) D 2).induce Dᶜ).Adj
      ⟨(1, 1), hD 1 (by decide)⟩ ⟨(1, 2), hD 2 (by decide)⟩ := nTotalGraph_induce_adj.mpr
    ⟨by dsimp; decide, Or.inl ⟨show (1 : ZMod 2) ^ 2 + 1 ^ 2 = 0 from by decide, Set.mem_univ _⟩⟩
  refine ⟨egirth_induce_zmod_two_prod_three_compl 2, fun hbot ↦ ?_⟩
  rw [hbot] at hadj; exact hadj

/-- With `D = ({0} × Set.univ) ∪ (Set.univ × {0})`, `3-TG(ZMod 2 × ZMod 3 \ D)` has extended
girth `⊤`, whereas `3-TG(ZMod 3 × ZMod 3 \ D')` has extended girth `3`. -/
theorem nTotalGraph_induce_compl_zmod_three_egirth :
    let D : Set (ZMod 2 × ZMod 3) :=
      (({0} : Set (ZMod 2)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
    let D' : Set (ZMod 3 × ZMod 3) :=
      (({0} : Set (ZMod 3)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set (ZMod 3)))
    ((nTotalGraph (ZMod 2 × ZMod 3) D 3).induce Dᶜ).egirth = ⊤ ∧
      ((nTotalGraph (ZMod 3 × ZMod 3) D' 3).induce D'ᶜ).egirth = 3 := by
  intro D D'
  let H' := (nTotalGraph (ZMod 3 × ZMod 3) D' 3).induce D'ᶜ
  have hD' : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → (a, b) ∈ D'ᶜ := fun _ _ ha hb h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ha h1; exact hb h2]
  have hadj1 : H'.Adj ⟨(1, 1), hD' 1 1 (by decide) (by decide)⟩
      ⟨(1, 2), hD' 1 2 (by decide) (by decide)⟩ := nTotalGraph_induce_adj.mpr
    ⟨by dsimp; decide, Or.inr ⟨Set.mem_univ _, show (1 : ZMod 3) ^ 3 + 2 ^ 3 = 0 from by decide⟩⟩
  have hadj2 : H'.Adj ⟨(1, 2), hD' 1 2 (by decide) (by decide)⟩
      ⟨(2, 2), hD' 2 2 (by decide) (by decide)⟩ := nTotalGraph_induce_adj.mpr
    ⟨by dsimp; decide, Or.inl ⟨show (1 : ZMod 3) ^ 3 + 2 ^ 3 = 0 from by decide, Set.mem_univ _⟩⟩
  have hadj3 : H'.Adj ⟨(2, 2), hD' 2 2 (by decide) (by decide)⟩
      ⟨(1, 1), hD' 1 1 (by decide) (by decide)⟩ := nTotalGraph_induce_adj.mpr
    ⟨by dsimp; decide, Or.inl ⟨show (2 : ZMod 3) ^ 3 + 1 ^ 3 = 0 from by decide, Set.mem_univ _⟩⟩
  have hc := isCycle_of_three hadj1 hadj2 hadj3
  exact ⟨egirth_induce_zmod_two_prod_three_compl 3,
    le_antisymm (by simpa using hc.egirth_le_length) H'.three_le_egirth⟩

/-- Over `(ZMod 2)[X₀, X₁, X₂]` with `D = (X₀) ∪ (X₁) ∪ (X₂) ∪ (1 + X₀ + X₁ + X₂)`, for every
`n ≥ 1`, `n-TG(R)` is connected with extended diameter `4` and `edist 0 1 = 4`, witnessed by the
explicit length-`4` walk `0 - X₀ - (X₀ + X₁) - (X₀ + X₁ + X₂) - 1`. -/
theorem nTotalGraph_mvPolynomial_three_zmod_two_connected_and_ediam {n : ℕ} (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin 3) (ZMod 2)
    let D : Set R :=
      (Ideal.span {(MvPolynomial.X 0 : R)} : Set R) ∪
        (Ideal.span {(MvPolynomial.X 1 : R)} : Set R) ∪
        (Ideal.span {(MvPolynomial.X 2 : R)} : Set R) ∪
        (Ideal.span {(1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : R)} : Set R)
    (nTotalGraph R D n).Connected ∧ (nTotalGraph R D n).ediam = 4 ∧
      (nTotalGraph R D n).edist 0 1 = 4 ∧
      ∃ w : (nTotalGraph R D n).Walk 0 1, w.length = 4 ∧
        w.support = [0, MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1,
          MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2, 1] := by
  intro R D
  have hg0 : mvPolyGen 3 0 = MvPolynomial.X 0 := mvPolyGen_castSucc 3 0
  have hg1 : mvPolyGen 3 1 = MvPolynomial.X 1 := mvPolyGen_castSucc 3 1
  have hg2 : mvPolyGen 3 2 = MvPolynomial.X 2 := mvPolyGen_castSucc 3 2
  have hg3 : mvPolyGen 3 3 = 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, mvPolyGen_last, Fin.sum_univ_three,
      ← add_assoc, ← add_assoc]
  have hUnion : (⋃ i : Fin 4, (mvPolyPrimeFamily 3 i : Set R)) = D := by
    ext f; simp only [Set.mem_iUnion, SetLike.mem_coe, mvPolyPrimeFamily_def]; constructor
    · rintro ⟨i, hi⟩; fin_cases i <;>
        [exact Or.inl (Or.inl (Or.inl (hg0 ▸ hi))); exact Or.inl (Or.inl (Or.inr (hg1 ▸ hi)));
         exact Or.inl (Or.inr (hg2 ▸ hi)); exact Or.inr (hg3 ▸ hi)]
    · rintro (((h0 | h1) | h2) | h3) <;>
        [exact ⟨0, hg0.symm ▸ h0⟩; exact ⟨1, hg1.symm ▸ h1⟩;
         exact ⟨2, hg2.symm ▸ h2⟩; exact ⟨3, hg3.symm ▸ h3⟩]
  obtain ⟨hspan, hmin⟩ := minSpanSize_mvPolyPrimeFamily 3
  have hu : ∃ u : R, u ^ n = -1 := ⟨1, by rw [one_pow, zmod2_neg_eq_self_mvPoly]⟩
  obtain ⟨hconn, hdiam, hedist⟩ :=
    connected_and_ediam_eq_minSpanSize_of_pow_eq_neg_one (mvPolyPrimeFamily 3) hn hu hspan
  rw [hmin, hUnion] at hdiam; rw [hUnion] at hconn hedist
  have hdiam4 : (nTotalGraph R D n).ediam = 4 := hdiam.trans (by norm_cast)
  have hadj : ∀ {a b : R} (i : Fin 4), a - b = mvPolyGen 3 i → (nTotalGraph R D n).Adj a b :=
    fun {a b} i hsub ↦ by
      have hne : a ≠ b := fun heq ↦ by
        have h0 : mvPolyGen 3 i = 0 := by rw [← hsub, heq, sub_self]
        have h1 : MvPolynomial.eval (mvPolyEvalPoint 3 i) (mvPolyGen 3 i) = 1 := by
          rw [eval_mvPolyEvalPoint_gen, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [h0, map_zero] at h1; exact zero_ne_one h1
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow a b n
      rw [hsub, sub_eq_add_neg, zmod2_neg_eq_self_mvPoly] at hq
      exact (nTotalGraph_adj R D n).mpr ⟨hne, hUnion ▸ Set.mem_iUnion.mpr ⟨i, by
        rw [mvPolyPrimeFamily_def, SetLike.mem_coe, Ideal.mem_span_singleton]; exact ⟨q, hq⟩⟩⟩
  refine ⟨hconn, hdiam4, hedist.symm.trans hdiam4, Walk.cons
    (hadj 0 (by rw [zero_sub, zmod2_neg_eq_self_mvPoly, hg0])) (Walk.cons
    (hadj 1 (by rw [sub_add_cancel_left, zmod2_neg_eq_self_mvPoly, hg1])) (Walk.cons
    (hadj 2 (by rw [sub_add_cancel_left, zmod2_neg_eq_self_mvPoly, hg2])) (Walk.cons
    (hadj 3 (by rw [sub_eq_add_neg, zmod2_neg_eq_self_mvPoly, hg3, add_comm _ 1, ← add_assoc,
      ← add_assoc])) .nil))), rfl, rfl⟩

end IntegralDomainAndProductExamples

end Papers.arxiv_2601_10845
