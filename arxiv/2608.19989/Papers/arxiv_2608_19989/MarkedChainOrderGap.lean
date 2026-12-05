module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderPolytope.MarkedFacetCount
public import PaperLib.Combinatorics.OrderPolytope.MarkedUnimodular
public import Papers.arxiv_2608_19989.GapTwoRealizations

import Mathlib.Tactic.Linarith

/-!
# Marked Chain-Order Polytopes and Question 17

This module formalizes Section 4 (`\label{sec:q17}`, lines 390–459) of Ghislain Fourier,
*On facet gaps of order and chain polytopes*, `arXiv:2608.19989v1`, inside
`namespace Papers.arxiv_2608_19989`.

For a finite regular marked poset $(P, A, \lambda)$ and an admissible vertex decomposition
$P \setminus A = U_1 \sqcup U_2$ (`Order.IsAdmissibleDecomposition`), Proposition 4.1
(`\label{prop:q17-ff}`, `\eqref{eq:co-facet-formula}`) expresses the facet count of the
Fang–Fourier marked chain-order polytope $\mathcal{CO}_{U_1, U_2}(\lambda)$ as the facet count of
the marked order polytope $\mathcal{O}_{P, A}(\lambda)$ plus the sum of local marked star weights
$w(q) = (|q \to| - 1)(|\rightsquigarrow q| - 1)$ over $q \in U_2 \cap \mathrm{St}(P)$. Specializing
to the bounded $(0, 1)$-extension $(\widehat{P}, \{\bot, \top\}, (0, 1))$ identifies $|q \to|$ with
$r(q)$ and $|\rightsquigarrow q|$ with $d(q)$, gives the exact facet formula for ordinary
interpolating chain-order polytopes `Order.chainOrderPolytope P I`, recovers Theorem 2.1 at
$I = \top$, and determines the exact facet-increment transitions across the gap-one stalk and the
three gap-two star configurations of Section 3 and Figure 2.

As noted at the end of Section 4 of `arXiv:2608.19989v1`, Proposition 4.1 applies to the
vertex-decomposed marked chain-order polytopes of Fang–Fourier (2016), whereas the paper makes no
claim for the edge-decomposed order-chain polytopes of Hibi–Li–Li–Mu–Tsuchiya (2019).

## Main declarations & source correspondence (`main__1_.tex`, `arXiv:2608.19989v1`)

- Fang–Fourier weight & step transitions (Section 4, lines 405–436):
  `markedStarWeight_eq_upperCover_sub_one_mul`,
  `unimodular_step_of_not_isMarkedStarElement`,
  `faceCount_step_of_isMarkedStarElement`.
- Proposition 4.1 (`\label{prop:q17-ff}`, `\eqref{eq:co-facet-formula}`, lines 420–428):
  `faceCount_markedChainOrderPolytope_eq_add_sum`,
  `faceCount_markedChainOrderPolytope_sub_eq`,
  `faceCount_markedChainOrderPolytope_add_sdiff_of_subset`,
  `faceCount_markedChainOrderPolytope_mono_of_subset`.
- Ordinary chain-order specialization on `WithBotTop P` (Section 4, line 438):
  `markedUpperCoverCount_withBotTop_eq_upCoverCount`,
  `markedSatChainCount_withBotTop_eq_downMaxChainCount`,
  `isMarkedStarElement_withBotTop_iff_isStarElement`,
  `markedStarWeight_withBotTop_eq_starWeight`,
  `faceCount_chainOrderPolytope_eq_add_sum`,
  `faceCount_chainOrderPolytope_sub_eq`,
  `posetFacetGap_eq_sum_starElements_via_marked`.
- Gap-one stalk & gap-two interpolating transitions and concrete realizations (lines 440–452):
  `faceCount_chainOrderPolytope_of_gap_one_stalk`,
  `faceCount_chainOrderPolytope_posetX`,
  `faceCount_chainOrderPolytope_of_incomparable_simple_stars`,
  `faceCount_chainOrderPolytope_gap2TikzIncomparablePoset`,
  `faceCount_chainOrderPolytope_of_comparable_simple_stars`,
  `faceCount_chainOrderPolytope_gap2TikzComparablePoset`,
  `faceCount_chainOrderPolytope_of_weight_two_star`,
  `faceCount_chainOrderPolytope_gap2TikzWeightTwo32Poset`,
  `faceCount_chainOrderPolytope_gap2TikzWeightTwo32Poset_orderDual`.

## Formalization Notes: None. -/

public section

namespace Papers.arxiv_2608_19989

open Order Set Finset

/-! ### Part 1: Proposition 4.1 and step transitions on marked chain-order polytopes -/

section MarkedChainOrderFormula

/-- Factor-order identity matching Section 4's display
$w(q) = (|q \to| - 1)(|\rightsquigarrow q| - 1)$ with `Order.markedStarWeight`. -/
theorem markedStarWeight_eq_upperCover_sub_one_mul {P : Type*} [PartialOrder P]
    (A : Set P) (q : {p : P // p ∉ A}) :
    (markedUpperCoverCount P q - 1) * (markedSatChainCount P A q - 1) =
      markedStarWeight P A q := by
  rw [markedStarWeight_def, mul_comm]

/-- Non-star single-element transition in the proof of Proposition 4.1: moving a maximal non-star
element `q` between `(insert q.1 U₁, U₂ \ {q.1})` and `(U₁, U₂)` under an integer-valued marking
preserves unimodular equivalence, facet count, and the set of marked star elements in the chain
part. -/
theorem unimodular_step_of_not_isMarkedStarElement {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.1 ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.1 ∈ U₂ → q ≤ u → u = q)
    (hnstar : ¬ IsMarkedStarElement P A q)
    (hlamZ : ∃ lamZ : A → ℤ, ∀ a : A, lam a = (lamZ a : ℝ))
    [Fintype {p : P // p ∉ A}] :
    Convex.UnimodularlyEquivalent
        (markedChainOrderPolytope P A lam (insert q.1 U₁) (U₂ \ {q.1}))
        (markedChainOrderPolytope P A lam U₁ U₂) ∧
      Convex.faceCount (markedChainOrderPolytope P A lam (insert q.1 U₁) (U₂ \ {q.1}))
          (Fintype.card {p : P // p ∉ A} - 1) =
        Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
          (Fintype.card {p : P // p ∉ A} - 1) ∧
      @Finset.filter _ (fun u ↦ u.1 ∈ U₂) (Classical.decPred _) (markedStarElements P A) =
        @Finset.filter _ (fun u ↦ u.1 ∈ U₂ \ {q.1}) (Classical.decPred _)
          (markedStarElements P A) := by
  have hunim := unimodularlyEquivalent_markedChainOrderPolytope_of_not_isMarkedStarElement
    hmark hadm hq hqmax hnstar hlamZ
  refine ⟨hunim, hunim.faceCount_eq _, ?_⟩
  ext u
  simp only [Finset.mem_filter, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨huS, hu₂⟩ ↦ ⟨huS, hu₂, fun huq ↦
      hnstar (Subtype.ext huq ▸ mem_markedStarElements.mp huS)⟩,
    fun ⟨huS, hu₂, _⟩ ↦ ⟨huS, hu₂⟩⟩

/-- Star single-element transition in the proof of Proposition 4.1: moving a maximal marked star
element `q` into the chain part adjoins `q` to the active star set and strictly increases the facet
count by $(|q \to| - 1)(|\rightsquigarrow q| - 1) = w(q) > 0$. -/
theorem faceCount_step_of_isMarkedStarElement {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.1 ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.1 ∈ U₂ → q ≤ u → u = q)
    (hqstar : IsMarkedStarElement P A q) [Fintype {p : P // p ∉ A}] :
    0 < markedStarWeight P A q ∧
      Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
          (Fintype.card {p : P // p ∉ A} - 1) =
        Convex.faceCount (markedChainOrderPolytope P A lam (insert q.1 U₁) (U₂ \ {q.1}))
          (Fintype.card {p : P // p ∉ A} - 1) +
          (markedUpperCoverCount P q - 1) * (markedSatChainCount P A q - 1) ∧
      @Finset.filter _ (fun u ↦ u.1 ∈ U₂) (Classical.decPred _) (markedStarElements P A) =
        @insert _ (Finset _) (@Finset.instInsert _ (Classical.decEq _)) q
          (@Finset.filter _ (fun u ↦ u.1 ∈ U₂ \ {q.1}) (Classical.decPred _)
            (markedStarElements P A)) := by
  refine ⟨markedStarWeight_pos_iff.mpr hqstar, ?_, ?_⟩
  · rw [faceCount_markedChainOrderPolytope_insert hreg hadm hq hqmax,
      markedStarWeight_eq_upperCover_sub_one_mul]
  · ext u
    rw [@Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_insert _ (Classical.decEq _),
      @Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨huS, hu₂⟩ ↦ (Classical.em (u.1 = q.1)).elim
        (fun huq ↦ Or.inl (Subtype.ext huq)) fun hne ↦ Or.inr ⟨huS, hu₂, hne⟩,
      fun h ↦ h.elim
        (fun huq ↦ huq ▸ ⟨mem_markedStarElements.mpr hqstar, hq⟩)
        fun ⟨huS, hu₂, _⟩ ↦ ⟨huS, hu₂⟩⟩

/-- **Proposition 4.1 (`\label{prop:q17-ff}`, `\eqref{eq:co-facet-formula}`)**: for every
admissible decomposition `(U₁, U₂)` of a finite regular marked poset `(P, A, lam)` with
$N = |P \setminus A|$,
$f_{N - 1}(\mathcal{CO}_{U_1, U_2}(\lambda)) = f_{N - 1}(\mathcal{O}_{P, A}(\lambda)) +
\sum_{q \in U_2 \cap \mathrm{St}(P)} w(q)$. -/
theorem faceCount_markedChainOrderPolytope_eq_add_sum {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) =
      Convex.faceCount (markedOrderPolytope P A lam)
        (Fintype.card {p : P // p ∉ A} - 1) +
        ∑ q ∈ @Finset.filter _ (fun q ↦ q.1 ∈ U₂) (Classical.decPred _)
          (markedStarElements P A), markedStarWeight P A q :=
  faceCount_markedChainOrderPolytope hreg hadm

/-- Pairwise facet-difference consequence of Proposition 4.1: facet differences between any two
admissible decompositions `(U₁, U₂)` and `(V₁, V₂)` of a finite regular marked poset equal the
difference of the corresponding sums of marked star weights. -/
theorem faceCount_markedChainOrderPolytope_sub_eq {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ V₁ V₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadmU : IsAdmissibleDecomposition P A U₁ U₂)
    (hadmV : IsAdmissibleDecomposition P A V₁ V₂) [Fintype {p : P // p ∉ A}] :
    (Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) : ℤ) -
      (Convex.faceCount (markedChainOrderPolytope P A lam V₁ V₂)
        (Fintype.card {p : P // p ∉ A} - 1) : ℤ) =
      (∑ q ∈ @Finset.filter _ (fun q ↦ q.1 ∈ U₂) (Classical.decPred _)
        (markedStarElements P A), (markedStarWeight P A q : ℤ)) -
      (∑ q ∈ @Finset.filter _ (fun q ↦ q.1 ∈ V₂) (Classical.decPred _)
        (markedStarElements P A), (markedStarWeight P A q : ℤ)) := by
  rw [faceCount_markedChainOrderPolytope_eq_add_sum hreg hadmU,
    faceCount_markedChainOrderPolytope_eq_add_sum hreg hadmV]
  push_cast
  ring

/-- Exact `ℕ` facet increment across nested chain parts `V₂ ⊆ U₂`: enlarging the chain part from
`V₂` to `U₂` adds the marked star weights over `U₂ \ V₂`. -/
theorem faceCount_markedChainOrderPolytope_add_sdiff_of_subset {P : Type*} [PartialOrder P]
    [Finite P] {A U₁ U₂ V₁ V₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadmU : IsAdmissibleDecomposition P A U₁ U₂)
    (hadmV : IsAdmissibleDecomposition P A V₁ V₂) (hsub : V₂ ⊆ U₂)
    [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) =
      Convex.faceCount (markedChainOrderPolytope P A lam V₁ V₂)
        (Fintype.card {p : P // p ∉ A} - 1) +
        ∑ q ∈ @Finset.filter _ (fun q ↦ q.1 ∈ U₂ \ V₂) (Classical.decPred _)
          (markedStarElements P A), markedStarWeight P A q := by
  let SU := @Finset.filter _ (fun q ↦ q.1 ∈ U₂) (Classical.decPred _) (markedStarElements P A)
  let SV := @Finset.filter _ (fun q ↦ q.1 ∈ V₂) (Classical.decPred _) (markedStarElements P A)
  let SD := @Finset.filter _ (fun q ↦ q.1 ∈ U₂ \ V₂) (Classical.decPred _) (markedStarElements P A)
  classical
  have hunion : SU = SV ∪ SD := by
    ext q
    rw [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_filter _ _ (Classical.decPred _),
      @Finset.mem_filter _ _ (Classical.decPred _), Set.mem_sdiff]
    exact ⟨fun ⟨hqS, hqU⟩ ↦ (Classical.em (q.1 ∈ V₂)).elim
        (fun hqV ↦ Or.inl ⟨hqS, hqV⟩) (fun hqV ↦ Or.inr ⟨hqS, hqU, hqV⟩),
      fun h ↦ h.elim (fun ⟨hqS, hqV⟩ ↦ ⟨hqS, hsub hqV⟩) fun ⟨hqS, hqU, _⟩ ↦ ⟨hqS, hqU⟩⟩
  have hdisj : Disjoint SV SD := Finset.disjoint_left.mpr fun _ hqV hqD ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hqD).2.2
      ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hqV).2
  rw [faceCount_markedChainOrderPolytope_eq_add_sum hreg hadmU,
    faceCount_markedChainOrderPolytope_eq_add_sum hreg hadmV]
  change _ + ∑ q ∈ SU, _ = (_ + ∑ q ∈ SV, _) + ∑ q ∈ SD, _
  rw [hunion, Finset.sum_union hdisj, add_assoc]

/-- Monotonicity of facet count with respect to inclusion `V₂ ⊆ U₂` of chain parts. -/
theorem faceCount_markedChainOrderPolytope_mono_of_subset {P : Type*} [PartialOrder P]
    [Finite P] {A U₁ U₂ V₁ V₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadmU : IsAdmissibleDecomposition P A U₁ U₂)
    (hadmV : IsAdmissibleDecomposition P A V₁ V₂) (hsub : V₂ ⊆ U₂)
    [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam V₁ V₂)
        (Fintype.card {p : P // p ∉ A} - 1) ≤
      Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) := by
  rw [faceCount_markedChainOrderPolytope_add_sdiff_of_subset hreg hadmU hadmV hsub]
  exact Nat.le_add_right _ _

end MarkedChainOrderFormula

/-! ### Part 2: Bounded-extension dictionary and ordinary chain-order polytopes -/

section OrdinaryChainOrderSpecialization

/-- On `(WithBotTop P, {⊥, ⊤})`, the marked upper cover count $|q \to|$ coincides with $r(q)$
(`upCoverCount P q`). -/
theorem markedUpperCoverCount_withBotTop_eq_upCoverCount (P : Type*) [PartialOrder P] (q : P) :
    markedUpperCoverCount (WithBotTop P)
      ⟨(q : WithBotTop P), coe_notMem_withBotTopMarkedSet q⟩ = upCoverCount P q := by
  rw [markedUpperCoverCount_withBotTop, upCoverCount_def]

/-- On `(WithBotTop P, {⊥, ⊤})`, the marked saturated-chain count $|\rightsquigarrow q|$ coincides
with $d(q)$ (`downMaxChainCount P q`). -/
theorem markedSatChainCount_withBotTop_eq_downMaxChainCount (P : Type*) [PartialOrder P]
    (q : P) :
    markedSatChainCount (WithBotTop P) (withBotTopMarkedSet P)
      ⟨(q : WithBotTop P), coe_notMem_withBotTopMarkedSet q⟩ = downMaxChainCount P q := by
  rw [markedSatChainCount_withBotTop, downMaxChainCount_def]

/-- Under the bounded extension `(WithBotTop P, {⊥, ⊤})`, `q` is a marked star element iff `q` is
a star element of `P`. -/
theorem isMarkedStarElement_withBotTop_iff_isStarElement (P : Type*) [PartialOrder P] (q : P) :
    IsMarkedStarElement (WithBotTop P) (withBotTopMarkedSet P)
      ⟨(q : WithBotTop P), coe_notMem_withBotTopMarkedSet q⟩ ↔ IsStarElement P q := by
  rw [isMarkedStarElement_iff, isStarElement_iff,
    markedSatChainCount_withBotTop_eq_downMaxChainCount,
    markedUpperCoverCount_withBotTop_eq_upCoverCount]

/-- Under the bounded extension `(WithBotTop P, {⊥, ⊤})`, the marked star weight of `q` equals
`starWeight P q`. -/
theorem markedStarWeight_withBotTop_eq_starWeight (P : Type*) [PartialOrder P] (q : P) :
    markedStarWeight (WithBotTop P) (withBotTopMarkedSet P)
      ⟨(q : WithBotTop P), coe_notMem_withBotTopMarkedSet q⟩ = starWeight P q := by
  rw [markedStarWeight_def, starWeight_def,
    markedSatChainCount_withBotTop_eq_downMaxChainCount,
    markedUpperCoverCount_withBotTop_eq_upCoverCount]

/-- Facet enumeration formula for ordinary chain-order polytopes `Order.chainOrderPolytope P I`
obtained from Proposition 4.1 via the $(0, 1)$-marked bounded extension `WithBotTop P`:
$f_{|P|-1}(\mathcal{CO}_I(P)) = f_{|P|-1}(\mathcal{O}(P)) + \sum_{q \in I \cap \mathrm{St}(P)}
w(q)$. -/
theorem faceCount_chainOrderPolytope_eq_add_sum (P : Type*) [PartialOrder P] [Fintype P]
    (I : LowerSet P) :
    Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
        ∑ q ∈ @Finset.filter P (· ∈ I) (Classical.decPred _) (starElements P),
          starWeight P q := by
  by_cases hP : IsEmpty P
  · have : IsEmpty P := hP
    have hCO : chainOrderPolytope P I = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ zero_mem_chainOrderPolytope P I
    have hO : orderPolytope P = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ zero_mem_orderPolytope P
    have hS : @Finset.filter P (· ∈ I) (Classical.decPred _) (starElements P) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hCO, hO, hS, Finset.sum_empty, add_zero]
  · have hne : Nonempty P := not_isEmpty_iff.mp hP
    have : Fintype (WithBotTop P) := Fintype.ofEquiv (Option (Option P)) (Equiv.refl _)
    have : Finite (WithBotTop P) := Finite.of_fintype _
    let eU : P ≃ {z : WithBotTop P // z ∉ withBotTopMarkedSet P} :=
      { toFun := fun p ↦ ⟨(p : WithBotTop P), coe_notMem_withBotTopMarkedSet p⟩
        invFun := withBotTopUnmarkedVal
        left_inv := fun _ ↦ WithBotTop.coe_injective (coe_withBotTopUnmarkedVal _)
        right_inv := fun z ↦ Subtype.ext (coe_withBotTopUnmarkedVal z) }
    have : Fintype {z : WithBotTop P // z ∉ withBotTopMarkedSet P} := Fintype.ofEquiv P eU
    have hcard : Fintype.card {z : WithBotTop P // z ∉ withBotTopMarkedSet P} = Fintype.card P :=
      Fintype.card_congr eU.symm
    have hreg := (isRegularMarkedPoset_withBotTop_iff P).mpr hne
    have hadm := isAdmissibleDecomposition_withBotTop P I
    rw [← image_withBotTopUnmarkedEquiv_markedChainOrderPolytope P I,
      Convex.faceCount_image_affineEquiv,
      ← image_withBotTopUnmarkedEquiv_markedOrderPolytope P,
      Convex.faceCount_image_affineEquiv, ← hcard,
      faceCount_markedChainOrderPolytope_eq_add_sum hreg hadm]
    congr 1
    refine Finset.sum_bij (fun q _ ↦ withBotTopUnmarkedVal q)
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ hEq ↦ eU.symm.injective hEq)
      (fun p hp ↦ ?_) (fun q _ ↦ ?_)
    · obtain ⟨hqS, r, hrI, hrEq⟩ := (@Finset.mem_filter _ _ (Classical.decPred _)).mp hq
      have hqr : withBotTopUnmarkedVal q = r :=
        WithBotTop.coe_injective ((coe_withBotTopUnmarkedVal q).trans hrEq.symm)
      have hEq : eU (withBotTopUnmarkedVal q) = q := eU.right_inv q
      have hstar_q : IsMarkedStarElement (WithBotTop P) (withBotTopMarkedSet P)
          (eU (withBotTopUnmarkedVal q)) := by
        rw [hEq]
        exact mem_markedStarElements.mp hqS
      exact (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
        ⟨mem_starElements.mpr
          ((isMarkedStarElement_withBotTop_iff_isStarElement P (withBotTopUnmarkedVal q)).mp
            hstar_q),
          hqr ▸ hrI⟩
    · obtain ⟨hpS, hpI⟩ := (@Finset.mem_filter _ _ (Classical.decPred _)).mp hp
      exact ⟨eU p, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
        ⟨mem_markedStarElements.mpr ((isMarkedStarElement_withBotTop_iff_isStarElement P p).mpr
          (mem_starElements.mp hpS)), ⟨p, hpI, rfl⟩⟩, eU.left_inv p⟩
    · have hEq : eU (withBotTopUnmarkedVal q) = q := eU.right_inv q
      conv_lhs => rw [← hEq]
      exact markedStarWeight_withBotTop_eq_starWeight P (withBotTopUnmarkedVal q)

/-- Pairwise facet-difference formula between ordinary chain-order polytopes for any two order
ideals `I, J : LowerSet P`. -/
theorem faceCount_chainOrderPolytope_sub_eq (P : Type*) [PartialOrder P] [Fintype P]
    (I J : LowerSet P) :
    (Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) : ℤ) -
      (Convex.faceCount (chainOrderPolytope P J) (Fintype.card P - 1) : ℤ) =
      (∑ q ∈ @Finset.filter P (· ∈ I) (Classical.decPred _) (starElements P),
        (starWeight P q : ℤ)) -
      (∑ q ∈ @Finset.filter P (· ∈ J) (Classical.decPred _) (starElements P),
        (starWeight P q : ℤ)) := by
  rw [faceCount_chainOrderPolytope_eq_add_sum P I, faceCount_chainOrderPolytope_eq_add_sum P J]
  push_cast
  ring

/-- Recovering Theorem 2.1 from Proposition 4.1 at the extreme order
ideal `I = ⊤`, where `chainOrderPolytope P ⊤ = chainPolytope P`. -/
theorem posetFacetGap_eq_sum_starElements_via_marked (P : Type*) [PartialOrder P] [Fintype P] :
    posetFacetGap P = ∑ q ∈ starElements P, (starWeight P q : ℤ) := by
  rw [posetFacetGap_def, ← chainOrderPolytope_top, faceCount_chainOrderPolytope_eq_add_sum P ⊤]
  have hfilt : @Finset.filter P (· ∈ (⊤ : LowerSet P)) (Classical.decPred _) (starElements P) =
      starElements P := by
    ext q; simp only [Finset.mem_filter, LowerSet.mem_top, and_true]
  rw [hfilt]
  push_cast
  ring

end OrdinaryChainOrderSpecialization

/-! ### Part 3: Small-gap interpolating transitions and concrete realizations -/

section SmallGapTransitions

private lemma sum_filter_singleton {α : Type*} (p : α → Prop) [DecidablePred p] (q : α)
    (f : α → ℕ) :
    ∑ x ∈ Finset.filter p ({q} : Finset α), f x = if p q then f q else 0 := by
  by_cases hpq : p q
  · rw [show Finset.filter p ({q} : Finset α) = {q} by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact hpq, Finset.sum_singleton]
    simp [hpq]
  · rw [show Finset.filter p ({q} : Finset α) = ∅ by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; exact hpq, Finset.sum_empty]
    simp [hpq]

private lemma sum_filter_pair {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {q₁ q₂ : α} (hne : q₁ ≠ q₂) (f : α → ℕ) :
    ∑ x ∈ Finset.filter p ({q₁, q₂} : Finset α), f x =
      (if p q₁ then f q₁ else 0) + (if p q₂ then f q₂ else 0) := by
  rw [Finset.filter_insert]
  by_cases h₁ : p q₁
  · have hnot : q₁ ∉ Finset.filter p ({q₂} : Finset α) := fun h ↦
      hne (Finset.mem_singleton.mp (Finset.mem_filter.mp h).1)
    simp only [h₁, ↓reduceIte, Finset.sum_insert hnot, sum_filter_singleton]
  · simp only [h₁, ↓reduceIte, zero_add, sum_filter_singleton]

private lemma sum_classicalFilter_pair {α : Type*} [DecidableEq α] (p : α → Prop)
    {q₁ q₂ : α} (hne : q₁ ≠ q₂) (f : α → ℕ) :
    ∑ x ∈ @Finset.filter α p (Classical.decPred p) ({q₁, q₂} : Finset α), f x =
      @ite ℕ (p q₁) (Classical.propDecidable _) (f q₁) 0 +
        @ite ℕ (p q₂) (Classical.propDecidable _) (f q₂) 0 :=
  @sum_filter_pair α _ p (Classical.decPred p) q₁ q₂ hne f

/-- **Gap-one stalk transition** (Section 4, lines 440–446): when `posetFacetGap P = 1` with unique
dual star `q_bot` and unique star `q_top`, the facet count of `chainOrderPolytope P I` increases by
`1` over `orderPolytope P` precisely when the entire linear stalk `Set.Icc q_bot q_top` has entered
the chain ideal `I`. -/
theorem faceCount_chainOrderPolytope_of_gap_one_stalk {P : Type*} [PartialOrder P] [Fintype P]
    (hgap : posetFacetGap P = 1) {q_bot q_top : P}
    (hbot : dualStarElements P = {q_bot}) (htop : starElements P = {q_top}) (I : LowerSet P) :
    Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
        @ite ℕ (Set.Icc q_bot q_top ⊆ (I : Set P)) (Classical.propDecidable _) 1 0 := by
  obtain ⟨_, _, hstalk⟩ := gap_one_stalk_of_singleton hgap hbot htop
  have hw : starWeight P q_top = 1 := by
    have h := posetFacetGap_eq_sum_starElements P
    rw [hgap, htop, Finset.sum_singleton] at h
    omega
  rw [faceCount_chainOrderPolytope_eq_add_sum P I, htop,
    @sum_filter_singleton P (· ∈ I) (Classical.decPred _) q_top, hw]
  congr 1
  by_cases hI : q_top ∈ I
  · have hsub : Set.Icc q_bot q_top ⊆ (I : Set P) := (hstalk I).mp hI
    simp [hI, hsub]
  · have hsub : ¬ Set.Icc q_bot q_top ⊆ (I : Set P) := mt (hstalk I).mpr hI
    simp [hI, hsub]

/-- Concrete gap-one transition on `Order.PosetX`: for every `I : LowerSet PosetX`,
`faceCount (chainOrderPolytope PosetX I) 4` equals `8` when `PosetX.c ∉ I` (e.g. `LowerSet.Iic .a`)
and `9` when `PosetX.c ∈ I` (e.g. `LowerSet.Iic .c`). -/
theorem faceCount_chainOrderPolytope_posetX :
    (∀ I : LowerSet PosetX,
      Convex.faceCount (chainOrderPolytope PosetX I) 4 =
        8 + @ite ℕ (PosetX.c ∈ I) (Classical.propDecidable _) 1 0) ∧
    Convex.faceCount (chainOrderPolytope PosetX (LowerSet.Iic PosetX.a)) 4 = 8 ∧
    Convex.faceCount (chainOrderPolytope PosetX (LowerSet.Iic PosetX.c)) 4 = 9 := by
  have hmain : ∀ I : LowerSet PosetX,
      Convex.faceCount (chainOrderPolytope PosetX I) 4 =
        8 + @ite ℕ (PosetX.c ∈ I) (Classical.propDecidable _) 1 0 := fun I ↦ by
    have h := faceCount_chainOrderPolytope_of_gap_one_stalk posetFacetGap_posetX
      dualStarElements_posetX starElements_posetX I
    rw [PosetX.card_eq_five, show 5 - 1 = 4 from rfl, faceCount_orderPolytope_posetX_four,
      Set.Icc_self, Set.singleton_subset_iff] at h
    exact h
  refine ⟨hmain, ?_, ?_⟩
  · have hnot : PosetX.c ∉ LowerSet.Iic PosetX.a := by
      rw [LowerSet.mem_Iic_iff]; decide
    rw [hmain]; simp [hnot]
  · have hmem : PosetX.c ∈ LowerSet.Iic PosetX.c := LowerSet.mem_Iic_iff.mpr le_rfl
    rw [hmain]; simp [hmem]

/-- **Gap-two transition for two incomparable simple stars** (Section 4, lines 448–449): when
`starElements P = {q₁, q₂}` consists of two incomparable stars of type `(2, 2)`, their weight-one
contributions enter independently, realized by `⊥` (`+ 0`), `LowerSet.Iic q₁` (`+ 1` with `q₁`
only), `LowerSet.Iic q₂` (`+ 1` with `q₂` only), and `LowerSet.Iic q₁ ⊔ LowerSet.Iic q₂` (`+ 2`).
-/
theorem faceCount_chainOrderPolytope_of_incomparable_simple_stars {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] {q₁ q₂ : P} (hS : starElements P = {q₁, q₂})
    (h12 : ¬ q₁ ≤ q₂) (h21 : ¬ q₂ ≤ q₁)
    (hty₁ : (downMaxChainCount P q₁, upCoverCount P q₁) = (2, 2))
    (hty₂ : (downMaxChainCount P q₂, upCoverCount P q₂) = (2, 2)) :
    (∀ I : LowerSet P,
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          (@ite ℕ (q₁ ∈ I) (Classical.propDecidable _) 1 0 +
            @ite ℕ (q₂ ∈ I) (Classical.propDecidable _) 1 0)) ∧
    Convex.faceCount (chainOrderPolytope P ⊥) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) ∧
    (q₁ ∈ LowerSet.Iic q₁ ∧ q₂ ∉ LowerSet.Iic q₁ ∧
      Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q₁)) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 1) ∧
    (q₂ ∈ LowerSet.Iic q₂ ∧ q₁ ∉ LowerSet.Iic q₂ ∧
      Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q₂)) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 1) ∧
    Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q₁ ⊔ LowerSet.Iic q₂))
        (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 2 := by
  have hne : q₁ ≠ q₂ := fun hEq ↦ h12 hEq.le
  have hw₁ : starWeight P q₁ = 1 := by
    rw [starWeight_def, (Prod.mk.inj hty₁).1, (Prod.mk.inj hty₁).2]
  have hw₂ : starWeight P q₂ = 1 := by
    rw [starWeight_def, (Prod.mk.inj hty₂).1, (Prod.mk.inj hty₂).2]
  have hgen : ∀ I : LowerSet P,
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          (@ite ℕ (q₁ ∈ I) (Classical.propDecidable _) 1 0 +
            @ite ℕ (q₂ ∈ I) (Classical.propDecidable _) 1 0) := fun I ↦ by
    rw [faceCount_chainOrderPolytope_eq_add_sum P I, hS, sum_classicalFilter_pair _ hne, hw₁, hw₂]
  have hq₁_in : q₁ ∈ LowerSet.Iic q₁ := LowerSet.mem_Iic_iff.mpr le_rfl
  have hq₂_notin : q₂ ∉ LowerSet.Iic q₁ := mt LowerSet.mem_Iic_iff.mp h21
  have hq₂_in : q₂ ∈ LowerSet.Iic q₂ := LowerSet.mem_Iic_iff.mpr le_rfl
  have hq₁_notin : q₁ ∉ LowerSet.Iic q₂ := mt LowerSet.mem_Iic_iff.mp h12
  refine ⟨hgen, ?_, ⟨hq₁_in, hq₂_notin, ?_⟩, ⟨hq₂_in, hq₁_notin, ?_⟩, ?_⟩
  · rw [hgen]; simp
  · rw [hgen]; simp [hq₁_in, hq₂_notin]
  · rw [hgen]; simp [hq₂_in, hq₁_notin]
  · rw [hgen]
    have h₁ : q₁ ∈ LowerSet.Iic q₁ ⊔ LowerSet.Iic q₂ := LowerSet.mem_sup_iff.mpr (Or.inl hq₁_in)
    have h₂ : q₂ ∈ LowerSet.Iic q₁ ⊔ LowerSet.Iic q₂ := LowerSet.mem_sup_iff.mpr (Or.inr hq₂_in)
    simp [h₁, h₂]

/-- Concrete Figure 2 left-diagram instantiation (`Gap2TikzIncomparablePoset`, dimension `14`):
the two incomparable simple stars `Sum.inl .q` and `Sum.inr .q` enter independently with increments
`0, 1, 1, 2`. -/
theorem faceCount_chainOrderPolytope_gap2TikzIncomparablePoset :
    Convex.faceCount (chainOrderPolytope Gap2TikzIncomparablePoset ⊥) 13 =
      Convex.faceCount (orderPolytope Gap2TikzIncomparablePoset) 13 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzIncomparablePoset (LowerSet.Iic (Sum.inl .q))) 13 =
      Convex.faceCount (orderPolytope Gap2TikzIncomparablePoset) 13 + 1 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzIncomparablePoset (LowerSet.Iic (Sum.inr .q))) 13 =
      Convex.faceCount (orderPolytope Gap2TikzIncomparablePoset) 13 + 1 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzIncomparablePoset
          (LowerSet.Iic (Sum.inl .q) ⊔ LowerSet.Iic (Sum.inr .q))) 13 =
      Convex.faceCount (orderPolytope Gap2TikzIncomparablePoset) 13 + 2 := by
  have h := faceCount_chainOrderPolytope_of_incomparable_simple_stars
    starElements_gap2TikzIncomparablePoset
    incomparable_stars_gap2TikzIncomparablePoset.1
    incomparable_stars_gap2TikzIncomparablePoset.2
    starType_gap2TikzIncomparablePoset.1
    starType_gap2TikzIncomparablePoset.2
  rw [card_gap2TikzIncomparablePoset, show 14 - 1 = 13 from rfl] at h
  exact ⟨h.2.1, h.2.2.1.2.2, h.2.2.2.1.2.2, h.2.2.2.2⟩

/-- **Gap-two transition for two comparable simple stars** (Section 4, lines 449–452): when
`q₁ < q₂` and `starElements P = {q₁, q₂}` consists of two simple stars of type `(2, 2)`, downward
closure forces `q₂ ∈ I → q₁ ∈ I` (`q₁` must enter before `q₂`), and `⊥`, `LowerSet.Iic q₁`, and
`LowerSet.Iic q₂` realize the ordered increments `0, 1, 2`. -/
theorem faceCount_chainOrderPolytope_of_comparable_simple_stars {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] {q₁ q₂ : P} (hqlt : q₁ < q₂)
    (hS : starElements P = {q₁, q₂})
    (hty₁ : (downMaxChainCount P q₁, upCoverCount P q₁) = (2, 2))
    (hty₂ : (downMaxChainCount P q₂, upCoverCount P q₂) = (2, 2)) :
    (∀ I : LowerSet P, (q₂ ∈ I → q₁ ∈ I) ∧
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          @ite ℕ (q₂ ∈ I) (Classical.propDecidable _) 2
            (@ite ℕ (q₁ ∈ I) (Classical.propDecidable _) 1 0)) ∧
    Convex.faceCount (chainOrderPolytope P ⊥) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) ∧
    (q₁ ∈ LowerSet.Iic q₁ ∧ q₂ ∉ LowerSet.Iic q₁ ∧
      Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q₁)) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 1) ∧
    Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q₂)) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 2 := by
  have hw₁ : starWeight P q₁ = 1 := by
    rw [starWeight_def, (Prod.mk.inj hty₁).1, (Prod.mk.inj hty₁).2]
  have hw₂ : starWeight P q₂ = 1 := by
    rw [starWeight_def, (Prod.mk.inj hty₂).1, (Prod.mk.inj hty₂).2]
  have hgen : ∀ I : LowerSet P, (q₂ ∈ I → q₁ ∈ I) ∧
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          @ite ℕ (q₂ ∈ I) (Classical.propDecidable _) 2
            (@ite ℕ (q₁ ∈ I) (Classical.propDecidable _) 1 0) := fun I ↦ by
    have himp : q₂ ∈ I → q₁ ∈ I := I.lower hqlt.le
    refine ⟨himp, ?_⟩
    rw [faceCount_chainOrderPolytope_eq_add_sum P I, hS, sum_classicalFilter_pair _ hqlt.ne,
      hw₁, hw₂]
    by_cases h₂ : q₂ ∈ I
    · simp [h₂, himp h₂]
    · by_cases h₁ : q₁ ∈ I <;> simp [h₁, h₂]
  have hq₁_in : q₁ ∈ LowerSet.Iic q₁ := LowerSet.mem_Iic_iff.mpr le_rfl
  have hq₂_notin : q₂ ∉ LowerSet.Iic q₁ := mt LowerSet.mem_Iic_iff.mp hqlt.not_ge
  have hq₂_in : q₂ ∈ LowerSet.Iic q₂ := LowerSet.mem_Iic_iff.mpr le_rfl
  refine ⟨hgen, ?_, ⟨hq₁_in, hq₂_notin, ?_⟩, ?_⟩
  · rw [(hgen ⊥).2]; simp
  · rw [(hgen (LowerSet.Iic q₁)).2]; simp [hq₁_in, hq₂_notin]
  · rw [(hgen (LowerSet.Iic q₂)).2]; simp [hq₂_in]

/-- Concrete Figure 2 middle-diagram instantiation (`Gap2TikzComparablePoset`, dimension `11`):
for the intertwined comparable stars `.q₁ < .q₂`, `.q₁` must enter before `.q₂` and `⊥`,
`LowerSet.Iic .q₁`, and `LowerSet.Iic .q₂` realize increments `0, 1, 2`. -/
theorem faceCount_chainOrderPolytope_gap2TikzComparablePoset :
    (∀ I : LowerSet Gap2TikzComparablePoset, .q₂ ∈ I → .q₁ ∈ I) ∧
    Convex.faceCount (chainOrderPolytope Gap2TikzComparablePoset ⊥) 10 =
      Convex.faceCount (orderPolytope Gap2TikzComparablePoset) 10 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzComparablePoset (LowerSet.Iic .q₁)) 10 =
      Convex.faceCount (orderPolytope Gap2TikzComparablePoset) 10 + 1 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzComparablePoset (LowerSet.Iic .q₂)) 10 =
      Convex.faceCount (orderPolytope Gap2TikzComparablePoset) 10 + 2 := by
  have h := faceCount_chainOrderPolytope_of_comparable_simple_stars
    q₁_lt_q₂_gap2TikzComparablePoset
    starElements_gap2TikzComparablePoset
    starType_gap2TikzComparablePoset.1
    starType_gap2TikzComparablePoset.2
  rw [card_gap2TikzComparablePoset, show 11 - 1 = 10 from rfl] at h
  exact ⟨fun I ↦ (h.1 I).1, h.2.1, h.2.2.1.2.2, h.2.2.2⟩

/-- **Gap-two transition for a single star of weight two** (Section 4, line 452): when
`starElements P = {q}` has local type `(3, 2)` or `(2, 3)`, its passage into the chain ideal `I`
produces a single jump of size `2` (never `+ 1`), realized by `⊥` (`+ 0`) and `LowerSet.Iic q`
(`+ 2`). -/
theorem faceCount_chainOrderPolytope_of_weight_two_star {P : Type*} [PartialOrder P] [Fintype P]
    {q : P} (hS : starElements P = {q})
    (hty : (downMaxChainCount P q, upCoverCount P q) = (3, 2) ∨
      (downMaxChainCount P q, upCoverCount P q) = (2, 3)) :
    (∀ I : LowerSet P,
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          @ite ℕ (q ∈ I) (Classical.propDecidable _) 2 0 ∧
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) ≠
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 1) ∧
    Convex.faceCount (chainOrderPolytope P ⊥) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) ∧
    Convex.faceCount (chainOrderPolytope P (LowerSet.Iic q)) (Fintype.card P - 1) =
      Convex.faceCount (orderPolytope P) (Fintype.card P - 1) + 2 := by
  have hw : starWeight P q = 2 := by
    rcases hty with h | h <;> rw [starWeight_def, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have hgen : ∀ I : LowerSet P,
      Convex.faceCount (chainOrderPolytope P I) (Fintype.card P - 1) =
        Convex.faceCount (orderPolytope P) (Fintype.card P - 1) +
          @ite ℕ (q ∈ I) (Classical.propDecidable _) 2 0 := fun I ↦ by
    rw [faceCount_chainOrderPolytope_eq_add_sum P I, hS,
      @sum_filter_singleton P (· ∈ I) (Classical.decPred _) q, hw]
  refine ⟨fun I ↦ ⟨hgen I, ?_⟩, ?_, ?_⟩
  · rw [hgen I]; by_cases hqI : q ∈ I <;> simp [hqI]
  · rw [hgen ⊥]; simp
  · have hq_in : q ∈ LowerSet.Iic q := LowerSet.mem_Iic_iff.mpr le_rfl
    rw [hgen (LowerSet.Iic q)]; simp [hq_in]

/-- Concrete Figure 2 right-diagram instantiation (`Gap2TikzWeightTwo32Poset`, dimension `9`, type
`(3, 2)`): every `I : LowerSet Gap2TikzWeightTwo32Poset` produces a single facet jump of `+ 2`
(never `+ 1`). -/
theorem faceCount_chainOrderPolytope_gap2TikzWeightTwo32Poset :
    (∀ I : LowerSet Gap2TikzWeightTwo32Poset,
      Convex.faceCount (chainOrderPolytope Gap2TikzWeightTwo32Poset I) 8 ≠
        Convex.faceCount (orderPolytope Gap2TikzWeightTwo32Poset) 8 + 1) ∧
    Convex.faceCount (chainOrderPolytope Gap2TikzWeightTwo32Poset ⊥) 8 =
      Convex.faceCount (orderPolytope Gap2TikzWeightTwo32Poset) 8 ∧
    Convex.faceCount
        (chainOrderPolytope Gap2TikzWeightTwo32Poset (LowerSet.Iic .q)) 8 =
      Convex.faceCount (orderPolytope Gap2TikzWeightTwo32Poset) 8 + 2 := by
  have h := faceCount_chainOrderPolytope_of_weight_two_star
    starElements_gap2TikzWeightTwo32Poset
    (Or.inl (Prod.ext starType_gap2TikzWeightTwo32Poset.1 starType_gap2TikzWeightTwo32Poset.2))
  rw [card_gap2TikzWeightTwo32Poset, show 9 - 1 = 8 from rfl] at h
  exact ⟨fun I ↦ (h.1 I).2, h.2.1, h.2.2⟩

/-- Dual Figure 2 right-diagram instantiation (`(Gap2TikzWeightTwo32Poset)ᵒᵈ`, dimension `9`, dual
type `(2, 3)` at `OrderDual.toDual .c₁`): every order ideal again produces a single facet jump of
`+ 2` (never `+ 1`). -/
theorem faceCount_chainOrderPolytope_gap2TikzWeightTwo32Poset_orderDual :
    (∀ I : LowerSet (Gap2TikzWeightTwo32Poset)ᵒᵈ,
      Convex.faceCount (chainOrderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ I) 8 ≠
        Convex.faceCount (orderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ) 8 + 1) ∧
    Convex.faceCount (chainOrderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ ⊥) 8 =
      Convex.faceCount (orderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ) 8 ∧
    Convex.faceCount
        (chainOrderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ
          (LowerSet.Iic (OrderDual.toDual .c₁))) 8 =
      Convex.faceCount (orderPolytope (Gap2TikzWeightTwo32Poset)ᵒᵈ) 8 + 2 := by
  have hcard : Fintype.card (Gap2TikzWeightTwo32Poset)ᵒᵈ = 9 := by
    rw [Fintype.card_congr OrderDual.ofDual, card_gap2TikzWeightTwo32Poset]
  have h := faceCount_chainOrderPolytope_of_weight_two_star
    starElements_gap2TikzWeightTwo32Poset_orderDual
    (Or.inr (Prod.ext starType_gap2TikzWeightTwo32Poset_orderDual.1
      starType_gap2TikzWeightTwo32Poset_orderDual.2))
  rw [hcard, show 9 - 1 = 8 from rfl] at h
  exact ⟨fun I ↦ (h.1 I).2, h.2.1, h.2.2⟩

end SmallGapTransitions

end Papers.arxiv_2608_19989
