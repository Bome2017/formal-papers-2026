module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Proof of
   Fishburn's latent-subset conjecture", arXiv:2609.35920, https://arxiv.org/abs/2609.35920.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35920/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FourierWeightedStar

/-!
# Definitions and Preliminaries for Fishburn's Latent-Subset Conjecture

This module defines the core set-family concepts and preliminary facts from Dong and Mao's proof of
Fishburn's latent-subset conjecture (`arXiv:2609.35920`): lower latent subsets $\mathcal{A}^L$,
dual intersecting families, coordinate stars $\mathcal{A}(i)$ and $\mathcal{A}^L(i)$, and the
preliminary characterizations of maximal intersecting families, Boolean duals, coordinate
influences, and the Chang–Liu–Liu Walsh–Fourier weighted star inequality (`prop_CLL`, `prop_CLL_on`,
conditional on `Finset.ChangLiuLiuWeightedStarHypothesis` from `arXiv:2609.19123v1`,
Proposition 5.3, together with the bound-parameterized helper `prop_CLL_of_bound` proved
unconditionally under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2609_35920.lowerLatent`: lower latent subsets $\mathcal{A}^L$ of a finite set
  family $\mathcal{A}$, with membership and partition APIs.
- `Papers.arxiv_2609_35920.IsDualIntersecting`: dual intersecting set families
  ($A \cap A' \ne \emptyset$ and $A \cup A' \ne \alpha$ for all $A, A' \in \mathcal{F}$), with
  complement-intersection equivalence `isDualIntersecting_iff_intersecting_and_complFamily`.
- `Papers.arxiv_2609_35920.star`, `Papers.arxiv_2609_35920.latentStar`: coordinate stars
  $\mathcal{A}(i)$ and $\mathcal{A}^L(i)$.
- `Papers.arxiv_2609_35920.lem_maximal_on`, `Papers.arxiv_2609_35920.lem_maximal`:
  characterization and $2^{n - 1}$ cardinality of inclusion-maximal intersecting families.
- `Papers.arxiv_2609_35920.eq_fourier_influence`,
  `Papers.arxiv_2609_35920.eq_last_coefficient`: Walsh–Fourier formula for coordinate influence
  and identification of the last-coordinate weight $\lambda_z$ with $\mathrm{Inf}_z(f)$.
- `Papers.arxiv_2609_35920.prop_CLL_of_bound`, `Papers.arxiv_2609_35920.prop_CLL_on`,
  `Papers.arxiv_2609_35920.prop_CLL`, `Papers.arxiv_2609_35920.prop_CLL_downset`: the
  Chang–Liu–Liu Walsh–Fourier weighted star inequality and its downset-indicator specialization.
- `Papers.arxiv_2609_35920.basiclemma`: upward closure and inclusion $\mathcal{A} \subseteq
  \mathcal{A}^\dagger$ for the Boolean dual.

## Source correspondence

From `fishburn_latent_subsets_proof_.tex` (`arXiv:2609.35920v1`):

- Section 1 definitions: `lowerLatent`, `IsDualIntersecting`,
  `isDualIntersecting_iff_intersecting_and_complFamily`, `star`, `latentStar`.
- Lemma 2.1: `lem_maximal_on`, `lem_maximal`.
- Eq. (1): `eq_fourier_influence`.
- Proposition 2.2 (Eq. (2)): `prop_CLL_of_bound`, `prop_CLL_on`,
  `prop_CLL`, `prop_CLL_downset`.
- Eq. (3): `eq_last_coefficient`.
- Lemma 3.1: `basiclemma`.
-/

public section

namespace Papers.arxiv_2609_35920

open PaperLib
open scoped BigOperators BooleanFunction

/-- Hypothesis asserting the Chang–Liu–Liu weighted star inequality on all `Fin n`. -/
def _root_.Finset.ChangLiuLiuWeightedStarHypothesis : Prop :=
  ∀ (n : ℕ), PaperLib.Finset.HasFourierWeightedStarBoundOn (Fin n)

theorem _root_.Finset.ChangLiuLiuWeightedStarHypothesis.hasFourierWeightedStarBoundOn
    (h : Finset.ChangLiuLiuWeightedStarHypothesis) (α : Type*) [Fintype α] [LinearOrder α] :
    PaperLib.Finset.HasFourierWeightedStarBoundOn α :=
  PaperLib.Finset.hasFourierWeightedStarBoundOn_of_card_eq rfl (h (Fintype.card α))

theorem _root_.Finset.ChangLiuLiuWeightedStarHypothesis.card_inter_isLowerSet_le
    (h : Finset.ChangLiuLiuWeightedStarHypothesis) {α : Type*} [Fintype α] [LinearOrder α]
    {ℬ 𝒟 : Finset (Finset α)} (hℬ : ℬ.IsMaxIntersectingFamily)
    (h𝒟 : IsLowerSet (𝒟 : Set (Finset α))) :
    ((ℬ ∩ 𝒟).card : ℝ) ≤
      ∑ i : α, ℬ.fourierMaxWeight i * ((𝒟.starAt {i}).card : ℝ) :=
  (h.hasFourierWeightedStarBoundOn α).card_inter_isLowerSet_le hℬ h𝒟

/-! ### 1. Lower Latent Subsets, Dual Intersecting Families, and Coordinate Stars -/

section CoreDefinitions

variable {α : Type*}

/-- The family of *lower latent subsets* $\mathcal{A}^L$ of a finite set family $\mathcal{A}$,
consisting of all subsets $T \notin \mathcal{A}$ such that $T \subseteq A$ for some
$A \in \mathcal{A}$. -/
def lowerLatent [DecidableEq α] (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  𝒜.biUnion Finset.powerset \ 𝒜

/-- Definitional unfolding of `lowerLatent`. -/
lemma lowerLatent_def [DecidableEq α] (𝒜 : Finset (Finset α)) :
    lowerLatent 𝒜 = 𝒜.biUnion Finset.powerset \ 𝒜 := by
  rfl

/-- Membership in `lowerLatent 𝒜`: `T ∈ lowerLatent 𝒜 ↔ T ∉ 𝒜 ∧ ∃ A ∈ 𝒜, T ⊆ A`. -/
@[simp, grind =]
theorem mem_lowerLatent [DecidableEq α] {𝒜 : Finset (Finset α)} {T : Finset α} :
    T ∈ lowerLatent 𝒜 ↔ T ∉ 𝒜 ∧ ∃ A ∈ 𝒜, T ⊆ A := by
  simp only [lowerLatent_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_powerset]
  exact and_comm

/-- `𝒜` and `lowerLatent 𝒜` are disjoint. -/
theorem disjoint_lowerLatent [DecidableEq α] (𝒜 : Finset (Finset α)) :
    Disjoint 𝒜 (lowerLatent 𝒜) :=
  Finset.disjoint_sdiff

/-- The union `𝒜 ∪ lowerLatent 𝒜` equals the downward closure `𝒜.biUnion Finset.powerset`. -/
theorem union_lowerLatent_eq [DecidableEq α] (𝒜 : Finset (Finset α)) :
    𝒜 ∪ lowerLatent 𝒜 = 𝒜.biUnion Finset.powerset := by
  rw [lowerLatent_def, Finset.union_sdiff_of_subset]
  intro A hA
  exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powerset.mpr Finset.Subset.rfl⟩

/-- A finite set family $\mathcal{F} \subseteq 2^\alpha$ is *dual intersecting* if
$A \cap A' \ne \emptyset$ and $A \cup A' \ne \alpha$ for all $A, A' \in \mathcal{F}$. -/
def IsDualIntersecting [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  (∀ A ∈ ℱ, ∀ A' ∈ ℱ, ¬ Disjoint A A') ∧ (∀ A ∈ ℱ, ∀ A' ∈ ℱ, A ∪ A' ≠ Finset.univ)

/-- Definitional unfolding of `IsDualIntersecting`. -/
lemma isDualIntersecting_def [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) :
    IsDualIntersecting ℱ ↔
      (∀ A ∈ ℱ, ∀ A' ∈ ℱ, ¬ Disjoint A A') ∧ (∀ A ∈ ℱ, ∀ A' ∈ ℱ, A ∪ A' ≠ Finset.univ) :=
  Iff.rfl

/-- Characterization of `IsDualIntersecting`. -/
@[grind =]
theorem isDualIntersecting_iff [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} :
    IsDualIntersecting ℱ ↔
      (∀ A ∈ ℱ, ∀ A' ∈ ℱ, ¬ Disjoint A A') ∧ (∀ A ∈ ℱ, ∀ A' ∈ ℱ, A ∪ A' ≠ Finset.univ) :=
  Iff.rfl

/-- Any dual intersecting family is intersecting. -/
theorem IsDualIntersecting.intersecting [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsDualIntersecting ℱ) : (ℱ : Set (Finset α)).Intersecting :=
  fun _ hA _ hA' ↦ (isDualIntersecting_iff.mp hℱ).1 _ hA _ hA'

/-- In a dual intersecting family, no two members cover the ground type. -/
theorem IsDualIntersecting.union_ne_univ [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsDualIntersecting ℱ) {A A' : Finset α} (hA : A ∈ ℱ) (hA' : A' ∈ ℱ) :
    A ∪ A' ≠ Finset.univ :=
  (isDualIntersecting_iff.mp hℱ).2 A hA A' hA'

/-- A family $\mathcal{F}$ is dual intersecting if and only if both $\mathcal{F}$ and its family
of complements $\check{\mathcal{F}}$ are intersecting. -/
theorem isDualIntersecting_iff_intersecting_and_complFamily [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} :
    IsDualIntersecting ℱ ↔
      (ℱ : Set (Finset α)).Intersecting ∧ (ℱ.complFamily : Set (Finset α)).Intersecting := by
  rw [isDualIntersecting_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h A hA A' hA'
      exact h A hA A' hA'
    · intro h A hA A' hA'
      exact h hA hA'
  · constructor
    · intro h C hC C' hC' hdisj
      rw [Finset.mem_coe, Finset.mem_complFamily_iff] at hC hC'
      have huniv : Cᶜ ∪ C'ᶜ = Finset.univ := by
        rw [← Finset.compl_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.compl_empty]
      exact h Cᶜ hC C'ᶜ hC' huniv
    · intro h A hA A' hA' huniv
      have hAc : Aᶜ ∈ (ℱ.complFamily : Set (Finset α)) := by
        rw [Finset.mem_coe, Finset.mem_complFamily_iff, compl_compl]
        exact hA
      have hA'c : A'ᶜ ∈ (ℱ.complFamily : Set (Finset α)) := by
        rw [Finset.mem_coe, Finset.mem_complFamily_iff, compl_compl]
        exact hA'
      have hdisj : Disjoint Aᶜ A'ᶜ := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        have hxU : x ∈ A ∪ A' := huniv.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxU with h1 | h2
        · exact (Finset.mem_compl.mp hx) h1
        · exact (Finset.mem_compl.mp hx') h2
      exact h hAc hA'c hdisj

/-- The *$i$-star* $\mathcal{A}(i) = \{A \in \mathcal{A} : i \in A\}$ of a finite set family
$\mathcal{A}$ at element $i \in \alpha$. -/
def star [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  𝒜.filter (fun A ↦ i ∈ A)

/-- Definitional unfolding of `star`. -/
lemma star_def [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    star 𝒜 i = 𝒜.filter (fun A ↦ i ∈ A) := by
  rfl

/-- Membership in `star 𝒜 i`. -/
@[simp, grind =]
theorem mem_star [DecidableEq α] {𝒜 : Finset (Finset α)} {i : α} {A : Finset α} :
    A ∈ star 𝒜 i ↔ A ∈ 𝒜 ∧ i ∈ A := by
  rw [star_def, Finset.mem_filter]

/-- Identification of `star 𝒜 i` with `Finset.starAt 𝒜 {i}`. -/
theorem star_eq_starAt [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    star 𝒜 i = 𝒜.starAt {i} := by
  ext A
  simp only [mem_star, Finset.mem_starAt, Finset.singleton_subset_iff]

/-- The family $\mathcal{A}^L(i) = \{T \in \mathcal{A}^L : i \in T\}$ of lower latent subsets of
$\mathcal{A}$ containing $i$. -/
def latentStar [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  (lowerLatent 𝒜).filter (fun T ↦ i ∈ T)

/-- Definitional unfolding of `latentStar`. -/
lemma latentStar_def [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    latentStar 𝒜 i = (lowerLatent 𝒜).filter (fun T ↦ i ∈ T) := by
  rfl

/-- Membership in `latentStar 𝒜 i`. -/
@[simp, grind =]
theorem mem_latentStar [DecidableEq α] {𝒜 : Finset (Finset α)} {i : α} {T : Finset α} :
    T ∈ latentStar 𝒜 i ↔ T ∈ lowerLatent 𝒜 ∧ i ∈ T := by
  rw [latentStar_def, Finset.mem_filter]

/-- Identification of `latentStar 𝒜 i` with `Finset.starAt (lowerLatent 𝒜) {i}`. -/
theorem latentStar_eq_starAt [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    latentStar 𝒜 i = (lowerLatent 𝒜).starAt {i} := by
  ext T
  simp only [mem_latentStar, Finset.mem_starAt, Finset.singleton_subset_iff]

/-- `star 𝒜 i` and `latentStar 𝒜 i` are disjoint. -/
theorem disjoint_star_latentStar [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    Disjoint (star 𝒜 i) (latentStar 𝒜 i) := by
  rw [Finset.disjoint_left]
  intro A hA hAL
  rw [mem_star] at hA
  rw [mem_latentStar, mem_lowerLatent] at hAL
  exact hAL.1.1 hA.1

/-- Partition cardinality identity:
$|\mathcal{A}(i)| + |\mathcal{A}^L(i)| = |\{T \subseteq \alpha : i \in T \text{ and }
\exists A \in \mathcal{A},\, T \subseteq A\}|$. -/
theorem card_star_add_card_latentStar [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    (star 𝒜 i).card + (latentStar 𝒜 i).card =
      ((𝒜.biUnion Finset.powerset).starAt {i}).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_star_latentStar 𝒜 i)]
  congr 1
  ext T
  simp only [Finset.mem_union, mem_star, mem_latentStar, mem_lowerLatent, Finset.mem_starAt,
    Finset.mem_biUnion, Finset.mem_powerset, Finset.singleton_subset_iff]
  constructor
  · rintro (⟨hT, hi⟩ | ⟨⟨_, A, hA, hTA⟩, hi⟩)
    · exact ⟨⟨T, hT, Finset.Subset.rfl⟩, hi⟩
    · exact ⟨⟨A, hA, hTA⟩, hi⟩
  · rintro ⟨⟨A, hA, hTA⟩, hi⟩
    by_cases hT : T ∈ 𝒜
    · exact Or.inl ⟨hT, hi⟩
    · exact Or.inr ⟨⟨hT, A, hA, hTA⟩, hi⟩

end CoreDefinitions

/-! ### 2. Preliminary Characterization, Boolean Dual, and Weighted Star Lemmas -/

section Preliminaries

/-- **Characterization of maximal intersecting families** on a nonempty finite ground type `α`:
$\mathcal{B}$ is maximal intersecting if and only if it is an upper set and antipodal, and in
that case $|\mathcal{B}| = 2^{|\alpha| - 1}$. -/
theorem lem_maximal_on {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ℬ : Finset (Finset α)) :
    (ℬ.IsMaxIntersectingFamily ↔
      IsUpperSet (ℬ : Set (Finset α)) ∧ ℬ.IsAntipodalFamily) ∧
    (ℬ.IsMaxIntersectingFamily → ℬ.card = 2 ^ (Fintype.card α - 1)) :=
  ⟨Finset.isMaxIntersectingFamily_iff_isUpperSet_and_isAntipodalFamily,
    fun hℬ ↦ hℬ.card_eq_two_pow_pred⟩

/-- **Characterization of maximal intersecting families** on `Fin n` for $n \ge 1$. -/
theorem lem_maximal {n : ℕ} (hn : 1 ≤ n) (ℬ : Finset (Finset (Fin n))) :
    (ℬ.IsMaxIntersectingFamily ↔
      IsUpperSet (ℬ : Set (Finset (Fin n))) ∧ ℬ.IsAntipodalFamily) ∧
    (ℬ.IsMaxIntersectingFamily → ℬ.card = 2 ^ (n - 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using lem_maximal_on ℬ

/-- **Walsh–Fourier formula for coordinate influence**:
$\mathrm{Inf}_i(f) = 4 \sum_{S \ni i} \widehat{f}(S)^2$. -/
theorem eq_fourier_influence {α : Type*} [Fintype α] [DecidableEq α] (i : α)
    (f : (α → Bool) → ℝ) :
    BooleanFunction.fourCoordInf i f =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S),
        BooleanFunction.fourierCoeff f S ^ 2 :=
  BooleanFunction.fourCoordInf_eq_sum_fourierCoeff_sq i f

/-- **Chang–Liu–Liu Walsh–Fourier weighted star inequality** from a local bound
`Finset.HasFourierWeightedStarBoundOn α` on a nonempty finite linear order $(\alpha, \prec)$. -/
theorem prop_CLL_of_bound {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (hBound : Finset.HasFourierWeightedStarBoundOn α) {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) {ω : Finset α → ℝ} (hω0 : ∀ S, 0 ≤ ω S)
    (hω_anti : ∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) :
    (∀ i : α, 0 ≤ ℬ.fourierMaxWeight i) ∧
    (∑ i : α, ℬ.fourierMaxWeight i = 1) ∧
    (∑ S ∈ ℬ, ω S ≤
      ∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) ∧
    (∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S)) := by
  have hchain := Finset.HasFourierWeightedStarBoundOn.chain hBound hℬ hω0 hω_anti
  exact ⟨fun i ↦ Finset.fourierMaxWeight_nonneg ℬ i,
    Finset.sum_fourierMaxWeight_eq_one hℬ, hchain.1, hchain.2⟩

/-- **Chang–Liu–Liu Walsh–Fourier weighted star inequality** on any nonempty finite linear order
$(\alpha, \prec)$, conditional on `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem prop_CLL_on (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] {ℬ : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) {ω : Finset α → ℝ} (hω0 : ∀ S, 0 ≤ ω S)
    (hω_anti : ∀ ⦃A B : Finset α⦄, A ⊆ B → ω B ≤ ω A) :
    (∀ i : α, 0 ≤ ℬ.fourierMaxWeight i) ∧
    (∑ i : α, ℬ.fourierMaxWeight i = 1) ∧
    (∑ S ∈ ℬ, ω S ≤
      ∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) ∧
    (∑ i : α, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : α ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S)) :=
  prop_CLL_of_bound (hCLL.hasFourierWeightedStarBoundOn α) hℬ hω0 hω_anti

/-- **Chang–Liu–Liu Walsh–Fourier weighted star inequality** on `Fin n` for $n \ge 1$, conditional
on `Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem prop_CLL (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis) {n : ℕ} (hn : 1 ≤ n)
    {ℬ : Finset (Finset (Fin n))} (hℬ : ℬ.IsMaxIntersectingFamily)
    {ω : Finset (Fin n) → ℝ} (hω0 : ∀ S, 0 ≤ ω S)
    (hω_anti : ∀ ⦃A B : Finset (Fin n)⦄, A ⊆ B → ω B ≤ ω A) :
    (∀ i : Fin n, 0 ≤ ℬ.fourierMaxWeight i) ∧
    (∑ i : Fin n, ℬ.fourierMaxWeight i = 1) ∧
    (∑ S ∈ ℬ, ω S ≤
      ∑ i : Fin n, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), ω S) ∧
    (∑ i : Fin n, ℬ.fourierMaxWeight i *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), ω S ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), ω S)) := by
  let hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := prop_CLL_on hCLL hℬ hω0 hω_anti
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Downset-indicator specialization of `prop_CLL`**: for any maximal intersecting family
$\mathcal{B}$ and downset $\mathcal{D}$ on a nonempty finite linear order $(\alpha, \prec)$,
$|\mathcal{B} \cap \mathcal{D}| \le \sum_{i \in \alpha} \lambda_i(\mathcal{B}) |\mathcal{D}(i)|
\le \max_{i \in \alpha} |\mathcal{D}(i)|$, conditional on
`Finset.ChangLiuLiuWeightedStarHypothesis`. -/
theorem prop_CLL_downset (hCLL : Finset.ChangLiuLiuWeightedStarHypothesis)
    {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] {ℬ 𝒟 : Finset (Finset α)}
    (hℬ : ℬ.IsMaxIntersectingFamily) (h𝒟 : IsLowerSet (𝒟 : Set (Finset α))) :
    ((ℬ ∩ 𝒟).card : ℝ) ≤
      ∑ i : α, ℬ.fourierMaxWeight i * ((star 𝒟 i).card : ℝ) ∧
    ∑ i : α, ℬ.fourierMaxWeight i * ((star 𝒟 i).card : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ ((star 𝒟 i).card : ℝ)) := by
  simp_rw [star_eq_starAt]
  refine ⟨hCLL.card_inter_isLowerSet_le hℬ h𝒟, ?_⟩
  let ω : Finset α → ℝ := fun S ↦ if S ∈ 𝒟 then 1 else 0
  have hsup := Finset.sum_fourierMaxWeight_mul_le_sup hℬ ω
  have hterm : ∀ i : α,
      (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ i ∈ S), ω S) =
        ((𝒟.starAt {i}).card : ℝ) := fun i ↦ by
    rw [Finset.sum_boole]
    refine congrArg (fun s : Finset (Finset α) ↦ (s.card : ℝ)) ?_
    ext S
    simp [Finset.starAt_def, Finset.singleton_subset_iff, and_comm]
  simpa only [hterm] using hsup

/-- **Last-coordinate Fourier weight identity**: if $z$ is the maximum element of $(\alpha, \prec)$,
then $\lambda_z(\mathcal{B}) = \mathrm{Inf}_z(\mathbf{1}_{\mathcal{B}})$. -/
theorem eq_last_coefficient {α : Type*} [Fintype α] [LinearOrder α]
    (ℬ : Finset (Finset α)) {z : α} (hz : ∀ j : α, j ≤ z) :
    ℬ.fourierMaxWeight z = BooleanFunction.fourCoordInf z (BooleanFunction.ofFinset ℬ) :=
  Finset.fourierMaxWeight_top_eq_fourCoordInf ℬ hz

/-- **Boolean dual properties**: if $\mathcal{A}$ is an upper set, then its Boolean dual
$\mathcal{A}^\dagger$ is an upper set; if $\mathcal{A}$ is intersecting, then
$\mathcal{A} \subseteq \mathcal{A}^\dagger$. -/
theorem basiclemma {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    (IsUpperSet (𝒜 : Set (Finset α)) → IsUpperSet (𝒜.booleanDual : Set (Finset α))) ∧
    ((𝒜 : Set (Finset α)).Intersecting → 𝒜 ⊆ 𝒜.booleanDual) :=
  ⟨fun hup ↦ Finset.IsUpperSet.booleanDual hup,
    fun hint ↦ Finset.subset_booleanDual_of_intersecting hint⟩

end Preliminaries

end Papers.arxiv_2609_35920

end
