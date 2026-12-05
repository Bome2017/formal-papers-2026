module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21274.LocalTestsAndBottom
public import Mathlib.Data.List.TFAE

import Mathlib.Order.Minimal

/-!
# Arbitrary Products and Least Elements

This module formalizes Section 7 of `arXiv:2609.21274` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Minimal-component decomposition for arbitrary L-dcpos: every `x : P` lies above a unique minimal
  element `minimalComponentBot x = min(↓x)`, the upper sets `Set.Ici m` for minimal `m` partition
  `P` into pairwise order-incomparable Scott-clopen sub-dcpos, and `P` has a least element if and
  only if it has a unique minimal element.
- Finite-support product transfer: if finite subproducts of
  a family of nonempty dcpos satisfy the Scott-product topology equality and all but finitely many
  factors admit least elements, then the arbitrary product satisfies the Scott-product equality.
- Exact characterization of arbitrary Scott products of nonempty countable meet-continuous
  L-dcpos, with necessity proved for arbitrary nonempty L-dcpos without
  countability or meet-continuity, and the arbitrary-power equivalence.
- Counterexample: the two-point antichain `TwoAntichain`
  is a finite meet-continuous L-dcpo whose countable power `ℕ → TwoAntichain` has the discrete
  Scott topology (`⊥`), strictly finer than the countable product of the factor Scott topologies.

## Main declarations

- `Papers.arxiv_2609_21274.minimalComponentBot`,
  `Papers.arxiv_2609_21274.minimalComponentBot_le`,
  `Papers.arxiv_2609_21274.minimal_minimalComponentBot`,
  `Papers.arxiv_2609_21274.minimalComponentBot_eq_of_le`,
  `Papers.arxiv_2609_21274.minimalComponentBot_eq_of_minimal`,
  `Papers.arxiv_2609_21274.minimal_component_decomposition`
- `Papers.arxiv_2609_21274.finite_support_product_scott`
- `Papers.arxiv_2609_21274.arbitrary_L_dcpo_product_scott_necessity`,
  `Papers.arxiv_2609_21274.arbitrary_L_dcpo_product_scott_iff`
- `Papers.arxiv_2609_21274.arbitrary_power_scott_iff`
- `Papers.arxiv_2609_21274.TwoAntichain`,
  `Papers.arxiv_2609_21274.scott_nat_twoAntichain_eq_bot`,
  `Papers.arxiv_2609_21274.pi_scott_nat_twoAntichain_ne_bot`,
  `Papers.arxiv_2609_21274.scott_nat_twoAntichain_ne_pi`

## Source correspondence

- `Scott_topologies_on_meet_continuous_domains.tex`
  (`arXiv:2609.21274`):
  - `\label{lem:minimal-component-decomposition}`:
    `Papers.arxiv_2609_21274.minimalComponentBot`,
    `Papers.arxiv_2609_21274.minimal_component_decomposition`
  - `\label{prop:finite-support-transfer}`,
    `\label{eq:finite-cylinder-with-exceptions}`:
    `Papers.arxiv_2609_21274.finite_support_product_scott`
  - `\label{thm:arbitrary-L-products}`,
    `\label{eq:minimal-component-product}`:
    `Papers.arxiv_2609_21274.arbitrary_L_dcpo_product_scott_necessity`,
    `Papers.arxiv_2609_21274.arbitrary_L_dcpo_product_scott_iff`
  - `\label{cor:arbitrary-powers}`:
    `Papers.arxiv_2609_21274.arbitrary_power_scott_iff`
  - `\label{ex:antichain-infinite-product}`:
    `Papers.arxiv_2609_21274.TwoAntichain`,
    `Papers.arxiv_2609_21274.scott_nat_twoAntichain_eq_bot`,
    `Papers.arxiv_2609_21274.pi_scott_nat_twoAntichain_ne_bot`,
    `Papers.arxiv_2609_21274.scott_nat_twoAntichain_lt_pi`,
    `Papers.arxiv_2609_21274.scott_nat_twoAntichain_ne_pi`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21274

open Set Topology

universe u v

/-! ### Minimal-Component Decomposition in L-DCPOs -/

/-- Least element `min(↓x)` of the principal ideal `Set.Iic x` in an L-dcpo `P`. -/
noncomputable def minimalComponentBot {P : Type*} [PartialOrder P] [Order.IsLDcpo P]
    (x : P) : P :=
  ((Order.IsLDcpo.completeLatticeIic x).bot).1

/-- Unfolding equation for `minimalComponentBot`. -/
theorem minimalComponentBot_def {P : Type*} [PartialOrder P] [Order.IsLDcpo P] (x : P) :
    minimalComponentBot x = ((Order.IsLDcpo.completeLatticeIic x).bot).1 := by
  rfl

/-- For every `x` in an L-dcpo, `minimalComponentBot x ≤ x`. -/
theorem minimalComponentBot_le {P : Type*} [PartialOrder P] [Order.IsLDcpo P] (x : P) :
    minimalComponentBot x ≤ x :=
  ((Order.IsLDcpo.completeLatticeIic x).bot).2

private lemma minimalComponentBot_le_of_le {P : Type*} [PartialOrder P] [Order.IsLDcpo P]
    {z x : P} (hzx : z ≤ x) :
    minimalComponentBot x ≤ z := by
  let L := Order.IsLDcpo.completeLatticeIic x
  exact @OrderBot.bot_le (Iic x) L.toPartialOrder.toPreorder.toLE L.toOrderBot ⟨z, hzx⟩

/-- For every `x` in an L-dcpo, `minimalComponentBot x` is a minimal element of `P`. -/
theorem minimal_minimalComponentBot {P : Type*} [PartialOrder P] [Order.IsLDcpo P] (x : P) :
    Minimal (· ∈ (univ : Set P)) (minimalComponentBot x) :=
  ⟨mem_univ _, fun _ _ hy ↦ minimalComponentBot_le_of_le (hy.trans (minimalComponentBot_le x))⟩

/-- Comparable elements in an L-dcpo have the same minimal component bottom: `x ≤ y` implies
`minimalComponentBot x = minimalComponentBot y`. -/
theorem minimalComponentBot_eq_of_le {P : Type*} [PartialOrder P] [Order.IsLDcpo P]
    {x y : P} (hxy : x ≤ y) :
    minimalComponentBot x = minimalComponentBot y := by
  have hby_bx : minimalComponentBot y ≤ minimalComponentBot x :=
    minimalComponentBot_le_of_le ((minimalComponentBot_le x).trans hxy)
  have hbx_by : minimalComponentBot x ≤ minimalComponentBot y :=
    minimalComponentBot_le_of_le (hby_bx.trans (minimalComponentBot_le x))
  exact le_antisymm hbx_by hby_bx

/-- Any minimal element `m` of an L-dcpo lying below `x` coincides with `minimalComponentBot x`. -/
theorem minimalComponentBot_eq_of_minimal {P : Type*} [PartialOrder P] [Order.IsLDcpo P]
    {m x : P} (hm : Minimal (· ∈ (univ : Set P)) m) (hmx : m ≤ x) :
    minimalComponentBot x = m :=
  le_antisymm (minimalComponentBot_le_of_le hmx)
    (hm.2 (mem_univ _) (minimalComponentBot_le_of_le hmx))

private lemma exists_bot_iff_existsUnique_minimal {P : Type*} [PartialOrder P]
    [Order.IsLDcpo P] :
    (∃ b : P, ∀ x : P, b ≤ x) ↔ ∃! m : P, Minimal (· ∈ (univ : Set P)) m := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ⟨mem_univ b, fun y _ _ ↦ hb y⟩, fun m hm ↦ ?_⟩
    exact le_antisymm (hm.2 (mem_univ b) (hb m)) (hb m)
  · rintro ⟨m, _, hm_uniq⟩
    refine ⟨m, fun x ↦ ?_⟩
    have hbx : minimalComponentBot x = m := hm_uniq _ (minimal_minimalComponentBot x)
    exact hbx ▸ minimalComponentBot_le x

/-- Minimal-component decomposition for an arbitrary L-dcpo `P`:
1. `minimalComponentBot x` is the unique minimal element of `P` below `x`, and `x ≤ y` implies
   `minimalComponentBot x = minimalComponentBot y`.
2. As `m` ranges over `M = {m : P | Minimal (· ∈ univ) m}`, the upper sets `Set.Ici m` cover `P`,
   admit no order comparabilities across distinct `m₁, m₂ ∈ M`, and are Scott-open, Scott-closed,
   directed-complete subsets of `P`.
3. `P` has a least element if and only if `P` has a unique minimal element. -/
theorem minimal_component_decomposition {P : Type*} [PartialOrder P] [Order.IsLDcpo P] :
    (∀ x : P, Minimal (· ∈ (univ : Set P)) (minimalComponentBot x) ∧
      (∀ m : P, Minimal (· ∈ (univ : Set P)) m → m ≤ x → m = minimalComponentBot x) ∧
      ∀ y : P, x ≤ y → minimalComponentBot x = minimalComponentBot y) ∧
    (let M : Set P := {m : P | Minimal (· ∈ (univ : Set P)) m};
      (⋃ m ∈ M, Ici m) = univ ∧
      (∀ m₁ ∈ M, ∀ m₂ ∈ M, ∀ x y : P, x ∈ Ici m₁ → y ∈ Ici m₂ → x ≤ y → m₁ = m₂) ∧
      ∀ m ∈ M, IsOpen[scott P univ] (Ici m) ∧ IsClosed[scott P univ] (Ici m) ∧
        Order.IsDirectedComplete (Ici m)) ∧
    ((∃ b : P, ∀ x : P, b ≤ x) ↔ ∃! m : P, Minimal (· ∈ (univ : Set P)) m) := by
  refine ⟨fun x ↦ ⟨minimal_minimalComponentBot x,
    fun m hm hmx ↦ (minimalComponentBot_eq_of_minimal hm hmx).symm,
    fun y hxy ↦ minimalComponentBot_eq_of_le hxy⟩, ?_, exists_bot_iff_existsUnique_minimal⟩
  let M : Set P := {m : P | Minimal (· ∈ (univ : Set P)) m}
  refine ⟨?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ mem_iUnion₂.mpr ?_
    exact ⟨minimalComponentBot x, minimal_minimalComponentBot x, minimalComponentBot_le x⟩
  · intro m₁ hm₁ m₂ hm₂ x y hx hy hxy
    calc m₁ = minimalComponentBot x := (minimalComponentBot_eq_of_minimal hm₁ hx).symm
      _ = minimalComponentBot y := minimalComponentBot_eq_of_le hxy
      _ = m₂ := minimalComponentBot_eq_of_minimal hm₂ hy
  · intro m hm
    let _ : TopologicalSpace P := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    have hlow : IsLowerSet (Ici m) := by
      intro x z hzx hx
      have hbz : minimalComponentBot z = m :=
        (minimalComponentBot_eq_of_le hzx).trans (minimalComponentBot_eq_of_minimal hm hx)
      exact hbz ▸ minimalComponentBot_le z
    have hopen : IsOpen[scott P univ] (Ici m) := by
      rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
      refine ⟨IsUpperSet.Ici m, fun D ⟨d, hdD⟩ _ s hslub hs ↦ ?_⟩
      exact ⟨d, hdD, hlow (hslub.1 hdD) hs⟩
    have hclosed : IsClosed[scott P univ] (Ici m) := by
      rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨hlow, fun D hD ⟨d, hdD⟩ _ s hslub ↦ ?_⟩
      exact (hD hdD).trans (hslub.1 hdD)
    exact ⟨hopen, hclosed, isDirectedComplete_of_isClosed_scott hclosed⟩

/-! ### Finite-Support Transfer for Arbitrary Products -/

private lemma continuous_scott_of_scottContinuous {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ScottContinuous f) :
    @Continuous α β (scott α univ) (scott β univ) f := by
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  have _ : IsScott α univ := ⟨rfl⟩
  have _ : IsScott β univ := ⟨rfl⟩
  exact (IsScott.scottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr hf)

private lemma scott_pi_le_pi_scott {ι : Type*} (P : ι → Type*) [∀ i, Preorder (P i)] :
    scott (∀ i, P i) univ ≤ @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) := by
  classical
  refine le_iInf fun i ↦ continuous_iff_le_induced.mp ?_
  refine continuous_scott_of_scottContinuous fun D _ _ u hu ↦ ?_
  refine ⟨by rintro _ ⟨d, hd, rfl⟩; exact hu.1 hd i, fun b hb ↦ ?_⟩
  have hub : Function.update u i b ∈ upperBounds D := fun d hd j ↦ by
    by_cases hj : j = i
    · subst hj
      simpa using hb (mem_image_of_mem (fun x : ∀ k, P k ↦ x j) hd)
    · simpa [Function.update, hj] using hu.1 hd j
  simpa using hu.2 hub i

/-- Finite-support transfer for Scott topologies on arbitrary products: if `(P i)` is a family of
nonempty partial orders (in particular, nonempty dcpos) whose finite subproducts satisfy the
Scott-product equality, and only finitely many factors lack least elements, then
`scott (∀ i, P i) univ` coincides with the product of the factor Scott topologies. -/
theorem finite_support_product_scott {ι : Type*} (P : ι → Type*)
    [∀ i, Nonempty (P i)] [∀ i, PartialOrder (P i)]
    (hfin : ∀ F : Finset ι,
      scott (∀ i : F, P i.1) univ =
        @Pi.topologicalSpace F (fun i : F ↦ P i.1) (fun i : F ↦ scott (P i.1) univ))
    (hJ : {i : ι | ¬ ∃ b : P i, ∀ x : P i, b ≤ x}.Finite) :
    scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) := by
  classical
  refine le_antisymm (scott_pi_le_pi_scott P) ?_
  intro W hW
  let J : Finset ι := hJ.toFinset
  have hbot_ex : ∀ {i : ι}, i ∉ J → ∃ b : P i, ∀ x : P i, b ≤ x := by
    intro i hi
    have hi' : i ∉ {j : ι | ¬ ∃ b : P j, ∀ x : P j, b ≤ x} := by
      simpa [J] using hi
    exact Classical.not_not.mp hi'
  let bot : ∀ i, P i := fun i ↦
    if hi : i ∉ J then (hbot_ex hi).choose else Classical.arbitrary (P i)
  have hbot_le : ∀ {i : ι} (hi : i ∉ J) (x : P i), bot i ≤ x := fun {i} hi x ↦ by
    simp only [bot, hi]
    exact (hbot_ex hi).choose_spec x
  let πF (F : Finset ι) : (∀ i, P i) → (∀ i : F, P i.1) := fun x i ↦ x i.1
  let eF (F : Finset ι) : (∀ i : F, P i.1) → (∀ i, P i) := fun y i ↦
    if hi : i ∈ F then y ⟨i, hi⟩ else bot i
  have : ∀ F : Finset ι, ScottContinuous (πF F) := fun F D _ _ u hu ↦ by
    refine ⟨by rintro _ ⟨d, hd, rfl⟩ i; exact hu.1 hd i.1, fun b hb ↦ ?_⟩
    let u' : ∀ j, P j := fun j ↦ if hj : j ∈ F then b ⟨j, hj⟩ else u j
    have hu' : u' ∈ upperBounds D := fun d hd j ↦ by
      by_cases hj : j ∈ F
      · simp only [u', hj, ↓reduceDIte]
        exact hb (mem_image_of_mem (πF F) hd) ⟨j, hj⟩
      · simp only [u', hj, ↓reduceDIte]
        exact hu.1 hd j
    intro i
    simpa [u', i.2] using hu.2 hu' i.1
  have he_sc : ∀ F : Finset ι, ScottContinuous (eF F) := fun F D ⟨d₀, hd₀⟩ _ u hu ↦ by
    refine ⟨?_, fun b hb j ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩ j
      by_cases hj : j ∈ F
      · simp only [eF, hj, ↓reduceDIte]
        exact hu.1 hd ⟨j, hj⟩
      · simp only [eF, hj, ↓reduceDIte, le_rfl]
    · by_cases hj : j ∈ F
      · have hbF : (fun i : F ↦ b i.1) ∈ upperBounds D := fun d hd i ↦ by
          have hbd := hb (mem_image_of_mem (eF F) hd) i.1
          simpa [eF, i.2] using hbd
        simpa [eF, hj] using hu.2 hbF ⟨j, hj⟩
      · have hbd₀ := hb (mem_image_of_mem (eF F) hd₀) j
        simpa [eF, hj] using hbd₀
  have hxF_mono : ∀ (x : ∀ i, P i) {F₁ F₂ : Finset ι}, J ⊆ F₁ → F₁ ⊆ F₂ →
      eF F₁ (πF F₁ x) ≤ eF F₂ (πF F₂ x) := by
    intro x F₁ F₂ hJF₁ hF₁₂ i
    by_cases hi₁ : i ∈ F₁
    · have hi₂ : i ∈ F₂ := hF₁₂ hi₁
      simp [eF, πF, hi₁, hi₂]
    · by_cases hi₂ : i ∈ F₂
      · have hiJ : i ∉ J := fun hiJ ↦ hi₁ (hJF₁ hiJ)
        simpa [eF, πF, hi₁, hi₂] using hbot_le hiJ (x i)
      · simp [eF, πF, hi₁, hi₂]
  have hxF_le : ∀ (x : ∀ i, P i) {F : Finset ι}, J ⊆ F → eF F (πF F x) ≤ x := by
    intro x F hJF i
    by_cases hi : i ∈ F
    · simp [eF, πF, hi]
    · have hbi : eF F (πF F x) i = bot i := by simp [eF, hi]
      exact hbi ▸ hbot_le (fun h ↦ hi (hJF h)) (x i)
  have hW_up : IsUpperSet W := by
    let _ : TopologicalSpace (∀ i, P i) := scott (∀ i, P i) univ
    have _ : IsScott (∀ i, P i) univ := ⟨rfl⟩
    exact IsScott.isUpperSet_of_isOpen (D := univ) hW
  have hW_inacc : DirSupInacc W := by
    let _ : TopologicalSpace (∀ i, P i) := scott (∀ i, P i) univ
    have _ : IsScott (∀ i, P i) univ := ⟨rfl⟩
    exact dirSupInaccOn_univ.mp
      ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hW).2
  have hW_eq : W = ⋃ (F : Finset ι) (_ : J ⊆ F), πF F ⁻¹' (eF F ⁻¹' W) := by
    ext x
    simp only [mem_iUnion, mem_preimage]
    constructor
    · intro hxW
      let S : Set (∀ i, P i) := (fun F : Finset ι ↦ eF F (πF F x)) '' {F : Finset ι | J ⊆ F}
      have hSne : S.Nonempty := ⟨eF J (πF J x), J, Finset.Subset.refl J, rfl⟩
      have hSdir : DirectedOn (· ≤ ·) S := by
        rintro _ ⟨F₁, hJF₁, rfl⟩ _ ⟨F₂, hJF₂, rfl⟩
        exact ⟨eF (F₁ ∪ F₂) (πF (F₁ ∪ F₂) x),
          ⟨F₁ ∪ F₂, hJF₁.trans Finset.subset_union_left, rfl⟩,
          hxF_mono x hJF₁ Finset.subset_union_left,
          hxF_mono x hJF₂ Finset.subset_union_right⟩
      have hSlub : IsLUB S x := by
        refine ⟨?_, fun b hb i ↦ ?_⟩
        · rintro _ ⟨F, hJF, rfl⟩
          exact hxF_le x hJF
        · have hbi := hb ⟨insert i J, Finset.subset_insert i J, rfl⟩ i
          simpa [eF, πF] using hbi
      obtain ⟨_, ⟨F, hJF, rfl⟩, hFW⟩ := hW_inacc hSne hSdir hSlub hxW
      exact ⟨F, hJF, hFW⟩
    · rintro ⟨F, hJF, hFW⟩
      exact hW_up (hxF_le x hJF) hFW
  let _ : ∀ i, TopologicalSpace (P i) := fun i ↦ scott (P i) univ
  change IsOpen W
  rw [hW_eq]
  refine isOpen_iUnion fun F ↦ isOpen_iUnion fun _ ↦ ?_
  let _ : ∀ i : F, TopologicalSpace (P i.1) := fun i ↦ scott (P i.1) univ
  have heW_scott : IsOpen[scott (∀ i : F, P i.1) univ] (eF F ⁻¹' W) :=
    @IsOpen.preimage _ _ (scott (∀ i : F, P i.1) univ) (scott (∀ i, P i) univ) (eF F)
      (continuous_scott_of_scottContinuous (he_sc F)) W hW
  have heW_pi : IsOpen (eF F ⁻¹' W) := by
    rwa [← hfin F]
  have hπ_cont : Continuous (πF F) := continuous_pi fun i ↦ continuous_apply i.1
  exact heW_pi.preimage hπ_cont

/-! ### Arbitrary Products and Powers of L-DCPOs -/

/-- Necessity in the arbitrary L-dcpo product theorem: for any family `(P i)` of nonempty L-dcpos
(without countability or meet-continuity assumptions), equality of `scott (∀ i, P i) univ` with the
product of the factor Scott topologies forces all but finitely many factors to have least
elements. -/
theorem arbitrary_L_dcpo_product_scott_necessity {ι : Type*} (P : ι → Type*)
    [∀ i, Nonempty (P i)] [∀ i, PartialOrder (P i)] [∀ i, Order.IsLDcpo (P i)]
    (hprod : scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ)) :
    {i : ι | ¬ ∃ b : P i, ∀ x : P i, b ≤ x}.Finite := by
  classical
  by_contra hinf
  let I₀ : Set ι := {i : ι | ¬ ∃ b : P i, ∀ x : P i, b ≤ x}
  have hI₀_inf : I₀.Infinite := hinf
  let m : ∀ i, P i := fun i ↦ minimalComponentBot (Classical.arbitrary (P i))
  have hm_min : ∀ i, Minimal (· ∈ (univ : Set (P i))) (m i) :=
    fun i ↦ minimal_minimalComponentBot _
  let W : Set (∀ i, P i) := Ici m
  have hW_scott : IsOpen[scott (∀ i, P i) univ] W := by
    let _ : TopologicalSpace (∀ i, P i) := scott (∀ i, P i) univ
    have _ : IsScott (∀ i, P i) univ := ⟨rfl⟩
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    refine ⟨IsUpperSet.Ici m, fun D ⟨d₀, hd₀⟩ _ s hslub hsW ↦ ?_⟩
    have hDW : D ⊆ W := fun d hd i ↦ by
      have hds : minimalComponentBot (d i) = minimalComponentBot (s i) :=
        minimalComponentBot_eq_of_le (hslub.1 hd i)
      have hsm : minimalComponentBot (s i) = m i :=
        minimalComponentBot_eq_of_minimal (hm_min i) (hsW i)
      exact (hds.trans hsm) ▸ minimalComponentBot_le (d i)
    exact ⟨d₀, hd₀, hDW hd₀⟩
  let _ : ∀ i, TopologicalSpace (P i) := fun i ↦ scott (P i) univ
  have hW_pi : IsOpen W := by rwa [← hprod]
  obtain ⟨F, u, hu_mem, hFuW⟩ := isOpen_pi_iff.mp hW_pi m (mem_Ici.mpr le_rfl)
  obtain ⟨j, hjI₀, hjF⟩ := (hI₀_inf.sdiff F.finite_toSet).nonempty
  have hnot_uniq : ¬ ∃! n : P j, Minimal (· ∈ (univ : Set (P j))) n :=
    fun hu ↦ hjI₀ (exists_bot_iff_existsUnique_minimal.mpr hu)
  have hex_other : ∃ nj : P j, Minimal (· ∈ (univ : Set (P j))) nj ∧ nj ≠ m j := by
    by_contra hall
    push Not at hall
    exact hnot_uniq ⟨m j, hm_min j, hall⟩
  obtain ⟨nj, hnj_min, hnj_ne⟩ := hex_other
  let z : ∀ i, P i := Function.update m j nj
  have hz_pi : z ∈ (F : Set ι).pi u := fun i hi ↦ by
    have hij : i ≠ j := fun h ↦ hjF (h ▸ hi)
    simpa [z, Function.update, hij] using (hu_mem i hi).2
  have hmj_nj : m j ≤ nj := by
    simpa [W, z] using hFuW hz_pi j
  exact hnj_ne (le_antisymm (hnj_min.2 (mem_univ _) hmj_nj) hmj_nj)

/-- Arbitrary Scott-product characterization for nonempty countable meet-continuous L-dcpos: the
Scott topology on `∀ i, P i` equals the product of the factor Scott topologies if and only if only
finitely many factors lack a least element. -/
theorem arbitrary_L_dcpo_product_scott_iff {ι : Type*} (P : ι → Type*)
    [∀ i, Nonempty (P i)] [∀ i, PartialOrder (P i)] [∀ i, Order.IsLDcpo (P i)]
    [∀ i, Order.IsMeetContinuousDcpo (P i)] [∀ i, Countable (P i)] :
    scott (∀ i, P i) univ = @Pi.topologicalSpace ι P (fun i ↦ scott (P i) univ) ↔
      {i : ι | ¬ ∃ b : P i, ∀ x : P i, b ≤ x}.Finite :=
  ⟨arbitrary_L_dcpo_product_scott_necessity P,
    finite_support_product_scott P fun F ↦ ldcpo_finite_product_scott fun i : F ↦ P i.1⟩

/-- Equivalence of least elements and arbitrary power Scott-product equalities for a nonempty
countable meet-continuous L-dcpo `P`. -/
theorem arbitrary_power_scott_iff {P : Type u} [Nonempty P] [PartialOrder P]
    [Order.IsLDcpo P] [Order.IsMeetContinuousDcpo P] [Countable P] :
    List.TFAE
      [∃ b : P, ∀ x : P, b ≤ x,
       scott (ℕ → P) univ = @Pi.topologicalSpace ℕ (fun _ ↦ P) (fun _ ↦ scott P univ),
       ∀ (ι : Type v),
         scott (ι → P) univ = @Pi.topologicalSpace ι (fun _ ↦ P) (fun _ ↦ scott P univ)] := by
  tfae_have 1 → 3 := fun hb ι ↦ by
    refine (arbitrary_L_dcpo_product_scott_iff (fun _ : ι ↦ P)).mpr ?_
    have hempty : {i : ι | ¬ ∃ b : P, ∀ x : P, b ≤ x} = ∅ := by
      ext i
      simp [hb]
    rw [hempty]
    exact finite_empty
  tfae_have 3 → 2 := fun hall ↦ by
    have hulift := hall (ULift.{v} ℕ)
    let e : (ℕ → P) ≃o (ULift.{v} ℕ → P) :=
      { toFun := fun f k ↦ f k.down
        invFun := fun g n ↦ g (ULift.up n)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := ⟨fun h n ↦ h (ULift.up n), fun h k ↦ h k.down⟩ }
    have he_scott : scott (ℕ → P) univ =
        TopologicalSpace.induced e (scott (ULift.{v} ℕ → P) univ) := by
      have h1 : @Continuous (ℕ → P) (ULift.{v} ℕ → P)
          (scott (ℕ → P) univ) (scott (ULift.{v} ℕ → P) univ) e :=
        continuous_scott_of_scottContinuous fun _ _ _ _ hu ↦ by simpa [e.isLUB_image] using hu
      have h2 : @Continuous (ULift.{v} ℕ → P) (ℕ → P)
          (scott (ULift.{v} ℕ → P) univ) (scott (ℕ → P) univ) e.symm :=
        continuous_scott_of_scottContinuous fun _ _ _ _ hu ↦ by
          simpa [e.symm.isLUB_image] using hu
      let _ : TopologicalSpace (ℕ → P) := scott (ℕ → P) univ
      let _ : TopologicalSpace (ULift.{v} ℕ → P) := scott (ULift.{v} ℕ → P) univ
      exact le_antisymm (continuous_iff_le_induced.mp h1) fun U hU ↦
        isOpen_induced_iff.mpr ⟨e.symm ⁻¹' U, hU.preimage h2, by ext; simp⟩
    have he_pi : @Pi.topologicalSpace ℕ (fun _ ↦ P) (fun _ ↦ scott P univ) =
        TopologicalSpace.induced e
          (@Pi.topologicalSpace (ULift.{v} ℕ) (fun _ ↦ P) (fun _ ↦ scott P univ)) := by
      let _ : TopologicalSpace P := scott P univ
      let homeo : (ℕ → P) ≃ₜ (ULift.{v} ℕ → P) :=
        { toEquiv := e.toEquiv
          continuous_toFun := continuous_pi fun k ↦ continuous_apply k.down
          continuous_invFun := continuous_pi fun n ↦ continuous_apply (ULift.up n) }
      exact homeo.isInducing.eq_induced
    rw [he_scott, hulift, ← he_pi]
  tfae_have 2 → 1 := fun hnat ↦ by
    have hfin := arbitrary_L_dcpo_product_scott_necessity (fun _ : ℕ ↦ P) hnat
    by_contra hnbot
    have huniv : {n : ℕ | ¬ ∃ b : P, ∀ x : P, b ≤ x} = univ := by
      ext n
      simp [hnbot]
    rw [huniv] at hfin
    exact infinite_univ hfin
  tfae_finish

/-! ### Two-Element Antichain Counterexample -/

/-- Two-element type `{a, b}` carrying the equality partial order, serving as a finite
meet-continuous L-dcpo without a least element whose countable power fails the Scott-product
topology equality. -/
inductive TwoAntichain : Type
  /-- First element of the two-point antichain. -/
  | a
  /-- Second element of the two-point antichain. -/
  | b
  deriving DecidableEq

/-- `TwoAntichain` is nonempty. -/
instance : Nonempty TwoAntichain := ⟨.a⟩

/-- `TwoAntichain` is nontrivial (`a ≠ b`). -/
instance : Nontrivial TwoAntichain := ⟨⟨.a, .b, by decide⟩⟩

/-- Finite enumeration of `TwoAntichain`. -/
instance : Fintype TwoAntichain where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- `TwoAntichain` is countable. -/
instance : Countable TwoAntichain := inferInstance

/-- Equality partial order on `TwoAntichain` (`x ≤ y ↔ x = y`). -/
instance : PartialOrder TwoAntichain where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- Characterization of the partial order on `TwoAntichain` as equality. -/
@[simp, grind =]
theorem twoAntichain_le_iff {x y : TwoAntichain} : x ≤ y ↔ x = y :=
  Iff.rfl

/-- `TwoAntichain` has no least element. -/
theorem not_exists_bot_twoAntichain : ¬ ∃ m : TwoAntichain, ∀ x : TwoAntichain, m ≤ x := by
  rintro ⟨m, hm⟩
  have hma : m = .a := hm .a
  have hmb : m = .b := hm .b
  exact absurd (hma.symm.trans hmb) (by decide)

/-- `TwoAntichain` is an L-dcpo: every directed subset is a singleton and every principal ideal is
a singleton complete lattice. -/
instance : Order.IsLDcpo TwoAntichain where
  exists_isLUB {D} hDne hDdir := by
    obtain ⟨x₀, hx₀⟩ := hDne
    refine ⟨x₀, fun y hy ↦ ?_, fun _ hc ↦ hc hx₀⟩
    obtain ⟨z, _, hxz, hyz⟩ := hDdir x₀ hx₀ y hy
    exact hyz.trans hxz.symm
  exists_isLUB_Iic r _ :=
    ⟨⟨r, mem_Iic.mpr le_rfl⟩, fun x _ ↦ x.2, fun c _ ↦ (c.2 : c.1 = r).symm⟩

/-- `TwoAntichain` is meet-continuous. -/
instance : Order.IsMeetContinuousDcpo TwoAntichain where
  mem_closure_scott x D u hDne _ hDlub hxu := by
    obtain ⟨d, hdD⟩ := hDne
    have hdu : d = u := hDlub.1 hdD
    have hxd : x ≤ d := hxu.trans hdu.symm
    exact subset_closure ⟨mem_Iic.mpr le_rfl, d, hdD, hxd⟩

private lemma scott_eq_bot_of_discrete_order {α : Type*} [PartialOrder α]
    (heq : ∀ x y : α, x ≤ y → x = y) :
    scott α univ = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro U _
  let _ : TopologicalSpace α := scott α univ
  have _ : IsScott α univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨fun x y hxy hxU ↦ heq x y hxy ▸ hxU, fun D ⟨d, hdD⟩ _ u hu huU ↦ ?_⟩
  exact ⟨d, hdD, (heq d u (hu.1 hdD)).symm ▸ huU⟩

/-- The Scott topology on `TwoAntichain` is the discrete topology (`⊥`). -/
theorem scott_twoAntichain_eq_bot : scott TwoAntichain univ = ⊥ :=
  scott_eq_bot_of_discrete_order fun _ _ h ↦ h

/-- The Scott topology on the countable power `ℕ → TwoAntichain` is the discrete topology (`⊥`). -/
theorem scott_nat_twoAntichain_eq_bot : scott (ℕ → TwoAntichain) univ = ⊥ :=
  scott_eq_bot_of_discrete_order fun _ _ h ↦ funext fun n ↦ h n

/-- Equipped with its Scott topology, `ℕ → TwoAntichain` is a discrete topological space. -/
theorem discreteTopology_scott_nat_twoAntichain :
    @DiscreteTopology (ℕ → TwoAntichain) (scott (ℕ → TwoAntichain) univ) :=
  @DiscreteTopology.mk (ℕ → TwoAntichain) (scott (ℕ → TwoAntichain) univ)
    scott_nat_twoAntichain_eq_bot

/-- The countable product of the Scott topologies on `TwoAntichain` is not the discrete topology
(`⊥`), since basic open neighborhoods restrict only finitely many coordinates. -/
theorem pi_scott_nat_twoAntichain_ne_bot :
    @Pi.topologicalSpace ℕ (fun _ ↦ TwoAntichain) (fun _ ↦ scott TwoAntichain univ) ≠ ⊥ := by
  intro hbot
  let _ : TopologicalSpace TwoAntichain := scott TwoAntichain univ
  let f₀ : ℕ → TwoAntichain := fun _ ↦ .a
  have hopen : IsOpen ({f₀} : Set (ℕ → TwoAntichain)) := by
    change IsOpen[@Pi.topologicalSpace ℕ (fun _ ↦ TwoAntichain)
      (fun _ ↦ scott TwoAntichain univ)] {f₀}
    rw [hbot]
    exact trivial
  obtain ⟨F, u, hu_mem, hFu⟩ := isOpen_pi_iff.mp hopen f₀ rfl
  let k : ℕ := F.sup id + 1
  have hkF : k ∉ F := fun hk ↦ by
    have hle : k ≤ F.sup id := Finset.le_sup (f := id) hk
    omega
  let g : ℕ → TwoAntichain := Function.update f₀ k .b
  have hg_mem : g ∈ (F : Set ℕ).pi u := fun n hn ↦ by
    have hnk : n ≠ k := fun h ↦ hkF (h ▸ hn)
    simpa [g, Function.update, hnk] using (hu_mem n hn).2
  have hgf₀ : g = f₀ := mem_singleton_iff.mp (hFu hg_mem)
  have hba : TwoAntichain.b = TwoAntichain.a := by
    simpa [g, f₀] using congrFun hgf₀ k
  exact absurd hba (by decide)

/-- The countable product of the Scott topologies on `TwoAntichain` is not discrete. -/
theorem not_discreteTopology_pi_scott_nat_twoAntichain :
    ¬ @DiscreteTopology (ℕ → TwoAntichain)
        (@Pi.topologicalSpace ℕ (fun _ ↦ TwoAntichain) (fun _ ↦ scott TwoAntichain univ)) :=
  fun h ↦ pi_scott_nat_twoAntichain_ne_bot h.eq_bot

/-- The Scott topology on `ℕ → TwoAntichain` is strictly finer than the countable product of the
Scott topologies on `TwoAntichain`. -/
theorem scott_nat_twoAntichain_lt_pi :
    scott (ℕ → TwoAntichain) univ <
      @Pi.topologicalSpace ℕ (fun _ ↦ TwoAntichain) (fun _ ↦ scott TwoAntichain univ) :=
  lt_of_le_of_ne (scott_pi_le_pi_scott fun _ : ℕ ↦ TwoAntichain)
    (scott_nat_twoAntichain_eq_bot.symm ▸ pi_scott_nat_twoAntichain_ne_bot.symm)

/-- The Scott topology on `ℕ → TwoAntichain` does not equal the countable product of the Scott
topologies on `TwoAntichain`. -/
theorem scott_nat_twoAntichain_ne_pi :
    scott (ℕ → TwoAntichain) univ ≠
      @Pi.topologicalSpace ℕ (fun _ ↦ TwoAntichain) (fun _ ↦ scott TwoAntichain univ) :=
  scott_nat_twoAntichain_lt_pi.ne

end Papers.arxiv_2609_21274
