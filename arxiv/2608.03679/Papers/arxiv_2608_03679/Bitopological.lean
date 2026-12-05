module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.PairwiseStone
public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Inseparable

/-!
# Bitopological Properties, Specialization Orders, and Prime Filter Separation

This module formalizes Section 3.1, the specialization-order and prime-filter prerequisites of
Section 3.2, and the topological homeomorphism and bihomeomorphism lemmas of Section 4.1 from
Joseph McDonald and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan algebra*
(`arXiv:2608.03679v1`), strictly inside `namespace Papers.«arxiv-2608.03679»`:

- **Pairwise compactness and separation (Section 3.1)**:
  - Characterization of pairwise zero-dimensionality in terms of $(\tau_1, \delta_2)$-biclopen and
    $(\delta_1, \tau_2)$-biclopen neighborhood bases (`isPairwiseZeroDimensional_iff_forall_mem`).
  - Equivalence between pairwise compactness and $\delta_1 \subseteq \sigma_2$,
    $\delta_2 \subseteq \sigma_1$ (`isPairwiseCompact_iff_isClosed_subset_isCompact`).
  - Biclopen separation of distinct points (`exists_disjoint_biclopen_of_ne`,
    `exists_biclopen₁₂_sep_of_ne`).
- **Specialization orders and twist continuity (Section 3.2)**:
  - Equivalence between pairwise Hausdorffness and $T_0$ in both topologies on pairwise
    zero-dimensional spaces (`isPairwiseHausdorff_iff_t0`).
  - Specialization order `specLe`, duality $x \le_{\tau_1} y \iff y \le_{\tau_2} x$
    (`specLe₁_iff_specLe₂_swap`), order-inversion of twist continuous maps
    (`twistContinuous_antitone_specLe`), and topological homeomorphism for twist continuous
    involutions (`homeomorph₁₂_of_twistContinuous_involutive`).
- **Compact-to-Hausdorff and bitopological bihomeomorphisms (Section 4.1)**:
  - `topology_lemma`, `bihomeomorph_of_bicontinuous_bijective_of_biclopen_image`,
    `bihomeomorph_of_bicontinuous_bijective_of_strong`, and a concrete two-point `PS4DSpace`
    witness `discreteBool_to_sierpinskiBitop_not_bihomeomorph` showing that an arbitrary
    bicontinuous bijection between `PS4DSpace`s need not have a bicontinuous inverse without
    order/biclopen preservation.
- **Prime Filter Theorem (`prime_filter_theorem`)** and generated filters/ideals
  (`pfilterSpan`, `idealSpan`).

## Main declarations

- `Papers.«arxiv-2608.03679».isPairwiseCompact_iff_isClosed_subset_isCompact`: characterization of
  pairwise compactness via cross-topology compactness of closed sets.
- `Papers.«arxiv-2608.03679».exists_disjoint_biclopen_of_ne`,
  `isPairwiseHausdorff_iff_t0`: biclopen separation and $T_0$ characterization.
- `Papers.«arxiv-2608.03679».specLe₁_iff_specLe₂_swap`,
  `twistContinuous_antitone_specLe`, `homeomorph₁₂_of_twistContinuous_involutive`: specialization
  orders and twist continuous involutions.
- `Papers.«arxiv-2608.03679».topology_lemma`,
  `bihomeomorph_of_bicontinuous_bijective_of_biclopen_image`: homeomorphism and bihomeomorphism
  criteria.
- `Papers.«arxiv-2608.03679».prime_filter_theorem`, `pfilterSpan`, `idealSpan`: Prime Filter
  Theorem and generated filters and ideals.

## Source correspondence

Formalizes Section 3.1 (Remark 3.2, Proposition 3.3 `\label{p:compact}`, Lemma 3.5
`\label{l:injectivity}`), Section 3.2 (Definition 3.6, `main.tex:223`, Lemmas 3.7 and 3.8,
Remark 3.10, Theorem 3.11 `\label{prime filter theorem}`), and Section 4.1 (Lemma 4.1
`\label{topology lemma}` and `main.tex:483`) of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open BitopologicalSpace

/-! ### Pairwise zero-dimensionality, compactness, and biclopen separation -/

section Section31

variable {X : Type*}

/-- A bitopological space is pairwise zero-dimensional if and only if $(\tau_1, \delta_2)$-biclopen
sets form neighborhood bases for $\tau_1$-open sets and $(\delta_1, \tau_2)$-biclopen sets form
neighborhood bases for $\tau_2$-open sets. -/
theorem isPairwiseZeroDimensional_iff_forall_mem {B : BitopologicalSpace X} :
    B.IsPairwiseZeroDimensional ↔
      (∀ U : Set X, B.IsOpen₁ U → ∀ x ∈ U, ∃ V : Set X, B.IsBiclopen₁₂ V ∧ x ∈ V ∧ V ⊆ U) ∧
      (∀ U : Set X, B.IsOpen₂ U → ∀ x ∈ U, ∃ V : Set X, B.IsBiclopen₂₁ V ∧ x ∈ V ∧ V ⊆ U) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun U hU x hx ↦ ?_, fun U hU x hx ↦ ?_⟩
    · let _ := B.top₁
      exact h₁.isOpen_iff.mp hU x hx
    · let _ := B.top₂
      exact h₂.isOpen_iff.mp hU x hx
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · let _ := B.top₁
      exact TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun U hU ↦ hU.1) (fun x U hx hU ↦ h₁ U hU x hx)
    · let _ := B.top₂
      exact TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun U hU ↦ hU.2) (fun x U hx hU ↦ h₂ U hU x hx)

/-- In a pairwise zero-dimensional space, every point of a $\tau_1$-open set has a
$(\tau_1, \delta_2)$-biclopen sub-neighborhood. -/
lemma exists_biclopen₁₂_subset {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) {U : Set X} (hU : B.IsOpen₁ U) {x : X} (hx : x ∈ U) :
    ∃ V : Set X, B.IsBiclopen₁₂ V ∧ x ∈ V ∧ V ⊆ U :=
  (isPairwiseZeroDimensional_iff_forall_mem.mp hzd).1 U hU x hx

/-- In a pairwise zero-dimensional space, every point of a $\tau_2$-open set has a
$(\delta_1, \tau_2)$-biclopen sub-neighborhood. -/
lemma exists_biclopen₂₁_subset {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) {U : Set X} (hU : B.IsOpen₂ U) {x : X} (hx : x ∈ U) :
    ∃ V : Set X, B.IsBiclopen₂₁ V ∧ x ∈ V ∧ V ⊆ U :=
  (isPairwiseZeroDimensional_iff_forall_mem.mp hzd).2 U hU x hx

/-- In a pairwise compact bitopological space, every $\tau_1$-closed subset is $\tau_2$-compact. -/
lemma isCompact₂_of_isClosed₁ {B : BitopologicalSpace X}
    (hc : B.IsPairwiseCompact) {F : Set X} (hF : B.IsClosed₁ F) : B.IsCompact₂ F := by
  classical
  let _ := B.top₂
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hFU ↦ ?_
  let cov : Option ι → Set X := Option.elim' Fᶜ U
  have hcov_open : ∀ i : Option ι, B.IsOpen₁ (cov i) ∨ B.IsOpen₂ (cov i) := by
    rintro (_ | i)
    · exact Or.inl (isOpen₁_compl_iff.mpr hF)
    · exact Or.inr (hUopen i)
  have hcov_univ : Set.univ ⊆ ⋃ i : Option ι, cov i := fun x _ ↦ by
    by_cases hx : x ∈ F
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hFU hx)
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover cov hcov_open hcov_univ
  refine ⟨s.biUnion (Option.elim' ∅ fun j ↦ {j}), fun x hxF ↦ ?_⟩
  obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  rcases i with _ | i
  · exact False.elim (hxi hxF)
  · exact Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_biUnion.mpr ⟨some i, his, Finset.mem_singleton_self i⟩, hxi⟩

/-- In a pairwise compact bitopological space, every $\tau_2$-closed subset is $\tau_1$-compact. -/
lemma isCompact₁_of_isClosed₂ {B : BitopologicalSpace X}
    (hc : B.IsPairwiseCompact) {F : Set X} (hF : B.IsClosed₂ F) : B.IsCompact₁ F := by
  classical
  let _ := B.top₁
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hFU ↦ ?_
  let cov : Option ι → Set X := Option.elim' Fᶜ U
  have hcov_open : ∀ i : Option ι, B.IsOpen₁ (cov i) ∨ B.IsOpen₂ (cov i) := by
    rintro (_ | i)
    · exact Or.inr (isOpen₂_compl_iff.mpr hF)
    · exact Or.inl (hUopen i)
  have hcov_univ : Set.univ ⊆ ⋃ i : Option ι, cov i := fun x _ ↦ by
    by_cases hx : x ∈ F
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hFU hx)
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover cov hcov_open hcov_univ
  refine ⟨s.biUnion (Option.elim' ∅ fun j ↦ {j}), fun x hxF ↦ ?_⟩
  obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  rcases i with _ | i
  · exact False.elim (hxi hxF)
  · exact Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_biUnion.mpr ⟨some i, his, Finset.mem_singleton_self i⟩, hxi⟩

/-- A bitopological space $(X; \tau_1, \tau_2)$ is pairwise compact if and only if every
$\tau_1$-closed set is $\tau_2$-compact and every $\tau_2$-closed set is $\tau_1$-compact. -/
theorem isPairwiseCompact_iff_isClosed_subset_isCompact (B : BitopologicalSpace X) :
    B.IsPairwiseCompact ↔
      (∀ F : Set X, B.IsClosed₁ F → B.IsCompact₂ F) ∧
      (∀ F : Set X, B.IsClosed₂ F → B.IsCompact₁ F) := by
  refine ⟨fun hc ↦ ⟨fun _ hF ↦ isCompact₂_of_isClosed₁ hc hF,
      fun _ hF ↦ isCompact₁_of_isClosed₂ hc hF⟩, ?_⟩
  rintro ⟨h12, h21⟩ S hS hScov
  let S₁ : Set (Set X) := {U ∈ S | B.IsOpen₁ U}
  let S₂ : Set (Set X) := {U ∈ S | B.IsOpen₂ U}
  have hV₁ : B.IsOpen₁ (⋃₀ S₁) := IsOpen₁.sUnion fun _ hU ↦ hU.2
  have hC₁ : B.IsCompact₂ (⋃₀ S₁)ᶜ := h12 _ (isOpen₁_compl_iff.mp (by simpa using hV₁))
  have hC₁_sub : (⋃₀ S₁)ᶜ ⊆ ⋃ U : S₂, (U : Set X) := fun x hx ↦ by
    obtain ⟨U, hUS, hxU⟩ := hScov (Set.mem_univ x)
    rcases hS U hUS with hU₁ | hU₂
    · exact False.elim (hx (Set.mem_sUnion.mpr ⟨U, ⟨hUS, hU₁⟩, hxU⟩))
    · exact Set.mem_iUnion.mpr ⟨⟨U, hUS, hU₂⟩, hxU⟩
  have hC₁_elim : ∃ t₂ : Finset S₂, (⋃₀ S₁)ᶜ ⊆ ⋃ U ∈ t₂, (U : Set X) := by
    let _ := B.top₂
    have hC₁' : IsCompact (⋃₀ S₁)ᶜ := hC₁
    exact hC₁'.elim_finite_subcover (fun U : S₂ ↦ (U : Set X)) (fun U ↦ U.2.2) hC₁_sub
  obtain ⟨t₂, ht₂cov⟩ := hC₁_elim
  let T₂ : Set (Set X) := Subtype.val '' (t₂ : Set S₂)
  have hT₂S₂ : T₂ ⊆ S₂ := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hT₂fin : T₂.Finite := t₂.finite_toSet.image Subtype.val
  have hT₂cov : (⋃₀ S₁)ᶜ ⊆ ⋃₀ T₂ := fun x hx ↦ by
    obtain ⟨u, hut₂, hxu⟩ := Set.mem_iUnion₂.mp (ht₂cov hx)
    exact Set.mem_sUnion.mpr ⟨u.1, ⟨u, hut₂, rfl⟩, hxu⟩
  have hW₂_open : B.IsOpen₂ (⋃₀ T₂) := IsOpen₂.sUnion fun U hU ↦ (hT₂S₂ hU).2
  have hC₂ : B.IsCompact₁ (⋃₀ T₂)ᶜ := h21 _ (isOpen₂_compl_iff.mp (by simpa using hW₂_open))
  have hC₂_sub : (⋃₀ T₂)ᶜ ⊆ ⋃ U : S₁, (U : Set X) := fun x hx ↦ by
    have hxS₁ : x ∈ ⋃₀ S₁ := by
      by_contra hnot
      exact hx (hT₂cov hnot)
    obtain ⟨U, hUS₁, hxU⟩ := Set.mem_sUnion.mp hxS₁
    exact Set.mem_iUnion.mpr ⟨⟨U, hUS₁⟩, hxU⟩
  have hC₂_elim : ∃ t₁ : Finset S₁, (⋃₀ T₂)ᶜ ⊆ ⋃ U ∈ t₁, (U : Set X) := by
    let _ := B.top₁
    have hC₂' : IsCompact (⋃₀ T₂)ᶜ := hC₂
    exact hC₂'.elim_finite_subcover (fun U : S₁ ↦ (U : Set X)) (fun U ↦ U.2.2) hC₂_sub
  obtain ⟨t₁, ht₁cov⟩ := hC₂_elim
  let T₁ : Set (Set X) := Subtype.val '' (t₁ : Set S₁)
  have hT₁S₁ : T₁ ⊆ S₁ := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hT₁fin : T₁.Finite := t₁.finite_toSet.image Subtype.val
  have hT₁cov : (⋃₀ T₂)ᶜ ⊆ ⋃₀ T₁ := fun x hx ↦ by
    obtain ⟨u, hut₁, hxu⟩ := Set.mem_iUnion₂.mp (ht₁cov hx)
    exact Set.mem_sUnion.mpr ⟨u.1, ⟨u, hut₁, rfl⟩, hxu⟩
  refine ⟨T₁ ∪ T₂, Set.union_subset (hT₁S₁.trans fun _ h ↦ h.1) (hT₂S₂.trans fun _ h ↦ h.1),
    hT₁fin.union hT₂fin, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ ⋃₀ T₂
  · obtain ⟨U, hU, hxU⟩ := hx
    exact Set.mem_sUnion.mpr ⟨U, Or.inr hU, hxU⟩
  · obtain ⟨U, hU, hxU⟩ := hT₁cov hx
    exact Set.mem_sUnion.mpr ⟨U, Or.inl hU, hxU⟩

/-- In a pairwise zero-dimensional and pairwise Hausdorff bitopological space, any two distinct
points $x \neq y$ are separated by disjoint biclopen sets $U \in \tau_1 \cap \delta_2$ and
$V \in \tau_2 \cap \delta_1$ with either $x \in U, y \in V$ or $y \in U, x \in V$. -/
theorem exists_disjoint_biclopen_of_ne {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) (hh : B.IsPairwiseHausdorff)
    {x y : X} (hne : x ≠ y) :
    ∃ U V : Set X, B.IsBiclopen₁₂ U ∧ B.IsBiclopen₂₁ V ∧ Disjoint U V ∧
      ((x ∈ U ∧ y ∈ V) ∨ (y ∈ U ∧ x ∈ V)) := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hdisj, hsep⟩ := hh hne
  rcases hsep with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨U, hUbic, hxU, hUU₀⟩ := exists_biclopen₁₂_subset hzd hU₀ hx
    obtain ⟨V, hVbic, hyV, hVV₀⟩ := exists_biclopen₂₁_subset hzd hV₀ hy
    exact ⟨U, V, hUbic, hVbic, hdisj.mono hUU₀ hVV₀, Or.inl ⟨hxU, hyV⟩⟩
  · obtain ⟨U, hUbic, hyU, hUU₀⟩ := exists_biclopen₁₂_subset hzd hU₀ hy
    obtain ⟨V, hVbic, hxV, hVV₀⟩ := exists_biclopen₂₁_subset hzd hV₀ hx
    exact ⟨U, V, hUbic, hVbic, hdisj.mono hUU₀ hVV₀, Or.inr ⟨hyU, hxV⟩⟩

/-- Under Kelly's strong pairwise Hausdorff condition together with pairwise zero-dimensionality,
any two distinct points $x \neq y$ admit disjoint $U \in \tau_1 \cap \delta_2$ ($x \in U$) and
$V \in \tau_2 \cap \delta_1$ ($y \in V$). -/
theorem exists_disjoint_biclopen_of_strong {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) (hh : B.IsStrongPairwiseHausdorff)
    {x y : X} (hne : x ≠ y) :
    ∃ U V : Set X, B.IsBiclopen₁₂ U ∧ B.IsBiclopen₂₁ V ∧ Disjoint U V ∧ x ∈ U ∧ y ∈ V := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hdisj, hx, hy⟩ := hh hne
  obtain ⟨U, hUbic, hxU, hUU₀⟩ := exists_biclopen₁₂_subset hzd hU₀ hx
  obtain ⟨V, hVbic, hyV, hVV₀⟩ := exists_biclopen₂₁_subset hzd hV₀ hy
  exact ⟨U, V, hUbic, hVbic, hdisj.mono hUU₀ hVV₀, hxU, hyV⟩

/-- In a pairwise zero-dimensional and pairwise Hausdorff bitopological space, any two distinct
points $x \neq y$ are separated by some `Biclopen₁₂ B` element containing exactly one of them. -/
theorem exists_biclopen₁₂_sep_of_ne {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) (hh : B.IsPairwiseHausdorff)
    {x y : X} (hne : x ≠ y) :
    ∃ U : Biclopen₁₂ B, (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U) := by
  obtain ⟨U, V, hU, _, hdisj, hsep⟩ := exists_disjoint_biclopen_of_ne hzd hh hne
  refine ⟨⟨U, hU.1, hU.2⟩, ?_⟩
  rcases hsep with ⟨hxU, hyV⟩ | ⟨hyU, hxV⟩
  · exact Or.inl ⟨hxU, fun hyU ↦ Set.disjoint_left.mp hdisj hyU hyV⟩
  · exact Or.inr ⟨hyU, fun hxU ↦ Set.disjoint_left.mp hdisj hxU hxV⟩

end Section31

/-! ### Separation, specialization orders, and twist continuity -/

section Specialization

variable {X : Type*}

/-- Every pairwise Hausdorff bitopological space is $T_0$ in its first topology $\tau_1$. -/
theorem t0Space₁_of_isPairwiseHausdorff {B : BitopologicalSpace X}
    (hh : B.IsPairwiseHausdorff) : @T0Space X B.top₁ := by
  let _ := B.top₁
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_contra hne
  obtain ⟨U, V, hU, _, hdisj, hsep⟩ := hh hne
  rcases hsep with ⟨hxU, hyV⟩ | ⟨hyU, hxV⟩
  · have hyU : y ∈ U := (inseparable_iff_forall_isOpen.mp hxy U hU).mp hxU
    exact Set.disjoint_left.mp hdisj hyU hyV
  · have hxU : x ∈ U := (inseparable_iff_forall_isOpen.mp hxy U hU).mpr hyU
    exact Set.disjoint_left.mp hdisj hxU hxV

/-- Every pairwise Hausdorff bitopological space is $T_0$ in its second topology $\tau_2$. -/
theorem t0Space₂_of_isPairwiseHausdorff {B : BitopologicalSpace X}
    (hh : B.IsPairwiseHausdorff) : @T0Space X B.top₂ := by
  let _ := B.top₂
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_contra hne
  obtain ⟨U, V, _, hV, hdisj, hsep⟩ := hh hne
  rcases hsep with ⟨hxU, hyV⟩ | ⟨hyU, hxV⟩
  · have hxV : x ∈ V := (inseparable_iff_forall_isOpen.mp hxy V hV).mpr hyV
    exact Set.disjoint_left.mp hdisj hxU hxV
  · have hyV : y ∈ V := (inseparable_iff_forall_isOpen.mp hxy V hV).mp hxV
    exact Set.disjoint_left.mp hdisj hyU hyV

/-- Specialization preorder $x \le_\tau y \iff x \in \overline{\{y\}}$ on a topological space.
Note that `specLe τ x y` corresponds to `y ⤳ x` in Mathlib's `Specializes` convention. -/
@[expose] def specLe (τ : TopologicalSpace X) (x y : X) : Prop :=
  x ∈ @closure X τ {y}

lemma specLe_def (τ : TopologicalSpace X) (x y : X) :
    specLe τ x y = (x ∈ @closure X τ {y}) := rfl

lemma specLe_iff_specializes (τ : TopologicalSpace X) (x y : X) :
    specLe τ x y ↔ @Specializes X τ y x := by
  let _ := τ
  exact specializes_iff_mem_closure.symm

lemma specLe_iff_forall_isOpen (τ : TopologicalSpace X) (x y : X) :
    specLe τ x y ↔ ∀ U : Set X, @IsOpen X τ U → x ∈ U → y ∈ U := by
  let _ := τ
  rw [specLe_iff_specializes, specializes_iff_forall_open]

lemma specLe_iff_forall_isClosed (τ : TopologicalSpace X) (x y : X) :
    specLe τ x y ↔ ∀ F : Set X, @IsClosed X τ F → y ∈ F → x ∈ F := by
  let _ := τ
  rw [specLe_iff_specializes, specializes_iff_forall_closed]

lemma specLe_refl (τ : TopologicalSpace X) (x : X) : specLe τ x x :=
  (specLe_iff_specializes τ x x).mpr (@specializes_rfl X τ x)

lemma specLe_trans (τ : TopologicalSpace X) {x y z : X}
    (hxy : specLe τ x y) (hyz : specLe τ y z) : specLe τ x z := by
  rw [specLe_iff_specializes] at hxy hyz ⊢
  exact hyz.trans hxy

lemma specLe_antisymm (τ : TopologicalSpace X) (ht0 : @T0Space X τ) {x y : X}
    (hxy : specLe τ x y) (hyx : specLe τ y x) : x = y := by
  rw [specLe_iff_specializes] at hxy hyx
  let _ := τ
  exact (hyx.antisymm hxy).eq

/-- Partial order structure on $X$ induced by the specialization order `specLe τ` of a $T_0$
topology. -/
@[expose, instance_reducible]
def specPartialOrder (τ : TopologicalSpace X) (ht0 : @T0Space X τ) : PartialOrder X where
  le := specLe τ
  le_refl := specLe_refl τ
  le_trans _ _ _ := specLe_trans τ
  le_antisymm _ _ := specLe_antisymm τ ht0

/-- In a pairwise zero-dimensional space, whenever $\neg (x \le_{\tau_1} y)$, there exist disjoint
biclopen sets $U \in \tau_1 \cap \delta_2$ ($x \in U$) and $V \in \tau_2 \cap \delta_1$
($y \in V$). -/
theorem exists_disjoint_biclopen_of_not_specLe₁ {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) {x y : X} (hnot : ¬ specLe B.top₁ x y) :
    ∃ U V : Set X, B.IsBiclopen₁₂ U ∧ B.IsBiclopen₂₁ V ∧ Disjoint U V ∧ x ∈ U ∧ y ∈ V := by
  rw [specLe_iff_forall_isOpen] at hnot
  push Not at hnot
  obtain ⟨W, hW, hxW, hyW⟩ := hnot
  obtain ⟨U, hUbic, hxU, hUW⟩ := exists_biclopen₁₂_subset hzd hW hxW
  refine ⟨U, Uᶜ, hUbic, isBiclopen₂₁_compl_iff.mpr hUbic, disjoint_compl_right, hxU,
    fun hyU ↦ hyW (hUW hyU)⟩

/-- For any pairwise zero-dimensional bitopological space, pairwise Hausdorffness is equivalent to
both underlying topologies $\tau_1$ and $\tau_2$ being $T_0$. -/
theorem isPairwiseHausdorff_iff_t0 {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) :
    B.IsPairwiseHausdorff ↔ @T0Space X B.top₁ ∧ @T0Space X B.top₂ := by
  refine ⟨fun hh ↦ ⟨t0Space₁_of_isPairwiseHausdorff hh, t0Space₂_of_isPairwiseHausdorff hh⟩, ?_⟩
  rintro ⟨ht0₁, _⟩ x y hne
  by_cases hxy : specLe B.top₁ x y
  · have hyx : ¬ specLe B.top₁ y x := fun hyx ↦ hne (specLe_antisymm B.top₁ ht0₁ hxy hyx)
    obtain ⟨U, V, hU, hV, hdisj, hyU, hxV⟩ := exists_disjoint_biclopen_of_not_specLe₁ hzd hyx
    exact ⟨U, V, hU.1, hV.2, hdisj, Or.inr ⟨hyU, hxV⟩⟩
  · obtain ⟨U, V, hU, hV, hdisj, hxU, hyV⟩ := exists_disjoint_biclopen_of_not_specLe₁ hzd hxy
    exact ⟨U, V, hU.1, hV.2, hdisj, Or.inl ⟨hxU, hyV⟩⟩

/-- In a pairwise zero-dimensional bitopological space, the two specialization preorders are
converse to one another: $x \le_{\tau_1} y \iff y \le_{\tau_2} x$. -/
theorem specLe₁_iff_specLe₂_swap {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) (x y : X) :
    specLe B.top₁ x y ↔ specLe B.top₂ y x := by
  constructor
  · intro hxy
    rw [specLe_iff_forall_isClosed]
    intro V hV hxV
    by_contra hyV
    have hVcompl : B.IsOpen₂ Vᶜ := isOpen₂_compl_iff.mpr hV
    obtain ⟨U, hUbic, hyU, hUVc⟩ := exists_biclopen₂₁_subset hzd hVcompl hyV
    have hxU : x ∈ U := (specLe_iff_forall_isClosed B.top₁ x y).mp hxy U hUbic.1 hyU
    exact hUVc hxU hxV
  · intro hyx
    rw [specLe_iff_forall_isClosed]
    intro U hU hyU
    by_contra hxU
    have hUcompl : B.IsOpen₁ Uᶜ := isOpen₁_compl_iff.mpr hU
    obtain ⟨V, hVbic, hxV, hVUc⟩ := exists_biclopen₁₂_subset hzd hUcompl hxU
    have hyV : y ∈ V := (specLe_iff_forall_isClosed B.top₂ y x).mp hyx V hVbic.2 hxV
    exact hVUc hyV hyU

/-- Any twist continuous self-map $g : X \to X$ on a pairwise zero-dimensional bitopological space
reverses both specialization orders $\le_{\tau_1}$ and $\le_{\tau_2}$. -/
theorem twistContinuous_antitone_specLe {B : BitopologicalSpace X}
    (hzd : B.IsPairwiseZeroDimensional) {g : X → X} (hg : B.TwistContinuous g) :
    (∀ ⦃x y : X⦄, specLe B.top₁ x y → specLe B.top₁ (g y) (g x)) ∧
    (∀ ⦃x y : X⦄, specLe B.top₂ x y → specLe B.top₂ (g y) (g x)) := by
  constructor
  · intro x y hxy
    rw [specLe_iff_forall_isOpen]
    intro U hU hgyU
    have hgU : B.IsOpen₂ (g ⁻¹' U) := hg.isOpen₂_preimage hU
    have hxy₂ : specLe B.top₂ y x := (specLe₁_iff_specLe₂_swap hzd x y).mp hxy
    exact (specLe_iff_forall_isOpen B.top₂ y x).mp hxy₂ (g ⁻¹' U) hgU hgyU
  · intro x y hxy
    rw [specLe_iff_forall_isOpen]
    intro U hU hgyU
    have hgU : B.IsOpen₁ (g ⁻¹' U) := hg.isOpen₁_preimage hU
    have hxy₁ : specLe B.top₁ y x := (specLe₁_iff_specLe₂_swap hzd y x).mpr hxy
    exact (specLe_iff_forall_isOpen B.top₁ y x).mp hxy₁ (g ⁻¹' U) hgU hgyU

/-- Every twist continuous involution $g : X \to X$ on $(X; \tau_1, \tau_2)$ defines a topological
homeomorphism between $(X, \tau_1)$ and $(X, \tau_2)$. -/
@[expose] def homeomorph₁₂_of_twistContinuous_involutive {B : BitopologicalSpace X} {g : X → X}
    (hg : B.TwistContinuous g) (hinv : Function.Involutive g) :
    @Homeomorph X X B.top₁ B.top₂ :=
  @Homeomorph.mk X X B.top₁ B.top₂ ⟨g, g, hinv, hinv⟩ hg.2 hg.1

end Specialization

/-! ### Homeomorphisms, bihomeomorphisms, and two-point `PS4DSpace` separating models -/

section Homeomorphisms

/-- Any continuous bijection from a compact space (in particular a compact Hausdorff space) to a
Hausdorff space is a homeomorphism. -/
@[expose] noncomputable def topology_lemma {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : X ≃ Y) (hf : Continuous f) : X ≃ₜ Y :=
  hf.homeoOfEquivCompactToT2

/-- Any bicontinuous bijection $f : X \simeq Y$ whose domain is pairwise zero-dimensional and that
maps $(\tau_1, \delta_2)$-biclopen sets into $\tau'_1$-open sets and $(\delta_1, \tau_2)$-biclopen
sets into $\tau'_2$-open sets is a bihomeomorphism. -/
@[expose] def bihomeomorph_of_bicontinuous_bijective_of_biclopen_image {X Y : Type*}
    {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    (hzd : B₁.IsPairwiseZeroDimensional) (f : X ≃ Y) (hf : B₁.Bicontinuous B₂ f)
    (himg₁ : ∀ ⦃U : Set X⦄, B₁.IsBiclopen₁₂ U → B₂.IsOpen₁ (f '' U))
    (himg₂ : ∀ ⦃V : Set X⦄, B₁.IsBiclopen₂₁ V → B₂.IsOpen₂ (f '' V)) :
    BitopHomeomorph B₁ B₂ where
  toEquiv := f
  bicontinuous_toFun := hf
  bicontinuous_invFun := by
    refine ⟨(@continuous_def Y X B₂.top₁ B₁.top₁ f.symm).mpr fun W hW ↦ ?_,
      (@continuous_def Y X B₂.top₂ B₁.top₂ f.symm).mpr fun W hW ↦ ?_⟩
    · rw [← f.image_eq_preimage_symm]
      refine (@isOpen_iff_forall_mem_open Y B₂.top₁ (f '' W)).mpr ?_
      rintro _ ⟨x, hxW, rfl⟩
      obtain ⟨U, hU, hxU, hUW⟩ := exists_biclopen₁₂_subset hzd hW hxW
      exact ⟨f '' U, Set.image_mono hUW, himg₁ hU, Set.mem_image_of_mem f hxU⟩
    · rw [← f.image_eq_preimage_symm]
      refine (@isOpen_iff_forall_mem_open Y B₂.top₂ (f '' W)).mpr ?_
      rintro _ ⟨x, hxW, rfl⟩
      obtain ⟨V, hV, hxV, hVW⟩ := exists_biclopen₂₁_subset hzd hW hxW
      exact ⟨f '' V, Set.image_mono hVW, himg₂ hV, Set.mem_image_of_mem f hxV⟩

private lemma isClosed₁_of_isCompact₂_of_strong {X : Type*} {B : BitopologicalSpace X}
    (hh : B.IsStrongPairwiseHausdorff) {K : Set X} (hK : B.IsCompact₂ K) : B.IsClosed₁ K := by
  rw [← isOpen₁_compl_iff]
  let _ := B.top₁
  refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
  have hsep : ∀ k : K, ∃ U V : Set X,
      B.IsOpen₁ U ∧ B.IsOpen₂ V ∧ Disjoint U V ∧ z ∈ U ∧ (k : X) ∈ V :=
    fun k ↦ hh (fun hzk ↦ hz (hzk ▸ k.2))
  choose U V hU hV hdisj hzU hkV using hsep
  have hKcov : K ⊆ ⋃ k : K, V k := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hkV ⟨y, hy⟩⟩
  have hfin : ∃ s : Finset K, K ⊆ ⋃ k ∈ s, V k := by
    let _ := B.top₂
    have hK' : IsCompact K := hK
    exact hK'.elim_finite_subcover V hV hKcov
  obtain ⟨s, hs⟩ := hfin
  refine ⟨⋂ k ∈ s, U k, fun w hw hwK ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, hks, hwk⟩ := Set.mem_iUnion₂.mp (hs hwK)
    exact Set.disjoint_left.mp (hdisj k) (Set.mem_iInter₂.mp hw k hks) hwk
  · exact isOpen_biInter_finset fun k _ ↦ hU k
  · exact Set.mem_iInter₂.mpr fun k _ ↦ hzU k

private lemma isClosed₂_of_isCompact₁_of_strong {X : Type*} {B : BitopologicalSpace X}
    (hh : B.IsStrongPairwiseHausdorff) {K : Set X} (hK : B.IsCompact₁ K) : B.IsClosed₂ K := by
  rw [← isOpen₂_compl_iff]
  let _ := B.top₂
  refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
  have hsep : ∀ k : K, ∃ U V : Set X,
      B.IsOpen₁ U ∧ B.IsOpen₂ V ∧ Disjoint U V ∧ (k : X) ∈ U ∧ z ∈ V :=
    fun k ↦ hh (fun hkz ↦ hz (hkz ▸ k.2))
  choose U V hU hV hdisj hkU hzV using hsep
  have hKcov : K ⊆ ⋃ k : K, U k := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hkU ⟨y, hy⟩⟩
  have hfin : ∃ s : Finset K, K ⊆ ⋃ k ∈ s, U k := by
    let _ := B.top₁
    have hK' : IsCompact K := hK
    exact hK'.elim_finite_subcover U hU hKcov
  obtain ⟨s, hs⟩ := hfin
  refine ⟨⋂ k ∈ s, V k, fun w hw hwK ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, hks, hwk⟩ := Set.mem_iUnion₂.mp (hs hwK)
    exact Set.disjoint_left.mp (hdisj k) hwk (Set.mem_iInter₂.mp hw k hks)
  · exact isOpen_biInter_finset fun k _ ↦ hV k
  · exact Set.mem_iInter₂.mpr fun k _ ↦ hzV k

/-- Any bicontinuous bijection from a pairwise compact space to a strongly pairwise Hausdorff space
is a bihomeomorphism. -/
@[expose] def bihomeomorph_of_bicontinuous_bijective_of_strong {X Y : Type*}
    {B₁ : BitopologicalSpace X} {B₂ : BitopologicalSpace Y}
    (hc : B₁.IsPairwiseCompact) (hh : B₂.IsStrongPairwiseHausdorff)
    (f : X ≃ Y) (hf : B₁.Bicontinuous B₂ f) : BitopHomeomorph B₁ B₂ where
  toEquiv := f
  bicontinuous_toFun := hf
  bicontinuous_invFun := by
    refine ⟨(@continuous_iff_isClosed Y X B₂.top₁ B₁.top₁ f.symm).mpr fun F hF ↦ ?_,
      (@continuous_iff_isClosed Y X B₂.top₂ B₁.top₂ f.symm).mpr fun F hF ↦ ?_⟩
    · have hK₂ : B₁.IsCompact₂ F := isCompact₂_of_isClosed₁ hc hF
      have himg : B₂.IsCompact₂ (f '' F) := @IsCompact.image X Y B₁.top₂ B₂.top₂ F f hK₂ hf.2
      have hcl₁ : B₂.IsClosed₁ (f '' F) := isClosed₁_of_isCompact₂_of_strong hh himg
      rwa [← f.image_eq_preimage_symm]
    · have hK₁ : B₁.IsCompact₁ F := isCompact₁_of_isClosed₂ hc hF
      have himg : B₂.IsCompact₁ (f '' F) := @IsCompact.image X Y B₁.top₁ B₂.top₁ F f hK₁ hf.1
      have hcl₂ : B₂.IsClosed₂ (f '' F) := isClosed₂_of_isCompact₁_of_strong hh himg
      rwa [← f.image_eq_preimage_symm]

/-- Discrete bitopological space on $X$, in which both $\tau_1$ and $\tau_2$ are the discrete
topology `⊥`. -/
@[expose] def discreteBitop (X : Type*) : BitopologicalSpace X where
  top₁ := ⊥
  top₂ := ⊥

private lemma discreteBitop_isOpen₁ {X : Type*} (U : Set X) : (discreteBitop X).IsOpen₁ U :=
  @isOpen_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) U

private lemma discreteBitop_isOpen₂ {X : Type*} (U : Set X) : (discreteBitop X).IsOpen₂ U :=
  @isOpen_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) U

private lemma discreteBitop_isClosed₁ {X : Type*} (U : Set X) : (discreteBitop X).IsClosed₁ U :=
  @isClosed_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) U

private lemma discreteBitop_isClosed₂ {X : Type*} (U : Set X) : (discreteBitop X).IsClosed₂ U :=
  @isClosed_discrete X ⊥ (@DiscreteTopology.mk X ⊥ rfl) U

private lemma discreteBitop_isBiclopen₁₂ {X : Type*} (U : Set X) :
    (discreteBitop X).IsBiclopen₁₂ U :=
  ⟨discreteBitop_isOpen₁ U, discreteBitop_isClosed₂ U⟩

private lemma discreteBitop_isBiclopen₂₁ {X : Type*} (U : Set X) :
    (discreteBitop X).IsBiclopen₂₁ U :=
  ⟨discreteBitop_isClosed₁ U, discreteBitop_isOpen₂ U⟩

/-- Two-point Sierpiński bitopological space on `Bool`: $\tau_1 = \{\emptyset, \{\mathrm{true}\},
\mathrm{univ}\}$ and $\tau_2 = \{\emptyset, \{\mathrm{false}\}, \mathrm{univ}\}$. -/
@[expose] def sierpinskiBitop : BitopologicalSpace Bool where
  top₁ :=
    { IsOpen := fun U ↦ U = ∅ ∨ U = {true} ∨ U = Set.univ
      isOpen_univ := Or.inr (Or.inr rfl)
      isOpen_inter := by
        rintro U V (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
      isOpen_sUnion := by
        rintro S hS
        by_cases hU : Set.univ ∈ S
        · right; right; exact Set.sUnion_eq_univ_iff.mpr fun b ↦ ⟨Set.univ, hU, trivial⟩
        · by_cases hT : ({true} : Set Bool) ∈ S
          · right; left; ext b
            refine ⟨fun ⟨u, huS, hbu⟩ ↦ ?_, fun hb ↦ ⟨{true}, hT, hb⟩⟩
            rcases hS u huS with rfl | rfl | rfl
            · cases hbu
            · exact hbu
            · exact False.elim (hU huS)
          · left; ext b
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro u huS
            rcases hS u huS with rfl | rfl | rfl
            · exact False.elim
            · exact False.elim (hT huS)
            · exact False.elim (hU huS) }
  top₂ :=
    { IsOpen := fun U ↦ U = ∅ ∨ U = {false} ∨ U = Set.univ
      isOpen_univ := Or.inr (Or.inr rfl)
      isOpen_inter := by
        rintro U V (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
      isOpen_sUnion := by
        rintro S hS
        by_cases hU : Set.univ ∈ S
        · right; right; exact Set.sUnion_eq_univ_iff.mpr fun b ↦ ⟨Set.univ, hU, trivial⟩
        · by_cases hF : ({false} : Set Bool) ∈ S
          · right; left; ext b
            refine ⟨fun ⟨u, huS, hbu⟩ ↦ ?_, fun hb ↦ ⟨{false}, hF, hb⟩⟩
            rcases hS u huS with rfl | rfl | rfl
            · cases hbu
            · exact hbu
            · exact False.elim (hU huS)
          · left; ext b
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro u huS
            rcases hS u huS with rfl | rfl | rfl
            · exact False.elim
            · exact False.elim (hF huS)
            · exact False.elim (hU huS) }

lemma sierpinskiBitop_isOpen₁_iff {U : Set Bool} :
    sierpinskiBitop.IsOpen₁ U ↔ U = ∅ ∨ U = {true} ∨ U = Set.univ := Iff.rfl

lemma sierpinskiBitop_isOpen₂_iff {U : Set Bool} :
    sierpinskiBitop.IsOpen₂ U ↔ U = ∅ ∨ U = {false} ∨ U = Set.univ := Iff.rfl

lemma sierpinskiBitop_isPairwiseCompact : sierpinskiBitop.IsPairwiseCompact := by
  rw [isPairwiseCompact_iff_isClosed_subset_isCompact]
  refine ⟨fun F _ ↦ @Set.Finite.isCompact Bool sierpinskiBitop.top₂ F F.toFinite,
    fun F _ ↦ @Set.Finite.isCompact Bool sierpinskiBitop.top₁ F F.toFinite⟩

lemma sierpinskiBitop_isPairwiseZeroDimensional :
    sierpinskiBitop.IsPairwiseZeroDimensional := by
  refine isPairwiseZeroDimensional_iff_forall_mem.mpr ⟨fun U hU x hx ↦ ?_, fun U hU x hx ↦ ?_⟩
  · refine ⟨U, ⟨hU, ?_⟩, hx, Set.Subset.rfl⟩
    rw [← isOpen₂_compl_iff, sierpinskiBitop_isOpen₂_iff]
    rcases hU with rfl | rfl | rfl
    · right; right; simp
    · right; left; ext b; cases b <;> simp
    · left; simp
  · refine ⟨U, ⟨?_, hU⟩, hx, Set.Subset.rfl⟩
    rw [← isOpen₁_compl_iff, sierpinskiBitop_isOpen₁_iff]
    rcases hU with rfl | rfl | rfl
    · right; right; simp
    · right; left; ext b; cases b <;> simp
    · left; simp

lemma sierpinskiBitop_isPairwiseHausdorff : sierpinskiBitop.IsPairwiseHausdorff := by
  intro a b hab
  refine ⟨{true}, {false}, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by simp, ?_⟩
  cases a <;> cases b
  · exact False.elim (hab rfl)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact False.elim (hab rfl)

/-- The two-point Sierpiński bitopological space `sierpinskiBitop` is a pairwise Stone space. -/
theorem sierpinskiBitop_isPairwiseStoneSpace : sierpinskiBitop.IsPairwiseStoneSpace :=
  ⟨sierpinskiBitop_isPairwiseCompact, sierpinskiBitop_isPairwiseZeroDimensional,
    sierpinskiBitop_isPairwiseHausdorff⟩

/-- `sierpinskiBitop` is a pairwise Stone space and $T_0$ in both topologies, yet fails Kelly's
asymmetric `IsStrongPairwiseHausdorff` condition. -/
theorem sierpinskiBitop_not_isStrongPairwiseHausdorff :
    sierpinskiBitop.IsPairwiseStoneSpace ∧
      @T0Space Bool sierpinskiBitop.top₁ ∧ @T0Space Bool sierpinskiBitop.top₂ ∧
      ¬ sierpinskiBitop.IsStrongPairwiseHausdorff := by
  refine ⟨sierpinskiBitop_isPairwiseStoneSpace,
    t0Space₁_of_isPairwiseHausdorff sierpinskiBitop_isPairwiseHausdorff,
    t0Space₂_of_isPairwiseHausdorff sierpinskiBitop_isPairwiseHausdorff, fun hh ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hdisj, hfalse, htrue⟩ := hh Bool.false_ne_true
  have hU_univ : U = Set.univ := by
    rcases hU with rfl | rfl | rfl
    · cases hfalse
    · cases hfalse
    · rfl
  have hV_univ : V = Set.univ := by
    rcases hV with rfl | rfl | rfl
    · cases htrue
    · cases htrue
    · rfl
  rw [hU_univ, hV_univ] at hdisj
  exact Set.disjoint_left.mp hdisj (Set.mem_univ false) (Set.mem_univ false)

/-- `(sierpinskiBitop, Bool.not, specLe sierpinskiBitop.top₁)` is a two-element `PS4DSpace`. -/
theorem sierpinskiBitop_isPS4DSpace :
    PS4DSpace sierpinskiBitop Bool.not (specLe sierpinskiBitop.top₁) where
  isPairwiseStone := sierpinskiBitop_isPairwiseStoneSpace
  twistContinuous_g := by
    refine twistContinuous_iff.mpr ⟨fun U hU ↦ ?_, fun U hU ↦ ?_⟩
    · rcases hU with rfl | rfl | rfl
      · left; exact Set.preimage_empty
      · right; left; ext b; cases b <;> simp
      · right; right; exact Set.preimage_univ
    · rcases hU with rfl | rfl | rfl
      · left; exact Set.preimage_empty
      · right; left; ext b; cases b <;> simp
      · right; right; exact Set.preimage_univ
  involutive_g := Bool.not_not
  refl_R := ⟨specLe_refl _⟩
  trans_R := ⟨fun _ _ _ ↦ specLe_trans _⟩
  relImage_biclopen := by
    intro U hU
    have heq : relImage (specLe sierpinskiBitop.top₁) U = U := by
      refine Set.Subset.antisymm ?_ (subset_relImage_of_refl ⟨specLe_refl _⟩ U)
      rintro y ⟨x, hxU, hxy⟩
      exact (specLe_iff_forall_isOpen _ x y).mp hxy U hU.1 hxU
    rwa [heq]
  sep_not_rel := by
    intro x y hnot
    obtain ⟨U, _, hU, _, hdisj, hxU, hyV⟩ :=
      exists_disjoint_biclopen_of_not_specLe₁ sierpinskiBitop_isPairwiseZeroDimensional hnot
    refine ⟨U, hU, hxU, ?_⟩
    rintro ⟨z, hzU, hzy⟩
    have hyU : y ∈ U := (specLe_iff_forall_isOpen _ z y).mp hzy U hU.1 hzU
    exact Set.disjoint_left.mp hdisj hyU hyV

/-- `(discreteBitop Bool, Bool.not, Eq)` is a two-element `PS4DSpace`. -/
theorem discreteBitopBool_isPS4DSpace :
    PS4DSpace (discreteBitop Bool) Bool.not Eq where
  isPairwiseStone :=
    { pairwiseCompact := by
        rw [isPairwiseCompact_iff_isClosed_subset_isCompact]
        exact ⟨fun F _ ↦ @Set.Finite.isCompact Bool ⊥ F F.toFinite,
          fun F _ ↦ @Set.Finite.isCompact Bool ⊥ F F.toFinite⟩
      pairwiseZeroDimensional :=
        isPairwiseZeroDimensional_iff_forall_mem.mpr
          ⟨fun U _ x hx ↦ ⟨U, discreteBitop_isBiclopen₁₂ U, hx, Set.Subset.rfl⟩,
            fun U _ x hx ↦ ⟨U, discreteBitop_isBiclopen₂₁ U, hx, Set.Subset.rfl⟩⟩
      pairwiseHausdorff := fun x y hne ↦
        ⟨{x}, {y}, discreteBitop_isOpen₁ _, discreteBitop_isOpen₂ _,
          Set.disjoint_singleton.mpr hne, Or.inl ⟨rfl, rfl⟩⟩ }
  twistContinuous_g :=
    twistContinuous_iff.mpr
      ⟨fun _ _ ↦ discreteBitop_isOpen₂ _, fun _ _ ↦ discreteBitop_isOpen₁ _⟩
  involutive_g := Bool.not_not
  refl_R := ⟨fun _ ↦ rfl⟩
  trans_R := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  relImage_biclopen := fun _ _ ↦ discreteBitop_isBiclopen₁₂ _
  sep_not_rel := fun x y hne ↦
    ⟨{x}, discreteBitop_isBiclopen₁₂ _, rfl, by rintro ⟨z, rfl, rfl⟩; exact hne rfl⟩

/-- Counterexample to the unguarded prose claim at `main.tex:483`: the identity bijection from
`discreteBitop Bool` to `sierpinskiBitop` is bicontinuous between two `PS4DSpace`s, yet its
inverse is not bicontinuous. -/
theorem discreteBool_to_sierpinskiBitop_not_bihomeomorph :
    PS4DSpace (discreteBitop Bool) Bool.not Eq ∧
      PS4DSpace sierpinskiBitop Bool.not (specLe sierpinskiBitop.top₁) ∧
      (discreteBitop Bool).Bicontinuous sierpinskiBitop (Equiv.refl Bool) ∧
      ¬ sierpinskiBitop.Bicontinuous (discreteBitop Bool) (Equiv.refl Bool).symm := by
  refine ⟨discreteBitopBool_isPS4DSpace, sierpinskiBitop_isPS4DSpace,
    ⟨(@continuous_def Bool Bool ⊥ sierpinskiBitop.top₁ id).mpr
        (fun _ _ ↦ discreteBitop_isOpen₁ _),
      (@continuous_def Bool Bool ⊥ sierpinskiBitop.top₂ id).mpr
        (fun _ _ ↦ discreteBitop_isOpen₂ _)⟩, fun hinv ↦ ?_⟩
  have hopen : sierpinskiBitop.IsOpen₁ ({false} : Set Bool) :=
    hinv.isOpen₁_preimage (U := {false}) (discreteBitop_isOpen₁ _)
  rcases hopen with h1 | h2 | h3
  · exact Set.singleton_ne_empty false h1
  · have : false ∈ ({true} : Set Bool) := h2 ▸ rfl
    cases this
  · have : true ∈ ({false} : Set Bool) := h3.symm ▸ trivial
    cases this

end Homeomorphisms

/-! ### Prime Filter Theorem and generated filters and ideals -/

section PrimeFilterSeparation

/-- If $F$ is a filter and $I$ is an ideal in a distributive lattice $A$ with $F \cap I =
\emptyset$, then there exists a prime filter $P \subseteq A$ such that $F \subseteq P$ and
$P \cap I = \emptyset$. -/
theorem prime_filter_theorem {A : Type*} [DistribLattice A]
    {F : Order.PFilter A} {I : Order.Ideal A} (hFI : Disjoint (F : Set A) (I : Set A)) :
    ∃ P : Order.PFilter A, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set A) (I : Set A) :=
  DistribLattice.prime_filter_of_disjoint_filter_ideal hFI

/-- Filter generated by a subset $S \subseteq A$ of a bounded distributive lattice: all elements
bounding a finite meet of elements of $S$. -/
@[expose] def pfilterSpan {A : Type*} [DistribLattice A] [BoundedOrder A] (S : Set A) :
    Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {a : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ s.inf id ≤ a})
      ⟨⊤, ∅, by simp, le_top⟩
      (by
        rintro x ⟨sx, hsx, hle_x⟩ y ⟨sy, hsy, hle_y⟩
        classical
        refine ⟨x ⊓ y, ⟨sx ∪ sy, ?_, ?_⟩, inf_le_left, inf_le_right⟩
        · exact Set.Subset.trans (Finset.coe_union sx sy).subset (Set.union_subset hsx hsy)
        · exact le_inf ((Finset.inf_mono Finset.subset_union_left).trans hle_x)
            ((Finset.inf_mono Finset.subset_union_right).trans hle_y))
      (fun hab ⟨s, hs, hle⟩ ↦ ⟨s, hs, hle.trans hab⟩)

lemma mem_pfilterSpan_iff {A : Type*} [DistribLattice A] [BoundedOrder A]
    {S : Set A} {a : A} :
    a ∈ pfilterSpan S ↔ ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ s.inf id ≤ a := Iff.rfl

lemma subset_pfilterSpan {A : Type*} [DistribLattice A] [BoundedOrder A]
    {S : Set A} {a : A} (ha : a ∈ S) : a ∈ pfilterSpan S :=
  ⟨{a}, by simpa using ha, by simp⟩

/-- Ideal generated by a subset $S \subseteq A$ of a bounded distributive lattice: all elements
bounded by a finite join of elements of $S$. -/
@[expose] def idealSpan {A : Type*} [DistribLattice A] [BoundedOrder A] (S : Set A) :
    Order.Ideal A where
  toLowerSet :=
    { carrier := {a : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ a ≤ s.sup id}
      lower' := fun _ _ hba ⟨s, hs, hle⟩ ↦ ⟨s, hs, hba.trans hle⟩ }
  nonempty' := ⟨⊥, ∅, by simp, bot_le⟩
  directed' x hx y hy := by
    obtain ⟨sx, hsx, hle_x⟩ := hx
    obtain ⟨sy, hsy, hle_y⟩ := hy
    classical
    refine ⟨x ⊔ y, ⟨sx ∪ sy, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · exact Set.Subset.trans (Finset.coe_union sx sy).subset (Set.union_subset hsx hsy)
    · exact sup_le (hle_x.trans (Finset.sup_mono Finset.subset_union_left))
        (hle_y.trans (Finset.sup_mono Finset.subset_union_right))

lemma mem_idealSpan_iff {A : Type*} [DistribLattice A] [BoundedOrder A]
    {S : Set A} {a : A} :
    a ∈ idealSpan S ↔ ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ a ≤ s.sup id := Iff.rfl

lemma subset_idealSpan {A : Type*} [DistribLattice A] [BoundedOrder A]
    {S : Set A} {a : A} (ha : a ∈ S) : a ∈ idealSpan S :=
  ⟨{a}, by simpa using ha, by simp⟩

end PrimeFilterSeparation

end Papers.arxiv_2608_03679
