module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Xinpeng Wen, "On three
   problems about well-filteredness of $T_0$-spaces", arXiv:2607.06308,
   https://arxiv.org/abs/2607.06308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Data.PNat.Defs
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Sober

import Mathlib.Order.Zorn

/-!
# Order-Compatible $d$-Topologies on Complete Lattices

This module formalizes Section 2 of Xiaoquan Xu and Xinpeng Wen, *On three problems about
well-filteredness of $T_0$-spaces* (`arXiv:2607.06308`), under standard Lean axioms.

Although both the upper topology $\upsilon(L)$ and the Scott topology $\sigma(L)$ on any complete
lattice $L$ are well-filtered (the former because $(L, \upsilon(L))$ is sober, and the latter by
the Xi–Lawson theorem), an intermediate order-compatible $d$-topology
$\upsilon(L) \subsetneqq \tau \subsetneqq \sigma(L)$ on a complete lattice need not be
well-filtered. We construct the countable Noetherian complete lattice
$L = \mathbb{N}^+ \cup \{\bot, \top\}$ (`QuestionALattice`) and the cofinite-tail upper-set
topology $\tau$ (`questionATopology`), establishing all order-compatibility, $d$-space, compact
saturated set, and non-well-filteredness properties to resolve Question A in the negative.

## Main declarations

- `quasiSober_of_isUpper_iff_forall_isIrreducible_exists_isLUB`,
  `quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB`,
  `quasiSober_of_isUpper_of_completeLattice`, `quasiSober_withUpper_of_completeLattice`,
  `isWellFilteredSpace_of_isUpper_of_completeLattice`,
  `isWellFilteredSpace_withUpper_of_completeLattice`: sobriety criterion for the upper topology on
  a poset and sobriety / well-filteredness of the upper topology on complete lattices.
- `continuous_sup_const_of_isScott`, `continuous_sup_const_withScott`,
  `isOpen_forall_sup_mem_of_isScott`, `isOpen_forall_sup_mem_withScott`,
  `isWellFilteredSpace_of_isScott_of_completeLattice`,
  `isWellFilteredSpace_withScott_of_completeLattice`: separate Scott continuity of binary join, the
  compact-tube openness lemma, and the unconditional Xi–Lawson theorem on complete lattices.
- `scott_eq_upperSet_of_wellFoundedGT`: coincidence of the Scott and upper-set topologies on
  Noetherian posets.
- `QuestionALattice`, `questionATopology`, `t0Space_questionATopology`,
  `mem_closure_singleton_questionATopology_iff`, `isDSpace_questionATopology`,
  `scott_questionALattice_eq_upperSet`, `questionATopology_lt_upper`, `scott_lt_questionATopology`,
  `upper_opens_ssubset_questionATopology_opens`, `questionATopology_opens_ssubset_scott_opens`,
  `nonemptyCompactSaturateds_questionATopology_eq`, `not_isWellFilteredSpace_questionATopology`,
  `exists_countable_noetherian_completeLattice_dTopology_not_wellFiltered`: the countable
  Noetherian complete lattice $\mathbb{N}^+ \cup \{\bot, \top\}$, its order-compatible
  non-well-filtered $d$-topology $\tau$, and the negative resolution of Question A.

## Source correspondence

Cites `On_three_problems_about_well-filteredness_of_T0-spaces.tex`
(`arXiv:2607.06308`, Section 2, lines 338–396):
- `\label{prop-upper-topology-sober}`:
  `quasiSober_of_isUpper_iff_forall_isIrreducible_exists_isLUB`,
  `quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB`,
  `quasiSober_of_isUpper_of_completeLattice`, `quasiSober_withUpper_of_completeLattice`,
  `isWellFilteredSpace_of_isUpper_of_completeLattice`,
  `isWellFilteredSpace_withUpper_of_completeLattice`.
- `\label{prop-Scott-topology-on-complete-lattice-WF}`: `continuous_sup_const_of_isScott`,
  `continuous_sup_const_withScott`, `isOpen_forall_sup_mem_of_isScott`,
  `isOpen_forall_sup_mem_withScott`, `isWellFilteredSpace_of_isScott_of_completeLattice`,
  `isWellFilteredSpace_withScott_of_completeLattice`.
- `\label{prop-Noethrian-Alexandroff-topology}`: `scott_eq_upperSet_of_wellFoundedGT`,
  `scott_questionALattice_eq_upperSet`.
- `Question A` and `\label{exam-order-compatible-d-topology-on-complete-lattice-not-WF}`:
  `QuestionALattice`, `questionATopology`, `isOpen_questionATopology_def`,
  `isOpen_questionATopology_iff`, `closure_singleton_questionATopology`,
  `mem_closure_singleton_questionATopology_iff`, `t0Space_questionATopology`,
  `isDSpace_questionATopology`, `isOpen_singleton_top_questionATopology`,
  `not_isOpen_singleton_top_upper`, `isOpen_pair_mid_one_top_scott`,
  `not_isOpen_pair_mid_one_top_questionATopology`, `questionATopology_le_upper`,
  `scott_le_questionATopology`, `questionATopology_lt_upper`, `scott_lt_questionATopology`,
  `upper_opens_ssubset_questionATopology_opens`, `questionATopology_opens_ssubset_scott_opens`,
  `isCompact_questionATopology`, `nonemptyCompactSaturateds_questionATopology_eq`,
  `questionAAntichainTail`, `upperClosure_questionAAntichainTail_eq`,
  `not_isWellFilteredSpace_questionATopology`,
  `exists_countable_noetherian_completeLattice_dTopology_not_wellFiltered`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_06308

/-! ### 1. Sobriety and Well-Filteredness of the Upper Topology -/

section UpperTopology

private lemma exists_subset_of_isIrreducible_subset_biUnion_isClosed {X ι : Type*}
    [TopologicalSpace X] {F : Set X} (hF : IsIrreducible F) (t : Finset ι) {C : ι → Set X}
    (hC : ∀ i ∈ t, IsClosed (C i)) (hsub : F ⊆ ⋃ i ∈ t, C i) : ∃ i ∈ t, F ⊆ C i := by
  classical
  induction t using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hF.nonempty; exact False.elim (by simpa using hsub hx)
  | insert a s _ ih =>
    have hsub' : F ⊆ C a ∪ ⋃ i ∈ s, C i := by simpa [Finset.set_biUnion_insert] using hsub
    have hCs : IsClosed (⋃ i ∈ s, C i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hC i (Finset.mem_insert_of_mem hi)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hF.isPreirreducible
        (C a) (⋃ i ∈ s, C i) (hC a (Finset.mem_insert_self a s)) hCs hsub' with hFa | hFs
    · exact ⟨a, Finset.mem_insert_self a s, hFa⟩
    · obtain ⟨i, his, hFi⟩ := ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi)) hFs
      exact ⟨i, Finset.mem_insert_of_mem his, hFi⟩

/-- A poset $P$ equipped with its upper topology $\upsilon(P)$ is quasi-sober (and hence sober, as
$\upsilon(P)$ is $T_0$) if and only if every irreducible subset $A \subseteq P$ admits a least
upper bound in $P$. -/
theorem quasiSober_of_isUpper_iff_forall_isIrreducible_exists_isLUB {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [IsUpper P] :
    QuasiSober P ↔ ∀ A : Set P, IsIrreducible A → ∃ x : P, IsLUB A x := by
  refine ⟨fun hQS A hA ↦ ?_, fun hlub ↦ ⟨fun {F} hFirr hFcl ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := @QuasiSober.sober P _ hQS (closure A) hA.closure isClosed_closure
    refine ⟨x, ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
    · have hmem : a ∈ closure ({x} : Set P) := hx.def ▸ subset_closure ha
      rwa [IsUpper.closure_singleton, mem_Iic] at hmem
    · have hsub : A ⊆ closure ({b} : Set P) := (IsUpper.closure_singleton b).symm ▸ hb
      have hxcl : x ∈ closure ({b} : Set P) := (closure_minimal hsub isClosed_closure) hx.mem
      rwa [IsUpper.closure_singleton, mem_Iic] at hxcl
  · obtain ⟨x, hx⟩ := hlub F hFirr
    have hFsub : F ⊆ closure ({x} : Set P) := (IsUpper.closure_singleton x).symm ▸ hx.1
    have hxF : x ∈ F := by
      by_contra hxnotF
      obtain ⟨U, ⟨t, htfin, rfl⟩, hxU, hUFc⟩ :=
        IsUpper.isTopologicalBasis.isOpen_iff.mp hFcl.isOpen_compl x hxnotF
      have hFcov : F ⊆ ⋃ a ∈ htfin.toFinset, Iic a := fun y hyF ↦ by
        have hylow : y ∈ (lowerClosure t : Set P) := by by_contra hynot; exact hUFc hynot hyF
        obtain ⟨a, hat, hya⟩ := mem_lowerClosure.mp hylow
        exact mem_biUnion (htfin.mem_toFinset.mpr hat) hya
      obtain ⟨a, hat, hFa⟩ := exists_subset_of_isIrreducible_subset_biUnion_isClosed hFirr
        htfin.toFinset (fun _ _ ↦ isClosed_Iic) hFcov
      exact hxU ⟨a, htfin.mem_toFinset.mp hat, hx.2 hFa⟩
    exact ⟨x, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hxF) hFcl) hFsub⟩

/-- For any partially ordered set $P$, `Topology.WithUpper P` is quasi-sober (and hence sober) if
and only if every irreducible subset of `Topology.WithUpper P` has a least upper bound in $P$. -/
theorem quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB {P : Type*} [PartialOrder P] :
    QuasiSober (WithUpper P) ↔
      ∀ A : Set (WithUpper P), IsIrreducible A → ∃ x : P, IsLUB (WithUpper.ofUpper '' A) x := by
  rw [quasiSober_of_isUpper_iff_forall_isIrreducible_exists_isLUB]
  refine forall₂_congr fun A _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨WithUpper.ofUpper x, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨WithUpper.toUpper x, ?_⟩⟩
  · exact ⟨by rintro _ ⟨a, ha, rfl⟩; exact hx.1 ha, fun b hb ↦ hx.2 fun a ha ↦ hb ⟨a, ha, rfl⟩⟩
  · exact ⟨fun a ha ↦ hx.1 ⟨a, ha, rfl⟩, fun b hb ↦ hx.2 (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩

/-- Every complete lattice $L$ equipped with its upper topology $\upsilon(L)$ is quasi-sober (and
hence sober). -/
theorem quasiSober_of_isUpper_of_completeLattice (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsUpper L] : QuasiSober L :=
  quasiSober_of_isUpper_iff_forall_isIrreducible_exists_isLUB.mpr fun A _ ↦ ⟨sSup A, isLUB_sSup A⟩

/-- For any complete lattice $L$, `Topology.WithUpper L` is quasi-sober (and hence sober). -/
theorem quasiSober_withUpper_of_completeLattice (L : Type*) [CompleteLattice L] :
    QuasiSober (WithUpper L) :=
  quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB.mpr fun A _ ↦
    ⟨sSup (WithUpper.ofUpper '' A), isLUB_sSup _⟩

/-- Every complete lattice $L$ equipped with its upper topology $\upsilon(L)$ is well-filtered. -/
theorem isWellFilteredSpace_of_isUpper_of_completeLattice (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsUpper L] : IsWellFilteredSpace L :=
  @IsWellFilteredSpace.of_quasiSober L _ (quasiSober_of_isUpper_of_completeLattice L)

/-- For any complete lattice $L$, `Topology.WithUpper L` is well-filtered. -/
theorem isWellFilteredSpace_withUpper_of_completeLattice (L : Type*) [CompleteLattice L] :
    IsWellFilteredSpace (WithUpper L) :=
  @IsWellFilteredSpace.of_quasiSober _ _ (quasiSober_withUpper_of_completeLattice L)

end UpperTopology

/-! ### 2. Xi–Lawson Theorem: Well-Filteredness of the Scott Topology on Complete Lattices -/

section XiLawson

private lemma exists_upperBound_finset_of_directedOn {P : Type*} [Preorder P] {D : Set P}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (t : Finset D) :
    ∃ d ∈ D, ∀ x ∈ t, (x : P) ≤ d := by
  classical
  induction t using Finset.induction_on with
  | empty => obtain ⟨d₀, hd₀⟩ := hDne; exact ⟨d₀, hd₀, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | insert a s _ ih =>
    obtain ⟨d₁, hd₁, hle₁⟩ := ih; obtain ⟨d₂, hd₂, had₂, hd₁d₂⟩ := hDdir a.1 a.2 d₁ hd₁
    refine ⟨d₂, hd₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact had₂
    · exact (hle₁ x hxs).trans hd₁d₂

private lemma exists_max_of_isChain_finset {X : Type*} {𝒞 : Set (Set X)}
    (h𝒞chain : IsChain (· ⊆ ·) 𝒞) {t : Finset 𝒞} (htne : t.Nonempty) :
    ∃ V ∈ t, ∀ W ∈ t, (W : Set X) ⊆ (V : Set X) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty htne).elim
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_singleton_self a, fun W hW ↦ (Finset.mem_singleton.mp hW) ▸ Subset.rfl⟩
    · obtain ⟨V, hVs, hVmax⟩ := ih hsne
      rcases h𝒞chain.total a.2 V.2 with haV | hVa
      · refine ⟨V, Finset.mem_insert_of_mem hVs, fun W hW ↦ ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWs
        · exact haV
        · exact hVmax W hWs
      · refine ⟨a, Finset.mem_insert_self a s, fun W hW ↦ ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWs
        · exact Subset.rfl
        · exact (hVmax W hWs).trans hVa

private lemma isWellFilteredSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [IsWellFilteredSpace Y] : IsWellFilteredSpace X := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  let ℱ' : Set (Set Y) := (fun K ↦ e '' K) '' ℱ
  have hK' : ∀ K' ∈ ℱ', IsCompactSaturated K' := by
    rintro _ ⟨K, hKmem, rfl⟩; exact e.isCompactSaturated_image.mpr (hK K hKmem)
  have hsub' : ⋂₀ ℱ' ⊆ e '' U := fun y hy ↦ by
    have hx : e.symm y ∈ ⋂₀ ℱ := fun K hKmem ↦ by
      obtain ⟨z, hzK, hzeq⟩ := hy (e '' K) ⟨K, hKmem, rfl⟩; simpa [← hzeq] using hzK
    exact ⟨e.symm y, hsub hx, e.apply_symm_apply y⟩
  obtain ⟨_, ⟨K, hKmem, rfl⟩, hKU⟩ :=
    IsWellFilteredSpace.exists_subset_of_sInter_subset (hℱ.image e) hK' (e.isOpenMap U hU) hsub'
  exact ⟨K, hKmem, (image_subset_image_iff e.injective).mp hKU⟩

/-- In a join-semilattice $L$ equipped with the Scott topology, right-translation
$x \mapsto x \sqcup a$ is continuous for every $a \in L$. -/
theorem continuous_sup_const_of_isScott {L : Type*} [SemilatticeSup L] [TopologicalSpace L]
    [IsScott L univ] (a : L) : Continuous (fun x : L ↦ x ⊔ a) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ mem_univ _),
    scottContinuousOn_univ]
  exact (ScottContinuous.id.prodMk (ScottContinuous.const a)).comp ScottContinuous.sup₂

/-- In `Topology.WithScott L` for a join-semilattice $L$, right-translation by a constant element
$a$ via binary join is continuous. -/
theorem continuous_sup_const_withScott {L : Type*} [SemilatticeSup L] (a : WithScott L) :
    Continuous
      (fun x : WithScott L ↦ WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott a)) := by
  let _ : TopologicalSpace L := scott L univ; have : IsScott L univ := ⟨rfl⟩
  let e : WithScott L ≃ₜ L := IsScott.withScottHomeomorph (α := L)
  exact e.symm.continuous.comp ((continuous_sup_const_of_isScott (e a)).comp e.continuous)

/-- In a join-semilattice $L$ equipped with the Scott topology, if $K \subseteq L$ is compact and
$V \subseteq L$ is Scott-open, then $\{z \in L \mid \forall x \in K,\, x \sqcup z \in V\}$ is
Scott-open. -/
theorem isOpen_forall_sup_mem_of_isScott {L : Type*} [SemilatticeSup L] [TopologicalSpace L]
    [IsScott L univ] {K V : Set L} (hK : IsCompact K) (hV : IsOpen V) :
    IsOpen {z : L | ∀ x ∈ K, x ⊔ z ∈ V} := by
  have hVboth := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hV
  have hVup : IsUpperSet V := hVboth.1
  have hVinacc : DirSupInacc V := dirSupInaccOn_univ.mp hVboth.2
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨fun z₁ z₂ hz hz₁ x hx ↦ hVup (sup_le_sup_left hz x) (hz₁ x hx),
    fun D hDne hDdir u hu huW ↦ ?_⟩
  have hcov : K ⊆ ⋃ d : D, {x : L | x ⊔ d.1 ∈ V} := fun x hxK ↦ by
    have hsc : ScottContinuous (fun z : L ↦ z ⊔ x) :=
      (ScottContinuous.id.prodMk (ScottContinuous.const x)).comp ScottContinuous.sup₂
    have hdirx : DirectedOn (· ≤ ·) ((fun z : L ↦ z ⊔ x) '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ sup_le_sup_right h x)
    have huxV : u ⊔ x ∈ V := sup_comm u x ▸ huW x hxK
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdxV⟩ := hVinacc (hDne.image _) hdirx (hsc hDne hDdir hu) huxV
    exact mem_iUnion.mpr ⟨⟨d, hdD⟩, by change x ⊔ d ∈ V; rwa [sup_comm]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun d : D ↦ {x : L | x ⊔ d.1 ∈ V})
    (fun d ↦ hV.preimage (continuous_sup_const_of_isScott d.1)) hcov
  obtain ⟨dstar, hdstarD, hdstar_ge⟩ := exists_upperBound_finset_of_directedOn hDne hDdir t
  refine ⟨dstar, hdstarD, fun x hxK ↦ ?_⟩
  obtain ⟨d, hdt, hxdV⟩ := mem_iUnion₂.mp (ht hxK)
  exact hVup (sup_le_sup_left (hdstar_ge d hdt) x) hxdV

/-- In `Topology.WithScott L` for a join-semilattice $L$, if $K$ is compact and $V$ is open, then
$\{z \mid \forall x \in K,\, x \sqcup z \in V\}$ is open in `Topology.WithScott L`. -/
theorem isOpen_forall_sup_mem_withScott {L : Type*} [SemilatticeSup L] {K V : Set (WithScott L)}
    (hK : IsCompact K) (hV : IsOpen V) :
    IsOpen {z : WithScott L |
      ∀ x ∈ K, WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott z) ∈ V} := by
  let _ : TopologicalSpace L := scott L univ; have : IsScott L univ := ⟨rfl⟩
  let e : WithScott L ≃ₜ L := IsScott.withScottHomeomorph (α := L)
  have hopenL : IsOpen {z : L | ∀ x ∈ e '' K, x ⊔ z ∈ e.symm ⁻¹' V} :=
    isOpen_forall_sup_mem_of_isScott (hK.image e.continuous) (hV.preimage e.symm.continuous)
  have heq : {z : WithScott L |
      ∀ x ∈ K, WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott z) ∈ V} =
      e ⁻¹' {z : L | ∀ x ∈ e '' K, x ⊔ z ∈ e.symm ⁻¹' V} := by
    ext z; dsimp [e, IsScott.withScottHomeomorph]
    exact ⟨fun hz y ⟨x, hxK, hxy⟩ ↦ hxy ▸ hz x hxK,
      fun hz x hxK ↦ hz (WithScott.ofScott x) ⟨x, hxK, rfl⟩⟩
  exact heq ▸ hopenL.preimage e.continuous

/-- **Xi–Lawson Theorem**: every complete lattice $L$ equipped with its Scott topology $\sigma(L)$
is well-filtered. -/
theorem isWellFilteredSpace_of_isScott_of_completeLattice (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsScott L univ] : IsWellFilteredSpace L := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  by_contra! hnot
  let 𝒱 : Set (Set L) := {V : Set L | IsOpen V ∧ U ⊆ V ∧ ∀ K ∈ ℱ, ¬ K ⊆ V}
  have hzorn : ∃ V, U ⊆ V ∧ Maximal (· ∈ 𝒱) V := by
    refine zorn_subset_nonempty 𝒱 (fun 𝒞 h𝒞𝒱 h𝒞chain ⟨V₀, hV₀⟩ ↦ ?_) U ⟨hU, Subset.rfl, hnot⟩
    refine ⟨⋃₀ 𝒞, ⟨isOpen_sUnion fun V hV ↦ (h𝒞𝒱 hV).1,
      (h𝒞𝒱 hV₀).2.1.trans (subset_sUnion_of_mem hV₀), fun K hKmem hKcov ↦ ?_⟩,
      fun V hV ↦ subset_sUnion_of_mem hV⟩
    obtain ⟨t, ht⟩ := (hK K hKmem).isCompact.elim_finite_subcover
      (fun V : 𝒞 ↦ (V : Set L)) (fun V ↦ (h𝒞𝒱 V.2).1) (sUnion_eq_iUnion ▸ hKcov)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact hnot K hKmem ((by simpa using ht : K ⊆ ∅).trans (empty_subset U))
    · obtain ⟨Vmax, _, hVmax⟩ := exists_max_of_isChain_finset h𝒞chain htne
      exact (h𝒞𝒱 Vmax.2).2.2 K hKmem (ht.trans (iUnion₂_subset fun W hWt ↦ hVmax W hWt))
  obtain ⟨V, _, hVmax⟩ := hzorn
  have hVopen : IsOpen V := hVmax.prop.1
  have hUV : U ⊆ V := hVmax.prop.2.1
  have hVnot : ∀ K ∈ ℱ, ¬ K ⊆ V := hVmax.prop.2.2
  have hVup : IsUpperSet V := IsScott.isUpperSet_of_isOpen (D := univ) hVopen
  let F : Set L := Vᶜ
  have hFdsc : DirSupClosed F := IsScott.dirSupClosed_of_isClosed hVopen.isClosed_compl
  have hKup : ∀ K ∈ ℱ, IsUpperSet K := fun K hKmem x y hxy hxK ↦
    (hK K hKmem).stableUnderGeneralization
      (by rwa [specializes_iff_mem_closure, IsScott.closure_singleton, mem_Iic]) hxK
  have hsV : sSup F ∈ V := hUV (hsub fun K hKmem ↦ by
    obtain ⟨x, hxK, hxnotV⟩ := not_subset.mp (hVnot K hKmem)
    exact hKup K hKmem (le_sSup hxnotV) hxK)
  obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
  obtain ⟨x₀, _, hx₀notV⟩ := not_subset.mp (hVnot K₀ hK₀)
  have hex_sup : ∃ a ∈ F, ∃ b ∈ F, a ⊔ b ∈ V := by
    by_contra! hall
    exact hFdsc Subset.rfl ⟨x₀, hx₀notV⟩
      (fun a ha b hb ↦ ⟨a ⊔ b, hall a ha b hb, le_sup_left, le_sup_right⟩) (isLUB_sSup F) hsV
  obtain ⟨a, haF, b, hbF, habV⟩ := hex_sup
  let Va : Set L := {y : L | y ⊔ a ∈ V}
  have hV_sub_Va : V ⊆ Va := fun _ hyV ↦ hVup le_sup_left hyV
  have hbVa : b ∈ Va := by change b ⊔ a ∈ V; rwa [sup_comm]
  have hexK₁ : ∃ K₁ ∈ ℱ, K₁ ⊆ Va := by
    by_contra! hall₁
    exact hbF (hVmax.le_of_ge ⟨hVopen.preimage (continuous_sup_const_of_isScott a),
      hUV.trans hV_sub_Va, hall₁⟩ hV_sub_Va hbVa)
  obtain ⟨K₁, hK₁, hK₁Va⟩ := hexK₁
  let W : Set L := {z : L | ∀ x ∈ K₁, x ⊔ z ∈ V}
  have hV_sub_W : V ⊆ W := fun _ hzV _ _ ↦ hVup le_sup_right hzV
  have hexK₂ : ∃ K₂ ∈ ℱ, K₂ ⊆ W := by
    by_contra! hall₂
    exact haF (hVmax.le_of_ge ⟨isOpen_forall_sup_mem_of_isScott (hK K₁ hK₁).isCompact hVopen,
      hUV.trans hV_sub_W, hall₂⟩ hV_sub_W fun x hxK₁ ↦ hK₁Va hxK₁)
  obtain ⟨K₂, hK₂, hK₂W⟩ := hexK₂
  obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hℱ.directedOn K₁ hK₁ K₂ hK₂
  exact hVnot K₃ hK₃ fun w hwK₃ ↦ sup_idem w ▸ hK₂W (h₃₂ hwK₃) w (h₃₁ hwK₃)

/-- **Xi–Lawson Theorem** (`Topology.WithScott` form): for any complete lattice $L$, the Scott
space `Topology.WithScott L` is well-filtered. -/
theorem isWellFilteredSpace_withScott_of_completeLattice (L : Type*) [CompleteLattice L] :
    IsWellFilteredSpace (WithScott L) := by
  let _ : TopologicalSpace L := scott L univ; have : IsScott L univ := ⟨rfl⟩
  have : IsWellFilteredSpace L := isWellFilteredSpace_of_isScott_of_completeLattice L
  exact isWellFilteredSpace_of_homeomorph (IsScott.withScottHomeomorph (α := L))

end XiLawson

/-! ### 3. Scott–Alexandroff Coincidence on Noetherian Posets -/

section NoetherianScott

private lemma exists_greatest_of_directedOn_wellFoundedGT {P : Type*} [PartialOrder P]
    [WellFoundedGT P] {D : Set P} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) :
    ∃ m ∈ D, ∀ d ∈ D, d ≤ m := by
  obtain ⟨m, hmD, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := P)) D hDne
  refine ⟨m, hmD, fun d hdD ↦ ?_⟩
  obtain ⟨z, hzD, hmz, hdz⟩ := hDdir m hmD d hdD
  exact hdz.trans (eq_of_le_of_not_lt hmz (hmax z hzD)).symm.le

/-- On any Noetherian partially ordered set $P$ (`[WellFoundedGT P]`), every nonempty directed
subset contains its supremum, so the Scott topology `Topology.scott P Set.univ` coincides with the
Alexandroff upper-set topology `Topology.upperSet P`. -/
theorem scott_eq_upperSet_of_wellFoundedGT (P : Type*) [PartialOrder P] [WellFoundedGT P] :
    scott P univ = upperSet P := by
  ext U; let _ : TopologicalSpace P := scott P univ; have : IsScott P univ := ⟨rfl⟩
  change IsOpen U ↔ IsUpperSet U
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨And.left, fun hU ↦ ⟨hU, fun D hDne hDdir u hu huU ↦ ?_⟩⟩
  obtain ⟨m, hmD, hmge⟩ := exists_greatest_of_directedOn_wellFoundedGT hDne hDdir
  exact ⟨m, hmD, (IsLUB.unique ⟨hmge, fun _ hb ↦ hb hmD⟩ hu) ▸ huU⟩

end NoetherianScott

/-! ### 4. Counterexample Lattice $L = \mathbb{N}^+ \cup \{\bot, \top\}$ and Question A -/

section QuestionA

/-- The countable height-$3$ complete lattice $L = \mathbb{N}^+ \cup \{\bot, \top\}$ consisting of
a least element `bot`, a greatest element `top`, and a countably infinite antichain of intermediate
elements `mid n` ($n \in \mathbb{N}^+$). -/
inductive QuestionALattice : Type
  | /-- The bottom element $\bot$. -/
    bot : QuestionALattice
  | /-- An intermediate element $n \in \mathbb{N}^+$ of the antichain. -/
    mid (n : ℕ+) : QuestionALattice
  | /-- The top element $\top$. -/
    top : QuestionALattice
  deriving DecidableEq

/-- `QuestionALattice` is nontrivial since `bot ≠ top`. -/
instance instNontrivialQuestionALattice : Nontrivial QuestionALattice :=
  ⟨⟨.bot, .top, by decide⟩⟩

/-- Explicit order relation on `QuestionALattice`: `bot ≤ x`, `x ≤ top`, and
`mid n ≤ mid m ↔ n = m`. -/
def QuestionALattice.le : QuestionALattice → QuestionALattice → Prop
  | .bot, _ => True
  | .mid _, .bot => False
  | .mid n, .mid m => n = m
  | .mid _, .top => True
  | .top, .bot => False
  | .top, .mid _ => False
  | .top, .top => True

/-- Partial-order structure on `QuestionALattice`. -/
instance instPartialOrderQuestionALattice : PartialOrder QuestionALattice where
  le := QuestionALattice.le
  le_refl x := by cases x <;> simp [QuestionALattice.le]
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [QuestionALattice.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [QuestionALattice.le]

@[simp] theorem QuestionALattice.bot_le_all (x : QuestionALattice) : .bot ≤ x := trivial
@[simp] theorem QuestionALattice.all_le_top (x : QuestionALattice) : x ≤ .top := by
  cases x <;> trivial

@[simp, grind =]
theorem QuestionALattice.mid_le_mid_iff {n m : ℕ+} :
    QuestionALattice.mid n ≤ QuestionALattice.mid m ↔ n = m := Iff.rfl

@[simp, grind =]
theorem QuestionALattice.le_bot_iff {x : QuestionALattice} : x ≤ .bot ↔ x = .bot := by
  cases x <;> simp [LE.le, QuestionALattice.le]

@[simp, grind =]
theorem QuestionALattice.top_le_iff {x : QuestionALattice} : .top ≤ x ↔ x = .top := by
  cases x <;> simp [LE.le, QuestionALattice.le]

theorem QuestionALattice.mid_le_iff {n : ℕ+} {x : QuestionALattice} :
    QuestionALattice.mid n ≤ x ↔ x = .mid n ∨ x = .top := by
  cases x <;> simp [LE.le, QuestionALattice.le, eq_comm]

theorem QuestionALattice.le_mid_iff {x : QuestionALattice} {n : ℕ+} :
    x ≤ QuestionALattice.mid n ↔ x = .bot ∨ x = .mid n := by
  cases x <;> simp [LE.le, QuestionALattice.le]

/-- Explicit binary join on `QuestionALattice`. -/
def QuestionALattice.sup : QuestionALattice → QuestionALattice → QuestionALattice
  | .bot, y => y | .mid n, .bot => .mid n | .mid n, .mid m => if n = m then .mid n else .top
  | .mid _, .top => .top | .top, _ => .top

/-- Explicit binary meet on `QuestionALattice`. -/
def QuestionALattice.inf : QuestionALattice → QuestionALattice → QuestionALattice
  | .top, y => y | .mid n, .top => .mid n | .mid n, .mid m => if n = m then .mid n else .bot
  | .mid _, .bot => .bot | .bot, _ => .bot

/-- Explicit supremum operation on `QuestionALattice`. -/
noncomputable def QuestionALattice.sSup (S : Set QuestionALattice) : QuestionALattice :=
  @dite _ (∀ x ∈ S, x ≤ .bot) (Classical.propDecidable _) (fun _ ↦ .bot)
    (fun _ ↦ @dite _ (∃ n : ℕ+, ∀ x ∈ S, x ≤ .mid n) (Classical.propDecidable _)
      (fun h ↦ .mid (Classical.choose h)) (fun _ ↦ .top))

/-- Explicit infimum operation on `QuestionALattice`. -/
noncomputable def QuestionALattice.sInf (S : Set QuestionALattice) : QuestionALattice :=
  @dite _ (∀ x ∈ S, .top ≤ x) (Classical.propDecidable _) (fun _ ↦ .top)
    (fun _ ↦ @dite _ (∃ n : ℕ+, ∀ x ∈ S, .mid n ≤ x) (Classical.propDecidable _)
      (fun h ↦ .mid (Classical.choose h)) (fun _ ↦ .bot))

private lemma isLUB_questionALatticeSSup (S : Set QuestionALattice) :
    IsLUB S (QuestionALattice.sSup S) := by
  dsimp [QuestionALattice.sSup]; split_ifs with hbot hmid
  · exact ⟨hbot, fun _ _ ↦ QuestionALattice.bot_le_all _⟩
  · have hn : ∀ x ∈ S, x ≤ .mid (Classical.choose hmid) := Classical.choose_spec hmid
    refine ⟨hn, fun b hb ↦ ?_⟩
    push Not at hbot; obtain ⟨x₀, hx₀S, hx₀not⟩ := hbot
    rcases QuestionALattice.le_mid_iff.mp (hn x₀ hx₀S) with rfl | hxeq
    · exact False.elim (hx₀not le_rfl)
    · exact hb (hxeq ▸ hx₀S)
  · refine ⟨fun x _ ↦ QuestionALattice.all_le_top x, fun b hb ↦ ?_⟩
    cases b with
    | bot => exact False.elim (hbot hb)
    | mid n => exact False.elim (hmid ⟨n, hb⟩)
    | top => exact le_rfl

private lemma isGLB_questionALatticeSInf (S : Set QuestionALattice) :
    IsGLB S (QuestionALattice.sInf S) := by
  dsimp [QuestionALattice.sInf]; split_ifs with htop hmid
  · exact ⟨htop, fun _ _ ↦ QuestionALattice.all_le_top _⟩
  · have hn : ∀ x ∈ S, .mid (Classical.choose hmid) ≤ x := Classical.choose_spec hmid
    refine ⟨hn, fun b hb ↦ ?_⟩
    push Not at htop; obtain ⟨x₀, hx₀S, hx₀not⟩ := htop
    rcases QuestionALattice.mid_le_iff.mp (hn x₀ hx₀S) with hxeq | rfl
    · exact hb (hxeq ▸ hx₀S)
    · exact False.elim (hx₀not le_rfl)
  · refine ⟨fun x _ ↦ QuestionALattice.bot_le_all x, fun b hb ↦ ?_⟩
    cases b with
    | top => exact False.elim (htop hb)
    | mid n => exact False.elim (hmid ⟨n, hb⟩)
    | bot => exact le_rfl

/-- Explicit complete-lattice structure on `QuestionALattice`. -/
noncomputable instance instCompleteLatticeQuestionALattice : CompleteLattice QuestionALattice where
  sup := QuestionALattice.sup
  le_sup_left x y := by
    cases x <;> cases y <;> simp [QuestionALattice.sup]; split_ifs with h <;> simp [h]
  le_sup_right x y := by
    cases x <;> cases y <;> simp [QuestionALattice.sup]; split_ifs with h <;> simp [h]
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [QuestionALattice.sup]
  inf := QuestionALattice.inf
  inf_le_left x y := by
    cases x <;> cases y <;> simp [QuestionALattice.inf]; split_ifs with h <;> simp [h]
  inf_le_right x y := by
    cases x <;> cases y <;> simp [QuestionALattice.inf]; split_ifs with h <;> simp [h]
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [QuestionALattice.inf]
  sSup := QuestionALattice.sSup
  isLUB_sSup := by exact isLUB_questionALatticeSSup
  sInf := QuestionALattice.sInf
  isGLB_sInf := by exact isGLB_questionALatticeSInf
  top := .top
  le_top := by exact QuestionALattice.all_le_top
  bot := .bot
  bot_le := by exact QuestionALattice.bot_le_all

@[simp] theorem QuestionALattice.bot_eq : (⊥ : QuestionALattice) = .bot := rfl
@[simp] theorem QuestionALattice.top_eq : (⊤ : QuestionALattice) = .top := rfl

/-- `QuestionALattice` is countable ($\mathbb{N}^+ \cup \{\bot, \top\}$ injects into
$\mathbb{N}$). -/
instance instCountableQuestionALattice : Countable QuestionALattice := by
  let encode : QuestionALattice → ℕ | .bot => 0 | .top => 1 | .mid n => n.1 + 1
  refine Function.Injective.countable (f := encode) fun x y hxy ↦ ?_
  cases x <;> cases y
  · rfl
  · exact False.elim (Nat.succ_ne_zero _ hxy.symm)
  · cases hxy
  · exact False.elim (Nat.succ_ne_zero _ hxy)
  · exact congrArg QuestionALattice.mid (PNat.eq (Nat.succ.inj hxy))
  · exact False.elim (Nat.ne_of_gt ‹ℕ+›.2 (Nat.succ.inj hxy))
  · cases hxy
  · exact False.elim (Nat.ne_of_gt ‹ℕ+›.2 (Nat.succ.inj hxy.symm))
  · rfl

/-- `QuestionALattice` is Noetherian (`WellFoundedGT`): every strictly ascending chain has length
at most $3$. -/
instance instWellFoundedGTQuestionALattice : WellFoundedGT QuestionALattice :=
  ⟨by
    let rank : QuestionALattice → ℕ | .top => 0 | .mid _ => 1 | .bot => 2
    have hsub : Subrelation (· > ·) (InvImage (· < ·) rank) := fun {x y} hgt ↦ by
      change y < x at hgt; rw [lt_iff_le_and_ne] at hgt
      cases y <;> cases x <;> simp_all [InvImage, rank]
    exact (hsub.wf (InvImage.wf rank wellFounded_lt)).apply⟩

/-- The topology $\tau$ on `QuestionALattice` whose open sets are the upper sets $U$ such that
whenever $U$ contains some `mid n`, $U$ contains `mid k` for all sufficiently large
$k \in \mathbb{N}^+$. -/
@[instance_reducible]
def questionATopology : TopologicalSpace QuestionALattice where
  IsOpen U :=
    IsUpperSet U ∧
      ((∃ n : ℕ+, QuestionALattice.mid n ∈ U) →
        ∃ m : ℕ+, ∀ k : ℕ+, m ≤ k → QuestionALattice.mid k ∈ U)
  isOpen_univ := by exact ⟨isUpperSet_univ, fun _ ↦ ⟨1, fun _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun ⟨n, hnU, hnV⟩ ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := hU.2 ⟨n, hnU⟩; obtain ⟨m₂, hm₂⟩ := hV.2 ⟨n, hnV⟩
    exact ⟨max m₁ m₂, fun k hk ↦ ⟨hm₁ k ((le_max_left m₁ m₂).trans hk),
      hm₂ k ((le_max_right m₁ m₂).trans hk)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨isUpperSet_sUnion fun U hU ↦ (hS U hU).1, fun ⟨n, U, hUS, hnU⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := (hS U hUS).2 ⟨n, hnU⟩
    exact ⟨m, fun k hk ↦ mem_sUnion_of_mem (hm k hk) hUS⟩

/-- Explicit formula for open sets in `questionATopology`. -/
theorem isOpen_questionATopology_def (U : Set QuestionALattice) :
    @IsOpen QuestionALattice questionATopology U =
      (IsUpperSet U ∧ ((∃ n : ℕ+, QuestionALattice.mid n ∈ U) →
        ∃ m : ℕ+, ∀ k : ℕ+, m ≤ k → QuestionALattice.mid k ∈ U)) := rfl

/-- Characterization of open sets in `questionATopology`. -/
@[simp, grind =]
theorem isOpen_questionATopology_iff {U : Set QuestionALattice} :
    @IsOpen QuestionALattice questionATopology U ↔
      IsUpperSet U ∧ ((∃ n : ℕ+, QuestionALattice.mid n ∈ U) →
        ∃ m : ℕ+, ∀ k : ℕ+, m ≤ k → QuestionALattice.mid k ∈ U) := Iff.rfl

/-- Every open set of the upper topology `Topology.upper QuestionALattice` is open in
`questionATopology` ($\upsilon(L) \subseteq \tau$, so `questionATopology ≤ upper` in Mathlib's
refinement order). -/
theorem questionATopology_le_upper : questionATopology ≤ Topology.upper QuestionALattice := by
  refine le_generateFrom ?_
  rintro _ ⟨a, rfl⟩
  refine isOpen_questionATopology_iff.mpr ⟨(IsLowerSet.Iic a).compl, fun ⟨n, hn⟩ ↦ ?_⟩
  cases a with
  | bot => exact ⟨1, fun k _ hk ↦ by simp at hk⟩
  | mid m₀ =>
    refine ⟨Nat.succPNat m₀.1, fun k hmk hk ↦ ?_⟩
    have hval : k.1 = m₀.1 := congrArg PNat.val (by simpa using hk : k = m₀)
    have hle : m₀.1 + 1 ≤ k.1 := hmk; omega
  | top => exact False.elim (hn (mem_Iic.mpr (QuestionALattice.all_le_top _)))

/-- On `QuestionALattice`, the Scott topology `Topology.scott QuestionALattice Set.univ` coincides
with the Alexandroff upper-set topology `Topology.upperSet QuestionALattice`. -/
theorem scott_questionALattice_eq_upperSet :
    Topology.scott QuestionALattice Set.univ = Topology.upperSet QuestionALattice :=
  scott_eq_upperSet_of_wellFoundedGT QuestionALattice

/-- Every open set of `questionATopology` is Scott-open ($\tau \subseteq \sigma(L)$, so
`scott ≤ questionATopology` in Mathlib's refinement order). -/
theorem scott_le_questionATopology :
    Topology.scott QuestionALattice Set.univ ≤ questionATopology := by
  rw [scott_questionALattice_eq_upperSet]
  exact fun _ hU ↦ (isOpen_questionATopology_iff.mp hU).1

/-- In `questionATopology`, the closure of a singleton `{y}` is the principal ideal `Set.Iic y`. -/
theorem closure_singleton_questionATopology (y : QuestionALattice) :
    @closure QuestionALattice questionATopology {y} = Iic y := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  refine Subset.antisymm ?_ fun x hxy ↦ mem_closure_iff.mpr fun U hU hxU ↦
    ⟨y, (isOpen_questionATopology_iff.mp hU).1 hxy hxU, mem_singleton y⟩
  have hIic_closed : IsClosed (Iic y) := isOpen_compl_iff.mp
    (questionATopology_le_upper (Iic y)ᶜ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, rfl⟩))
  exact closure_minimal (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) hIic_closed

/-- `questionATopology` is order-compatible on `QuestionALattice`: $x \in \overline{\{y\}}$ holds
if and only if $x \le y$. -/
@[simp, grind =]
theorem mem_closure_singleton_questionATopology_iff (x y : QuestionALattice) :
    x ∈ @closure QuestionALattice questionATopology {y} ↔ x ≤ y := by
  rw [closure_singleton_questionATopology, mem_Iic]

/-- `(QuestionALattice, questionATopology)` is a $T_0$-space. -/
theorem t0Space_questionATopology : @T0Space QuestionALattice questionATopology := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  refine (t0Space_iff_inseparable QuestionALattice).mpr fun x y hxy ↦ Iic_injective ?_
  simpa only [inseparable_iff_closure_eq, closure_singleton_questionATopology] using hxy

/-- `(QuestionALattice, questionATopology)` is a $d$-space (hence `questionATopology` is an
order-compatible $d$-topology on `QuestionALattice`). -/
theorem isDSpace_questionATopology : @IsDSpace QuestionALattice questionATopology := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  refine ⟨fun D hD ↦ ?_⟩
  have hDdir : DirectedOn (· ≤ ·) D := fun x hx y hy ↦ by
    obtain ⟨z, hz, hzx, hzy⟩ := hD.directedOn x hx y hy
    rw [specializes_iff_mem_closure, mem_closure_singleton_questionATopology_iff] at hzx hzy
    exact ⟨z, hz, hzx, hzy⟩
  obtain ⟨m, hmD, hmge⟩ := exists_greatest_of_directedOn_wellFoundedGT hD.nonempty hDdir
  exact ⟨m, Subset.antisymm
    (closure_minimal (singleton_subset_iff.mpr (subset_closure hmD)) isClosed_closure)
    (closure_minimal (fun d hdD ↦ (mem_closure_singleton_questionATopology_iff d m).mpr
      (hmge d hdD)) isClosed_closure)⟩

/-- The singleton `{top}` is open in `questionATopology`. -/
theorem isOpen_singleton_top_questionATopology :
    @IsOpen QuestionALattice questionATopology {QuestionALattice.top} := by
  refine isOpen_questionATopology_iff.mpr ⟨fun x y hxy hx ↦ ?_, fun ⟨_, hn⟩ ↦ ?_⟩
  · rw [mem_singleton_iff] at hx ⊢; subst hx; exact QuestionALattice.top_le_iff.mp hxy
  · cases mem_singleton_iff.mp hn

/-- The singleton `{top}` is not open in the upper topology `Topology.upper QuestionALattice`. -/
theorem not_isOpen_singleton_top_upper :
    ¬ @IsOpen QuestionALattice (Topology.upper QuestionALattice) {QuestionALattice.top} := by
  let _ : TopologicalSpace QuestionALattice := Topology.upper QuestionALattice
  have : IsUpper QuestionALattice := ⟨rfl⟩
  intro hopen
  obtain ⟨U, ⟨t, htfin, rfl⟩, htopU, hUsub⟩ :=
    IsUpper.isTopologicalBasis.isOpen_iff.mp hopen QuestionALattice.top (mem_singleton _)
  let idx : QuestionALattice → ℕ | .mid n => n.1 | _ => 0
  have hfin_idx : (idx '' t).Finite := htfin.image idx
  let M : ℕ := hfin_idx.toFinset.sup id
  have hmU : QuestionALattice.mid (Nat.succPNat M) ∈ (lowerClosure t : Set QuestionALattice)ᶜ :=
    fun hmlow ↦ by
      obtain ⟨a, hat, hma⟩ := mem_lowerClosure.mp hmlow
      rcases QuestionALattice.mid_le_iff.mp hma with rfl | rfl
      · have hmem_idx : M + 1 ∈ idx '' t := ⟨.mid (Nat.succPNat M), hat, rfl⟩
        have hle : M + 1 ≤ M := Finset.le_sup (f := id) (hfin_idx.mem_toFinset.mpr hmem_idx)
        omega
      · exact htopU ⟨.top, hat, le_rfl⟩
  cases mem_singleton_iff.mp (hUsub hmU)

/-- The two-element upper set `{mid 1, top}` is Scott-open in `QuestionALattice`. -/
theorem isOpen_pair_mid_one_top_scott :
    @IsOpen QuestionALattice (Topology.scott QuestionALattice Set.univ)
      {QuestionALattice.mid 1, QuestionALattice.top} := by
  rw [scott_questionALattice_eq_upperSet]; intro x y hxy hx
  rcases hx with rfl | rfl
  · exact (QuestionALattice.mid_le_iff.mp hxy).imp id id
  · exact Or.inr (QuestionALattice.top_le_iff.mp hxy)

/-- The two-element upper set `{mid 1, top}` is not open in `questionATopology`. -/
theorem not_isOpen_pair_mid_one_top_questionATopology :
    ¬ @IsOpen QuestionALattice questionATopology
      {QuestionALattice.mid 1, QuestionALattice.top} := by
  intro hopen
  obtain ⟨m, hm⟩ := (isOpen_questionATopology_iff.mp hopen).2 ⟨1, Or.inl rfl⟩
  rcases hm (max m 2) (le_max_left m 2) with hkeq | hktop
  · have hk1 : max m 2 = 1 := by injection hkeq
    exact absurd (hk1 ▸ le_max_right m 2 : (2 : ℕ+) ≤ 1) (by decide)
  · cases hktop

/-- `questionATopology` is strictly finer than `Topology.upper QuestionALattice`
($\upsilon(L) \subsetneqq \tau$). -/
theorem questionATopology_lt_upper : questionATopology < Topology.upper QuestionALattice :=
  lt_of_le_of_ne questionATopology_le_upper fun heq ↦
    not_isOpen_singleton_top_upper (heq ▸ isOpen_singleton_top_questionATopology)

/-- `Topology.scott QuestionALattice Set.univ` is strictly finer than `questionATopology`
($\tau \subsetneqq \sigma(L)$). -/
theorem scott_lt_questionATopology :
    Topology.scott QuestionALattice Set.univ < questionATopology :=
  lt_of_le_of_ne scott_le_questionATopology fun heq ↦
    not_isOpen_pair_mid_one_top_questionATopology (heq ▸ isOpen_pair_mid_one_top_scott)

/-- Strict inclusion of open-set lattices $\upsilon(L) \subsetneqq \tau$, witnessed by `{top}`. -/
theorem upper_opens_ssubset_questionATopology_opens :
    {U : Set QuestionALattice | @IsOpen QuestionALattice (Topology.upper QuestionALattice) U} ⊂
      {U : Set QuestionALattice | @IsOpen QuestionALattice questionATopology U} :=
  ⟨fun U hU ↦ questionATopology_le_upper U hU, fun hsub ↦
    not_isOpen_singleton_top_upper (hsub isOpen_singleton_top_questionATopology)⟩

/-- Strict inclusion of open-set lattices $\tau \subsetneqq \sigma(L)$, witnessed by
`{mid 1, top}`. -/
theorem questionATopology_opens_ssubset_scott_opens :
    {U : Set QuestionALattice | @IsOpen QuestionALattice questionATopology U} ⊂
      {U : Set QuestionALattice |
        @IsOpen QuestionALattice (Topology.scott QuestionALattice Set.univ) U} :=
  ⟨fun U hU ↦ scott_le_questionATopology U hU, fun hsub ↦
    not_isOpen_pair_mid_one_top_questionATopology (hsub isOpen_pair_mid_one_top_scott)⟩

/-- Every subset of `QuestionALattice` is compact with respect to `questionATopology`, because any
open set meeting $\mathbb{N}^+$ covers all but finitely many points of `QuestionALattice`. -/
theorem isCompact_questionATopology (V : Set QuestionALattice) :
    @IsCompact QuestionALattice questionATopology V := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  refine isCompact_of_finite_subcover fun {ι} U hUopen hcov ↦ ?_
  have htwoFin : ({QuestionALattice.bot, QuestionALattice.top} : Set QuestionALattice).Finite :=
    (finite_singleton QuestionALattice.top).insert QuestionALattice.bot
  by_cases hmid : ∃ n : ℕ+, QuestionALattice.mid n ∈ V
  · obtain ⟨n₀, hn₀V⟩ := hmid
    obtain ⟨i₀, hni₀⟩ := mem_iUnion.mp (hcov hn₀V)
    obtain ⟨m, hm⟩ := (isOpen_questionATopology_iff.mp (hUopen i₀)).2 ⟨n₀, hni₀⟩
    let tail : Set QuestionALattice := {x | ∃ k : ℕ+, m ≤ k ∧ x = .mid k}
    let embedFin : Fin m.1 → QuestionALattice := fun j ↦
      if hj : 0 < j.1 then QuestionALattice.mid ⟨j.1, hj⟩ else .bot
    have hremFin : (V \ tail).Finite := by
      refine (htwoFin.union ((@finite_univ (Fin m.1) inferInstance).image embedFin)).subset
        fun x ⟨_, hxnot⟩ ↦ ?_
      cases x with
      | bot => exact Or.inl (Or.inl rfl)
      | top => exact Or.inl (Or.inr rfl)
      | mid k =>
        have hklt : k.1 < m.1 := by
          by_contra hge; exact hxnot ⟨k, Nat.not_lt.mp hge, rfl⟩
        exact Or.inr ⟨⟨k.1, hklt⟩, mem_univ _, by simp [embedFin, k.2]; rfl⟩
    obtain ⟨t, ht⟩ := hremFin.isCompact.elim_finite_subcover U hUopen (sdiff_subset.trans hcov)
    classical
    refine ⟨insert i₀ t, fun x hxV ↦ ?_⟩
    by_cases hxt : x ∈ tail
    · obtain ⟨k, hmk, rfl⟩ := hxt
      exact mem_biUnion (Finset.mem_insert_self i₀ t) (hm k hmk)
    · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl) (ht ⟨hxV, hxt⟩)
  · push Not at hmid
    have hVsub : V ⊆ {QuestionALattice.bot, QuestionALattice.top} := fun x hxV ↦ by
      cases x with
      | bot => exact Or.inl rfl
      | top => exact Or.inr rfl
      | mid n => exact False.elim (hmid n hxV)
    exact (htwoFin.subset hVsub).isCompact.elim_finite_subcover U hUopen hcov

/-- In `(QuestionALattice, questionATopology)`, the family $Q((L, \tau))$ of nonempty compact
saturated subsets coincides with the family $\alpha(L) \setminus \{\emptyset\}$ of all nonempty
upper sets. -/
theorem nonemptyCompactSaturateds_questionATopology_eq :
    @nonemptyCompactSaturateds QuestionALattice questionATopology =
      {V : Set QuestionALattice | V.Nonempty ∧ IsUpperSet V} := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  have hsat_iff : ∀ V : Set QuestionALattice, StableUnderGeneralization V ↔ IsUpperSet V :=
    fun V ↦ ⟨fun hV _ _ hxy hxV ↦ hV
        ((specializes_iff_mem_closure.trans (mem_closure_singleton_questionATopology_iff _ _)).mpr
          hxy) hxV,
      fun hV _ _ hyx hxV ↦ hV
        ((specializes_iff_mem_closure.trans (mem_closure_singleton_questionATopology_iff _ _)).mp
          hyx) hxV⟩
  ext V
  simp only [mem_nonemptyCompactSaturateds_iff, isCompactSaturated_iff, hsat_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hne, _, hup⟩ ↦ ⟨hne, hup⟩,
    fun ⟨hne, hup⟩ ↦ ⟨hne, isCompact_questionATopology V, hup⟩⟩

/-- The cofinite antichain tail $A_n = \{\mathrm{mid}\;l \mid n \le l\} \subseteq L$ for
$n \in \mathbb{N}^+$. -/
def questionAAntichainTail (n : ℕ+) : Set QuestionALattice :=
  {x : QuestionALattice | ∃ l : ℕ+, n ≤ l ∧ x = .mid l}

/-- Explicit set-builder formula for `questionAAntichainTail`. -/
theorem questionAAntichainTail_def (n : ℕ+) :
    questionAAntichainTail n = {x : QuestionALattice | ∃ l : ℕ+, n ≤ l ∧ x = .mid l} := rfl

/-- Membership characterization for `questionAAntichainTail`. -/
@[simp, grind =]
theorem mem_questionAAntichainTail_iff {n : ℕ+} {x : QuestionALattice} :
    x ∈ questionAAntichainTail n ↔ ∃ l : ℕ+, n ≤ l ∧ x = .mid l := Iff.rfl

/-- The upper closure $\uparrow A_n$ of `questionAAntichainTail n` in `QuestionALattice` equals
$A_n \cup \{\top\}$. -/
theorem upperClosure_questionAAntichainTail_eq (n : ℕ+) :
    (upperClosure (questionAAntichainTail n) : Set QuestionALattice) =
      questionAAntichainTail n ∪ {QuestionALattice.top} := by
  ext y; rw [SetLike.mem_coe, mem_upperClosure]; constructor
  · rintro ⟨_, ⟨l, hnl, rfl⟩, hly⟩
    exact (QuestionALattice.mid_le_iff.mp hly).imp (fun h ↦ ⟨l, hnl, h⟩) mem_singleton_iff.mpr
  · rintro (⟨l, hnl, rfl⟩ | hytop)
    · exact ⟨.mid l, ⟨l, hnl, rfl⟩, le_rfl⟩
    · rw [mem_singleton_iff] at hytop; subst hytop
      exact ⟨.mid n, ⟨n, le_rfl, rfl⟩, QuestionALattice.all_le_top _⟩

/-- `(QuestionALattice, questionATopology)` is not well-filtered, witnessed by the filtered family
$\{\uparrow A_n \mid n \in \mathbb{N}^+\}$ of nonempty compact saturated sets whose intersection
`{top}` is open in `questionATopology` while no $\uparrow A_n$ is contained in `{top}`. -/
theorem not_isWellFilteredSpace_questionATopology :
    ¬ @IsWellFilteredSpace QuestionALattice questionATopology := by
  let _ : TopologicalSpace QuestionALattice := questionATopology
  intro hWF
  let K : ℕ+ → Set QuestionALattice := fun n ↦ upperClosure (questionAAntichainTail n)
  let ℱ : Set (Set QuestionALattice) := range K
  have hK_anti : ∀ {n₁ n₂ : ℕ+}, n₁ ≤ n₂ → K n₂ ⊆ K n₁ := fun hle x hx ↦ by
    obtain ⟨_, ⟨l, hnl, rfl⟩, hyx⟩ := mem_upperClosure.mp hx
    exact mem_upperClosure.mpr ⟨.mid l, ⟨l, hle.trans hnl, rfl⟩, hyx⟩
  have hℱ : IsFilteredFamily ℱ := ⟨⟨K 1, ⟨1, rfl⟩⟩, by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨K (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, hK_anti (le_max_left n₁ n₂),
      hK_anti (le_max_right n₁ n₂)⟩⟩
  have hKsat : ∀ S ∈ ℱ, IsCompactSaturated S := by
    rintro _ ⟨n, rfl⟩
    have hmem : K n ∈ @nonemptyCompactSaturateds QuestionALattice questionATopology := by
      rw [nonemptyCompactSaturateds_questionATopology_eq]; refine ⟨⟨.top, ?_⟩, UpperSet.upper _⟩
      change .top ∈ (upperClosure (questionAAntichainTail n) : Set QuestionALattice)
      rw [upperClosure_questionAAntichainTail_eq]; exact Or.inr (mem_singleton _)
    exact hmem.2
  have hsInter : ⋂₀ ℱ ⊆ {QuestionALattice.top} := fun x hx ↦ by
    cases x with
    | top => exact mem_singleton _
    | bot =>
      have h1 : QuestionALattice.bot ∈
          (upperClosure (questionAAntichainTail 1) : Set QuestionALattice) := hx (K 1) ⟨1, rfl⟩
      rw [upperClosure_questionAAntichainTail_eq] at h1
      rcases h1 with ⟨_, _, hbot⟩ | hbot <;> cases hbot
    | mid k =>
      have hk : .mid k ∈ (upperClosure (questionAAntichainTail (Nat.succPNat k.1)) :
          Set QuestionALattice) := hx (K (Nat.succPNat k.1)) ⟨Nat.succPNat k.1, rfl⟩
      rw [upperClosure_questionAAntichainTail_eq] at hk
      rcases hk with ⟨l, hkl, heq⟩ | htop
      · have hval : l.1 = k.1 := congrArg PNat.val (by injection heq : k = l).symm
        have hle : k.1 + 1 ≤ l.1 := hkl; omega
      · cases mem_singleton_iff.mp htop
  obtain ⟨_, ⟨m, rfl⟩, hmtop⟩ :=
    hWF.exists_subset_of_sInter_subset hℱ hKsat isOpen_singleton_top_questionATopology hsInter
  cases mem_singleton_iff.mp (hmtop (subset_upperClosure ⟨m, le_rfl, rfl⟩))

/-- **Negative Answer to Question A**: there exists a countable Noetherian complete lattice $L$ and
a $T_0$ $d$-topology $\tau$ on $L$ strictly between the upper topology $\upsilon(L)$ and the Scott
topology $\sigma(L)$ (`Topology.scott L Set.univ < τ` and `τ < Topology.upper L` in Mathlib's
refinement order) whose specialization order agrees with the lattice order on $L$, such that
$(L, \tau)$ is not well-filtered. -/
theorem exists_countable_noetherian_completeLattice_dTopology_not_wellFiltered :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Countable L) (_ : WellFoundedGT L)
      (τ : TopologicalSpace L),
      @T0Space L τ ∧ @IsDSpace L τ ∧ Topology.scott L Set.univ < τ ∧ τ < Topology.upper L ∧
      (∀ x y : L, x ∈ @closure L τ {y} ↔ x ≤ y) ∧ ¬ @IsWellFilteredSpace L τ :=
  ⟨QuestionALattice, inferInstance, inferInstance, inferInstance, questionATopology,
    t0Space_questionATopology, isDSpace_questionATopology, scott_lt_questionATopology,
    questionATopology_lt_upper, mem_closure_singleton_questionATopology_iff,
    not_isWellFilteredSpace_questionATopology⟩

end QuestionA

end Papers.arxiv_2607_06308
