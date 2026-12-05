module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Some new results on
   well-filteredness of $T_0$-spaces", arXiv:2606.18796, https://arxiv.org/abs/2606.18796.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu,
"Some new results on well-filteredness of $T_0$-spaces",
arXiv:2606.18796 (v1), https://arxiv.org/abs/2606.18796.
Original paper copyright © 2026 Xiaoquan Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(disclaimer of warranties in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See Papers/arxiv_2606_18796/README.md.
-/

public import PaperLib.Topology.DomainTopology.SmythPower

/-!
# Order-Compatible Topologies, Rudin Sets, and Well-Filtered Determined Sets

This module formalizes the preliminary order-topological and domain-topological theory of
Sections 1 and 2 of Xiaoquan Xu, *Some new results on well-filteredness of $T_0$-spaces*,
`arXiv:2606.18796v1` (building on the domain-topology infrastructure imported from
`PaperLib.Topology.DomainTopology.Rudin` and `PaperLib.Topology.DomainTopology.SmythPower`):

1. **Order-compatible topologies and order-compatible $d$-topologies**:
   `Topology.IsOrderCompatibleTopology` characterizes topologies on a preorder $P$ whose
   specialization order agrees with the given order ($x \leadsto y \iff y \le x$, i.e.,
   $y \in \overline{\{x\}} \iff y \le x$), establishes the interval formulas
   $\overline{\{x\}} = \mathord{\downarrow} x$ and $\mathrm{nhdsKer}\{x\} = \mathord{\uparrow} x$,
   provides instances for the upper topology $\upsilon(P)$, Scott topology $\sigma(P)$, and
   Alexandrov upper-set topology $\alpha(P)$, and proves the two sandwich characterizations
   $\upsilon(P) \subseteq \tau \subseteq \alpha(P)$
   (`Topology.isOrderCompatibleTopology_iff_upperSet_le_and_le_upper`) and
   $\text{dcpo} + (\upsilon(P) \subseteq \delta \subseteq \sigma(P))$
   (`Topology.isOrderCompatibleTopology_and_isDSpace_iff`).
2. **Closed subset families, Rudin sets, and well-filtered determined ($\mathsf{WD}$) sets**:
   defines the families $\mathcal{S}_c(X)$ (`TopologicalSpace.singletonClosures`),
   $\mathcal{D}_c(X)$ (`TopologicalSpace.directedClosures`), $\mathsf{Irr}_c(X)$
   (`TopologicalSpace.irreducibleCloseds`), Rudin sets (`TopologicalSpace.IsRudinSet`,
   `TopologicalSpace.closedRudinSets`, and their equivalence with closed KF-sets), and
   well-filtered determined sets (`TopologicalSpace.IsWDSet`, `TopologicalSpace.closedWDSets`),
   proving that every KF-set is a $\mathsf{WD}$-set and every $\mathsf{WD}$-set is nonempty and
   irreducible.
3. **Closed-family chain and characterizations of $d$-spaces, sober spaces, and well-filtered
   spaces**: establishes the chain
   $\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}(X) \subseteq
   \mathsf{WD}(X) \subseteq \mathsf{Irr}_c(X)$ (`TopologicalSpace.closed_families_chain`), the
   three-way equivalences for $d$-spaces (`TopologicalSpace.isDSpace_tfae`) and sober spaces
   (`TopologicalSpace.quasiSober_tfae`), the five-way Rudin/$\mathsf{WD}$ characterization of
   well-filtered spaces (`TopologicalSpace.isWellFilteredSpace_rudin_wd_tfae`), the closed-family
   derivation of the hierarchy $\text{sober} \Rightarrow \text{well-filtered} \Rightarrow
   d\text{-space}$, and concrete `[Nontrivial]` separation witnesses on `CofiniteTopology ℕ`,
   `CocountableSetNat`, `Topology.WithScott ℕ`, and `ℝ`.

## Main declarations

Inside `namespace Papers.arxiv_2606_18796`:

- `IsOrderCompatibleTopology`, `isOrderCompatibleTopology_iff`,
  `IsOrderCompatibleTopology.specializationOrderIso`,
  `IsOrderCompatibleTopology.t0Space`,
  `isOrderCompatibleTopology_iff_upperSet_le_and_le_upper`,
  `isOrderCompatibleTopology_and_isDSpace_iff`.
- `singletonClosures`, `directedClosures`,
  `irreducibleCloseds`, `IsRudinSet`,
  `closedRudinSets`, `isRudinSet_iff_isClosed_and_isKFSet`,
  `IsWDSet`, `closedWDSets`,
  `IsKFSet.existsUnique_isGenericPoint_closure_image`,
  `IsKFSet.isWDSet`, `IsWDSet.nonempty`,
  `IsWDSet.isIrreducible`.
- `isDSpace_tfae`, `quasiSober_tfae`,
  `singletonClosures_subset_directedClosures`,
  `directedClosures_subset_closedRudinSets`,
  `closedRudinSets_subset_closedWDSets`,
  `closedWDSets_subset_irreducibleCloseds`,
  `closed_families_chain`,
  `isWellFilteredSpace_rudin_wd_tfae`,
  `isWellFilteredSpace_of_quasiSober_via_closedFamilies`,
  `isDSpace_of_isWellFilteredSpace_via_closedFamilies`.
- `univ_mem_closedRudinSets_sdiff_directedClosures_cofinite_nat`,
  `singletonClosures_ssubset_closedRudinSets_cofinite_nat`,
  `univ_mem_irreducibleCloseds_sdiff_closedWDSets_cocountableSetNat`,
  `closedWDSets_ssubset_irreducibleCloseds_cocountableSetNat`,
  `singletonClosures_ssubset_directedClosures_withScott_nat`,
  `isOrderCompatibleTopology_and_isDSpace_withScott_set_nat`,
  `not_isOrderCompatibleTopology_real`.

## Source correspondence

Xiaoquan Xu, *Some new results on well-filteredness of $T_0$-spaces*, `arXiv:2606.18796v1`,
Sections 1 and 2 (all local declarations in `Papers.arxiv_2606_18796`):

- Section 1 prose (lines 250–252, order-compatible topologies, $\mathcal{S}_c(X)$,
  $\mathcal{D}_c(X)$, and order-compatible $d$-topologies):
  `IsOrderCompatibleTopology`, `isOrderCompatibleTopology_iff`,
  `IsOrderCompatibleTopology.specialization_toEquiv_le_iff`,
  `IsOrderCompatibleTopology.specializationOrderIso`,
  `IsOrderCompatibleTopology.closure_singleton`,
  `IsOrderCompatibleTopology.nhdsKer_singleton`,
  `IsOrderCompatibleTopology.isUpperSet_of_isOpen`,
  `IsOrderCompatibleTopology.isLowerSet_of_isClosed`,
  `IsOrderCompatibleTopology.t0Space`,
  `instIsOrderCompatibleTopologyOfIsUpper`,
  `instIsOrderCompatibleTopologyOfIsScott`,
  `instIsOrderCompatibleTopologyOfIsUpperSet`,
  `isOrderCompatibleTopology_iff_upperSet_le_and_le_upper`,
  `isOrderCompatibleTopology_and_isDSpace_iff`,
  `singletonClosures`, `directedClosures`.
-  (Proposition 1.1): `isDSpace_tfae`.
-  (Proposition 1.2) and $\mathsf{Irr}_c(X)$ (line 268):
  `irreducibleCloseds`, `quasiSober_tfae`.
-  (Proposition 1.3): imported via
  `Topology.IsUpper.quasiSober_iff_forall_isIrreducible_exists_isLUB`,
  `Topology.IsUpper.quasiSober_of_completeLattice`,
  `Topology.WithUpper.quasiSober_of_completeLattice`.
-  (Lemma 1.4): imported via
  `TopologicalSpace.SmythPower.exists_isLUB_range_iff_iInter_mem`,
  `TopologicalSpace.SmythPower.isLUB_range_of_iInter_mem`,
  `TopologicalSpace.SmythPower.carrier_eq_iInter_of_isLUB_range`.
-  (Lemma 1.5): imported via
  `Topology.IsUpperSet.isIrreducible_iff_isDirectedSet`,
  `Topology.IsUpperSet.mem_nonemptyCompactSaturateds_iff`.
-  (Lemma 1.6): imported via
  `TopologicalSpace.SmythPower.biUnion_carrier_mem_nonemptyCompactSaturateds`.
-  (Theorem 1.7): imported via
  `TopologicalSpace.quasiSober_smythPower_tfae`,
  `TopologicalSpace.quasiSober_smythPower_iff`.
-  (Definition 2.1): imported via `TopologicalSpace.IsWellFilteredSpace`,
  `TopologicalSpace.isWellFilteredSpace_iff_nonemptyCompactSaturateds`.
-  (Proposition 2.2): imported via
  `TopologicalSpace.isWellFilteredSpace_iff_isDSpace_smythPower`.
-  (Corollary 2.3): imported via
  `TopologicalSpace.IsWellFilteredSpace.sInter_mem_nonemptyCompactSaturateds`,
  `TopologicalSpace.SmythPower.isLUB_sInter_of_isFilteredFamily`.
-  (Proposition 2.4): imported via
  `Topology.IsScott.isWellFilteredSpace_of_completeLattice`,
  `Topology.WithScott.isWellFilteredSpace_of_completeLattice`.
-  (Lemma 2.5): `exists_isRudinSet_and_isIrreducible_subset`
  (building on `TopologicalSpace.exists_minimalHitCloseds_subset` and
  `TopologicalSpace.isIrreducible_of_mem_minimalHitCloseds`).
-  (Definition 2.6): `IsRudinSet`,
  `closedRudinSets`, `isRudinSet_iff_isClosed_and_isKFSet`,
  `mem_closedRudinSets_iff_isClosed_and_isKFSet`, `IsWDSet`,
  `closedWDSets`,
  `IsKFSet.existsUnique_isGenericPoint_closure_image`,
  `IsKFSet.isWDSet`, `IsWDSet.nonempty`,
  `IsWDSet.isIrreducible`.
-  (Lemma 2.7):
  `singletonClosures_subset_directedClosures`,
  `directedClosures_subset_closedRudinSets`,
  `closedRudinSets_subset_closedWDSets`,
  `closedWDSets_subset_irreducibleCloseds`,
  `closed_families_chain`.
-  (Proposition 2.8): `isWellFilteredSpace_rudin_wd_tfae`.
-  (Corollary 2.9):
  `isWellFilteredSpace_of_quasiSober_via_closedFamilies`,
  `isDSpace_of_isWellFilteredSpace_via_closedFamilies` (alongside
  `TopologicalSpace.IsWellFilteredSpace.of_quasiSober` and
  `TopologicalSpace.IsDSpace.of_isWellFilteredSpace`).
-  (Proposition 2.10): imported via
  `Topology.WithUpperSet.wellFoundedGT_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18796

open Set Filter Topology TopologicalSpace

universe u

/-! ### Part 1: Order-compatible topologies and order-compatible $d$-topologies -/

/-- A topology on a preordered type $P$ is *order-compatible* if its specialization preorder agrees
with the given order on $P$: for all $x, y \in P$, $x \leadsto y$ (i.e., $y \in \overline{\{x\}}$)
if and only if $y \le x$. -/
class IsOrderCompatibleTopology (P : Type*) [Preorder P] [TopologicalSpace P] : Prop where
  /-- Specialization `x ⤳ y` (`y ∈ closure {x}`) coincides with `y ≤ x`. -/
  specializes_iff_le : ∀ x y : P, x ⤳ y ↔ y ≤ x

/-- Unfolding characterization of `Topology.IsOrderCompatibleTopology`. -/
@[simp, grind =]
theorem isOrderCompatibleTopology_iff (P : Type*) [Preorder P] [TopologicalSpace P] :
    IsOrderCompatibleTopology P ↔ ∀ x y : P, x ⤳ y ↔ y ≤ x :=
  ⟨fun h ↦ h.specializes_iff_le, fun h ↦ ⟨h⟩⟩

namespace IsOrderCompatibleTopology

section Preorder
variable {P : Type*} [Preorder P] [TopologicalSpace P] [IsOrderCompatibleTopology P]

/-- For an order-compatible topology on $P$, `Specialization.toEquiv` is order-preserving and
order-reflecting. -/
theorem specialization_toEquiv_le_iff {x y : P} :
    Specialization.toEquiv x ≤ Specialization.toEquiv y ↔ x ≤ y :=
  Specialization.toEquiv_le_toEquiv.trans (IsOrderCompatibleTopology.specializes_iff_le y x)

variable (P) in
/-- For an order-compatible topology on $P$, `Specialization.ofEquiv` is an order isomorphism
between `Specialization P` and $P$. -/
def specializationOrderIso : Specialization P ≃o P where
  toEquiv := Specialization.ofEquiv
  map_rel_iff' := by
    intro a b
    induction a using Specialization.rec with
    | h x =>
      induction b using Specialization.rec with
      | h y => exact specialization_toEquiv_le_iff.symm

variable (P) in
/-- Underlying equivalence of `IsOrderCompatibleTopology.specializationOrderIso`. -/
theorem specializationOrderIso_toEquiv :
    (specializationOrderIso P).toEquiv = Specialization.ofEquiv :=
  rfl

/-- Pointwise forward evaluation of `IsOrderCompatibleTopology.specializationOrderIso`. -/
@[simp, grind =]
theorem specializationOrderIso_apply (a : Specialization P) :
    specializationOrderIso P a = Specialization.ofEquiv a :=
  rfl

/-- Pointwise inverse evaluation of `IsOrderCompatibleTopology.specializationOrderIso`. -/
@[simp, grind =]
theorem specializationOrderIso_symm_apply (x : P) :
    (specializationOrderIso P).symm x = Specialization.toEquiv x :=
  rfl

/-- In an order-compatible topology on $P$, the closure of a singleton `{x}` is the principal lower
set `Set.Iic x` ($\mathord{\downarrow} x$). -/
theorem closure_singleton (x : P) : closure ({x} : Set P) = Set.Iic x := by
  ext y
  rw [← specializes_iff_mem_closure, IsOrderCompatibleTopology.specializes_iff_le, mem_Iic]

/-- In an order-compatible topology on $P$, the neighborhoods kernel `nhdsKer {x}` is the principal
upper set `Set.Ici x` ($\mathord{\uparrow} x$). -/
theorem nhdsKer_singleton (x : P) : nhdsKer ({x} : Set P) = Set.Ici x := by
  ext y
  rw [mem_nhdsKer_singleton, IsOrderCompatibleTopology.specializes_iff_le, mem_Ici]

/-- Every open subset of an order-compatible topological space is an upper set. -/
theorem isUpperSet_of_isOpen {U : Set P} (hU : IsOpen U) : _root_.IsUpperSet U :=
  fun x y hxy hx ↦ ((IsOrderCompatibleTopology.specializes_iff_le y x).mpr hxy).mem_open hU hx

/-- Every closed subset of an order-compatible topological space is a lower set. -/
theorem isLowerSet_of_isClosed {F : Set P} (hF : IsClosed F) : _root_.IsLowerSet F :=
  fun x y hyx hx ↦
    hF.stableUnderSpecialization ((IsOrderCompatibleTopology.specializes_iff_le x y).mpr hyx) hx

end Preorder

/-- Every order-compatible topology on a partially ordered set $P$ is a $T_0$ space. -/
theorem t0Space (P : Type*) [PartialOrder P] [TopologicalSpace P] [IsOrderCompatibleTopology P] :
    T0Space P :=
  (t0Space_iff_inseparable P).mpr fun x y h ↦
    le_antisymm ((IsOrderCompatibleTopology.specializes_iff_le y x).mp h.specializes')
      ((IsOrderCompatibleTopology.specializes_iff_le x y).mp h.specializes)

end IsOrderCompatibleTopology

/-- The upper topology $\upsilon(P)$ on a preorder $P$ is order-compatible. -/
instance instIsOrderCompatibleTopologyOfIsUpper {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpper P] : IsOrderCompatibleTopology P where
  specializes_iff_le x y := by
    rw [specializes_iff_mem_closure, Topology.IsUpper.closure_singleton, mem_Iic]

/-- The Scott topology $\sigma(P)$ on a preorder $P$ is order-compatible. -/
instance instIsOrderCompatibleTopologyOfIsScott {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsScott P Set.univ] : IsOrderCompatibleTopology P where
  specializes_iff_le x y := by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]

/-- The Alexandrov upper-set topology $\alpha(P)$ on a preorder $P$ is order-compatible. -/
instance instIsOrderCompatibleTopologyOfIsUpperSet {P : Type*} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpperSet P] : IsOrderCompatibleTopology P where
  specializes_iff_le _ _ := Topology.IsUpperSet.specializes_iff_le

/-- A topology $\tau$ on a preorder $P$ is order-compatible if and only if its open sets lie between
the upper topology $\upsilon(P)$ and the Alexandrov upper-set topology $\alpha(P)$, i.e.,
`Topology.upperSet P ≤ τ ∧ τ ≤ Topology.upper P`. -/
theorem isOrderCompatibleTopology_iff_upperSet_le_and_le_upper {P : Type*} [Preorder P]
    [τ : TopologicalSpace P] :
    IsOrderCompatibleTopology P ↔ Topology.upperSet P ≤ τ ∧ τ ≤ Topology.upper P := by
  constructor
  · intro hOC
    refine ⟨fun U hU ↦ IsOrderCompatibleTopology.isUpperSet_of_isOpen hU,
      le_generateFrom fun s hs ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hs
    rw [← IsOrderCompatibleTopology.closure_singleton a]
    exact isClosed_closure.isOpen_compl
  · rintro ⟨h_upperSet, h_upper⟩
    refine ⟨fun x y ↦ ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩⟩
    · have hopen_upper : IsOpen[Topology.upper P] (Set.Iic x)ᶜ :=
        TopologicalSpace.GenerateOpen.basic _ ⟨x, rfl⟩
      have hclosed : IsClosed (Set.Iic x) := isOpen_compl_iff.mp (h_upper _ hopen_upper)
      exact closure_minimal (singleton_subset_iff.mpr le_rfl) hclosed
        (specializes_iff_mem_closure.mp hxy)
    · rw [specializes_iff_forall_open]
      intro U hU hyU
      have hUup : _root_.IsUpperSet U := h_upperSet U hU
      exact hUup hyx hyU

private lemma isOpen_withScott_preimage_of_orderIso {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {V : Set β} (hV : IsOpen (Topology.WithScott.ofScott ⁻¹' V)) :
    IsOpen (Topology.WithScott.ofScott ⁻¹' (e ⁻¹' V)) := by
  let e' : Topology.WithScott α ≃o Topology.WithScott β :=
    { toEquiv := Topology.WithScott.ofScott.trans (e.toEquiv.trans Topology.WithScott.toScott)
      map_rel_iff' := e.map_rel_iff' }
  let W : Set (Topology.WithScott β) := Topology.WithScott.ofScott ⁻¹' V
  change IsOpen (e' ⁻¹' W)
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
    at hV ⊢
  refine ⟨fun x y hxy hx ↦ hV.1 (e'.monotone hxy) hx, fun D hDne hDdir a ha haW ↦ ?_⟩
  have himg_lub : IsLUB (e' '' D) (e' a) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact e'.monotone (ha.1 hd)
    · rw [← e'.le_symm_apply]
      exact ha.2 fun d hd ↦ e'.le_symm_apply.mpr (hb ⟨d, hd, rfl⟩)
  obtain ⟨_, ⟨d, hdD, rfl⟩, hdW⟩ :=
    hV.2 (hDne.image e') (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e'.monotone h))
      himg_lub haW
  exact ⟨d, hdD, hdW⟩

private lemma isOpen_scott_ofEquiv_preimage_iff {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsOrderCompatibleTopology P] {U : Set P} :
    @IsOpen (Specialization P) (Topology.scott (Specialization P) Set.univ)
        (Specialization.ofEquiv ⁻¹' U) ↔
      @IsOpen P (Topology.scott P Set.univ) U := by
  let e : Specialization P ≃o P := IsOrderCompatibleTopology.specializationOrderIso P
  change IsOpen (Topology.WithScott.ofScott ⁻¹' (e ⁻¹' U)) ↔
    IsOpen (Topology.WithScott.ofScott ⁻¹' U)
  refine ⟨fun h ↦ ?_, isOpen_withScott_preimage_of_orderIso e⟩
  have h' := isOpen_withScott_preimage_of_orderIso e.symm h
  have hpre : e.symm ⁻¹' (e ⁻¹' U) = U := by
    ext x
    simp
  rwa [hpre] at h'

/-- A topology $\delta$ on a poset $P$ is an order-compatible $d$-topology if and only if $P$ is a
directed-complete poset and the open sets of $\delta$ lie between the upper topology $\upsilon(P)$
and the Scott topology $\sigma(P)$, i.e.,
`Order.IsDirectedComplete P ∧ Topology.scott P Set.univ ≤ δ ∧ δ ≤ Topology.upper P`. -/
theorem isOrderCompatibleTopology_and_isDSpace_iff {P : Type*} [PartialOrder P]
    [δ : TopologicalSpace P] :
    IsOrderCompatibleTopology P ∧ TopologicalSpace.IsDSpace P ↔
      Order.IsDirectedComplete P ∧ Topology.scott P Set.univ ≤ δ ∧ δ ≤ Topology.upper P := by
  constructor
  · rintro ⟨hOC, hD⟩
    have h_upper : δ ≤ Topology.upper P :=
      (isOrderCompatibleTopology_iff_upperSet_le_and_le_upper.mp hOC).2
    obtain ⟨hdc_spec, hscott_spec⟩ :=
      TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp hD
    have hdc : Order.IsDirectedComplete P :=
      @Order.IsDirectedComplete.of_orderIso _ _ _ _ hdc_spec
        (IsOrderCompatibleTopology.specializationOrderIso P)
    refine ⟨hdc, fun U hU ↦ ?_, h_upper⟩
    exact isOpen_scott_ofEquiv_preimage_iff.mp (hscott_spec U hU)
  · rintro ⟨hdc, h_scott, h_upper⟩
    have hOC : IsOrderCompatibleTopology P :=
      isOrderCompatibleTopology_iff_upperSet_le_and_le_upper.mpr
        ⟨Topology.upperSet_le_scott.trans h_scott, h_upper⟩
    refine ⟨hOC, TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mpr ⟨?_, ?_⟩⟩
    · exact (Order.isDirectedComplete_iff_of_orderIso
        (IsOrderCompatibleTopology.specializationOrderIso P)).mpr hdc
    · intro U hU
      exact isOpen_scott_ofEquiv_preimage_iff.mpr (h_scott U hU)

/-- Positive `[Nontrivial]` witness: `Set ℕ` equipped with the Scott topology (`Topology.WithScott
(Set ℕ)`) carries an order-compatible $d$-topology. -/
theorem isOrderCompatibleTopology_and_isDSpace_withScott_set_nat :
    IsOrderCompatibleTopology (Topology.WithScott (Set ℕ)) ∧
      TopologicalSpace.IsDSpace (Topology.WithScott (Set ℕ)) :=
  ⟨inferInstance, TopologicalSpace.IsDSpace.of_isWellFilteredSpace⟩

/-- Negative `[Nontrivial]` witness: Euclidean `ℝ` with its standard linear order is not
order-compatible (since `(0 : ℝ) ≤ 1` whereas `1` does not specialize to `0` in a $T_1$ space). -/
theorem not_isOrderCompatibleTopology_real : ¬ IsOrderCompatibleTopology ℝ := by
  intro hOC
  have hsp : (1 : ℝ) ⤳ 0 := (hOC.specializes_iff_le 1 0).mpr zero_le_one
  exact one_ne_zero hsp.eq

/-! ### Part 2: Closed subset families, Rudin sets, and well-filtered determined sets -/

section ClosedFamilies

/-- The family $\mathcal{S}_c(X) = \{\overline{\{x\}} : x \in X\}$ of singleton closures in a
topological space $X$. -/
def singletonClosures (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | ∃ x : X, F = closure {x}}

/-- Explicit set-builder formula for `TopologicalSpace.singletonClosures`. -/
theorem singletonClosures_def (X : Type*) [TopologicalSpace X] :
    singletonClosures X = {F : Set X | ∃ x : X, F = closure {x}} :=
  rfl

/-- Membership characterization for `TopologicalSpace.singletonClosures`. -/
@[simp, grind =]
theorem mem_singletonClosures_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    F ∈ singletonClosures X ↔ ∃ x : X, F = closure {x} :=
  Iff.rfl

/-- The family $\mathcal{D}_c(X) = \{\overline{D} : D \in \mathcal{D}(X)\}$ of closures of directed
subsets of a topological space $X$. -/
def directedClosures (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | ∃ D : Set X, IsDirectedSet D ∧ F = closure D}

/-- Explicit set-builder formula for `TopologicalSpace.directedClosures`. -/
theorem directedClosures_def (X : Type*) [TopologicalSpace X] :
    directedClosures X = {F : Set X | ∃ D : Set X, IsDirectedSet D ∧ F = closure D} :=
  rfl

/-- Membership characterization for `TopologicalSpace.directedClosures`. -/
@[simp, grind =]
theorem mem_directedClosures_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    F ∈ directedClosures X ↔ ∃ D : Set X, IsDirectedSet D ∧ F = closure D :=
  Iff.rfl

/-- The family $\mathsf{Irr}_c(X)$ of all irreducible closed subsets of a topological space $X$. -/
def irreducibleCloseds (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | IsClosed F ∧ IsIrreducible F}

/-- Explicit set-builder formula for `TopologicalSpace.irreducibleCloseds`. -/
theorem irreducibleCloseds_def (X : Type*) [TopologicalSpace X] :
    irreducibleCloseds X = {F : Set X | IsClosed F ∧ IsIrreducible F} :=
  rfl

/-- Membership characterization for `TopologicalSpace.irreducibleCloseds`. -/
@[simp, grind =]
theorem mem_irreducibleCloseds_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    F ∈ irreducibleCloseds X ↔ IsClosed F ∧ IsIrreducible F :=
  Iff.rfl

/-- A subset $A \subseteq X$ is a *Rudin set* if $A$ is nonempty, closed, and a minimal closed set
hitting every member of some filtered family $\mathcal{K} \subseteq \mathcal{Q}^*(X)$ of nonempty
compact saturated subsets (`A ∈ minimalHitCloseds 𝒦`). -/
def IsRudinSet {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ A.Nonempty ∧
    ∃ 𝒦 : Set (Set X),
      IsFilteredFamily 𝒦 ∧ 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X ∧
        A ∈ minimalHitCloseds 𝒦

/-- Explicit formula for `TopologicalSpace.IsRudinSet`. -/
theorem isRudinSet_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsRudinSet A =
      (IsClosed A ∧ A.Nonempty ∧
        ∃ 𝒦 : Set (Set X),
          IsFilteredFamily 𝒦 ∧ 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X ∧
            A ∈ minimalHitCloseds 𝒦) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsRudinSet`. -/
@[grind =]
theorem isRudinSet_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsRudinSet A ↔
      IsClosed A ∧ A.Nonempty ∧
        ∃ 𝒦 : Set (Set X),
          IsFilteredFamily 𝒦 ∧ 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X ∧
            A ∈ minimalHitCloseds 𝒦 :=
  Iff.rfl

/-- The family $\mathsf{RD}(X)$ of all Rudin sets in a topological space $X$. -/
def closedRudinSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {A : Set X | IsRudinSet A}

/-- Explicit set-builder formula for `TopologicalSpace.closedRudinSets`. -/
theorem closedRudinSets_def (X : Type*) [TopologicalSpace X] :
    closedRudinSets X = {A : Set X | IsRudinSet A} :=
  rfl

/-- Membership characterization for `TopologicalSpace.closedRudinSets`. -/
@[simp, grind =]
theorem mem_closedRudinSets_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ closedRudinSets X ↔ IsRudinSet A :=
  Iff.rfl

/-- Every Rudin set is closed. -/
theorem IsRudinSet.isClosed {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsRudinSet A) :
    IsClosed A :=
  hA.1

/-- Every Rudin set is nonempty. -/
theorem IsRudinSet.nonempty {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsRudinSet A) :
    A.Nonempty :=
  hA.2.1

/-- Filtered topological Rudin lemma in Rudin-set form: for any filtered family
$\mathcal{K} \subseteq \mathcal{Q}^*(X)$ of nonempty compact saturated sets and any closed set
$C \in \mathcal{M}(\mathcal{K})$, $C$ contains an irreducible Rudin set $A \in m(\mathcal{K})$. -/
theorem exists_isRudinSet_and_isIrreducible_subset {X : Type*} [TopologicalSpace X]
    {𝒦 : Set (Set X)} (h𝒦filt : IsFilteredFamily 𝒦)
    (h𝒦sub : 𝒦 ⊆ SmythPower.nonemptyCompactSaturateds X)
    {C : Set X} (hC : C ∈ hitCloseds 𝒦) :
    ∃ A ∈ minimalHitCloseds 𝒦, IsRudinSet A ∧ IsIrreducible A ∧ A ⊆ C := by
  have hKcomp : ∀ K ∈ 𝒦, IsCompact K :=
    fun K hK ↦ (SmythPower.mem_nonemptyCompactSaturateds_iff.mp (h𝒦sub hK)).2.isCompact
  obtain ⟨A, hAmin, hAC⟩ := exists_minimalHitCloseds_subset hKcomp hC
  have hAirr : IsIrreducible A := isIrreducible_of_mem_minimalHitCloseds h𝒦filt hAmin
  have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hAmin
  exact ⟨A, hAmin, isRudinSet_iff.mpr ⟨hAcl, hAirr.nonempty, 𝒦, h𝒦filt, h𝒦sub, hAmin⟩, hAirr, hAC⟩

/-- A subset $A \subseteq X$ is a Rudin set if and only if $A$ is closed and a KF-set. -/
theorem isRudinSet_iff_isClosed_and_isKFSet {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsRudinSet A ↔ IsClosed A ∧ IsKFSet A := by
  rw [isRudinSet_iff, isKFSet_iff]
  constructor
  · rintro ⟨hAcl, hAne, 𝒦, h𝒦filt, h𝒦sub, hAmin⟩
    refine ⟨hAcl, hAne, 𝒦, h𝒦filt,
      fun K hK ↦ (SmythPower.mem_nonemptyCompactSaturateds_iff.mp (h𝒦sub hK)).2, ?_⟩
    rwa [hAcl.closure_eq]
  · rintro ⟨hAcl, hAne, ℱ, hℱfilt, hℱcs, hAmin⟩
    have hAmin' : A ∈ minimalHitCloseds ℱ := by rwa [← hAcl.closure_eq]
    have hAhit : A ∈ hitCloseds ℱ := mem_hitCloseds_of_mem_minimalHitCloseds hAmin'
    refine ⟨hAcl, hAne, ℱ, hℱfilt, fun K hK ↦ ?_, hAmin'⟩
    rw [SmythPower.mem_nonemptyCompactSaturateds_iff]
    exact ⟨((mem_hitCloseds_iff.mp hAhit).2 K hK).mono inter_subset_right, hℱcs K hK⟩

/-- Membership in `closedRudinSets X` is equivalent to `IsClosed A ∧ IsKFSet A`. -/
theorem mem_closedRudinSets_iff_isClosed_and_isKFSet {X : Type*} [TopologicalSpace X]
    {A : Set X} :
    A ∈ closedRudinSets X ↔ IsClosed A ∧ IsKFSet A := by
  rw [mem_closedRudinSets_iff, isRudinSet_iff_isClosed_and_isKFSet]

/-- Every Rudin set is a KF-set. -/
theorem IsRudinSet.isKFSet {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsRudinSet A) :
    IsKFSet A :=
  (isRudinSet_iff_isClosed_and_isKFSet.mp hA).2

/-- Every Rudin set is irreducible. -/
theorem IsRudinSet.isIrreducible {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsRudinSet A) : IsIrreducible A :=
  hA.isKFSet.isIrreducible

end ClosedFamilies

section WDSets

/-- A subset $A \subseteq X$ (with `X : Type u`) is a *well-filtered determined set*
($\mathsf{WD}$-set) if for every continuous map $f : X \to Y$ into a $T_0$ well-filtered space
`Y : Type u`, the closure $\overline{f(A)}$ admits a unique generic point in $Y$. -/
def IsWDSet {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsWellFilteredSpace Y] (f : X → Y),
    Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A))

/-- Explicit formula for `TopologicalSpace.IsWDSet`. -/
theorem isWDSet_def {X : Type u} [TopologicalSpace X] (A : Set X) :
    IsWDSet A =
      (∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsWellFilteredSpace Y] (f : X → Y),
        Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A))) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsWDSet`. -/
@[grind =]
theorem isWDSet_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsWDSet A ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsWellFilteredSpace Y] (f : X → Y),
        Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A)) :=
  Iff.rfl

/-- The family $\mathsf{WD}(X)$ of all closed well-filtered determined subsets of $X$. -/
def closedWDSets (X : Type u) [TopologicalSpace X] : Set (Set X) :=
  {A : Set X | IsClosed A ∧ IsWDSet A}

/-- Explicit set-builder formula for `TopologicalSpace.closedWDSets`. -/
theorem closedWDSets_def (X : Type u) [TopologicalSpace X] :
    closedWDSets X = {A : Set X | IsClosed A ∧ IsWDSet A} :=
  rfl

/-- Membership characterization for `TopologicalSpace.closedWDSets`. -/
@[simp, grind =]
theorem mem_closedWDSets_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    A ∈ closedWDSets X ↔ IsClosed A ∧ IsWDSet A :=
  Iff.rfl

/-- For any KF-set $A \subseteq X$ and any continuous map $f : X \to Y$ into a $T_0$ well-filtered
space $Y$ (in any universe), $\overline{f(A)}$ admits a unique generic point in $Y$. -/
theorem IsKFSet.existsUnique_isGenericPoint_closure_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [IsWellFilteredSpace Y] {A : Set X} (hA : IsKFSet A)
    {f : X → Y} (hf : Continuous f) :
    ∃! y : Y, IsGenericPoint y (_root_.closure (f '' A)) := by
  obtain ⟨y, hy⟩ :=
    (isWellFilteredSpace_iff_forall_isKFSet.mp ‹IsWellFilteredSpace Y›) (hA.image hf)
  exact ⟨y, hy, fun y' hy' ↦ hy'.eq hy⟩

/-- Every KF-set is a well-filtered determined set (`IsWDSet`). -/
theorem IsKFSet.isWDSet {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsKFSet A) :
    IsWDSet A := by
  intro Y _ _ _ f hf
  obtain ⟨y, hy⟩ :=
    (isWellFilteredSpace_iff_forall_isKFSet.mp ‹IsWellFilteredSpace Y›) (hA.image hf)
  exact ⟨y, hy, fun y' hy' ↦ hy'.eq hy⟩

/-- Every well-filtered determined set is nonempty. -/
theorem IsWDSet.nonempty {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsWDSet A) :
    A.Nonempty := by
  by_contra hAe
  rw [not_nonempty_iff_eq_empty] at hAe
  have : QuasiSober (ULift.{u} Unit) := quasiSober_of_finite
  have : IsWellFilteredSpace (ULift.{u} Unit) := IsWellFilteredSpace.of_quasiSober
  obtain ⟨y, hy, -⟩ :=
    (isWDSet_iff.mp hA) (ULift.{u} Unit) (fun _ ↦ ULift.up ()) continuous_const
  have hyempty : y ∈ (∅ : Set (ULift.{u} Unit)) := by
    simpa [hAe] using hy.mem
  exact hyempty

private lemma continuous_indicator_withUpperSet_bool {X : Type u} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) [DecidablePred (· ∉ F)] :
    Continuous (fun x : X ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F))) := by
  rw [continuous_def]
  intro U hU
  have hUup : _root_.IsUpperSet U := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hU
  by_cases h0 : Topology.WithUpperSet.toUpperSet false ∈ U
  · have huniv : (fun x : X ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F))) ⁻¹' U =
        Set.univ := by
      ext x
      simp only [mem_preimage, mem_univ, iff_true]
      exact hUup (Topology.WithUpperSet.toUpperSet_le_iff.mpr (Bool.false_le _)) h0
    rw [huniv]
    exact isOpen_univ
  · by_cases h1 : Topology.WithUpperSet.toUpperSet true ∈ U
    · have hcompl : (fun x : X ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F))) ⁻¹' U =
          Fᶜ := by
        ext x
        simp only [mem_preimage, mem_compl_iff]
        by_cases hxF : x ∉ F <;> simp [hxF, h1, h0]
      rw [hcompl]
      exact hF.isOpen_compl
    · have hempty : (fun x : X ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F))) ⁻¹' U =
          ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        by_cases hxF : x ∉ F <;> simp [hxF, h1, h0]
      rw [hempty]
      exact isOpen_empty

/-- Every well-filtered determined set is irreducible. -/
theorem IsWDSet.isIrreducible {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsWDSet A) :
    IsIrreducible A := by
  classical
  refine ⟨hA.nonempty,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hAsub ↦ ?_⟩
  by_contra! hneither
  obtain ⟨⟨x₁, hx₁A, hx₁notF₁⟩, ⟨x₂, hx₂A, hx₂notF₂⟩⟩ :=
    not_subset.mp hneither.1, not_subset.mp hneither.2
  let S := Topology.WithUpperSet Bool
  let Y := ULift.{u} (S × S)
  have : Finite S := Finite.of_equiv Bool Topology.WithUpperSet.toUpperSet
  have : T0Space (Topology.WithUpperSet Bool) :=
    IsOrderCompatibleTopology.t0Space (Topology.WithUpperSet Bool)
  have : T0Space Y := Homeomorph.ulift.isEmbedding.t0Space
  have : QuasiSober Y := quasiSober_of_finite
  have : IsWellFilteredSpace Y := IsWellFilteredSpace.of_quasiSober
  let g₁ : X → S := fun x ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F₁))
  let g₂ : X → S := fun x ↦ Topology.WithUpperSet.toUpperSet (decide (x ∉ F₂))
  let f : X → Y := fun x ↦ ULift.up (g₁ x, g₂ x)
  have hf : Continuous f :=
    continuous_uliftUp.comp
      ((continuous_indicator_withUpperSet_bool hF₁).prodMk
        (continuous_indicator_withUpperSet_bool hF₂))
  let t1 : S := Topology.WithUpperSet.toUpperSet true
  have ht1_open : IsOpen ({t1} : Set S) := by
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro a b hab ha
    rw [mem_singleton_iff] at ha ⊢
    subst ha
    exact Topology.WithUpperSet.ofUpperSet_inj.mp
      (le_antisymm (Bool.le_true _) (Topology.WithUpperSet.ofUpperSet_le_iff.mpr hab))
  let U_top : Set Y := ULift.down ⁻¹' ({t1} ×ˢ {t1})
  have hU_top_open : IsOpen U_top := (ht1_open.prod ht1_open).preimage continuous_uliftDown
  have hfA_sub : f '' A ⊆ U_topᶜ := by
    rintro _ ⟨x, hxA, rfl⟩ ⟨h₁, h₂⟩
    have hx₁ : decide (x ∉ F₁) = true := Topology.WithUpperSet.toUpperSet_inj.mp h₁
    have hx₂ : decide (x ∉ F₂) = true := Topology.WithUpperSet.toUpperSet_inj.mp h₂
    rcases hAsub hxA with hxF₁ | hxF₂
    · exact (of_decide_eq_true hx₁) hxF₁
    · exact (of_decide_eq_true hx₂) hxF₂
  have hcl_sub : closure (f '' A) ⊆ U_topᶜ := closure_minimal hfA_sub hU_top_open.isClosed_compl
  obtain ⟨y, hy, -⟩ := (isWDSet_iff.mp hA) Y f hf
  have hsp₁ : y ⤳ f x₁ :=
    specializes_iff_mem_closure.mpr (hy.def ▸ subset_closure ⟨x₁, hx₁A, rfl⟩)
  have hsp₂ : y ⤳ f x₂ :=
    specializes_iff_mem_closure.mpr (hy.def ▸ subset_closure ⟨x₂, hx₂A, rfl⟩)
  have hb₁ : y.down.1 = t1 := by
    have hsp : y.down.1 ⤳ g₁ x₁ := hsp₁.map (continuous_fst.comp continuous_uliftDown)
    have hle : g₁ x₁ ≤ y.down.1 := Topology.IsUpperSet.specializes_iff_le.mp hsp
    have hg₁ : g₁ x₁ = t1 := by simp [g₁, t1, hx₁notF₁]
    rw [hg₁] at hle
    exact Topology.WithUpperSet.ofUpperSet_inj.mp
      (le_antisymm (Bool.le_true _) (Topology.WithUpperSet.ofUpperSet_le_iff.mpr hle))
  have hb₂ : y.down.2 = t1 := by
    have hsp : y.down.2 ⤳ g₂ x₂ := hsp₂.map (continuous_snd.comp continuous_uliftDown)
    have hle : g₂ x₂ ≤ y.down.2 := Topology.IsUpperSet.specializes_iff_le.mp hsp
    have hg₂ : g₂ x₂ = t1 := by simp [g₂, t1, hx₂notF₂]
    rw [hg₂] at hle
    exact Topology.WithUpperSet.ofUpperSet_inj.mp
      (le_antisymm (Bool.le_true _) (Topology.WithUpperSet.ofUpperSet_le_iff.mpr hle))
  have hyU : y ∈ U_top := ⟨hb₁, hb₂⟩
  exact hcl_sub hy.mem hyU

end WDSets

/-! ### Part 3: Characterizations of $d$-spaces, sober spaces, and well-filtered spaces -/

section Characterizations

private lemma exists_isGenericPoint_closure_iff_forall_isOpen {X : Type*} [TopologicalSpace X]
    {A : Set X} :
    (∃ x : X, IsGenericPoint x (closure A)) ↔
      ∀ U : Set X, IsOpen U → (⋂ a ∈ A, nhdsKer {a}) ⊆ U → ∃ a ∈ A, nhdsKer {a} ⊆ U := by
  constructor
  · rintro ⟨x, hx⟩ U hU hsub
    have hxI : x ∈ ⋂ a ∈ A, nhdsKer {a} := by
      refine mem_iInter₂.mpr fun a ha ↦ mem_nhdsKer_singleton.mpr ?_
      exact specializes_iff_mem_closure.mpr (hx.def ▸ subset_closure ha)
    have hxU : x ∈ U := hsub hxI
    obtain ⟨a, haU, haA⟩ := mem_closure_iff.mp hx.mem U hU hxU
    exact ⟨a, haA, fun y hy ↦ (mem_nhdsKer_singleton.mp hy).mem_open hU haU⟩
  · intro h
    have hnot : ¬ ((⋂ a ∈ A, nhdsKer {a}) ⊆ (closure A)ᶜ) := by
      intro hsub
      obtain ⟨a, haA, haUc⟩ := h (closure A)ᶜ isClosed_closure.isOpen_compl hsub
      exact haUc (subset_nhdsKer (mem_singleton a)) (subset_closure haA)
    rw [not_subset] at hnot
    obtain ⟨x, hxI, hxcl⟩ := hnot
    rw [mem_compl_iff, not_not] at hxcl
    refine ⟨x,
      Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hxcl) isClosed_closure) ?_⟩
    refine closure_minimal (fun a ha ↦ ?_) isClosed_closure
    exact specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp (mem_iInter₂.mp hxI a ha))

private lemma mem_singletonClosures_iff_forall_isOpen {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) :
    A ∈ singletonClosures X ↔
      ∀ U : Set X, IsOpen U → (⋂ a ∈ A, nhdsKer {a}) ⊆ U → ∃ a ∈ A, nhdsKer {a} ⊆ U := by
  rw [← exists_isGenericPoint_closure_iff_forall_isOpen, mem_singletonClosures_iff]
  refine exists_congr fun x ↦ ?_
  rw [isGenericPoint_def, hA.closure_eq, eq_comm]

/-- Every singleton closure belongs to `directedClosures X`
($\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X)$). -/
theorem singletonClosures_subset_directedClosures {X : Type*} [TopologicalSpace X] :
    singletonClosures X ⊆ directedClosures X := by
  rintro _ ⟨x, rfl⟩
  exact ⟨{x}, isDirectedSet_singleton x, rfl⟩

/-- Every closure of a directed subset belongs to `closedRudinSets X`
($\mathcal{D}_c(X) \subseteq \mathsf{RD}(X)$). -/
theorem directedClosures_subset_closedRudinSets {X : Type*} [TopologicalSpace X] :
    directedClosures X ⊆ closedRudinSets X := by
  rintro _ ⟨D, hD, rfl⟩
  exact mem_closedRudinSets_iff_isClosed_and_isKFSet.mpr ⟨isClosed_closure, hD.isKFSet.closure⟩

/-- Every Rudin set is a closed well-filtered determined set
($\mathsf{RD}(X) \subseteq \mathsf{WD}(X)$). -/
theorem closedRudinSets_subset_closedWDSets {X : Type u} [TopologicalSpace X] :
    closedRudinSets X ⊆ closedWDSets X := by
  intro A hA
  obtain ⟨hAcl, hAKF⟩ := mem_closedRudinSets_iff_isClosed_and_isKFSet.mp hA
  exact ⟨hAcl, IsKFSet.isWDSet hAKF⟩

/-- Every closed well-filtered determined set is an irreducible closed set
($\mathsf{WD}(X) \subseteq \mathsf{Irr}_c(X)$). -/
theorem closedWDSets_subset_irreducibleCloseds {X : Type u} [TopologicalSpace X] :
    closedWDSets X ⊆ irreducibleCloseds X := by
  rintro A ⟨hAcl, hAWD⟩
  exact ⟨hAcl, hAWD.isIrreducible⟩

/-- **Closed-family inclusion chain**: for any topological space $X$ (in particular any $T_0$
space), $\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}(X) \subseteq
\mathsf{WD}(X) \subseteq \mathsf{Irr}_c(X)$. -/
theorem closed_families_chain (X : Type u) [TopologicalSpace X] :
    singletonClosures X ⊆ directedClosures X ∧
      directedClosures X ⊆ closedRudinSets X ∧
      closedRudinSets X ⊆ closedWDSets X ∧
      closedWDSets X ⊆ irreducibleCloseds X :=
  ⟨singletonClosures_subset_directedClosures,
    directedClosures_subset_closedRudinSets,
    closedRudinSets_subset_closedWDSets,
    closedWDSets_subset_irreducibleCloseds⟩

/-- **Three-way characterization of $d$-spaces**: for any topological space $X$ (in particular any
$T_0$ space), the following are equivalent:
1. $X$ is a $d$-space (`IsDSpace X`);
2. `directedClosures X = singletonClosures X` ($\mathcal{D}_c(X) = \mathcal{S}_c(X)$);
3. for every directed set $D \subseteq X$ and open set $U \subseteq X$,
   $(\bigcap_{d \in D} \mathrm{nhdsKer}\{d\}) \subseteq U$ implies
   $\mathrm{nhdsKer}\{d\} \subseteq U$ for some $d \in D$. -/
theorem isDSpace_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [IsDSpace X,
       directedClosures X = singletonClosures X,
       ∀ D : Set X, IsDirectedSet D →
         ∀ U : Set X, IsOpen U → (⋂ d ∈ D, nhdsKer {d}) ⊆ U → ∃ d ∈ D, nhdsKer {d} ⊆ U] := by
  tfae_have 1 → 2 := by
    intro hD
    refine Subset.antisymm ?_ singletonClosures_subset_directedClosures
    rintro _ ⟨D, hDdir, rfl⟩
    obtain ⟨x, hx⟩ := (isDSpace_iff X).mp hD hDdir
    exact ⟨x, hx.def.symm⟩
  tfae_have 2 → 3 := by
    intro h2 D hD
    have hmem : closure D ∈ singletonClosures X := h2 ▸ ⟨D, hD, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    exact exists_isGenericPoint_closure_iff_forall_isOpen.mp ⟨x, hx.symm⟩
  tfae_have 3 → 1 := by
    intro h3
    exact (isDSpace_iff X).mpr fun D hD ↦
      exists_isGenericPoint_closure_iff_forall_isOpen.mpr (h3 D hD)
  tfae_finish

/-- **Three-way characterization of quasi-sober / sober spaces**: for any topological space $X$ (in
particular any $T_0$ space, where quasi-sobriety coincides with sobriety), the following are
equivalent:
1. $X$ is quasi-sober (`QuasiSober X`);
2. `irreducibleCloseds X = singletonClosures X` ($\mathsf{Irr}_c(X) = \mathcal{S}_c(X)$);
3. for every irreducible subset $A \subseteq X$ and open set $U \subseteq X$,
   $(\bigcap_{a \in A} \mathrm{nhdsKer}\{a\}) \subseteq U$ implies
   $\mathrm{nhdsKer}\{a\} \subseteq U$ for some $a \in A$. -/
theorem quasiSober_tfae (X : Type*) [TopologicalSpace X] :
    List.TFAE
      [QuasiSober X,
       irreducibleCloseds X = singletonClosures X,
       ∀ A : Set X, IsIrreducible A →
         ∀ U : Set X, IsOpen U → (⋂ a ∈ A, nhdsKer {a}) ⊆ U → ∃ a ∈ A, nhdsKer {a} ⊆ U] := by
  tfae_have 1 → 2 := by
    intro hQS
    refine Subset.antisymm ?_ ?_
    · rintro F ⟨hFcl, hFirr⟩
      obtain ⟨x, hx⟩ := hQS.sober hFirr hFcl
      exact ⟨x, hx.def.symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩
  tfae_have 2 → 3 := by
    intro h2 A hA
    have hmem : closure A ∈ singletonClosures X :=
      h2 ▸ ⟨isClosed_closure, hA.closure⟩
    obtain ⟨x, hx⟩ := hmem
    exact exists_isGenericPoint_closure_iff_forall_isOpen.mp ⟨x, hx.symm⟩
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
    obtain ⟨x, hx⟩ := exists_isGenericPoint_closure_iff_forall_isOpen.mpr (h3 F hFirr)
    exact ⟨x, hFcl.closure_eq ▸ hx⟩
  tfae_finish

/-- **Five-way Rudin and $\mathsf{WD}$-set characterization of well-filtered spaces**: for a $T_0$
space $X$, the following are equivalent:
1. $X$ is well-filtered (`IsWellFilteredSpace X`);
2. `closedRudinSets X = singletonClosures X` ($\mathsf{RD}(X) = \mathcal{S}_c(X)$);
3. `closedWDSets X = singletonClosures X` ($\mathsf{WD}(X) = \mathcal{S}_c(X)$);
4. for every $A \in \mathsf{RD}(X)$ and open set $U \subseteq X$,
   $(\bigcap_{a \in A} \mathrm{nhdsKer}\{a\}) \subseteq U$ implies
   $\mathrm{nhdsKer}\{a\} \subseteq U$ for some $a \in A$;
5. for every $A \in \mathsf{WD}(X)$ and open set $U \subseteq X$,
   $(\bigcap_{a \in A} \mathrm{nhdsKer}\{a\}) \subseteq U$ implies
   $\mathrm{nhdsKer}\{a\} \subseteq U$ for some $a \in A$. -/
theorem isWellFilteredSpace_rudin_wd_tfae (X : Type u) [TopologicalSpace X] [T0Space X] :
    List.TFAE
      [IsWellFilteredSpace X,
       closedRudinSets X = singletonClosures X,
       closedWDSets X = singletonClosures X,
       ∀ A ∈ closedRudinSets X,
         ∀ U : Set X, IsOpen U → (⋂ a ∈ A, nhdsKer {a}) ⊆ U → ∃ a ∈ A, nhdsKer {a} ⊆ U,
       ∀ A ∈ closedWDSets X,
         ∀ U : Set X, IsOpen U → (⋂ a ∈ A, nhdsKer {a}) ⊆ U → ∃ a ∈ A, nhdsKer {a} ⊆ U] := by
  have hSc_RD : singletonClosures X ⊆ closedRudinSets X :=
    singletonClosures_subset_directedClosures.trans directedClosures_subset_closedRudinSets
  have hSc_WD : singletonClosures X ⊆ closedWDSets X :=
    hSc_RD.trans closedRudinSets_subset_closedWDSets
  tfae_have 1 → 3 := by
    intro hWF
    refine Subset.antisymm ?_ hSc_WD
    rintro A ⟨hAcl, hAWD⟩
    obtain ⟨x, hx, -⟩ := (isWDSet_iff.mp hAWD) X id continuous_id
    rw [image_id, hAcl.closure_eq] at hx
    exact ⟨x, hx.def.symm⟩
  tfae_have 3 → 2 := fun h3 ↦
    Subset.antisymm (closedRudinSets_subset_closedWDSets.trans h3.le) hSc_RD
  tfae_have 2 → 1 := by
    intro h2
    refine isWellFilteredSpace_iff_forall_isKFSet.mpr fun A hA ↦ ?_
    have hmem : closure A ∈ singletonClosures X :=
      h2 ▸ mem_closedRudinSets_iff_isClosed_and_isKFSet.mpr ⟨isClosed_closure, hA.closure⟩
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, hx.symm⟩
  tfae_have 2 ↔ 4 := by
    refine ⟨fun h2 A hA ↦ (mem_singletonClosures_iff_forall_isOpen hA.isClosed).mp (h2 ▸ hA),
      fun h4 ↦ Subset.antisymm ?_ hSc_RD⟩
    intro A hA
    exact (mem_singletonClosures_iff_forall_isOpen hA.isClosed).mpr (h4 A hA)
  tfae_have 3 ↔ 5 := by
    refine ⟨fun h3 A hA ↦ (mem_singletonClosures_iff_forall_isOpen hA.1).mp (h3 ▸ hA),
      fun h5 ↦ Subset.antisymm ?_ hSc_WD⟩
    intro A hA
    exact (mem_singletonClosures_iff_forall_isOpen hA.1).mpr (h5 A hA)
  tfae_finish

/-- Every sober ($T_0$ quasi-sober) space is well-filtered, proved directly from the closed-family
inclusions $\mathcal{S}_c(X) \subseteq \mathsf{RD}(X) \subseteq \mathsf{Irr}_c(X)$ and the
singleton-closure characterizations of sobriety and well-filteredness. -/
theorem isWellFilteredSpace_of_quasiSober_via_closedFamilies (X : Type u) [TopologicalSpace X]
    [T0Space X] [QuasiSober X] : IsWellFilteredSpace X := by
  have hIrr : irreducibleCloseds X = singletonClosures X :=
    ((quasiSober_tfae X).out 1 2).mp ‹QuasiSober X›
  have hchain := closed_families_chain X
  have hRD : closedRudinSets X = singletonClosures X :=
    Subset.antisymm ((hchain.2.2.1.trans hchain.2.2.2).trans hIrr.le)
      (hchain.1.trans hchain.2.1)
  exact ((isWellFilteredSpace_rudin_wd_tfae X).out 2 1).mp hRD

/-- Every $T_0$ well-filtered space is a $d$-space, proved directly from the closed-family
inclusions $\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}(X)$ and the
singleton-closure characterizations of well-filteredness and $d$-spaces. -/
theorem isDSpace_of_isWellFilteredSpace_via_closedFamilies (X : Type u) [TopologicalSpace X]
    [T0Space X] [IsWellFilteredSpace X] : IsDSpace X := by
  have hRD : closedRudinSets X = singletonClosures X :=
    ((isWellFilteredSpace_rudin_wd_tfae X).out 1 2).mp ‹IsWellFilteredSpace X›
  have hchain := closed_families_chain X
  have hDc : directedClosures X = singletonClosures X :=
    Subset.antisymm (hchain.2.1.trans hRD.le) hchain.1
  exact ((isDSpace_tfae X).out 2 1).mp hDc

end Characterizations

/-! ### Part 4: `[Nontrivial]` separation witnesses for the closed-family chain -/

section SeparationWitnesses

/-- Positive and negative `[Nontrivial]` witness on `CofiniteTopology ℕ`: `Set.univ` is a Rudin set
that is not the closure of any directed subset, separating `closedRudinSets` from
`directedClosures` on $T_1$ $d$-spaces. -/
theorem univ_mem_closedRudinSets_sdiff_directedClosures_cofinite_nat :
    (Set.univ : Set (CofiniteTopology ℕ)) ∈
      closedRudinSets (CofiniteTopology ℕ) \ directedClosures (CofiniteTopology ℕ) := by
  refine ⟨mem_closedRudinSets_iff_isClosed_and_isKFSet.mpr
      ⟨isClosed_univ, isKFSet_univ_cofinite_nat⟩,
    fun hmem ↦ ?_⟩
  have hDc : directedClosures (CofiniteTopology ℕ) = singletonClosures (CofiniteTopology ℕ) :=
    ((isDSpace_tfae (CofiniteTopology ℕ)).out 1 2).mp isDSpace_cofinite_nat
  obtain ⟨x, hx⟩ := hDc ▸ hmem
  rw [isClosed_singleton.closure_eq] at hx
  have h0 : CofiniteTopology.of (0 : ℕ) = x := mem_singleton_iff.mp (hx ▸ mem_univ _)
  have h1 : CofiniteTopology.of (1 : ℕ) = x := mem_singleton_iff.mp (hx ▸ mem_univ _)
  exact zero_ne_one (CofiniteTopology.of.injective (h0.trans h1.symm))

/-- `[Nontrivial]` strict inclusion $\mathcal{S}_c(X) \subsetneq \mathsf{RD}(X)$ on
`CofiniteTopology ℕ`. -/
theorem singletonClosures_ssubset_closedRudinSets_cofinite_nat :
    singletonClosures (CofiniteTopology ℕ) ⊂ closedRudinSets (CofiniteTopology ℕ) := by
  refine ssubset_iff_subset_ne.mpr
    ⟨singletonClosures_subset_directedClosures.trans directedClosures_subset_closedRudinSets,
      fun heq ↦ ?_⟩
  have hDc : directedClosures (CofiniteTopology ℕ) = singletonClosures (CofiniteTopology ℕ) :=
    ((isDSpace_tfae (CofiniteTopology ℕ)).out 1 2).mp isDSpace_cofinite_nat
  exact univ_mem_closedRudinSets_sdiff_directedClosures_cofinite_nat.2
    (hDc.symm ▸ heq.symm ▸ univ_mem_closedRudinSets_sdiff_directedClosures_cofinite_nat.1)

/-- Positive and negative `[Nontrivial]` witness on `CocountableSetNat`: `Set.univ` is an
irreducible closed set that is not well-filtered determined, separating `irreducibleCloseds` from
`closedWDSets` on $T_1$ well-filtered spaces. -/
theorem univ_mem_irreducibleCloseds_sdiff_closedWDSets_cocountableSetNat :
    (Set.univ : Set CocountableSetNat) ∈
      irreducibleCloseds CocountableSetNat \ closedWDSets CocountableSetNat := by
  have hirr : IsIrreducible (Set.univ : Set CocountableSetNat) := by
    refine ⟨⟨⟨∅⟩, trivial⟩, fun U V hU hV hUne hVne ↦ ?_⟩
    have hU' : U.Nonempty := by simpa [univ_inter] using hUne
    have hV' : V.Nonempty := by simpa [univ_inter] using hVne
    have hUV : (U ∩ V).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp
        (not_disjoint_of_isOpen_nonempty_cocountableSetNat hU hU' hV hV')
    simpa [univ_inter] using hUV
  refine ⟨⟨isClosed_univ, hirr⟩, fun hmem ↦ ?_⟩
  have hWD : closedWDSets CocountableSetNat = singletonClosures CocountableSetNat :=
    ((isWellFilteredSpace_rudin_wd_tfae CocountableSetNat).out 1 3).mp
      isWellFilteredSpace_cocountableSetNat
  obtain ⟨x, hx⟩ := hWD ▸ hmem
  rw [isClosed_singleton.closure_eq] at hx
  obtain ⟨y, hyx⟩ := exists_ne x
  exact hyx (mem_singleton_iff.mp (hx ▸ mem_univ y))

/-- `[Nontrivial]` strict inclusion $\mathsf{WD}(X) \subsetneq \mathsf{Irr}_c(X)$ on
`CocountableSetNat`. -/
theorem closedWDSets_ssubset_irreducibleCloseds_cocountableSetNat :
    closedWDSets CocountableSetNat ⊂ irreducibleCloseds CocountableSetNat := by
  refine ssubset_iff_subset_ne.mpr ⟨closedWDSets_subset_irreducibleCloseds, fun heq ↦ ?_⟩
  exact univ_mem_irreducibleCloseds_sdiff_closedWDSets_cocountableSetNat.2
    (heq.symm ▸ univ_mem_irreducibleCloseds_sdiff_closedWDSets_cocountableSetNat.1)

/-- `[Nontrivial]` strict inclusion $\mathcal{S}_c(X) \subsetneq \mathcal{D}_c(X)$ on
`Topology.WithScott ℕ`. -/
theorem singletonClosures_ssubset_directedClosures_withScott_nat :
    singletonClosures (Topology.WithScott ℕ) ⊂ directedClosures (Topology.WithScott ℕ) := by
  refine ssubset_iff_subset_ne.mpr ⟨singletonClosures_subset_directedClosures, fun heq ↦ ?_⟩
  exact not_isDSpace_withScott_nat
    (((isDSpace_tfae (Topology.WithScott ℕ)).out 2 1).mp heq.symm)

end SeparationWitnesses

end Papers.arxiv_2606_18796
