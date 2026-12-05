module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2603_04627/README.md. -/

public import Papers.arxiv_2603_04627.Approach

/-!
# Completion of Base Spaces

Formalization of Section 4 (`CmplBasSpSec`, lines 500–653) of Earnest Akofor, *Completeness of
topological spaces: An induction-free review* (`arXiv:2603.04627v1`, `Completeness.tex`), verified
under standard Lean axioms.

## Main declarations

- **Marginal convergence & net-approach**:
  `GradedBase.IsLocallySymmetric.approaches_of_bi_marginal`,
  `GradedBase.IsLocallySymmetric.toNetApproachSpace`, `GradedBase.IsLocallySymmetric.toNACSpace`,
  `exists_not_approaches_of_bi_marginal_sierpinski`.
- **Tail exclusion**: `GradedBase.IsCauchy.frequentlyIn_iff_eventuallyIn_of_mem_total`,
  `GradedBase.IsCauchy.exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total`,
  `GradedBase.IsCauchy.not_approaches_const_iff`,
  `GradedBase.not_approaches_const_iff_exists_not_eventuallyIn`,
  `GradedBase.IsCauchy.not_approaches_iff_forall_exists_eventuallyIn_compl`,
  `GradedBase.IsCauchy.not_approaches_iff_exists_subnet_eventuallyIn_compl`.
- **Derived & net filters**: `derivedFilter_const`, `DirectedNet.IsSubnetOf.derivedFilter_le`,
  `derivedFilter_mono_of_netFilter_le`, `derivedFilter_le_of_isDerivedNet`,
  `GradedBase.IsCauchy.approaches_of_derivedFilter_le`,
  `GradedBase.IsCauchy.approaches_of_netFilter_le`, `netFilter_le_of_isDerivedNet`,
  `exists_isSubnetOf_netFilter_eq`, `exists_derivedNet_derivedFilter_ne_forall_subnet`,
  `cantor_approaches_not_derivedFilter_le`,
  `GradedBase.IsCauchySymmetric.isFilterNetCauchy_derivedFilter`,
  `GradedBase.IsCauchySymmetric.isDerivedNetCauchy_derivedFilter`.
- **Dense bi-net approximation & uniform extension**:
  `GradedBase.IsLocallySymmetric.exists_bi_approaches_of_dense_approaches`,
  `GradedBase.IsLocallySymmetric.exists_bi_isCauchy_of_dense_isCauchy`,
  `GradedBase.IsLocallySymmetric.existsUnique_uniform_extension`.
- **Isomorphisms & completions**: `GradedBase.IsBaseIso`, `GradedBase.IsBiUniformEmbedding`,
  `GradedBase.IsCompletion`, `natParityGradedBase_no_uniform_completion`,
  `GradedBase.unique_completion_of_isLocallySymmetric`, `PartitionCompletion`,
  `toPartitionCompletion`, `partitionCompletionGradedBase`,
  `isPartitionBase_partitionCompletionGradedBase`, `t2Space_partitionCompletion`,
  `isComplete_partitionCompletionGradedBase`, `isCompletion_toPartitionCompletion`,
  `existsUnique_lift_partitionCompletion`, `isPrecompact_iff_compactSpace_partitionCompletion`,
  `isCompletion_toPartitionCompletion_rat`, `isCompletion_toPartitionCompletion_natCofinite`.
- **Cauchy structures**: `CauchyStructure`, `CauchyStructure.topology`,
  `CauchyStructure.IsComplete`, `CauchyStructure.InducesTopology`,
  `GradedBase.IsCauchySymmetric.toCauchyStructure`,
  `GradedBase.IsCauchySymmetric.inducesTopology_toCauchyStructure`,
  `GradedBase.IsCauchySymmetric.isComplete_iff_cauchyStructure_complete`,
  `discreteNatSingletonGradedBase`, `exists_isDerivedNetCauchy_not_ax2_partitionBase`.

## Source correspondence (`arXiv:2603.04627v1`, lines 500–653)

- `\label{BcnvLimit}` (503) & `\label{NtAppSpThm}` (531): `approaches_of_bi_marginal`,
  `toNetApproachSpace`, `toNACSpace`, `exists_not_approaches_of_bi_marginal_sierpinski`.
- `\label{TailExcLmm}` (538), `\label{TailExcCrl}` (545), `\label{TailExcCrlII}` (549):
  `not_approaches_const_iff`, `frequentlyIn_iff_eventuallyIn_of_mem_total`,
  `exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total`,
  `not_approaches_iff_forall_exists_eventuallyIn_compl`,
  `not_approaches_iff_exists_subnet_eventuallyIn_compl`.
- `\label{NFBscsLmm}` (553), `\label{NetFiltFN}` (647), `\label{CchyFltLmm}` (560):
  `derivedFilter_le_of_isDerivedNet`, `approaches_of_derivedFilter_le`,
  `netFilter_le_of_isDerivedNet`, `exists_isSubnetOf_netFilter_eq`,
  `exists_derivedNet_derivedFilter_ne_forall_subnet`, `cantor_approaches_not_derivedFilter_le`,
  `isFilterNetCauchy_derivedFilter`, `isDerivedNetCauchy_derivedFilter`.
- `\label{tUConLmm4}` (567), `\label{tUConThm}` (575), `\label{tUConLmm3}` (582):
  `exists_bi_approaches_of_dense_approaches`, `exists_bi_isCauchy_of_dense_isCauchy`,
  `existsUnique_uniform_extension`.
- `\label{IsoBspsDfn}` (589), `\label{ComplDfn}` (375), `\label{BSpCmplThm}` (595),
  Corollary (625): `IsBaseIso`, `IsBiUniformEmbedding`, `IsCompletion`,
  `unique_completion_of_isLocallySymmetric`, `PartitionCompletion`,
  `existsUnique_lift_partitionCompletion`, `isPrecompact_iff_compactSpace_partitionCompletion`,
  `natParityGradedBase_no_uniform_completion`.
- `\label{ConvChSpDfn}` (629) & `\label{EBPCSthm}` (638): `CauchyStructure`, `toCauchyStructure`,
  `inducesTopology_toCauchyStructure`, `isComplete_iff_cauchyStructure_complete`,
  `exists_isDerivedNetCauchy_not_ax2_partitionBase`.

## Formalization notes

- `\label{BcnvLimit}` / `\label{NtAppSpThm}` hold for `lsb`-spaces (`IsLocallySymmetric`),
  failing on general base spaces (`exists_not_approaches_of_bi_marginal_sierpinski`).
- `\label{NFBscsLmm}` / `\label{NetFiltFN}` hold for `netFilter`, whereas `derivedFilter` fails
  subnet matching and principal representation
  (`exists_derivedNet_derivedFilter_ne_forall_subnet`), and `u ~ v` fails `derivedFilter` inclusion
  (`cantor_approaches_not_derivedFilter_le`).
- `\label{BSpCmplThm}` existence fails for general Hausdorff `lsb`-spaces
  (`natParityGradedBase_no_uniform_completion`); uniqueness holds for all Hausdorff `lsb`-spaces,
  while existence and the universal property hold for all Hausdorff partition base spaces.
- `\label{EBPCSthm}` holds using `IsFilterNetCauchy`; `IsDerivedNetCauchy` violates Axiom (2) on
  discrete partition base spaces (`exists_isDerivedNetCauchy_not_ax2_partitionBase`). -/
@[expose] public section
namespace Papers.arxiv_2603_04627
open Filter Set Topology
universe u v v₂
namespace BaseSpace
namespace GradedBase
section MarginalAndTailExclusion
variable {X : Type u} {E : Type v} [TopologicalSpace X]
/-- Repaired `\label{BcnvLimit}`: in an `lsb`-space `B`, marginal convergence preserves
net-approach of bi-nets. -/
theorem IsLocallySymmetric.approaches_of_bi_marginal {B : GradedBase X E}
    (hB : B.IsLocallySymmetric)
    {I₁ J₁ I₂ J₂ : Type u} {rI₁ : I₁ → I₁ → Prop} {rJ₁ : J₁ → J₁ → Prop}
    {rI₂ : I₂ → I₂ → Prop} {rJ₂ : J₂ → J₂ → Prop}
    (hrI₁ : IsDirectedRel rI₁) (hrJ₁ : IsDirectedRel rJ₁)
    (hrI₂ : IsDirectedRel rI₂) (hrJ₂ : IsDirectedRel rJ₂)
    {u : I₁ → J₁ → X} {u' : J₁ → X} {v : I₂ → J₂ → X} {v' : J₂ → X}
    (huv : B.Approaches (DirectedNet.bi hrI₁ hrJ₁ u) (DirectedNet.bi hrI₂ hrJ₂ v))
    (hu : ∀ j : J₁, (DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j)).Tendsto (u' j))
    (hv : ∀ l : J₂, (DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l)).Tendsto (v' l)) :
    B.Approaches (DirectedNet.ofRel rJ₁ hrJ₁ u') (DirectedNet.ofRel rJ₂ hrJ₂ v') := by
  classical
  intro ε O
  let P : HomogeneousSelection B ε (DirectedNet.bi hrI₂ hrJ₂ v) :=
    { toFun := fun p ↦ if v p.1 p.2 ∈ O p.2 then O p.2 else (B.isCover ε (v p.1 p.2)).choose
      mem_cover := fun p ↦ by
        by_cases hp : v p.1 p.2 ∈ O p.2 <;> simp only [hp, ↓reduceIte]
        exacts [O.mem_cover p.2, (B.isCover ε (v p.1 p.2)).choose_spec.1]
      mem_toFun := fun p ↦ by
        by_cases hp : v p.1 p.2 ∈ O p.2 <;> simp only [hp, ↓reduceIte]
        exacts [hp, (B.isCover ε (v p.1 p.2)).choose_spec.2] }
  obtain ⟨⟨k₀, l₀⟩, hkl₀⟩ := huv ε P; refine ⟨l₀, fun l hl ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := DirectedNet.tendsto_iff.mp (hv l) (O l)
    ((B.isOpen_mem ε (O l) (O.mem_cover l)).mem_nhds (O.mem_toFun l))
  obtain ⟨k₂, hk₂₀, hk₂₁⟩ := hrI₂.directed k₀ k₁; have hv_mem : v k₂ l ∈ O l := hk₁ k₂ hk₂₁
  have hP_eq : P (k₂, l) = O l := by
    change (if v k₂ l ∈ O l then O l else (B.isCover ε (v k₂ l)).choose) = O l
    by_cases hv : v k₂ l ∈ O l
    · simp [hv]
    · exact absurd hv_mem hv
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hkl₀ (k₂, l) ⟨hk₂₀, hl⟩)
  rw [hP_eq] at hij₀; refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨j₀, fun j hj ↦ ?_⟩
  by_contra hnot; have hcl : IsClopen (O l) := hB.isClopen_of_mem_cover (O.mem_cover l)
  obtain ⟨i₁, hi₁⟩ := DirectedNet.tendsto_iff.mp (hu j) (O l)ᶜ
    (hcl.isClosed.isOpen_compl.mem_nhds hnot)
  obtain ⟨i₂, hi₂₀, hi₂₁⟩ := hrI₁.directed i₀ i₁; exact hi₁ i₂ hi₂₁ (hij₀ (i₂, j) ⟨hi₂₀, hj⟩)
/-- Repaired `\label{NtAppSpThm}`: every `lsb`-space canonically forms a `NetApproachSpace`. -/
def IsLocallySymmetric.toNetApproachSpace {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    NetApproachSpace X where
  sufficientNets := Set.univ; const_mem _ := trivial; subnet_mem _ _ _ _ := trivial
  approachSet := {p | B.Approaches p.1 p.2}; ax1 _ x := B.approaches_const_iff_tendsto _ x
  ax2 _ _ hwu huv := huv.mono_left hwu; ax3 _ _ _ huv hvw := huv.trans hvw
  ax4 hrI₁ hrJ₁ hrI₂ hrJ₂ _ _ _ _ _ _ huv hu hv :=
    hB.approaches_of_bi_marginal hrI₁ hrJ₁ hrI₂ hrJ₂ huv
      (fun j ↦ (B.approaches_const_iff_tendsto _ _).mp (hu j))
      (fun l ↦ (B.approaches_const_iff_tendsto _ _).mp (hv l))

@[simp] theorem toNetApproachSpace_sufficientNets {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : hB.toNetApproachSpace.sufficientNets = Set.univ := rfl
@[simp] theorem toNetApproachSpace_approaches {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {u v : DirectedNet X} : hB.toNetApproachSpace.approaches u v ↔ B.Approaches u v := Iff.rfl
/-- `hB.toNetApproachSpace` is locally symmetric. -/
theorem isLocallySymmetric_toNetApproachSpace {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    hB.toNetApproachSpace.IsLocallySymmetric := fun _ _ x hux ↦ hB x hux
/-- Every `lsb`-space canonically forms a `NACSpace`. -/
def IsLocallySymmetric.toNACSpace {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    NACSpace X where
  toNetConvergenceSpace := NetConvergenceSpace.ofTopologicalSpace X
  approaches v := {u : DirectedNet X | B.Approaches u v}
  ax1 _ x := B.approaches_const_iff_tendsto _ x; ax2 _ _ _ huv hvw := huv.trans hvw
  ax3 _ _ hwu huv := huv.mono_left hwu
  ax4 hrI₁ hrJ₁ hrI₂ hrJ₂ _ _ _ _ _ _ huv hu hv :=
    hB.approaches_of_bi_marginal hrI₁ hrJ₁ hrI₂ hrJ₂ huv
      (fun j ↦ (B.approaches_const_iff_tendsto _ _).mp (hu j))
      (fun l ↦ (B.approaches_const_iff_tendsto _ _).mp (hv l))
@[simp] theorem toNACSpace_sufficientNets {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    hB.toNACSpace.sufficientNets = Set.univ := rfl
@[simp] theorem toNACSpace_converges {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {u : DirectedNet X} {x : X} : u ∈ hB.toNACSpace.converges x ↔ u.Tendsto x := Iff.rfl
@[simp] theorem toNACSpace_approaches {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {u v : DirectedNet X} : u ∈ hB.toNACSpace.approaches v ↔ B.Approaches u v := Iff.rfl
/-- `hB.toNACSpace` is locally symmetric. -/
theorem isLocallySymmetric_toNACSpace {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    hB.toNACSpace.IsLocallySymmetric := fun _ _ x hux ↦ hB x hux

/-- Tail exclusion equivalence: for a Cauchy net `u` and `s ∈ B.total`,
`u` visits `s` cofinally iff `u` is eventually in `s`. -/
theorem IsCauchy.frequentlyIn_iff_eventuallyIn_of_mem_total {B : GradedBase X E}
    {u : DirectedNet X} (hu : B.IsCauchy u) {s : Set X} (hs : s ∈ B.total) :
    u.FrequentlyIn s ↔ u.EventuallyIn s := by
  refine ⟨fun hfreq ↦ by_contra fun hnot ↦ ?_, fun hev i ↦ ?_⟩
  · obtain ⟨ε, hε⟩ := mem_total_iff.mp hs
    obtain ⟨v, hv_sub, hv_mem⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp hfreq
    obtain ⟨w, hw_sub, hw_compl⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp
      (DirectedNet.not_eventuallyIn_iff.mp hnot)
    obtain ⟨b₀, hb₀⟩ := hu hw_sub hv_sub ε ⟨fun _ ↦ s, fun _ ↦ hε, fun b ↦ hv_mem b⟩
    obtain ⟨b₁, hb₁, _⟩ := v.directed.directed b₀ b₀
    obtain ⟨c₀, hc₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hb₀ b₁ hb₁)
    obtain ⟨c₁, hc₁, _⟩ := w.directed.directed c₀ c₀; exact hw_compl c₁ (hc₀ c₁ hc₁)
  · obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hev
    obtain ⟨j, hji, hji₀⟩ := u.directed.directed i i₀; exact ⟨j, hji, hi₀ j hji₀⟩
/-- A Cauchy net `u` admits a subnet lying in `sᶜ` iff `u` is eventually in `sᶜ`, for any
`s ∈ B.total`. -/
theorem IsCauchy.exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total {B : GradedBase X E}
    {u : DirectedNet X} (hu : B.IsCauchy u) {s : Set X} (hs : s ∈ B.total) :
    (∃ w : DirectedNet X, w.IsSubnetOf u ∧ ∀ b : w.index, w.toFun b ∉ s) ↔ u.EventuallyIn sᶜ := by
  change (∃ w : DirectedNet X, w.IsSubnetOf u ∧ ∀ b : w.index, w.toFun b ∈ sᶜ) ↔ u.EventuallyIn sᶜ
  rw [← DirectedNet.frequentlyIn_iff_exists_isSubnetOf, ← DirectedNet.not_eventuallyIn_iff,
    ← hu.frequentlyIn_iff_eventuallyIn_of_mem_total hs, ← compl_compl s,
    ← DirectedNet.not_eventuallyIn_iff, not_not]; simp only [compl_compl]

/-- Tail exclusion lemma: a Cauchy net `u` fails to approach `{x}` iff `x`
has a subbasic `B`-neighborhood excluding a tail of `u`. -/
theorem IsCauchy.not_approaches_const_iff {B : GradedBase X E} {u : DirectedNet X}
    (hu : B.IsCauchy u) (x : X) :
    ¬ B.Approaches u (DirectedNet.const X x) ↔ ∃ s ∈ B.total, x ∈ s ∧ u.EventuallyIn sᶜ := by
  rw [approaches_const_iff_forall_mem]; push Not
  refine ⟨fun ⟨ε, s, hs, hxs, hnot⟩ ↦ ⟨s, mem_total_iff.mpr ⟨ε, hs⟩, hxs,
      (hu.exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total (mem_total_iff.mpr ⟨ε, hs⟩)).mp
        (DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp
          (DirectedNet.not_eventuallyIn_iff.mp hnot))⟩,
    fun ⟨s, hs, hxs, hev⟩ ↦ let ⟨ε, hε⟩ := mem_total_iff.mp hs
      ⟨ε, s, hε, hxs, (not_congr (hu.frequentlyIn_iff_eventuallyIn_of_mem_total hs)).mp
        fun hfreq ↦ by
          obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hev
          obtain ⟨j, hji₀, hjs⟩ := hfreq i₀; exact hi₀ j hji₀ hjs⟩⟩
/-- General characterization of `¬ B.Approaches u (const X x)` via failure of eventual
membership. -/
theorem not_approaches_const_iff_exists_not_eventuallyIn (B : GradedBase X E)
    (u : DirectedNet X) (x : X) :
    ¬ B.Approaches u (DirectedNet.const X x) ↔ ∃ s ∈ B.total, x ∈ s ∧ ¬ u.EventuallyIn s := by
  rw [approaches_const_iff_forall_mem]; push Not
  exact ⟨fun ⟨ε, s, hs, hxs, h⟩ ↦ ⟨s, mem_total_iff.mpr ⟨ε, hs⟩, hxs, h⟩,
    fun ⟨s, hs, hxs, h⟩ ↦ let ⟨ε, hε⟩ := mem_total_iff.mp hs; ⟨ε, s, hε, hxs, h⟩⟩
/-- Tail exclusion for `u` Cauchy (`\label{TailExcCrlII}`, first form). -/
theorem IsCauchy.not_approaches_iff_forall_exists_eventuallyIn_compl {B : GradedBase X E}
    {u : DirectedNet X} (hu : B.IsCauchy u) (v : DirectedNet X) :
    ¬ B.Approaches u v ↔ ∃ (ε : E) (O : HomogeneousSelection B ε v),
      ∀ j₀ : v.index, ∃ j : v.index, v.rel j j₀ ∧ u.EventuallyIn (O j)ᶜ := by
  rw [not_approaches_iff]; refine exists₂_congr fun ε O ↦ forall_congr' fun _ ↦
    exists_congr fun j ↦ and_congr_right fun _ ↦
      hu.exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total
        (mem_total_iff.mpr ⟨ε, O.mem_cover j⟩)
/-- Tail exclusion for `u` Cauchy (`\label{TailExcCrlII}`, subnet form). -/
theorem IsCauchy.not_approaches_iff_exists_subnet_eventuallyIn_compl {B : GradedBase X E}
    {u : DirectedNet X} (hu : B.IsCauchy u) (v : DirectedNet X) :
    ¬ B.Approaches u v ↔
      ∃ (ε : E) (w : DirectedNet X) (_ : w.IsSubnetOf v) (O : HomogeneousSelection B ε w),
        ∀ b : w.index, u.EventuallyIn (O b)ᶜ := by
  rw [not_approaches_iff_exists_subnet]; refine exists₃_congr fun ε w _ ↦
    exists_congr fun O ↦ forall_congr' fun b ↦
      hu.exists_subnet_compl_iff_eventuallyIn_compl_of_mem_total
        (mem_total_iff.mpr ⟨ε, O.mem_cover b⟩)
end MarginalAndTailExclusion
end GradedBase
/-- Counterexample to `\label{BcnvLimit}` without `IsLocallySymmetric`: on `sierpinskiGradedBase`,
$u_{\bullet\bullet} \equiv \mathrm{true}$, $v_{\bullet\bullet} \equiv \mathrm{true}$,
$u'_\bullet \equiv \mathrm{false}$, and $v'_\bullet \equiv \mathrm{true}$ satisfy all
hypotheses of `\label{BcnvLimit}` yet fail $u'_\bullet \rightarrowtail v'_\bullet$. -/
theorem exists_not_approaches_of_bi_marginal_sierpinski :
    ∃ (I₁ J₁ I₂ J₂ : Type) (rI₁ : I₁ → I₁ → Prop) (rJ₁ : J₁ → J₁ → Prop)
      (rI₂ : I₂ → I₂ → Prop) (rJ₂ : J₂ → J₂ → Prop) (hrI₁ : IsDirectedRel rI₁)
      (hrJ₁ : IsDirectedRel rJ₁) (hrI₂ : IsDirectedRel rI₂) (hrJ₂ : IsDirectedRel rJ₂)
      (u : I₁ → J₁ → WithTopology Bool sierpinskiTopology)
      (u' : J₁ → WithTopology Bool sierpinskiTopology)
      (v : I₂ → J₂ → WithTopology Bool sierpinskiTopology)
      (v' : J₂ → WithTopology Bool sierpinskiTopology),
      sierpinskiGradedBase.Approaches (DirectedNet.bi hrI₁ hrJ₁ u) (DirectedNet.bi hrI₂ hrJ₂ v) ∧
      (∀ j, (DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j)).Tendsto (u' j)) ∧
      (∀ l, (DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l)).Tendsto (v' l)) ∧
      ¬ sierpinskiGradedBase.Approaches
        (DirectedNet.ofRel rJ₁ hrJ₁ u') (DirectedNet.ofRel rJ₂ hrJ₂ v') := by
  let xt := WithTopology.toTopology sierpinskiTopology true
  let xf := WithTopology.toTopology sierpinskiTopology false
  let r : PUnit → PUnit → Prop := fun _ _ ↦ True
  have hr : IsDirectedRel r :=
    ⟨⟨PUnit.unit⟩, fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨PUnit.unit, trivial, trivial⟩⟩
  refine ⟨PUnit, PUnit, PUnit, PUnit, r, r, r, r, hr, hr, hr, hr, fun _ _ ↦ xt, fun _ ↦ xf,
    fun _ _ ↦ xt, fun _ ↦ xt, fun _ O ↦ ⟨(PUnit.unit, PUnit.unit), fun p _ ↦
      DirectedNet.eventuallyIn_iff_forall.mpr ⟨(PUnit.unit, PUnit.unit), fun _ _ ↦ O.mem_toFun p⟩⟩,
    fun _ ↦ DirectedNet.tendsto_iff.mpr fun _ hU ↦ ⟨PUnit.unit, fun _ _ ↦
      let ⟨W, hWU, hWopen, hxfW⟩ := mem_nhds_iff.mp hU
      hWU ((isOpen_sierpinski_mem_false_eq_univ W hWopen hxfW) ▸ trivial)⟩,
    fun _ ↦ DirectedNet.tendsto_iff.mpr fun _ hU ↦ ⟨PUnit.unit, fun _ _ ↦ mem_of_mem_nhds hU⟩,
    fun happ ↦ ?_⟩
  let O : GradedBase.HomogeneousSelection sierpinskiGradedBase ()
      (DirectedNet.ofRel r hr fun _ : PUnit ↦ xt) :=
    ⟨fun _ ↦ (WithTopology.toTopology sierpinskiTopology) '' ({true} : Set Bool),
      fun _ ↦ Or.inl rfl, fun _ ↦ ⟨true, rfl, rfl⟩⟩
  obtain ⟨j₀, hj₀⟩ := happ () O; obtain ⟨_, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp
    (hj₀ j₀ trivial)
  obtain ⟨b, hb, hbf⟩ := hi₀ PUnit.unit trivial
  exact Bool.false_ne_true ((WithTopology.toTopology_injective _ hbf) ▸ hb)

section DerivedFiltersAndCauchyFilters
variable {X : Type u} [TopologicalSpace X]
/-- The derived filter of a constant net `{x}` equals `𝓝 x`. -/
@[simp] theorem derivedFilter_const (x : X) : (DirectedNet.const X x).derivedFilter = 𝓝 x := by
  ext A; rw [DirectedNet.mem_derivedFilter_iff, mem_nhds_iff]
  exact ⟨fun ⟨O, hO, ⟨_, hi₀⟩, hOA⟩ ↦ ⟨O, hOA, hO, hi₀ ⟨PUnit.unit, trivial, rfl⟩⟩,
    fun ⟨O, hOA, hO, hxO⟩ ↦
      ⟨O, hO, DirectedNet.eventuallyIn_iff_forall.mpr ⟨PUnit.unit, fun _ _ ↦ hxO⟩, hOA⟩⟩
/-- If `u` is a Kelley subnet of `v`, then `u.derivedFilter ≤ v.derivedFilter`. -/
theorem DirectedNet.IsSubnetOf.derivedFilter_le {u v : DirectedNet X}
    (h : u.IsSubnetOf v) : u.derivedFilter ≤ v.derivedFilter := fun _ hA ↦
  let ⟨O, hOopen, hOv, hOA⟩ := DirectedNet.mem_derivedFilter_iff.mp hA
  DirectedNet.mem_derivedFilter_iff.mpr ⟨O, hOopen, DirectedNet.eventuallyIn_iff_mem_netFilter.mpr
    (h.netFilter_le (DirectedNet.eventuallyIn_iff_mem_netFilter.mp hOv)), hOA⟩
/-- Refinement of elementary net filters implies refinement of derived filters. -/
theorem derivedFilter_mono_of_netFilter_le {u v : DirectedNet X}
    (h : u.netFilter ≤ v.netFilter) : u.derivedFilter ≤ v.derivedFilter := fun _ hA ↦
  let ⟨O, hOopen, hOv, hOA⟩ := DirectedNet.mem_derivedFilter_iff.mp hA
  DirectedNet.mem_derivedFilter_iff.mpr ⟨O, hOopen, DirectedNet.eventuallyIn_iff_mem_netFilter.mpr
    (h (DirectedNet.eventuallyIn_iff_mem_netFilter.mp hOv)), hOA⟩
/-- First half of `\label{NFBscsLmm}` (i) and `\label{NetFiltFN}` (i): every derived net of
`v.derivedFilter` has derived filter refining `v.derivedFilter`. -/
theorem derivedFilter_le_of_isDerivedNet {v : DirectedNet X}
    (w : {A : Set X // A ∈ v.derivedFilter} → X) (hw : ∀ A, w A ∈ A.1) :
    (DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1)
      (GradedBase.isDirectedRel_filter_superset v.derivedFilter) w).derivedFilter ≤
      v.derivedFilter := fun _ hS ↦ by
  obtain ⟨O, hOopen, hOv, hOS⟩ := DirectedNet.mem_derivedFilter_iff.mp hS
  refine DirectedNet.mem_derivedFilter_iff.mpr ⟨O, hOopen,
    DirectedNet.eventuallyIn_iff_forall.mpr ⟨⟨O, DirectedNet.mem_derivedFilter_iff.mpr
      ⟨O, hOopen, hOv, Subset.rfl⟩⟩, fun A hAO ↦ hAO (hw A)⟩, hOS⟩
/-- Every derived net of a proper filter `F` has `netFilter` refining `F` (positive
`\label{NetFiltFN}` (i) for `netFilter`). -/
theorem netFilter_le_of_isDerivedNet {X : Type u} (F : Filter X)
    (w : {A : Set X // A ∈ F} → X) (hw : ∀ A, w A ∈ A.1) :
    (DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1)
      (GradedBase.isDirectedRel_filter_superset F) w).netFilter ≤ F := fun S hS ↦
  DirectedNet.mem_netFilter_iff.mpr ⟨⟨S, hS⟩, fun A hAS ↦ hAS (hw A)⟩
/-- Positive `\label{NetFiltFN}` (iv) for `netFilter`: every proper filter `F ≤ v.netFilter`
equals `u.netFilter` for some Kelley subnet `u` of `v`. -/
theorem exists_isSubnetOf_netFilter_eq {X : Type u} {v : DirectedNet X} {F : Filter X} [F.NeBot]
    (hF : F ≤ v.netFilter) : ∃ u : DirectedNet X, u.IsSubnetOf v ∧ u.netFilter = F := by
  let D : Type u := {p : v.index × Set X // p.2 ∈ F ∧ v.toFun p.1 ∈ p.2}
  let r : D → D → Prop := fun p q ↦ v.rel p.1.1 q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hr : IsDirectedRel r :=
    ⟨let ⟨j₀⟩ := v.directed.nonempty; ⟨⟨(j₀, Set.univ), Filter.univ_mem, trivial⟩⟩,
     fun _ _ _ h₁ h₂ ↦ ⟨v.directed.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩, fun p q ↦ by
      obtain ⟨j₀, hj₀p, hj₀q⟩ := v.directed.directed p.1.1 q.1.1
      have hA : p.1.2 ∩ q.1.2 ∈ F := Filter.inter_mem p.2.1 q.2.1
      obtain ⟨_, hxA, j, hjj₀, rfl⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem hA (hF (v.tail_mem_netFilter j₀)))
      exact ⟨⟨(j, p.1.2 ∩ q.1.2), hA, hxA⟩,
        ⟨v.directed.trans hjj₀ hj₀p, Set.inter_subset_left⟩,
        ⟨v.directed.trans hjj₀ hj₀q, Set.inter_subset_right⟩⟩⟩
  let u : DirectedNet X := DirectedNet.ofRel r hr (fun p ↦ v.toFun p.1.1)
  refine ⟨u, DirectedNet.isSubnetOf_iff.mpr ⟨fun p ↦ p.1.1, fun _ ↦ rfl,
    isKelleySubnetMap_iff.mpr fun j₀ ↦ by
      obtain ⟨_, j₁, hj₁, _⟩ := Filter.nonempty_of_mem (hF (v.tail_mem_netFilter j₀))
      exact ⟨⟨(j₁, Set.univ), Filter.univ_mem, trivial⟩, fun p hp ↦ v.directed.trans hp.1 hj₁⟩⟩,
    le_antisymm (fun A hA ↦ by
      obtain ⟨j₀⟩ := v.directed.nonempty
      obtain ⟨_, hxA, j₁, _, rfl⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem hA (hF (v.tail_mem_netFilter j₀)))
      exact DirectedNet.mem_netFilter_iff.mpr ⟨⟨(j₁, A), hA, hxA⟩, fun p hp ↦ hp.2 p.2.2⟩)
      (fun B hB ↦ by
        obtain ⟨p₀, hp₀⟩ := DirectedNet.mem_netFilter_iff.mp hB
        refine Filter.mem_of_superset
          (Filter.inter_mem p₀.2.1 (hF (v.tail_mem_netFilter p₀.1.1))) ?_
        rintro x ⟨hx, j, hj, rfl⟩; exact hp₀ ⟨(j, p₀.1.2), p₀.2.1, hx⟩ ⟨hj, Subset.rfl⟩)⟩
/-- Reverse direction of `\label{NFBscsLmm}` (iii): if `v` is Cauchy and `u.derivedFilter ≤
v.derivedFilter`, then `B.Approaches u v`. -/
theorem GradedBase.IsCauchy.approaches_of_derivedFilter_le {E : Type v} {B : GradedBase X E}
    {u v : DirectedNet X} (hv : B.IsCauchy v) (hle : u.derivedFilter ≤ v.derivedFilter) :
    B.Approaches u v := fun ε O ↦ by
  obtain ⟨j₀, hj₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hv) ε O
  refine ⟨j₀, fun j hj ↦ ?_⟩
  obtain ⟨W, _, hWu, hWO⟩ := DirectedNet.mem_derivedFilter_iff.mp
    (hle (DirectedNet.mem_derivedFilter_iff.mpr
      ⟨O j, B.isOpen_mem ε (O j) (O.mem_cover j), hj₀ j hj, Subset.rfl⟩))
  exact hWu.mono hWO
/-- Variant of `\label{NFBscsLmm}` (iii) `←`: if `v` is Cauchy and `u.netFilter ≤ v.netFilter`,
then `B.Approaches u v`. -/
theorem GradedBase.IsCauchy.approaches_of_netFilter_le {E : Type v} {B : GradedBase X E}
    {u v : DirectedNet X} (hv : B.IsCauchy v) (hle : u.netFilter ≤ v.netFilter) :
    B.Approaches u v :=
  hv.approaches_of_derivedFilter_le (derivedFilter_mono_of_netFilter_le hle)
/-- `\label{CchyFltLmm}` (filter-net form): in a `csb`-space, `u.derivedFilter` is filter-net
Cauchy whenever `u` is Cauchy. -/
theorem GradedBase.IsCauchySymmetric.isFilterNetCauchy_derivedFilter {E : Type v}
    {B : GradedBase X E} (hB : B.IsCauchySymmetric) {u : DirectedNet X} (hu : B.IsCauchy u) :
    B.IsFilterNetCauchy u.derivedFilter := by
  let w := DirectedNet.ofFilter u.derivedFilter
  have hwu : B.Approaches w u := hu.approaches_of_derivedFilter_le fun A hA ↦ by
    obtain ⟨O, hOopen, hOu, hOA⟩ := DirectedNet.mem_derivedFilter_iff.mp hA
    have hO_mem : O ∈ w.netFilter := by
      rw [DirectedNet.netFilter_ofFilter]
      exact DirectedNet.mem_derivedFilter_iff.mpr ⟨O, hOopen, hOu, Subset.rfl⟩
    exact DirectedNet.mem_derivedFilter_iff.mpr
      ⟨O, hOopen, DirectedNet.eventuallyIn_iff_mem_netFilter.mpr hO_mem, hOA⟩
  intro v₁ v₂ hv₁ hv₂; exact (hwu.mono_left hv₁).trans ((hB hu hwu).mono_right hv₂)
/-- `\label{CchyFltLmm}` (derived-net form): in a `csb`-space, `u.derivedFilter` is derived-net
Cauchy whenever `u` is Cauchy. -/
theorem GradedBase.IsCauchySymmetric.isDerivedNetCauchy_derivedFilter {E : Type v}
    {B : GradedBase X E} (hB : B.IsCauchySymmetric) {u : DirectedNet X} (hu : B.IsCauchy u) :
    B.IsDerivedNetCauchy u.derivedFilter :=
  (hB.isFilterNetCauchy_derivedFilter hu).isDerivedNetCauchy
/-- Counterexample to `\label{NFBscsLmm}` (i) second half and `\label{NetFiltFN}` (ii)/(iv) for
`derivedFilter`: on `ℝ`, `v = DirectedNet.const ℝ 0` has `v.derivedFilter = 𝓝 0`, a derived net
picking nonzero points in every `A ∈ 𝓝 0` fails to match `(v').derivedFilter` for any subnet `v'`
of `v`, and `pure (0 : ℝ) ≤ v.derivedFilter` equals `v'.derivedFilter` for no net `v'`. -/
theorem exists_derivedNet_derivedFilter_ne_forall_subnet :
    (DirectedNet.const ℝ 0).derivedFilter = 𝓝 (0 : ℝ) ∧
      (∃ w : {A : Set ℝ // A ∈ (DirectedNet.const ℝ 0).derivedFilter} → ℝ,
        (∀ A, w A ∈ A.1) ∧
          ∀ u' : DirectedNet ℝ, u'.IsSubnetOf (DirectedNet.const ℝ 0) →
            (DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1)
              (GradedBase.isDirectedRel_filter_superset (DirectedNet.const ℝ 0).derivedFilter)
              w).derivedFilter ≠ u'.derivedFilter) ∧
      (pure (0 : ℝ) ≤ (DirectedNet.const ℝ 0).derivedFilter ∧
        ∀ v' : DirectedNet ℝ, v'.derivedFilter ≠ pure (0 : ℝ)) := by
  classical
  have hv_eq : (DirectedNet.const ℝ 0).derivedFilter = 𝓝 (0 : ℝ) := derivedFilter_const 0
  have hex : ∀ A : {A : Set ℝ // A ∈ (DirectedNet.const ℝ 0).derivedFilter},
      ∃ x : ℝ, x ∈ A.1 ∧ x ≠ 0 := fun A ↦ by
    have hAnhds : A.1 ∈ 𝓝 (0 : ℝ) := hv_eq ▸ A.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hAnhds
    exact ⟨r / 2, hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hr)]; linarith), by linarith⟩
  let w := fun A ↦ (hex A).choose
  let u := DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1)
    (GradedBase.isDirectedRel_filter_superset (DirectedNet.const ℝ 0).derivedFilter) w
  refine ⟨hv_eq, ⟨w, fun A ↦ (hex A).choose_spec.1, fun u' hu' heq ↦ ?_⟩,
    hv_eq ▸ pure_le_nhds 0, fun v' hv' ↦ ?_⟩
  · have hmem_u : ({0} : Set ℝ)ᶜ ∈ u.derivedFilter := DirectedNet.mem_derivedFilter_iff.mpr
      ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl,
        DirectedNet.eventuallyIn_iff_forall.mpr ⟨⟨Set.univ, Filter.univ_mem⟩,
          fun A _ ↦ (hex A).choose_spec.2⟩, Subset.rfl⟩
    obtain ⟨O, _, hOu', hOcompl⟩ := DirectedNet.mem_derivedFilter_iff.mp (heq ▸ hmem_u)
    obtain ⟨φ, hφ_eq, _⟩ := DirectedNet.isSubnetOf_iff.mp hu'
    obtain ⟨b₀, hb₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hOu'
    obtain ⟨b₁, hb₁, _⟩ := u'.directed.directed b₀ b₀
    have h0eq : (0 : ℝ) = u'.toFun b₁ := (hφ_eq b₁).symm
    exact hOcompl (h0eq ▸ hb₀ b₁ hb₁) rfl
  · obtain ⟨O, hOopen, ⟨i₀, hi₀⟩, hOsub⟩ :=
      DirectedNet.mem_derivedFilter_iff.mp (hv' ▸ (Filter.mem_pure.mpr rfl : ({0} : Set ℝ) ∈ _))
    obtain ⟨x, hx⟩ := v'.tail_nonempty i₀
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (hOsub (hi₀ hx))
    have hOeq : O = {0} := Subset.antisymm hOsub (Set.singleton_subset_iff.mpr (hx0 ▸ hi₀ hx))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hOeq ▸ hOopen) 0 rfl
    linarith [Set.mem_singleton_iff.mp (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith))]
/-- Counterexample to `\label{NFBscsLmm}` (ii) and (iii) `→` for `derivedFilter`: on the compact
Hausdorff `sb`-space `cantorGradedBase`, `u = const (fun _ ↦ false)` and
`v_n = (fun k ↦ decide (k = n))` are both Cauchy and approach-equivalent, yet
`¬ (u.derivedFilter ≤ v.derivedFilter)`. -/
theorem cantor_approaches_not_derivedFilter_le :
    cantorGradedBase.IsCauchy (DirectedNet.const (ℕ → Bool) fun _ ↦ false) ∧
      cantorGradedBase.IsCauchy (DirectedNet.ofSeq fun n k ↦ decide (k = n)) ∧
      cantorGradedBase.ApproachEquiv (DirectedNet.const (ℕ → Bool) fun _ ↦ false)
        (DirectedNet.ofSeq fun n k ↦ decide (k = n)) ∧
      ¬ ((DirectedNet.const (ℕ → Bool) fun _ ↦ false).derivedFilter ≤
          (DirectedNet.ofSeq fun n k ↦ decide (k = n)).derivedFilter) := by
  let c0 : ℕ → Bool := fun _ ↦ false
  let u : DirectedNet (ℕ → Bool) := DirectedNet.const (ℕ → Bool) c0
  let v : DirectedNet (ℕ → Bool) := DirectedNet.ofSeq fun n k ↦ decide (k = n)
  have hv_tend : v.Tendsto c0 := by
    rw [DirectedNet.tendsto_iff]; intro U hU
    obtain ⟨O, hOU, hOopen, hc0O⟩ := mem_nhds_iff.mp hU
    obtain ⟨I, _, hI_sub, hI_open⟩ := isOpen_pi_iff.mp hOopen c0 hc0O
    refine ⟨ULift.up (I.sup Nat.succ), fun j hj ↦ hOU (hI_open fun k hkI ↦ ?_)⟩
    have hjk : decide (k = j.down) = false :=
      decide_eq_false (Nat.lt_of_lt_of_le (Finset.le_sup (f := Nat.succ) hkI) hj).ne
    change decide (k = j.down) ∈ _; rw [hjk]; exact (hI_sub k hkI).2
  refine ⟨GradedBase.isCauchy_const cantorGradedBase c0,
    GradedBase.tendsto_isCauchy_of_isLocallySymmetric isLocallySymmetric_cantorGradedBase hv_tend,
    (isLocallySymmetric_cantorGradedBase.approachEquiv_const_iff_tendsto v c0).mpr hv_tend |>.symm,
    fun hle ↦ ?_⟩
  have hmem_v : ({c0} : Set (ℕ → Bool))ᶜ ∈ v.derivedFilter := DirectedNet.mem_derivedFilter_iff.mpr
    ⟨({c0} : Set (ℕ → Bool))ᶜ, isClosed_singleton.isOpen_compl,
      DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up 0, fun n _ hcon ↦ by
        have hval := congrFun hcon n.down
        change decide (n.down = n.down) = false at hval; simp at hval⟩, Subset.rfl⟩
  obtain ⟨O, _, ⟨i₀, hi₀⟩, hOsub⟩ := DirectedNet.mem_derivedFilter_iff.mp (hle hmem_v)
  obtain ⟨x, hx⟩ := u.tail_nonempty i₀; obtain ⟨_, _, rfl⟩ := DirectedNet.mem_tail_iff.mp hx
  exact hOsub (hi₀ hx) rfl
end DerivedFiltersAndCauchyFilters
/-! ### Dense bi-net approximation and uniform extension (`tUConLmm4`, `tUConLmm3`, `tUConThm`) -/
namespace GradedBase
section UniformExtension
variable {X : Type u} {E : Type v} [TopologicalSpace X]
private def denseApproxIndex (x : DirectedNet X) : Type u :=
  {g : x.index → Set X // ∀ α : x.index, g α ∈ 𝓝 (x.toFun α)}
private def denseApproxRel (x : DirectedNet X) (g₁ g₂ : denseApproxIndex x) : Prop :=
  ∀ α : x.index, g₁.1 α ⊆ g₂.1 α
private lemma isDirectedRel_denseApproxRel (x : DirectedNet X) : IsDirectedRel (denseApproxRel x) :=
  ⟨⟨⟨fun _ ↦ Set.univ, fun _ ↦ Filter.univ_mem⟩⟩, fun _ _ _ h₁ h₂ α ↦ (h₁ α).trans (h₂ α),
    fun g₁ g₂ ↦ ⟨⟨fun α ↦ g₁.1 α ∩ g₂.1 α, fun α ↦ Filter.inter_mem (g₁.2 α) (g₂.2 α)⟩,
      fun _ ↦ Set.inter_subset_left, fun _ ↦ Set.inter_subset_right⟩⟩
private noncomputable def denseApproxFun {S : Set X} (hS : Dense S) (x : DirectedNet X)
    (g : denseApproxIndex x) (α : x.index) : S :=
  ⟨(hS.inter_open_nonempty (interior (g.1 α)) isOpen_interior
    ⟨x.toFun α, mem_interior_iff_mem_nhds.mpr (g.2 α)⟩).choose,
   (hS.inter_open_nonempty (interior (g.1 α)) isOpen_interior
    ⟨x.toFun α, mem_interior_iff_mem_nhds.mpr (g.2 α)⟩).choose_spec.2⟩
private lemma denseApproxFun_mem {S : Set X} (hS : Dense S) (x : DirectedNet X)
    (g : denseApproxIndex x) (α : x.index) : (denseApproxFun hS x g α : X) ∈ g.1 α :=
  interior_subset (hS.inter_open_nonempty (interior (g.1 α)) isOpen_interior
    ⟨x.toFun α, mem_interior_iff_mem_nhds.mpr (g.2 α)⟩).choose_spec.1
private lemma denseApproxFun_tendsto {S : Set X} (hS : Dense S) (x : DirectedNet X)
    (α : x.index) :
    ((DirectedNet.ofRel (denseApproxRel x) (isDirectedRel_denseApproxRel x)
      (fun g ↦ denseApproxFun hS x g α)).comp Subtype.val).Tendsto (x.toFun α) := by
  classical
  rw [DirectedNet.tendsto_iff]; intro W hW
  let g₀ : denseApproxIndex x := ⟨fun γ ↦ if γ = α then W else Set.univ, fun γ ↦ by
    by_cases h : γ = α
    · subst h; simpa using hW
    · simp [h]⟩
  refine ⟨g₀, fun g hg ↦ ?_⟩
  have hm : (denseApproxFun hS x g α : X) ∈ g₀.1 α := hg α (denseApproxFun_mem hS x g α)
  change (denseApproxFun hS x g α : X) ∈ W; simpa [g₀] using hm
private lemma approaches_forall_mem_cover {B : GradedBase X E} {x y : DirectedNet X}
    (hxy : B.Approaches x y) (ε : E) :
    ∃ β₀ : y.index, ∀ β : y.index, y.rel β β₀ →
      ∀ s ∈ B.cover ε, y.toFun β ∈ s → x.EventuallyIn s := by
  classical
  by_contra hnot; push Not at hnot
  let P : HomogeneousSelection B ε y :=
    { toFun := fun β ↦ if h : ∃ s ∈ B.cover ε, y.toFun β ∈ s ∧ ¬ x.EventuallyIn s then h.choose
        else (B.isCover ε (y.toFun β)).choose
      mem_cover := fun β ↦ by
        by_cases h : ∃ s ∈ B.cover ε, y.toFun β ∈ s ∧ ¬ x.EventuallyIn s <;>
          simp only [h, ↓reduceDIte]
        exacts [h.choose_spec.1, (B.isCover ε (y.toFun β)).choose_spec.1]
      mem_toFun := fun β ↦ by
        by_cases h : ∃ s ∈ B.cover ε, y.toFun β ∈ s ∧ ¬ x.EventuallyIn s <;>
          simp only [h, ↓reduceDIte]
        exacts [h.choose_spec.2.1, (B.isCover ε (y.toFun β)).choose_spec.2] }
  obtain ⟨β₀, hβ₀⟩ := hxy ε P; obtain ⟨β, hβ, s, hs, hyβ, hnot_ev⟩ := hnot β₀
  have hex : ∃ s ∈ B.cover ε, y.toFun β ∈ s ∧ ¬ x.EventuallyIn s := ⟨s, hs, hyβ, hnot_ev⟩
  have hP_not : ¬ x.EventuallyIn (P β) := by
    change ¬ x.EventuallyIn (if h : _ then _ else _); simp only [hex, ↓reduceDIte]
    exact hex.choose_spec.2.2
  exact hP_not (hβ₀ β hβ)
private lemma denseApprox_approaches {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {S : Set X} (hS : Dense S) {x y : DirectedNet X} (hxy : B.Approaches x y) :
    (B.restrict S).Approaches
      (DirectedNet.bi (isDirectedRel_denseApproxRel x) x.directed (denseApproxFun hS x))
      (DirectedNet.bi (isDirectedRel_denseApproxRel y) y.directed (denseApproxFun hS y)) := by
  classical
  rw [restrict_approaches_iff]; intro ε O
  choose U hU_nhds hU_sub using (isLocallySymmetric_iff_forall_exists_nhds B).mp hB
  obtain ⟨β₀, hβ₀⟩ := approaches_forall_mem_cover hxy ε
  refine ⟨(⟨fun β ↦ U (y.toFun β) ε, fun β ↦ hU_nhds (y.toFun β) ε⟩, β₀), fun ⟨f, β⟩ ⟨hf, hβ⟩ ↦ ?_⟩
  have hy_mem : y.toFun β ∈ O (f, β) := hU_sub (y.toFun β) ε (O (f, β)) (O.mem_cover (f, β))
    ⟨(denseApproxFun hS y f β : X), hf β (denseApproxFun_mem hS y f β), O.mem_toFun (f, β)⟩
  obtain ⟨α₀, hα₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp
    (hβ₀ β hβ (O (f, β)) (O.mem_cover (f, β)) hy_mem)
  let g₀ : denseApproxIndex x :=
    ⟨fun α ↦ if x.toFun α ∈ O (f, β) then O (f, β) else Set.univ, fun α ↦ by
      by_cases hx : x.toFun α ∈ O (f, β)
      · simp only [hx, ↓reduceIte]
        exact (B.isOpen_mem ε (O (f, β)) (O.mem_cover (f, β))).mem_nhds hx
      · simp [hx]⟩
  refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨(g₀, α₀), fun ⟨g, α⟩ ⟨hg, hα⟩ ↦ ?_⟩
  have hg₀_eq : g₀.1 α = O (f, β) := by simp [g₀, hα₀ α hα]
  exact hg₀_eq ▸ hg α (denseApproxFun_mem hS x g α)
/-- Dense bi-net approximation for approaching nets. -/
theorem IsLocallySymmetric.exists_bi_approaches_of_dense_approaches {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) {S : Set X} (hS : Dense S) {x y : DirectedNet X}
    (hxy : B.Approaches x y) :
    ∃ (I₁ I₂ : Type u) (rI₁ : I₁ → I₁ → Prop) (rI₂ : I₂ → I₂ → Prop)
      (hrI₁ : IsDirectedRel rI₁) (hrI₂ : IsDirectedRel rI₂)
      (e : I₁ → x.index → S) (e' : I₂ → y.index → S),
      (B.restrict S).Approaches (DirectedNet.bi hrI₁ x.directed e)
        (DirectedNet.bi hrI₂ y.directed e') ∧
      (∀ α : x.index,
        ((DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ e i α)).comp Subtype.val).Tendsto (x.toFun α)) ∧
      (∀ β : y.index,
        ((DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ e' k β)).comp Subtype.val).Tendsto (y.toFun β)) :=
  ⟨denseApproxIndex x, denseApproxIndex y, denseApproxRel x, denseApproxRel y,
    isDirectedRel_denseApproxRel x, isDirectedRel_denseApproxRel y,
    denseApproxFun hS x, denseApproxFun hS y, denseApprox_approaches hB hS hxy,
    denseApproxFun_tendsto hS x, denseApproxFun_tendsto hS y⟩
/-- Dense Cauchy bi-net approximation for a Cauchy net. -/
theorem IsLocallySymmetric.exists_bi_isCauchy_of_dense_isCauchy {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) {S : Set X} (hS : Dense S) {x : DirectedNet X}
    (hx : B.IsCauchy x) :
    ∃ (I : Type u) (rI : I → I → Prop) (hrI : IsDirectedRel rI) (e : I → x.index → S),
      (B.restrict S).IsCauchy (DirectedNet.bi hrI x.directed e) ∧
      (∀ α : x.index,
        ((DirectedNet.ofRel rI hrI (fun i ↦ e i α)).comp Subtype.val).Tendsto (x.toFun α)) :=
  ⟨denseApproxIndex x, denseApproxRel x, isDirectedRel_denseApproxRel x, denseApproxFun hS x,
    isCauchy_iff_approaches_self.mpr
      (denseApprox_approaches hB hS (isCauchy_iff_approaches_self.mp hx)),
    denseApproxFun_tendsto hS x⟩
private lemma tendsto_image_of_dense_approx {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} (hB₁ : B₁.IsLocallySymmetric) {B₂ : GradedBase Y E₂}
    {S : Set X} {f : S → Y} (hf : (B₁.restrict S).IsUniformMap B₂ f)
    {u v : DirectedNet S} {x : X} {y : Y}
    (hu : (u.comp Subtype.val).Tendsto x) (hv : (v.comp Subtype.val).Tendsto x)
    (hfv : (v.comp f).Tendsto y) : (u.comp f).Tendsto y :=
  (approaches_const_iff_tendsto B₂ (u.comp f) y).mp
    ((hf ((restrict_approaches_iff u v).mpr (((approaches_const_iff_tendsto B₁ _ x).mpr hu).trans
      (hB₁ x ((approaches_const_iff_tendsto B₁ _ x).mpr hv))))).trans
      ((approaches_const_iff_tendsto B₂ (v.comp f) y).mpr hfv))
/-- Uniform extension theorem: a uniform map from a dense subset `S` of an
`lsb`-space `(X, B₁)` into a complete Hausdorff `lsb`-space `(Y, B₂)` extends to a unique uniform
map `F : X → Y` (which is also the unique continuous extension). -/
theorem IsLocallySymmetric.existsUnique_uniform_extension {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] {E₂ : Type v₂} {B₁ : GradedBase X E} (hB₁ : B₁.IsLocallySymmetric)
    {B₂ : GradedBase Y E₂} (hB₂ : B₂.IsLocallySymmetric)
    {S : Set X} (hS : Dense S) (hY : B₂.IsComplete)
    {f : S → Y} (hf : (B₁.restrict S).IsUniformMap B₂ f) :
    ∃! F : X → Y, B₁.IsUniformMap B₂ F ∧ ∀ x : S, F x = f x := by
  classical
  have hex_lim : ∀ x : X, ∃ u : DirectedNet S, ∃ y : Y,
      (u.comp Subtype.val).Tendsto x ∧ (u.comp f).Tendsto y := fun x ↦ by
    obtain ⟨D, r, y, hr, hyS, hyx⟩ := mem_closure_iff_exists_isNetTendsto.mp (hS x)
    let u : DirectedNet S := DirectedNet.ofRel r hr (fun d ↦ ⟨y d, hyS d⟩)
    obtain ⟨l, hl⟩ := hY (u.comp f) (hf.isCauchyContinuousMap
      ((restrict_isCauchy_iff u).mpr (tendsto_isCauchy_of_isLocallySymmetric hB₁ hyx)))
    exact ⟨u, l, hyx, hl⟩
  let F : X → Y := fun x ↦ (hex_lim x).choose_spec.choose
  have hF_ext : ∀ x : S, F x = f x := fun x ↦
    (hex_lim x.1).choose_spec.choose_spec.2.unique ((by
      rw [DirectedNet.tendsto_iff_netFilter_le, nhds_subtype_eq_comap, ← Filter.tendsto_iff_comap]
      exact DirectedNet.tendsto_iff_netFilter_le.mp
        (hex_lim x.1).choose_spec.choose_spec.1 : (hex_lim x.1).choose.Tendsto x).comp
      hf.continuous)
  have hF_unif : B₁.IsUniformMap B₂ F := fun x y hxy ↦ by
    obtain ⟨I₁, I₂, rI₁, rI₂, hrI₁, hrI₂, e, e', hee', he, he'⟩ :=
      hB₁.exists_bi_approaches_of_dense_approaches hS hxy
    have hcomp₁ : (DirectedNet.bi hrI₁ x.directed e).comp f =
        DirectedNet.bi hrI₁ x.directed (fun i α ↦ f (e i α)) := rfl
    have hcomp₂ : (DirectedNet.bi hrI₂ y.directed e').comp f =
        DirectedNet.bi hrI₂ y.directed (fun k β ↦ f (e' k β)) := rfl
    have hf_bi : B₂.Approaches (DirectedNet.bi hrI₁ x.directed (fun i α ↦ f (e i α)))
        (DirectedNet.bi hrI₂ y.directed (fun k β ↦ f (e' k β))) := hcomp₁ ▸ hcomp₂ ▸ hf hee'
    exact hB₂.approaches_of_bi_marginal hrI₁ x.directed hrI₂ y.directed hf_bi
      (fun α ↦ tendsto_image_of_dense_approx hB₁ hf (he α)
        (hex_lim (x.toFun α)).choose_spec.choose_spec.1
        (hex_lim (x.toFun α)).choose_spec.choose_spec.2)
      (fun β ↦ tendsto_image_of_dense_approx hB₁ hf (he' β)
        (hex_lim (y.toFun β)).choose_spec.choose_spec.1
        (hex_lim (y.toFun β)).choose_spec.choose_spec.2)
  refine ⟨F, ⟨hF_unif, hF_ext⟩, fun G ⟨hG_unif, hG_ext⟩ ↦
    hG_unif.continuous.ext_on hS hF_unif.continuous fun z hz ↦
      (hG_ext ⟨z, hz⟩).trans (hF_ext ⟨z, hz⟩).symm⟩
/-- Uniqueness of continuous extensions matching a uniform extension on a dense subset. -/
theorem IsLocallySymmetric.eq_of_continuous_of_isUniformMap_eq_on_dense {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] {E₂ : Type v₂} {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂}
    {S : Set X} (hS : Dense S) {F G : X → Y}
    (hF : B₁.IsUniformMap B₂ F) (hG : Continuous G) (hFG : ∀ x : S, G x = F x) : G = F :=
  hG.ext_on hS hF.continuous fun z hz ↦ hFG ⟨z, hz⟩
end UniformExtension
/-! ### Base space isomorphisms, completions, and uniqueness (`IsoBspsDfn`, `BSpCmplThm`) -/
section CompletionDefinitionsAndUniqueness
variable {X : Type u} {E : Type v} [TopologicalSpace X]
/-- An isomorphism of graded base spaces: a homeomorphism `e : X ≃ₜ Y`
such that both `e` and `e.symm` are uniform maps. -/
def IsBaseIso {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (e : X ≃ₜ Y) : Prop :=
  B₁.IsUniformMap B₂ e ∧ B₂.IsUniformMap B₁ e.symm
@[grind =] theorem isBaseIso_iff {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (e : X ≃ₜ Y) :
    B₁.IsBaseIso B₂ e ↔ B₁.IsUniformMap B₂ e ∧ B₂.IsUniformMap B₁ e.symm := Iff.rfl
/-- Identity homeomorphism is a base space isomorphism. -/
theorem IsBaseIso.refl (B : GradedBase X E) : B.IsBaseIso B (Homeomorph.refl X) :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
/-- Inverse of a base space isomorphism is a base space isomorphism. -/
theorem IsBaseIso.symm {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} {e : X ≃ₜ Y}
    (h : B₁.IsBaseIso B₂ e) : B₂.IsBaseIso B₁ e.symm := ⟨h.2, h.1⟩
/-- Composition of base space isomorphisms is a base space isomorphism. -/
theorem IsBaseIso.trans {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {E₂ E₃ : Type*} {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} {B₃ : GradedBase Z E₃}
    {e₁ : X ≃ₜ Y} {e₂ : Y ≃ₜ Z} (h₁ : B₁.IsBaseIso B₂ e₁) (h₂ : B₂.IsBaseIso B₃ e₂) :
    B₁.IsBaseIso B₃ (e₁.trans e₂) := ⟨fun _ _ h ↦ h₂.1 (h₁.1 h), fun _ _ h ↦ h₁.2 (h₂.2 h)⟩
/-- A bi-uniform topological embedding `f : X → Y`: `f` is a topological
embedding preserving and reflecting net-approach. -/
def IsBiUniformEmbedding {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) : Prop :=
  Topology.IsEmbedding f ∧
    ∀ u v : DirectedNet X, B₁.Approaches u v ↔ B₂.Approaches (u.comp f) (v.comp f)
@[grind =] theorem isBiUniformEmbedding_iff {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) :
    B₁.IsBiUniformEmbedding B₂ f ↔
      Topology.IsEmbedding f ∧
        ∀ u v : DirectedNet X, B₁.Approaches u v ↔ B₂.Approaches (u.comp f) (v.comp f) := Iff.rfl
/-- Every bi-uniform embedding is a uniform map. -/
theorem IsBiUniformEmbedding.isUniformMap {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} {f : X → Y}
    (hf : B₁.IsBiUniformEmbedding B₂ f) : B₁.IsUniformMap B₂ f := fun u v h ↦ (hf.2 u v).mp h
/-- A graded base space `(Y, B₂)` together with `f : X → Y` is a completion of `(X, B₁)` if `B₂`
is complete and `f` is a dense bi-uniform embedding. -/
def IsCompletion {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) : Prop :=
  B₂.IsComplete ∧ B₁.IsBiUniformEmbedding B₂ f ∧ Dense (Set.range f)
@[grind =] theorem isCompletion_iff {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) :
    B₁.IsCompletion B₂ f ↔
      B₂.IsComplete ∧ B₁.IsBiUniformEmbedding B₂ f ∧ Dense (Set.range f) := Iff.rfl
private lemma isUniformMap_rangeSplitting_comp {Y₁ Y₂ : Type u} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {E₁ E₂ E₃ : Type*} {B : GradedBase X E₁} {B₁ : GradedBase Y₁ E₂}
    {B₂ : GradedBase Y₂ E₃} {f₁ : X → Y₁} {g : X → Y₂}
    (h₁ : B.IsBiUniformEmbedding B₁ f₁) (hg : B.IsUniformMap B₂ g) :
    (B₁.restrict (Set.range f₁)).IsUniformMap B₂ (fun y ↦ g (Set.rangeSplitting f₁ y)) := by
  intro u v huv; let u₀ : DirectedNet X := u.comp (Set.rangeSplitting f₁)
  let v₀ : DirectedNet X := v.comp (Set.rangeSplitting f₁)
  have hu_eq : u₀.comp f₁ = u.comp Subtype.val := by
    change DirectedNet.ofRel u.rel u.directed (fun i ↦ f₁ (Set.rangeSplitting f₁ (u.toFun i))) =
      DirectedNet.ofRel u.rel u.directed (fun i ↦ (u.toFun i : Y₁))
    congr 1; funext i; exact Set.apply_rangeSplitting f₁ _
  have hv_eq : v₀.comp f₁ = v.comp Subtype.val := by
    change DirectedNet.ofRel v.rel v.directed (fun i ↦ f₁ (Set.rangeSplitting f₁ (v.toFun i))) =
      DirectedNet.ofRel v.rel v.directed (fun i ↦ (v.toFun i : Y₁))
    congr 1; funext i; exact Set.apply_rangeSplitting f₁ _
  exact hg ((h₁.2 u₀ v₀).mpr (hu_eq ▸ hv_eq ▸ (restrict_approaches_iff u v).mp huv))
/-- Uniqueness of completions for `lsb`-spaces: any two complete Hausdorff
`lsb`-space completions of `(X, B)` are uniquely isomorphic as base spaces compatibly with the
canonical embeddings. -/
theorem unique_completion_of_isLocallySymmetric {Y₁ Y₂ : Type u} [TopologicalSpace Y₁]
    [T2Space Y₁] [TopologicalSpace Y₂] [T2Space Y₂] {E₂ E₃ : Type*}
    {B : GradedBase X E} {B₁ : GradedBase Y₁ E₂} {B₂ : GradedBase Y₂ E₃}
    (hB₁ : B₁.IsLocallySymmetric) (hB₂ : B₂.IsLocallySymmetric)
    {f₁ : X → Y₁} {f₂ : X → Y₂} (hc₁ : B.IsCompletion B₁ f₁) (hc₂ : B.IsCompletion B₂ f₂) :
    ∃! e : Y₁ ≃ₜ Y₂, B₁.IsBaseIso B₂ e ∧ e ∘ f₁ = f₂ := by
  classical
  have hg₁₂_eq : ∀ x : X, f₂ (Set.rangeSplitting f₁ ⟨f₁ x, x, rfl⟩) = f₂ x := fun x ↦
    congrArg f₂ (hc₁.2.1.1.injective (Set.apply_rangeSplitting f₁ ⟨f₁ x, x, rfl⟩))
  obtain ⟨F, ⟨hF_unif, hF_ext⟩, _⟩ := hB₁.existsUnique_uniform_extension hB₂ hc₁.2.2 hc₂.1
    (isUniformMap_rangeSplitting_comp hc₁.2.1 hc₂.2.1.isUniformMap)
  have hg₂₁_eq : ∀ x : X, f₁ (Set.rangeSplitting f₂ ⟨f₂ x, x, rfl⟩) = f₁ x := fun x ↦
    congrArg f₁ (hc₂.2.1.1.injective (Set.apply_rangeSplitting f₂ ⟨f₂ x, x, rfl⟩))
  obtain ⟨G, ⟨hG_unif, hG_ext⟩, _⟩ := hB₂.existsUnique_uniform_extension hB₁ hc₂.2.2 hc₁.1
    (isUniformMap_rangeSplitting_comp hc₂.2.1 hc₁.2.1.isUniformMap)
  have hF_comp : F ∘ f₁ = f₂ := funext fun x ↦ (hF_ext ⟨f₁ x, x, rfl⟩).trans (hg₁₂_eq x)
  have hG_comp : G ∘ f₂ = f₁ := funext fun x ↦ (hG_ext ⟨f₂ x, x, rfl⟩).trans (hg₂₁_eq x)
  have hGF : G ∘ F = id := (hG_unif.continuous.comp hF_unif.continuous).ext_on hc₁.2.2
    continuous_id fun y ⟨x, hx⟩ ↦ by
      subst hx; change G ((F ∘ f₁) x) = f₁ x; rw [hF_comp]; exact congrFun hG_comp x
  have hFG : F ∘ G = id := (hF_unif.continuous.comp hG_unif.continuous).ext_on hc₂.2.2
    continuous_id fun y ⟨x, hx⟩ ↦ by
      subst hx; change F ((G ∘ f₂) x) = f₂ x; rw [hG_comp]; exact congrFun hF_comp x
  let e : Y₁ ≃ₜ Y₂ := ⟨⟨F, G, congrFun hGF, congrFun hFG⟩, hF_unif.continuous, hG_unif.continuous⟩
  refine ⟨e, ⟨⟨hF_unif, hG_unif⟩, hF_comp⟩, fun e' ⟨he'_iso, he'_comp⟩ ↦ ?_⟩
  ext y; exact congrFun (he'_iso.1.continuous.ext_on hc₁.2.2 e.continuous fun z ⟨x, hx⟩ ↦ by
    subst hx; exact (congrFun he'_comp x).trans (congrFun hF_comp x).symm) y
end CompletionDefinitionsAndUniqueness
end GradedBase
/-- Counterexample to `\label{BSpCmplThm}` existence for general Hausdorff `lsb`-spaces:
`natParityGradedBase` on discrete `ℕ` is a precompact Hausdorff `lsb`-basis, yet admits no
uniform topological embedding into any complete Hausdorff `lsb`-space. -/
theorem natParityGradedBase_no_uniform_completion :
    natParityGradedBase.IsBasis ∧ natParityGradedBase.IsLocallySymmetric ∧
      natParityGradedBase.IsPrecompact ∧
      ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {E : Type v} {B : GradedBase Y E}
        (_ : B.IsComplete) (f : ℕ → Y),
        Topology.IsEmbedding f → ¬ natParityGradedBase.IsUniformMap B f := by
  have havoid : ∀ {w : DirectedNet ℕ} (k : ℕ),
      (k = 0 → w.EventuallyIn ({n : ℕ | Even n}ᶜ)) →
      (∀ m, k = m + 1 → w.EventuallyIn ({m} : Set ℕ)ᶜ) →
      ∀ O : GradedBase.HomogeneousSelection natParityGradedBase k w,
        ∃ j₀, ∀ j, w.rel j j₀ → w.EventuallyIn (O j) := fun {w} k h0 hs O ↦ by
    cases k with
    | zero =>
      obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (h0 rfl)
      refine ⟨i₀, fun j hj ↦ ?_⟩
      rcases O.mem_cover j with hO | hO
      · have hm : w.toFun j ∈ O j := O.mem_toFun j; rw [hO] at hm; exact absurd hm (hi₀ j hj)
      · rw [hO]; exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun _ _ ↦ trivial⟩
    | succ m =>
      obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hs m rfl)
      refine ⟨i₀, fun j hj ↦ ?_⟩
      rcases O.mem_cover j with hO | hO
      · exact absurd (hO ▸ O.mem_toFun j) (hi₀ j hj)
      · rw [hO]; exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun _ _ ↦ trivial⟩
  have hmem_even : ∀ {w : DirectedNet ℕ} (k : ℕ) (hw : ∀ i, Even (w.toFun i))
      (O : GradedBase.HomogeneousSelection natParityGradedBase k
        (DirectedNet.ofSeq fun m : ℕ ↦ 2 * m)),
      ∃ j₀, ∀ j, (DirectedNet.ofSeq fun m : ℕ ↦ 2 * m).rel j j₀ → w.EventuallyIn (O j) :=
    fun {w} k hw O ↦ by
      cases k with
      | zero =>
        refine ⟨ULift.up 0, fun j _ ↦
          DirectedNet.eventuallyIn_iff_forall.mpr ⟨w.directed.nonempty.some, fun i _ ↦ ?_⟩⟩
        rcases O.mem_cover j with hO | hO
        · rw [hO]; exact hw i
        · rw [hO]; trivial
      | succ m =>
        refine ⟨ULift.up (m + 1), fun j hj ↦ ?_⟩
        have hne : (DirectedNet.ofSeq fun k : ℕ ↦ 2 * k).toFun j ∉ ({m} : Set ℕ) := by
          change 2 * j.down ≠ m; have hj' : j.down ≥ m + 1 := hj; omega
        rcases O.mem_cover j with hO | hO
        · exact absurd (hO ▸ O.mem_toFun j) hne
        · rw [hO]; exact DirectedNet.eventuallyIn_iff_forall.mpr
            ⟨w.directed.nonempty.some, fun _ _ ↦ trivial⟩
  have hpre : natParityGradedBase.IsPrecompact := fun u ↦ by
    by_cases hfreq : ∃ n : ℕ, u.FrequentlyIn {n}
    · obtain ⟨n, hn⟩ := hfreq
      obtain ⟨v, hv_sub, hv_eq⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp hn
      exact ⟨v, hv_sub, GradedBase.tendsto_isCauchy_of_isLocallySymmetric
        isLocallySymmetric_natParityGradedBase (DirectedNet.tendsto_iff.mpr fun _ hU ↦
          ⟨v.directed.nonempty.some, fun b _ ↦ hv_eq b ▸ mem_of_mem_nhds hU⟩)⟩
    · push Not at hfreq
      have hev_compl : ∀ n : ℕ, u.EventuallyIn ({n} : Set ℕ)ᶜ := fun n ↦
        by_contra fun hnot ↦ hfreq n (by simpa using DirectedNet.not_eventuallyIn_iff.mp hnot)
      by_cases hev : u.FrequentlyIn {n : ℕ | Even n}
      · obtain ⟨v, hv_sub, hv_even⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp hev
        refine ⟨v, hv_sub, GradedBase.isCauchy_iff_approaches_self.mpr fun k O ↦ ?_⟩
        cases k with
        | zero =>
          refine ⟨v.directed.nonempty.some, fun j _ ↦
            DirectedNet.eventuallyIn_iff_forall.mpr ⟨v.directed.nonempty.some, fun i _ ↦ ?_⟩⟩
          rcases O.mem_cover j with hO | hO
          · rw [hO]; exact hv_even i
          · rw [hO]; trivial
        | succ m =>
          exact havoid (m + 1) (fun h ↦ absurd h (by omega)) (fun m' hm' ↦ by
            cases hm'; exact DirectedNet.eventuallyIn_iff_mem_netFilter.mpr
              (hv_sub.netFilter_le (DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hev_compl m)))) O
      · have hev_odd : u.EventuallyIn ({n : ℕ | Even n}ᶜ) := by
          by_contra hnot; rw [DirectedNet.not_eventuallyIn_iff, compl_compl] at hnot; exact hev hnot
        exact ⟨u, DirectedNet.IsSubnetOf.refl u, GradedBase.isCauchy_iff_approaches_self.mpr
          fun k ↦ havoid k (fun _ ↦ hev_odd) fun m _ ↦ hev_compl m⟩
  refine ⟨isBasis_natParityGradedBase, isLocallySymmetric_natParityGradedBase, hpre,
    fun {Y} _ _ {E} {B} hComp f hf_emb hf_unif ↦ ?_⟩
  let v := DirectedNet.ofSeq fun m : ℕ ↦ 2 * m
  have hv_cauchy : natParityGradedBase.IsCauchy v := GradedBase.isCauchy_iff_approaches_self.mpr
    fun k ↦ hmem_even k fun i ↦ ⟨i.down, by change 2 * i.down = i.down + i.down; omega⟩
  have h0v : natParityGradedBase.Approaches (DirectedNet.const ℕ 0) v :=
    fun k ↦ hmem_even k fun _ ↦ ⟨0, rfl⟩
  obtain ⟨y, hy⟩ := hComp (v.comp f) (hf_unif.isCauchyContinuousMap hv_cauchy)
  have hf0_eq : f 0 = y := ((GradedBase.pointApproaches_iff_specializes B (f 0) y).mp
    ((hf_unif h0v).trans ((GradedBase.approaches_const_iff_tendsto B (v.comp f) y).mpr hy))).eq
  have hv_tend_0 : v.Tendsto 0 := by
    rw [DirectedNet.tendsto_iff_netFilter_le, hf_emb.isInducing.nhds_eq_comap,
      ← Filter.tendsto_iff_comap]
    exact (DirectedNet.tendsto_iff_netFilter_le.mp (hf0_eq ▸ hy))
  rw [DirectedNet.tendsto_ofSeq_iff] at hv_tend_0
  have hmem : ({0} : Set ℕ) ∈ 𝓝 (0 : ℕ) := by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hv_tend_0 hmem)
  have h1 : 2 * (N + 1) = 0 := hN (N + 1) (Nat.le_succ N); omega
/-! ### Partition completions and compactness corollary (`BSpCmplThm`) -/
section PartitionCompletion
variable {X : Type u} {E : Type v} [TopologicalSpace X]
/-- Proper Cauchy filters on `(X, B)`: proper filters `F` whose canonical
filter net `DirectedNet.ofFilter F` is Cauchy in `B`. -/
abbrev CauchyProperFilter (B : GradedBase X E) : Type u :=
  {F : Filter X // ∃ h : F.NeBot, @GradedBase.IsFilterNetCauchy X E _ B F h}
/-- Equivalence relation of mutual net-approach on `CauchyProperFilter B`. -/
def cauchyFilterSetoid (B : GradedBase X E) : Setoid (CauchyProperFilter B) where
  r F G := have _ := F.2.1; have _ := G.2.1
    B.ApproachEquiv (DirectedNet.ofFilter F.1) (DirectedNet.ofFilter G.1)
  iseqv := { refl := fun F ↦ have _ := F.2.1; GradedBase.isCauchy_iff_approachEquiv.mp F.2.2
             symm := fun h ↦ h.symm, trans := fun h₁ h₂ ↦ h₁.trans h₂ }
/-- Completion quotient of a graded base space `B` by mutual approach of Cauchy proper filters
(`\label{BSpCmplThm}`, repaired for partition base spaces). -/
def PartitionCompletion (B : GradedBase X E) : Type u := Quotient (cauchyFilterSetoid B)
/-- The point filter `pure x` is always filter-net Cauchy in any graded base space. -/
theorem isCauchy_ofFilter_pure (B : GradedBase X E) (x : X) : B.IsFilterNetCauchy (pure x) := by
  rw [GradedBase.isFilterNetCauchy_iff, GradedBase.isCauchy_iff_approaches_self]; intro ε O
  let px : (DirectedNet.ofFilter (pure x)).index :=
    ⟨(x, ({x} : Set X)), Filter.mem_pure.mpr rfl, rfl⟩
  refine ⟨px, fun p hp ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨px, fun q hq ↦ ?_⟩⟩
  have hpx : (DirectedNet.ofFilter (pure x)).toFun p = x := Set.mem_singleton_iff.mp (hp p.2.2)
  have hqx : (DirectedNet.ofFilter (pure x)).toFun q = x := Set.mem_singleton_iff.mp (hq q.2.2)
  have hmem : x ∈ O p := by have hm := O.mem_toFun p; rwa [hpx] at hm
  rwa [hqx]
private lemma mem_of_approachEquiv_of_mem_cover {B : GradedBase X E} {ε : E} {s : Set X}
    (hs : s ∈ B.cover ε) {F G : CauchyProperFilter B}
    (hFG : have _ := F.2.1; have _ := G.2.1
      B.Approaches (DirectedNet.ofFilter F.1) (DirectedNet.ofFilter G.1))
    (hsG : s ∈ G.1) : s ∈ F.1 := by
  classical
  have _ := F.2.1; have _ := G.2.1
  let O : GradedBase.HomogeneousSelection B ε (DirectedNet.ofFilter G.1) :=
    { toFun := fun p ↦ if p.1.1 ∈ s then s else (B.isCover ε p.1.1).choose
      mem_cover := fun p ↦ by
        by_cases hp : p.1.1 ∈ s <;> simp only [hp, ↓reduceIte]
        exacts [hs, (B.isCover ε p.1.1).choose_spec.1]
      mem_toFun := fun p ↦ by
        by_cases hp : p.1.1 ∈ s <;> simp only [hp, ↓reduceIte]
        exacts [hp, (B.isCover ε p.1.1).choose_spec.2] }
  obtain ⟨p₀, hp₀⟩ := hFG ε O; obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hsG
  obtain ⟨p₁, hp₁₀, hp₁s⟩ := (DirectedNet.ofFilter G.1).directed.directed p₀ ⟨(x₀, s), hsG, hx₀⟩
  have hO_eq : O p₁ = s := by simp [O, hp₁s p₁.2.2]
  have hev := DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hO_eq ▸ hp₀ p₁ hp₁₀)
  rwa [DirectedNet.netFilter_ofFilter] at hev

/-- Canonical extension `extSet B s` of a set `s : Set X` to `PartitionCompletion B`. -/
def extSet (B : GradedBase X E) (s : Set X) : Set (PartitionCompletion B) :=
  {q | ∀ F : CauchyProperFilter B, Quotient.mk (cauchyFilterSetoid B) F = q → s ∈ F.1}
/-- Membership in `extSet B s` on `⟦F⟧` reduces to `s ∈ F.1` whenever `s ∈ B.total`. -/
theorem mem_extSet_mk_iff {B : GradedBase X E} {s : Set X} (hs : s ∈ B.total)
    (F : CauchyProperFilter B) :
    Quotient.mk (cauchyFilterSetoid B) F ∈ extSet B s ↔ s ∈ F.1 := by
  obtain ⟨_, hε⟩ := GradedBase.mem_total_iff.mp hs; refine ⟨fun h ↦ h F rfl, fun hsF G hGF ↦ ?_⟩
  have _ := F.2.1; have _ := G.2.1
  have heq : B.ApproachEquiv (DirectedNet.ofFilter G.1) (DirectedNet.ofFilter F.1) :=
    Quotient.exact hGF
  exact mem_of_approachEquiv_of_mem_cover hε heq.1 hsF
instance instTopologicalSpacePartitionCompletion (B : GradedBase X E) :
    TopologicalSpace (PartitionCompletion B) :=
  TopologicalSpace.generateFrom (⋃ ε : E, (fun s ↦ extSet B s) '' B.cover ε)
/-- Graded base on `PartitionCompletion B` induced by `extSet B '' B.cover ε`. -/
def partitionCompletionGradedBase (B : GradedBase X E) :
    GradedBase (PartitionCompletion B) E where
  cover ε := (fun s ↦ extSet B s) '' B.cover ε
  isOpen_mem ε _ hs := TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_iUnion.mpr ⟨ε, hs⟩)
  isCover ε q := Quotient.inductionOn q fun F ↦ by
    classical
    have _ := F.2.1
    let O : GradedBase.HomogeneousSelection B ε (DirectedNet.ofFilter F.1) :=
      ⟨fun p ↦ (B.isCover ε p.1.1).choose, fun p ↦ (B.isCover ε p.1.1).choose_spec.1,
        fun p ↦ (B.isCover ε p.1.1).choose_spec.2⟩
    obtain ⟨p₀, hp₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp F.2.2) ε O
    obtain ⟨p₁, hp₁, _⟩ := (DirectedNet.ofFilter F.1).directed.directed p₀ p₀
    have hsF : O p₁ ∈ F.1 := by
      have h := DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hp₀ p₁ hp₁)
      rwa [DirectedNet.netFilter_ofFilter] at h
    exact ⟨extSet B (O p₁), ⟨O p₁, O.mem_cover p₁, rfl⟩,
      (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, O.mem_cover p₁⟩) F).mpr hsF⟩
  isSubbasis := rfl
@[simp] theorem mem_partitionCompletion_cover_iff (B : GradedBase X E) (ε : E)
    (U : Set (PartitionCompletion B)) :
    U ∈ (partitionCompletionGradedBase B).cover ε ↔ ∃ s ∈ B.cover ε, extSet B s = U := Iff.rfl
/-- Canonical map `X → PartitionCompletion B` sending `x` to the class of `pure x`. -/
def toPartitionCompletion (B : GradedBase X E) (x : X) : PartitionCompletion B :=
  Quotient.mk (cauchyFilterSetoid B) ⟨pure x, inferInstance, isCauchy_ofFilter_pure B x⟩
@[simp] theorem toPartitionCompletion_preimage_extSet {B : GradedBase X E} {s : Set X}
    (hs : s ∈ B.total) : toPartitionCompletion B ⁻¹' extSet B s = s := by
  ext x; exact (mem_extSet_mk_iff hs _).trans Filter.mem_pure
/-- `partitionCompletionGradedBase B` is a partition base whenever `B` is. -/
theorem isPartitionBase_partitionCompletionGradedBase {B : GradedBase X E}
    (hB : B.IsPartitionBase) : (partitionCompletionGradedBase B).IsPartitionBase := by
  rintro ε _ _ q ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ hq₁ hq₂
  obtain ⟨F, rfl⟩ := Quotient.exists_rep q; have _ := F.2.1
  obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    ((mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs₁⟩) F).mp hq₁)
    ((mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs₂⟩) F).mp hq₂))
  rw [hB ε s₁ s₂ x hs₁ hs₂ hx₁ hx₂]
/-- `partitionCompletionGradedBase B` is symmetric when `B` is a partition base. -/
theorem isSymmetric_partitionCompletionGradedBase {B : GradedBase X E} (hB : B.IsPartitionBase) :
    (partitionCompletionGradedBase B).IsSymmetric :=
  (isPartitionBase_partitionCompletionGradedBase hB).isSymmetric
/-- `partitionCompletionGradedBase B` is locally symmetric when `B` is a partition base. -/
theorem isLocallySymmetric_partitionCompletionGradedBase {B : GradedBase X E}
    (hB : B.IsPartitionBase) : (partitionCompletionGradedBase B).IsLocallySymmetric :=
  (isPartitionBase_partitionCompletionGradedBase hB).isLocallySymmetric
private lemma ofFilter_approaches_of_forall_mem {B : GradedBase X E} (hB : B.IsPartitionBase)
    {F G : CauchyProperFilter B} (h : ∀ (ε : E) (s : Set X), s ∈ B.cover ε → s ∈ G.1 → s ∈ F.1) :
    have _ := F.2.1; have _ := G.2.1
    B.Approaches (DirectedNet.ofFilter F.1) (DirectedNet.ofFilter G.1) := fun ε O ↦ by
  have _ := F.2.1; have _ := G.2.1
  obtain ⟨p₀, hp₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp G.2.2) ε O
  obtain ⟨p₁, hp₁, _⟩ := (DirectedNet.ofFilter G.1).directed.directed p₀ p₀
  have hOp₁_G : O p₁ ∈ G.1 := by
    have hm := DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hp₀ p₁ hp₁)
    rwa [DirectedNet.netFilter_ofFilter] at hm
  obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hOp₁_G
  refine ⟨⟨(x₀, O p₁), hOp₁_G, hx₀⟩, fun p hp ↦ ?_⟩
  rw [hB ε _ _ p.1.1 (O.mem_cover p) (O.mem_cover p₁) (O.mem_toFun p) (hp p.2.2),
    DirectedNet.eventuallyIn_iff_mem_netFilter, DirectedNet.netFilter_ofFilter]
  exact h ε (O p₁) (O.mem_cover p₁) hOp₁_G
/-- `PartitionCompletion B` is Hausdorff whenever `B` is a partition base. -/
theorem t2Space_partitionCompletion {B : GradedBase X E} (hB : B.IsPartitionBase) :
    T2Space (PartitionCompletion B) := by
  refine ⟨fun {q₁ q₂} hne ↦ ?_⟩
  obtain ⟨F, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨G, rfl⟩ := Quotient.exists_rep q₂
  have _ := F.2.1; have _ := G.2.1
  have hnot_all : ¬ ∀ (ε : E) (s : Set X), s ∈ B.cover ε → s ∈ G.1 → s ∈ F.1 := fun h ↦
    hne (Quotient.sound ⟨ofFilter_approaches_of_forall_mem hB h,
      hB.isSymmetric (ofFilter_approaches_of_forall_mem hB h)⟩)
  push Not at hnot_all; obtain ⟨ε, s, hs, hsG, hs_notF⟩ := hnot_all
  obtain ⟨U, ⟨t, ht, rfl⟩, hFt⟩ := (partitionCompletionGradedBase B).isCover ε (⟦F⟧)
  have htF : t ∈ F.1 := (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, ht⟩) F).mp hFt
  have hdisj : Disjoint (extSet B t) (extSet B s) := Set.disjoint_left.mpr fun q hqt hqs ↦ by
    obtain ⟨H, rfl⟩ := Quotient.exists_rep q; have _ := H.2.1
    obtain ⟨x, hxt, hxs⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      ((mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, ht⟩) H).mp hqt)
      ((mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩) H).mp hqs))
    exact hs_notF ((hB ε t s x ht hs hxt hxs) ▸ htF)
  exact ⟨extSet B t, extSet B s, (partitionCompletionGradedBase B).isOpen_mem ε _ ⟨t, ht, rfl⟩,
    (partitionCompletionGradedBase B).isOpen_mem ε _ ⟨s, hs, rfl⟩, hFt,
    (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩) G).mpr hsG, hdisj⟩
private lemma isFilterNetCauchy_generate_of_cover {B : GradedBase X E} (hB : B.IsPartitionBase)
    {S₀ : Set (Set X)} (hS₀_cov : ∀ ε : E, ∃ s ∈ B.cover ε, s ∈ S₀)
    [(Filter.generate S₀).NeBot] : B.IsFilterNetCauchy (Filter.generate S₀) := by
  rw [GradedBase.isFilterNetCauchy_iff, GradedBase.isCauchy_iff_approaches_self]
  intro ε O; obtain ⟨s, hs, hsS₀⟩ := hS₀_cov ε
  have hsF : s ∈ Filter.generate S₀ := Filter.mem_generate_of_mem hsS₀
  obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hsF
  refine ⟨⟨(x₀, s), hsF, hx₀⟩, fun p hp ↦ ?_⟩
  rw [hB ε _ _ p.1.1 (O.mem_cover p) hs (O.mem_toFun p) (hp p.2.2),
    DirectedNet.eventuallyIn_iff_mem_netFilter, DirectedNet.netFilter_ofFilter]
  exact hsF
/-- `partitionCompletionGradedBase B` is complete whenever `B` is a partition base. -/
theorem isComplete_partitionCompletionGradedBase {B : GradedBase X E} (hB : B.IsPartitionBase) :
    (partitionCompletionGradedBase B).IsComplete := by
  intro w hw; let S₀ : Set (Set X) := {s : Set X | s ∈ B.total ∧ w.EventuallyIn (extSet B s)}
  let F : Filter X := Filter.generate S₀
  have hS₀_cover : ∀ ε : E, ∃ s ∈ B.cover ε, s ∈ S₀ := fun ε ↦ by
    classical
    let O : GradedBase.HomogeneousSelection (partitionCompletionGradedBase B) ε w :=
      ⟨fun i ↦ ((partitionCompletionGradedBase B).isCover ε (w.toFun i)).choose,
        fun i ↦ ((partitionCompletionGradedBase B).isCover ε (w.toFun i)).choose_spec.1,
        fun i ↦ ((partitionCompletionGradedBase B).isCover ε (w.toFun i)).choose_spec.2⟩
    obtain ⟨i₀, hi₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hw) ε O
    obtain ⟨i₁, hi₁, _⟩ := w.directed.directed i₀ i₀
    obtain ⟨s, hs, hO_eq⟩ := (mem_partitionCompletion_cover_iff B ε (O i₁)).mp (O.mem_cover i₁)
    exact ⟨s, hs, GradedBase.mem_total_iff.mpr ⟨ε, hs⟩, hO_eq ▸ hi₀ i₁ hi₁⟩
  have hF_ne : F.NeBot := by
    rw [Filter.generate_neBot_iff]; intro T hTS hTfin
    have hev_inter : ∀ T' : Set (Set X), T'.Finite → T' ⊆ S₀ →
        w.EventuallyIn (⋂ s ∈ T', extSet B s) := fun T' hT'fin ↦ by
      refine Set.Finite.induction_on T' hT'fin (fun _ ↦ ?_) ?_
      · refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨w.directed.nonempty.some, fun _ _ ↦ ?_⟩
        simp
      · intro s T'' _ _ ih hsub; rw [Set.insert_subset_iff] at hsub
        simpa only [Set.biInter_insert] using hsub.1.2.inter (ih hsub.2)
    obtain ⟨i₀, hi₀⟩ := hev_inter T hTfin hTS; obtain ⟨q, hq⟩ := w.tail_nonempty i₀
    obtain ⟨H, rfl⟩ := Quotient.exists_rep q; have _ := H.2.1; rw [Set.sInter_eq_biInter]
    exact Filter.nonempty_of_mem ((Filter.biInter_mem hTfin).mpr fun s hsT ↦
      (mem_extSet_mk_iff (hTS hsT).1 H).mp (Set.mem_iInter₂.mp (hi₀ hq) s hsT))
  have hF_cauchy := isFilterNetCauchy_generate_of_cover hB hS₀_cover
  let q₀ : PartitionCompletion B := Quotient.mk (cauchyFilterSetoid B) ⟨F, hF_ne, hF_cauchy⟩
  refine ⟨q₀,
    (GradedBase.approaches_const_iff_tendsto (partitionCompletionGradedBase B) w q₀).mp ?_⟩
  rw [GradedBase.approaches_const_iff_forall_mem]; rintro ε _ ⟨s, hs, rfl⟩ hq₀
  have hsF : s ∈ F :=
    (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩) ⟨F, hF_ne, hF_cauchy⟩).mp hq₀
  obtain ⟨t, ht, htS₀⟩ := hS₀_cover ε
  obtain ⟨x, hxs, hxt⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hsF (Filter.mem_generate_of_mem htS₀))
  rw [hB ε s t x hs ht hxs hxt]; exact htS₀.2
/-- `toPartitionCompletion B` preserves and reflects net-approach for any `GradedBase`. -/
theorem approaches_comp_toPartitionCompletion_iff (B : GradedBase X E) (u v : DirectedNet X) :
    (partitionCompletionGradedBase B).Approaches
        (u.comp (toPartitionCompletion B)) (v.comp (toPartitionCompletion B)) ↔
      B.Approaches u v := by
  classical
  constructor
  · intro h ε O
    let P : GradedBase.HomogeneousSelection (partitionCompletionGradedBase B) ε
        (v.comp (toPartitionCompletion B)) :=
      ⟨fun j ↦ extSet B (O j), fun j ↦ ⟨O j, O.mem_cover j, rfl⟩, fun j ↦ by
        change toPartitionCompletion B (v.toFun j) ∈ extSet B (O j)
        rw [← Set.mem_preimage,
          toPartitionCompletion_preimage_extSet (GradedBase.mem_total_iff.mpr ⟨ε, O.mem_cover j⟩)]
        exact O.mem_toFun j⟩
    obtain ⟨j₀, hj₀⟩ := h ε P; refine ⟨j₀, fun j hj ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
    refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ ?_⟩
    have hm : toPartitionCompletion B (u.toFun i) ∈ extSet B (O j) := hi₀ i hi
    rwa [← Set.mem_preimage,
      toPartitionCompletion_preimage_extSet (GradedBase.mem_total_iff.mpr ⟨ε, O.mem_cover j⟩)] at hm
  · intro h ε P
    choose s hs_cov hs_eq using fun j ↦
      (mem_partitionCompletion_cover_iff B ε (P j)).mp (P.mem_cover j)
    let O : GradedBase.HomogeneousSelection B ε v := ⟨s, hs_cov, fun j ↦ by
      have hm : toPartitionCompletion B (v.toFun j) ∈ extSet B (s j) :=
        (hs_eq j).symm ▸ P.mem_toFun j
      rwa [← Set.mem_preimage,
        toPartitionCompletion_preimage_extSet (GradedBase.mem_total_iff.mpr ⟨ε, hs_cov j⟩)] at hm⟩
    obtain ⟨j₀, hj₀⟩ := h ε O; refine ⟨j₀, fun j hj ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
    refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ ?_⟩
    rw [← hs_eq j]; change toPartitionCompletion B (u.toFun i) ∈ extSet B (s j)
    rw [← Set.mem_preimage,
      toPartitionCompletion_preimage_extSet (GradedBase.mem_total_iff.mpr ⟨ε, hs_cov j⟩)]
    exact hi₀ i hi
/-- For a Hausdorff space `[T2Space X]`, `toPartitionCompletion B` is a bi-uniform embedding. -/
theorem isBiUniformEmbedding_toPartitionCompletion [T2Space X] (B : GradedBase X E) :
    B.IsBiUniformEmbedding (partitionCompletionGradedBase B) (toPartitionCompletion B) := by
  refine ⟨⟨⟨?_⟩, ?_⟩, fun u v ↦ (approaches_comp_toPartitionCompletion_iff B u v).symm⟩
  · have hEq : (toPartitionCompletion B ⁻¹' ·) ''
        (⋃ ε : E, (fun s ↦ extSet B s) '' B.cover ε) = ⋃ ε : E, B.cover ε := by
      ext s; simp only [Set.mem_image, Set.mem_iUnion]
      exact ⟨fun ⟨_, ⟨ε, t, ht, rfl⟩, hts⟩ ↦
          ⟨ε, hts ▸ (toPartitionCompletion_preimage_extSet
            (GradedBase.mem_total_iff.mpr ⟨ε, ht⟩)).symm ▸ ht⟩,
        fun ⟨ε, hs⟩ ↦ ⟨extSet B s, ⟨ε, s, hs, rfl⟩,
          toPartitionCompletion_preimage_extSet (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩)⟩⟩
    have hind : TopologicalSpace.induced (toPartitionCompletion B)
        (instTopologicalSpacePartitionCompletion B) = ‹TopologicalSpace X› := by
      change TopologicalSpace.induced (toPartitionCompletion B)
        (TopologicalSpace.generateFrom (⋃ ε : E, (fun s ↦ extSet B s) '' B.cover ε)) = _
      rw [induced_generateFrom_eq, hEq, B.isSubbasis]
    exact hind.symm
  · intro x y hxy
    have hpt : B.PointApproaches x y := by
      have happ := (Quotient.exact hxy).1
      change B.Approaches (DirectedNet.const X x) (DirectedNet.const X y)
      refine ((isCauchy_ofFilter_pure B x).approaches_of_netFilter_le ?_).trans
        (happ.trans ((GradedBase.isCauchy_const B y).approaches_of_netFilter_le ?_)) <;>
        simp [DirectedNet.netFilter_const]
    exact ((GradedBase.pointApproaches_iff_specializes B x y).mp hpt).eq
/-- `Set.range (toPartitionCompletion B)` is dense in `PartitionCompletion B`. -/
theorem denseRange_toPartitionCompletion (B : GradedBase X E) :
    Dense (Set.range (toPartitionCompletion B)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨q, hqU⟩
  obtain ⟨F, rfl⟩ := Quotient.exists_rep q; have _ := F.2.1
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
    (t := instTopologicalSpacePartitionCompletion B) rfl
  obtain ⟨_, ⟨T, ⟨hT_fin, hT_sub⟩, rfl⟩, hFT, hTU⟩ := hbasis.mem_nhds_iff.mp (hU.mem_nhds hqU)
  have hT_cov : ∀ V ∈ T, ∃ s ∈ B.total, extSet B s = V := fun V hV ↦ by
    obtain ⟨ε, s, hs, rfl⟩ := Set.mem_iUnion.mp (hT_sub hV)
    exact ⟨s, GradedBase.mem_total_iff.mpr ⟨ε, hs⟩, rfl⟩
  classical
  choose s hs_tot hs_eq using hT_cov
  have hF_inter : (⋂ V ∈ T, ⋂ hV : V ∈ T, s V hV) ∈ F.1 :=
    (Filter.biInter_mem hT_fin).mpr fun V hV ↦ by
      have hmem : ⟦F⟧ ∈ extSet B (s V hV) := by rw [hs_eq V hV]; exact hFT V hV
      exact Filter.mem_of_superset ((mem_extSet_mk_iff (hs_tot V hV) F).mp hmem)
        fun x hx ↦ Set.mem_iInter.mpr fun _ ↦ hx
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hF_inter
  refine ⟨toPartitionCompletion B x, hTU fun V hV ↦ ?_, x, rfl⟩
  rw [← hs_eq V hV, ← Set.mem_preimage, toPartitionCompletion_preimage_extSet (hs_tot V hV)]
  have hmem := Set.mem_iInter₂.mp hx V hV; have hmem' : x ∈ ⋂ _ : V ∈ T, s V hV := hmem
  exact Set.mem_iInter.mp hmem' hV
/-- Repaired `\label{BSpCmplThm}` (existence): every Hausdorff partition graded base space
`(X, B)` embeds densely and bi-uniformly into the complete Hausdorff partition graded base space
`(PartitionCompletion B, partitionCompletionGradedBase B)`. -/
theorem isCompletion_toPartitionCompletion [T2Space X] {B : GradedBase X E}
    (hB : B.IsPartitionBase) :
    B.IsCompletion (partitionCompletionGradedBase B) (toPartitionCompletion B) :=
  ⟨isComplete_partitionCompletionGradedBase hB, isBiUniformEmbedding_toPartitionCompletion B,
    denseRange_toPartitionCompletion B⟩
/-- Universal property of `PartitionCompletion B` (`\label{BSpCmplThm}` NB): every uniform map
from a Hausdorff partition base space `(X, B)` into a complete Hausdorff `lsb`-space `(Z, B₂)`
factors uniquely through `toPartitionCompletion B` via a uniform map. -/
theorem existsUnique_lift_partitionCompletion [T2Space X] {B : GradedBase X E}
    (hB : B.IsPartitionBase) {Z : Type u} [TopologicalSpace Z] [T2Space Z] {E₂ : Type v₂}
    {B₂ : GradedBase Z E₂} (hB₂ : B₂.IsLocallySymmetric) (hComp₂ : B₂.IsComplete)
    {g : X → Z} (hg : B.IsUniformMap B₂ g) :
    ∃! G : PartitionCompletion B → Z,
      (partitionCompletionGradedBase B).IsUniformMap B₂ G ∧ G ∘ toPartitionCompletion B = g := by
  classical
  have hEmb := isBiUniformEmbedding_toPartitionCompletion B
  have hg₀_eq : ∀ x : X, g (Set.rangeSplitting (toPartitionCompletion B)
      ⟨toPartitionCompletion B x, x, rfl⟩) = g x := fun x ↦
    congrArg g (hEmb.1.injective (Set.apply_rangeSplitting (toPartitionCompletion B) _))
  obtain ⟨G, ⟨hG_unif, hG_ext⟩, hG_uniq⟩ :=
    (isLocallySymmetric_partitionCompletionGradedBase hB).existsUnique_uniform_extension hB₂
      (denseRange_toPartitionCompletion B) hComp₂
      (GradedBase.isUniformMap_rangeSplitting_comp hEmb hg)
  refine ⟨G, ⟨hG_unif, funext fun x ↦ (hG_ext ⟨_, x, rfl⟩).trans (hg₀_eq x)⟩,
    fun G' ⟨hG'_unif, hG'_comp⟩ ↦ hG_uniq G' ⟨hG'_unif, fun ⟨_, x, hx⟩ ↦ ?_⟩⟩
  subst hx; exact (congrFun hG'_comp x).trans (hg₀_eq x).symm
private lemma finite_nonempty_cover_of_isPrecompact {B : GradedBase X E} (hB : B.IsPartitionBase)
    (hPre : B.IsPrecompact) (ε : E) : {s ∈ B.cover ε | s.Nonempty}.Finite := by
  classical
  by_contra hinf
  have hInf : {s ∈ B.cover ε | s.Nonempty}.Infinite := hinf
  let f := hInf.natEmbedding; let x : ℕ → X := fun n ↦ (f n).2.2.choose
  have hx_mem : ∀ n : ℕ, x n ∈ (f n).1 := fun n ↦ (f n).2.2.choose_spec
  obtain ⟨v, hv_sub, hv_cauchy⟩ := hPre (DirectedNet.ofSeq x)
  obtain ⟨φ, hφ_eq, hφ⟩ := DirectedNet.isSubnetOf_iff.mp hv_sub
  let O : GradedBase.HomogeneousSelection B ε v :=
    ⟨fun b ↦ (f (φ b).down).1, fun b ↦ (f (φ b).down).2.1,
      fun b ↦ (hφ_eq b).symm ▸ hx_mem (φ b).down⟩
  obtain ⟨b₀, hb₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hv_cauchy) ε O
  obtain ⟨b₁, hb₁, _⟩ := v.directed.directed b₀ b₀
  obtain ⟨b₂, hb₂⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hb₀ b₁ hb₁)
  obtain ⟨b₃, hb₃⟩ := (isKelleySubnetMap_iff.mp hφ) (ULift.up ((φ b₁).down + 1))
  obtain ⟨b, hbb₂, hbb₃⟩ := v.directed.directed b₂ b₃
  have hmem_v : v.toFun b ∈ (f (φ b).down).1 := (hφ_eq b).symm ▸ hx_mem (φ b).down
  have hEq : (f (φ b).down).1 = (f (φ b₁).down).1 :=
    hB ε _ _ _ (f (φ b).down).2.1 (f (φ b₁).down).2.1 hmem_v (hb₂ b hbb₂)
  have hlt : (φ b₁).down < (φ b).down := Nat.lt_of_succ_le (hb₃ b hbb₃)
  have hinj := f.injective (Subtype.ext hEq); omega
/-- Compactness of the partition completion (`\label{BSpCmplThm}` Corollary): for a partition
graded base space `(X, B)`, `B` is precompact if and only if `PartitionCompletion B` is compact. -/
theorem isPrecompact_iff_compactSpace_partitionCompletion {B : GradedBase X E}
    (hB : B.IsPartitionBase) : B.IsPrecompact ↔ CompactSpace (PartitionCompletion B) := by
  classical
  constructor
  · intro hPre
    refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun U _ ↦ ?_⟩
    have hU_cov : ∀ ε : E, ∃ s ∈ B.cover ε, extSet B s ∈ (U : Filter (PartitionCompletion B)) := by
      intro ε; have hT_fin := finite_nonempty_cover_of_isPrecompact hB hPre ε
      have hUnion : (⋃ s ∈ ({s ∈ B.cover ε | s.Nonempty} : Set (Set X)), extSet B s) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun q ↦ by
          obtain ⟨V, ⟨s, hs, rfl⟩, hqV⟩ := (partitionCompletionGradedBase B).isCover ε q
          obtain ⟨F, rfl⟩ := Quotient.exists_rep q; have _ := F.2.1
          have hsF := (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩) F).mp hqV
          exact Set.mem_iUnion₂.mpr ⟨s, ⟨hs, Filter.nonempty_of_mem hsF⟩, hqV⟩
      have hmem_univ :
          (⋃ s ∈ ({s ∈ B.cover ε | s.Nonempty} : Set (Set X)), extSet B s) ∈
            (U : Filter (PartitionCompletion B)) := by rw [hUnion]; exact Filter.univ_mem
      obtain ⟨s, hsT, hsU⟩ := (Ultrafilter.finite_biUnion_mem_iff hT_fin).mp hmem_univ
      exact ⟨s, hsT.1, hsU⟩
    let S₀ : Set (Set X) :=
      {s : Set X | s ∈ B.total ∧ extSet B s ∈ (U : Filter (PartitionCompletion B))}
    let F : Filter X := Filter.generate S₀
    have hF_ne : F.NeBot := by
      rw [Filter.generate_neBot_iff]; intro T hTS hTfin
      obtain ⟨q, hq⟩ := Ultrafilter.nonempty_of_mem
        ((Filter.biInter_mem hTfin).mpr fun s hs ↦ (hTS hs).2)
      obtain ⟨H, rfl⟩ := Quotient.exists_rep q; have _ := H.2.1; rw [Set.sInter_eq_biInter]
      exact Filter.nonempty_of_mem ((Filter.biInter_mem hTfin).mpr fun s hsT ↦
        (mem_extSet_mk_iff (hTS hsT).1 H).mp (Set.mem_iInter₂.mp hq s hsT))
    have hF_cauchy : B.IsFilterNetCauchy F := isFilterNetCauchy_generate_of_cover hB fun ε ↦ by
      obtain ⟨s, hs, hsU⟩ := hU_cov ε; exact ⟨s, hs, GradedBase.mem_total_iff.mpr ⟨ε, hs⟩, hsU⟩
    let q₀ : PartitionCompletion B := Quotient.mk (cauchyFilterSetoid B) ⟨F, hF_ne, hF_cauchy⟩
    refine ⟨q₀, trivial, ?_⟩
    rw [← (partitionCompletionGradedBase B).isSubbasis, TopologicalSpace.nhds_generateFrom]
    refine le_iInf fun V ↦ le_iInf fun hV ↦ ?_; rw [Filter.le_principal_iff]
    obtain ⟨hq₀, hV_mem⟩ := hV; obtain ⟨ε, s, hs, rfl⟩ := Set.mem_iUnion.mp hV_mem
    have hsF : s ∈ F :=
      (mem_extSet_mk_iff (GradedBase.mem_total_iff.mpr ⟨ε, hs⟩) ⟨F, hF_ne, hF_cauchy⟩).mp hq₀
    obtain ⟨t, ht, htU⟩ := hU_cov ε
    have htF : t ∈ F := Filter.mem_generate_of_mem ⟨GradedBase.mem_total_iff.mpr ⟨ε, ht⟩, htU⟩
    obtain ⟨x, hxs, hxt⟩ := Filter.nonempty_of_mem (Filter.inter_mem hsF htF)
    rw [hB ε s t x hs ht hxs hxt]; exact htU
  · intro hCpt u
    obtain ⟨D, r, y, q, hsub, htend⟩ :=
      (compactSpace_iff_forall_net_exists_kelleySubnet_tendsto (PartitionCompletion B)).mp hCpt
        u.index u.rel (u.comp (toPartitionCompletion B)).toFun u.directed
    let φ := (isKelleySubnet_iff.mp hsub).2.choose
    have hφ_eq := (isKelleySubnet_iff.mp hsub).2.choose_spec.1
    have hφ := (isKelleySubnet_iff.mp hsub).2.choose_spec.2
    let v : DirectedNet X := DirectedNet.ofRel r hsub.1 (u.toFun ∘ φ)
    have hv_sub : v.IsSubnetOf u := DirectedNet.isSubnetOf_iff.mpr ⟨φ, fun _ ↦ rfl, hφ⟩
    have htend_v : (v.comp (toPartitionCompletion B)).Tendsto q := by
      rw [DirectedNet.tendsto_iff]; intro W hW
      obtain ⟨d₀, hd₀⟩ := htend W hW; exact ⟨d₀, fun d hd ↦ (hφ_eq d) ▸ hd₀ d hd⟩
    have hv_cauchy_pc :
        (partitionCompletionGradedBase B).IsCauchy (v.comp (toPartitionCompletion B)) :=
      GradedBase.tendsto_isCauchy_of_isLocallySymmetric
        (isLocallySymmetric_partitionCompletionGradedBase hB) htend_v
    exact ⟨v, hv_sub, fun v₁ v₂ hv₁ hv₂ ↦ (approaches_comp_toPartitionCompletion_iff B v₁ v₂).mp
      (hv_cauchy_pc (hv₁.comp (toPartitionCompletion B)) (hv₂.comp (toPartitionCompletion B)))⟩
/-- Concrete instantiation of `\label{BSpCmplThm}` on `ratPartitionGradedBase`. -/
theorem isCompletion_toPartitionCompletion_rat :
    ratPartitionGradedBase.IsCompletion (partitionCompletionGradedBase ratPartitionGradedBase)
      (toPartitionCompletion ratPartitionGradedBase) ∧
      T2Space (PartitionCompletion ratPartitionGradedBase) ∧
      ¬ CompactSpace (PartitionCompletion ratPartitionGradedBase) := by
  have hpart := ratPartitionGradedBase_complete_not_baireSpace.2.1
  refine ⟨isCompletion_toPartitionCompletion hpart, t2Space_partitionCompletion hpart,
    fun hCpt ↦ ?_⟩
  have hCptQ : CompactSpace ℚ :=
    (GradedBase.compactSpace_iff_isComplete_and_isPrecompact hpart.isLocallySymmetric).mpr
      ⟨ratPartitionGradedBase_complete_not_baireSpace.2.2.2.1,
        (isPrecompact_iff_compactSpace_partitionCompletion hpart).mpr hCpt⟩
  let u : DirectedNet ℚ := DirectedNet.ofSeq Nat.cast
  obtain ⟨_, r, y, q, hsub, htend⟩ :=
    (compactSpace_iff_forall_net_exists_kelleySubnet_tendsto ℚ).mp hCptQ
      u.index u.rel u.toFun u.directed
  obtain ⟨φ, hφ_eq, hφ⟩ := (isKelleySubnet_iff.mp hsub).2
  obtain ⟨d₀, hd₀⟩ := htend (Metric.ball q 1) (Metric.ball_mem_nhds q one_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (q + 1); obtain ⟨b₀, hb₀⟩ := hφ (ULift.up N)
  obtain ⟨b, hbd₀, hbb₀⟩ := hsub.1.directed d₀ b₀
  have hmem := hd₀ b hbd₀; rw [hφ_eq b, Metric.mem_ball, Rat.dist_eq] at hmem
  have hle : ((N : ℚ) : ℝ) ≤ ((u.toFun (φ b) : ℚ) : ℝ) :=
    Rat.cast_le.mpr (Nat.cast_le.mpr (hb₀ b hbb₀))
  have hq_lt : ((u.toFun (φ b) : ℚ) : ℝ) < (q : ℝ) + 1 := by linarith [(abs_lt.mp hmem).2]
  have hN' : (q : ℝ) + 1 < ((N : ℚ) : ℝ) := by exact_mod_cast hN
  linarith
/-- Concrete non-degenerate instantiation of `\label{BSpCmplThm}` on `natCofiniteGradedBase`. -/
theorem isCompletion_toPartitionCompletion_natCofinite :
    natCofiniteGradedBase.IsCompletion (partitionCompletionGradedBase natCofiniteGradedBase)
      (toPartitionCompletion natCofiniteGradedBase) ∧
      T2Space (PartitionCompletion natCofiniteGradedBase) ∧
      CompactSpace (PartitionCompletion natCofiniteGradedBase) ∧
      ¬ Function.Surjective (toPartitionCompletion natCofiniteGradedBase) := by
  have hpart := isPartitionBase_natCofiniteGradedBase
  refine ⟨isCompletion_toPartitionCompletion hpart, t2Space_partitionCompletion hpart,
    (isPrecompact_iff_compactSpace_partitionCompletion hpart).mp
      isPrecompact_natCofiniteGradedBase, fun hsurj ↦ ?_⟩
  have hC : natCofiniteGradedBase.IsFilterNetCauchy Filter.cofinite := by
    rw [GradedBase.isFilterNetCauchy_iff, GradedBase.isCauchy_iff_approaches_self]
    intro F O; have hF_cof : (F : Set ℕ)ᶜ ∈ (Filter.cofinite : Filter ℕ) := by simp
    obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem hF_cof
    refine ⟨⟨(n₀, (F : Set ℕ)ᶜ), hF_cof, hn₀⟩, fun p hp ↦ ?_⟩
    rcases mem_natCofiniteGradedBase_cover_iff.mp (O.mem_cover p) with hO | ⟨n, hnF, hO⟩
    · rw [hO, DirectedNet.eventuallyIn_iff_mem_netFilter, DirectedNet.netFilter_ofFilter]
      exact hF_cof
    · have hp_mem : p.1.1 ∈ ({n} : Set ℕ) := hO ▸ O.mem_toFun p
      exact absurd (Set.mem_singleton_iff.mp hp_mem ▸ hnF) (hp p.2.2)
  obtain ⟨m, hm⟩ := hsurj (Quotient.mk (cauchyFilterSetoid natCofiniteGradedBase)
    ⟨Filter.cofinite, Filter.cofinite_neBot, hC⟩)
  have hmem := mem_of_approachEquiv_of_mem_cover
    (mem_natCofiniteGradedBase_cover_iff.mpr (Or.inr ⟨m, Finset.mem_singleton_self m, rfl⟩))
    (Quotient.exact hm).2 (Filter.mem_pure.mpr rfl : ({m} : Set ℕ) ∈ pure m)
  rw [Filter.mem_cofinite] at hmem
  exact Set.infinite_univ (hmem.union (Set.finite_singleton m) |>.subset fun k _ ↦ by
    by_cases hk : k = m <;> [exact Or.inr hk; exact Or.inl hk])
end PartitionCompletion
/-! ### Cauchy spaces and `EBPCSthm` (`ConvChSpDfn`, `EBPCSthm`) -/
section CauchyStructures
/-- A Cauchy structure on `X`: a set `filters` of proper filters on `X`
containing all point filters `pure x`, closed upward (smaller in `Filter X`), and closed under
compatible intersections (`F ⊔ G` in `Filter X` when `F ⊓ G` is `NeBot`). -/
@[ext] structure CauchyStructure (X : Type u) where
  /-- The family $\mathcal{C}(X)$ of Cauchy proper filters in `X`. -/
  filters : Set (Filter X)
  /-- Every filter in `filters` is proper (`NeBot`). -/
  neBot_mem : ∀ ⦃F : Filter X⦄, F ∈ filters → F.NeBot
  /-- Axiom (1): every point filter `pure x` belongs to `filters`. -/
  pure_mem : ∀ x : X, pure x ∈ filters
  /-- Axiom (2): `filters` is closed under filter refinement (`G ≤ F` means `G ⊇ F`). -/
  le_mem : ∀ ⦃F G : Filter X⦄, G.NeBot → F ∈ filters → G ≤ F → G ∈ filters
  /-- Axiom (3): if `F, G ∈ filters` share a nonempty intersection (`(F ⊓ G).NeBot`), then
  `F ⊔ G ∈ filters` (their set-theoretic intersection `F ∩ G`). -/
  sup_mem : ∀ ⦃F G : Filter X⦄, F ∈ filters → G ∈ filters → (F ⊓ G).NeBot → F ⊔ G ∈ filters
namespace CauchyStructure
/-- Convergence of a proper filter `F` to `x` in a `CauchyStructure`: `F ⊔ pure x ∈ C.filters`. -/
def FilterTendsto {X : Type u} (C : CauchyStructure X) (F : Filter X) (x : X) : Prop :=
  F.NeBot ∧ F ⊔ pure x ∈ C.filters
/-- The topology induced by a `CauchyStructure`: `O` is open iff `O ∈ F` whenever `F` converges
to `x ∈ O`. -/
@[instance_reducible] def topology {X : Type u} (C : CauchyStructure X) : TopologicalSpace X where
  IsOpen O := ∀ ⦃F : Filter X⦄ (x : X), x ∈ O → C.FilterTendsto F x → O ∈ F
  isOpen_univ := fun _ _ _ _ ↦ Filter.univ_mem
  isOpen_inter := fun _ _ h₁ h₂ _ x hx hF ↦ Filter.inter_mem (h₁ x hx.1 hF) (h₂ x hx.2 hF)
  isOpen_sUnion := fun _ hS _ x hx hF ↦
    let ⟨O, hOS, hxO⟩ := hx
    Filter.mem_of_superset (hS O hOS x hxO hF) (Set.subset_sUnion_of_mem hOS)
/-- `C.InducesTopology` holds when `C.topology` equals the ambient `[TopologicalSpace X]`. -/
def InducesTopology {X : Type u} [TopologicalSpace X] (C : CauchyStructure X) : Prop :=
  C.topology = ‹TopologicalSpace X›
/-- A `CauchyStructure` is complete if every `F ∈ C.filters` converges to some `x : X`. -/
def IsComplete {X : Type u} (C : CauchyStructure X) : Prop :=
  ∀ ⦃F : Filter X⦄, F ∈ C.filters → ∃ x : X, C.FilterTendsto F x
end CauchyStructure
variable {X : Type u} {E : Type v} [TopologicalSpace X]
private lemma filter_le_nhds_of_isFilterNetCauchy_sup_pure {B : GradedBase X E}
    (hB : B.IsCauchySymmetric) {F : Filter X} [F.NeBot] {x : X}
    (hC : B.IsFilterNetCauchy (F ⊔ pure x)) : F ≤ 𝓝 x :=
  (DirectedNet.tendsto_ofFilter_iff F x).mp ((B.approaches_const_iff_tendsto _ x).mp
    ((hC.approaches_of_netFilter_le (by
      rw [DirectedNet.netFilter_ofFilter, DirectedNet.netFilter_ofFilter]; exact le_sup_left)).trans
      (hB hC (hC.approaches_of_netFilter_le (u := DirectedNet.const X x) (by
        rw [DirectedNet.netFilter_const, DirectedNet.netFilter_ofFilter]
        exact (le_sup_right : pure x ≤ F ⊔ pure x))))))
private lemma isFilterNetCauchy_sup_pure_of_le_nhds {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) {F : Filter X} {x : X} (hF : F ≤ 𝓝 x) :
    B.IsFilterNetCauchy (F ⊔ pure x) :=
  GradedBase.tendsto_isCauchy_of_isLocallySymmetric hB
    ((DirectedNet.tendsto_ofFilter_iff (F ⊔ pure x) x).mpr (sup_le hF (pure_le_nhds x)))
/-- In a `csb`-space `(X, B)`, if two filter-net Cauchy filters `F` and `G` intersect properly,
then `F ⊔ G` (`F ∩ G`) is also filter-net Cauchy. -/
theorem isFilterNetCauchy_sup_of_neBot_inf {B : GradedBase X E}
    (hB : B.IsCauchySymmetric) {F G : Filter X} [F.NeBot] [G.NeBot]
    (hF : B.IsFilterNetCauchy F) (hG : B.IsFilterNetCauchy G) (hFG : (F ⊓ G).NeBot) :
    B.IsFilterNetCauchy (F ⊔ G) := by
  let H := F ⊓ G
  have hHF := hF.approaches_of_netFilter_le (u := DirectedNet.ofFilter H) (by
    rw [DirectedNet.netFilter_ofFilter, DirectedNet.netFilter_ofFilter]; exact inf_le_left)
  have hHG := hG.approaches_of_netFilter_le (u := DirectedNet.ofFilter H) (by
    rw [DirectedNet.netFilter_ofFilter, DirectedNet.netFilter_ofFilter]; exact inf_le_right)
  have hFG_eq : B.ApproachEquiv (DirectedNet.ofFilter F) (DirectedNet.ofFilter G) :=
    ⟨(hB hF hHF).trans hHG, (hB hG hHG).trans hHF⟩
  rw [GradedBase.isFilterNetCauchy_iff, GradedBase.isCauchy_iff_approaches_self]
  intro ε O; by_contra hnot; push Not at hnot; let u := DirectedNet.ofFilter (F ⊔ G)
  have hnot_mem : ∀ p₀ : u.index, ∃ p : u.index, u.rel p p₀ ∧ (O p ∉ F ∨ O p ∉ G) := fun p₀ ↦ by
    obtain ⟨p, hp, hnp⟩ := hnot p₀; refine ⟨p, hp, ?_⟩
    rwa [DirectedNet.eventuallyIn_iff_mem_netFilter, DirectedNet.netFilter_ofFilter,
      Filter.mem_sup, not_and_or] at hnp
  have hkill : ∀ (K : Filter X) [K.NeBot], B.IsFilterNetCauchy K →
      B.Approaches (DirectedNet.ofFilter F) (DirectedNet.ofFilter K) →
      B.Approaches (DirectedNet.ofFilter G) (DirectedNet.ofFilter K) →
      (∀ p₀ : u.index, ∃ p : u.index, u.rel p p₀ ∧ O p ∉ K) → False := fun K _ hK hFK hGK hP ↦ by
    have hdir : IsDirectedRel (fun a b : {p : u.index // O p ∉ K} ↦ u.rel a.1 b.1) :=
      ⟨let ⟨p₀⟩ := u.directed.nonempty; let ⟨p, _, hp⟩ := hP p₀; ⟨⟨p, hp⟩⟩,
       fun _ _ _ h₁ h₂ ↦ u.directed.trans h₁ h₂, fun a b ↦
         let ⟨p₀, hp₀a, hp₀b⟩ := u.directed.directed a.1 b.1; let ⟨p, hpp₀, hp⟩ := hP p₀
         ⟨⟨p, hp⟩, u.directed.trans hpp₀ hp₀a, u.directed.trans hpp₀ hp₀b⟩⟩
    let w : DirectedNet X := DirectedNet.ofRel (fun a b : {p : u.index // O p ∉ K} ↦ u.rel a.1 b.1)
      hdir (fun a ↦ u.toFun a.1)
    have hw_sub : w.IsSubnetOf u := DirectedNet.isSubnetOf_iff.mpr
      ⟨Subtype.val, fun _ ↦ rfl, isKelleySubnetMap_iff.mpr fun p₀ ↦
        let ⟨p, hpp₀, hp⟩ := hP p₀; ⟨⟨p, hp⟩, fun _ hb ↦ u.directed.trans hb hpp₀⟩⟩
    let U : Ultrafilter X := Ultrafilter.of w.netFilter
    obtain ⟨w', hw'_sub, hw'_nf⟩ := exists_isSubnetOf_netFilter_eq
      (v := w) (F := (U : Filter X)) (Ultrafilter.of_le w.netFilter)
    obtain ⟨φ, hφ_eq, _⟩ := DirectedNet.isSubnetOf_iff.mp hw'_sub
    have hU_sup : (U : Filter X) ≤ F ⊔ G := (Ultrafilter.of_le w.netFilter).trans
      (hw_sub.netFilter_le.trans (by rw [DirectedNet.netFilter_ofFilter]))
    have hU_or : (U : Filter X) ≤ F ∨ (U : Filter X) ≤ G := by
      by_contra hnot_or; push Not at hnot_or
      obtain ⟨A, hAF, hAU⟩ := Filter.not_le.mp hnot_or.1
      obtain ⟨B', hBG, hBU⟩ := Filter.not_le.mp hnot_or.2
      rcases Ultrafilter.union_mem_iff.mp (hU_sup (Filter.mem_sup.mpr
        ⟨Filter.mem_of_superset hAF Set.subset_union_left,
          Filter.mem_of_superset hBG Set.subset_union_right⟩)) with hA | hB'
      · exact hAU hA
      · exact hBU hB'
    have hw'K : B.Approaches w' (DirectedNet.ofFilter K) := by
      rcases hU_or with hUF | hUG
      · exact (hF.approaches_of_netFilter_le (by
          rw [hw'_nf, DirectedNet.netFilter_ofFilter]; exact hUF)).trans hFK
      · exact (hG.approaches_of_netFilter_le (by
          rw [hw'_nf, DirectedNet.netFilter_ofFilter]; exact hUG)).trans hGK
    let O' : GradedBase.HomogeneousSelection B ε w' :=
      ⟨fun d ↦ O (φ d).1, fun d ↦ O.mem_cover (φ d).1, fun d ↦ (hφ_eq d).symm ▸ O.mem_toFun (φ d).1⟩
    obtain ⟨d₀, hd₀⟩ := (hB hK hw'K) ε O'; obtain ⟨d₁, hd₁, _⟩ := w'.directed.directed d₀ d₀
    have hmem : O' d₁ ∈ K := by
      have hm := DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hd₀ d₁ hd₁)
      rwa [DirectedNet.netFilter_ofFilter] at hm
    exact (φ d₁).2 hmem
  by_cases hP_F : ∀ p₀ : u.index, ∃ p : u.index, u.rel p p₀ ∧ O p ∉ F
  · exact hkill F hF (GradedBase.isCauchy_iff_approaches_self.mp hF) hFG_eq.2 hP_F
  · push Not at hP_F; obtain ⟨p₁, hp₁⟩ := hP_F
    refine hkill G hG hFG_eq.1 (GradedBase.isCauchy_iff_approaches_self.mp hG) fun p₀ ↦ ?_
    obtain ⟨p₂, hp₂₀, hp₂₁⟩ := u.directed.directed p₀ p₁; obtain ⟨p, hpp₂, hp_or⟩ := hnot_mem p₂
    exact ⟨p, u.directed.trans hpp₂ hp₂₀,
      hp_or.resolve_left (not_not.mpr (hp₁ p (u.directed.trans hpp₂ hp₂₁)))⟩
/-- Repaired `\label{EBPCSthm}`: every `csb`-space `(X, B)` admits a Cauchy structure
`hB.toCauchyStructure` (the family of proper filter-net Cauchy filters) that induces the topology
of `X`. -/
def GradedBase.IsCauchySymmetric.toCauchyStructure {B : GradedBase X E}
    (hB : B.IsCauchySymmetric) : CauchyStructure X where
  filters := {F : Filter X | ∃ h : F.NeBot, @GradedBase.IsFilterNetCauchy X E _ B F h}
  neBot_mem _ h := h.1; pure_mem x := ⟨inferInstance, isCauchy_ofFilter_pure B x⟩
  le_mem := fun {F G} hG ⟨_, hF⟩ hGF ↦ ⟨hG, fun v₁ v₂ hv₁ hv₂ ↦
    (hF.approaches_of_netFilter_le (u := v₁) (by
      rw [DirectedNet.netFilter_ofFilter]; exact hv₁.netFilter_le.trans
        (by rw [DirectedNet.netFilter_ofFilter]; exact hGF))).trans
      (hB hF (hF.approaches_of_netFilter_le (u := v₂) (by
        rw [DirectedNet.netFilter_ofFilter]; exact hv₂.netFilter_le.trans
          (by rw [DirectedNet.netFilter_ofFilter]; exact hGF))))⟩
  sup_mem := fun {F G} ⟨_, hF⟩ ⟨_, hG⟩ hFG ↦
    ⟨inferInstance, isFilterNetCauchy_sup_of_neBot_inf hB hF hG hFG⟩
/-- `hB.toCauchyStructure` induces the topology of `X`. -/
theorem GradedBase.IsCauchySymmetric.inducesTopology_toCauchyStructure {B : GradedBase X E}
    (hB : B.IsCauchySymmetric) : hB.toCauchyStructure.InducesTopology :=
  TopologicalSpace.ext_iff.mpr fun _ ↦
    ⟨fun hO ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦
      hO x hx ⟨inferInstance, inferInstance,
        isFilterNetCauchy_sup_pure_of_le_nhds hB.isLocallySymmetric le_rfl⟩,
    fun hO _ _ hx ⟨_, _, hC⟩ ↦
      (filter_le_nhds_of_isFilterNetCauchy_sup_pure hB hC) (hO.mem_nhds hx)⟩
/-- Completeness of a `csb`-space `(X, B)` coincides with completeness of `hB.toCauchyStructure`. -/
theorem GradedBase.IsCauchySymmetric.isComplete_iff_cauchyStructure_complete {B : GradedBase X E}
    (hB : B.IsCauchySymmetric) : B.IsComplete ↔ hB.toCauchyStructure.IsComplete := by
  refine ⟨fun hComp F ⟨hF_ne, hF⟩ ↦ ?_, fun hComp u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hComp (DirectedNet.ofFilter F) hF; rw [DirectedNet.tendsto_ofFilter_iff] at hx
    exact ⟨x, hF_ne, inferInstance, isFilterNetCauchy_sup_pure_of_le_nhds hB.isLocallySymmetric hx⟩
  · obtain ⟨x, _, _, hx⟩ := hComp ⟨u.instNeBotDerivedFilter, hB.isFilterNetCauchy_derivedFilter hu⟩
    exact ⟨x, DirectedNet.tendsto_iff_derivedFilter_le.mpr
      (filter_le_nhds_of_isFilterNetCauchy_sup_pure hB hx)⟩
/-- Singleton partition base on discrete `ℕ`. -/
def discreteNatSingletonGradedBase : GradedBase ℕ Unit :=
  GradedBase.ofBasis (fun _ ↦ Set.range (fun n : ℕ ↦ ({n} : Set ℕ)))
    (fun _ _ _ ↦ isOpen_discrete _) (fun _ n ↦ ⟨{n}, ⟨n, rfl⟩, rfl⟩)
    (fun n _ hn _ ↦ ⟨(), {n}, ⟨n, rfl⟩, rfl, Set.singleton_subset_iff.mpr hn⟩)
/-- `discreteNatSingletonGradedBase` is a partition base (hence `sb`, `csb`, and `lsb`). -/
theorem isPartitionBase_discreteNatSingletonGradedBase :
    discreteNatSingletonGradedBase.IsPartitionBase := by
  rintro _ _ _ x ⟨n₁, rfl⟩ ⟨n₂, rfl⟩ hx₁ hx₂
  change x ∈ ({n₁} : Set ℕ) at hx₁; change x ∈ ({n₂} : Set ℕ) at hx₂
  rw [← Set.mem_singleton_iff.mp hx₁, ← Set.mem_singleton_iff.mp hx₂]
/-- Counterexample to `\label{EBPCSthm}` using `IsDerivedNetCauchy`: on the discrete partition
base `discreteNatSingletonGradedBase`, `⊤` is derived-net Cauchy and `Filter.cofinite ≤ ⊤`, yet
`Filter.cofinite` is not derived-net Cauchy, violating Axiom (2) of `\label{ConvChSpDfn}`. -/
theorem exists_isDerivedNetCauchy_not_ax2_partitionBase :
    discreteNatSingletonGradedBase.IsDerivedNetCauchy (⊤ : Filter ℕ) ∧
      (Filter.cofinite : Filter ℕ) ≤ (⊤ : Filter ℕ) ∧
      ¬ discreteNatSingletonGradedBase.IsDerivedNetCauchy (Filter.cofinite : Filter ℕ) := by
  refine ⟨fun w _ ↦ ?_, le_top, fun hC ↦ ?_⟩
  · rw [GradedBase.isCauchy_iff_approaches_self]; intro _ O
    let A₀ : {A : Set ℕ // A ∈ (⊤ : Filter ℕ)} := ⟨Set.univ, Filter.univ_mem⟩
    refine ⟨A₀, fun A _ ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨A₀, fun B _ ↦ ?_⟩⟩
    have hBA : B = A := Subtype.ext ((Filter.mem_top.mp B.2).trans (Filter.mem_top.mp A.2).symm)
    rw [hBA]; exact O.mem_toFun A
  · classical
    have hA_inf : ∀ A : Set ℕ, A ∈ (Filter.cofinite : Filter ℕ) → A.Infinite := fun A hA hfin ↦
      Set.infinite_univ ((hfin.union (Filter.mem_cofinite.mp hA)).subset fun n _ ↦ by
        by_cases hn : n ∈ A <;> [exact Or.inl hn; exact Or.inr hn])
    let w : {A : Set ℕ // A ∈ (Filter.cofinite : Filter ℕ)} → ℕ :=
      fun A ↦ (hA_inf A.1 A.2).nonempty.some
    have hw : ∀ A, w A ∈ A.1 := fun A ↦ (hA_inf A.1 A.2).nonempty.some_mem
    obtain ⟨A₀, hA₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp (hC w hw)) ()
      ⟨fun A ↦ {w A}, fun A ↦ ⟨w A, rfl⟩, fun _ ↦ rfl⟩
    obtain ⟨A₁, hA₁⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hA₀ A₀ Subset.rfl)
    let B : {A : Set ℕ // A ∈ (Filter.cofinite : Filter ℕ)} :=
      ⟨A₁.1 ∩ ({w A₀} : Set ℕ)ᶜ, Filter.inter_mem A₁.2 (Filter.mem_cofinite.mpr (by simp))⟩
    have heq : w B = w A₀ := Set.mem_singleton_iff.mp (hA₁ B Set.inter_subset_left)
    exact (hw B).2 (Set.mem_singleton_iff.mpr heq)
end CauchyStructures
end BaseSpace
end Papers.arxiv_2603_04627
