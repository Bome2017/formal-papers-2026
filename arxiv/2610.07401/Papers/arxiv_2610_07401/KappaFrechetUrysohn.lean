module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# $\varkappa$-Fréchet–Urysohn and Strongly $\varkappa$-Fréchet–Urysohn Spaces and Groups

This module formalizes the theory of $\varkappa$-Fréchet–Urysohn and strongly
$\varkappa$-Fréchet–Urysohn topological spaces and topological groups in Lean with standard
axioms:

- **$\varkappa$-Fréchet–Urysohn spaces**: pointwise predicate `KappaFrechetUrysohnAt` and mixin
  class `KappaFrechetUrysohnSpace`, implication from `FrechetUrysohnSpace`, homeomorphism
  invariance, and open-subspace permanence (`IsOpen.kappaFrechetUrysohnSpace`).
- **Strongly $\varkappa$-Fréchet–Urysohn spaces**: pointwise predicate
  `StronglyKappaFrechetUrysohnAt` and mixin class `StronglyKappaFrechetUrysohnSpace`, implications
  to `KappaFrechetUrysohnSpace` and from `StronglyFrechetUrysohnSpace`, homeomorphism invariance,
  open-subspace permanence (`IsOpen.stronglyKappaFrechetUrysohnSpace`), and the strictly-increasing
  index subsequence characterization (`stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono`).
- **Product characterizations**: five-way `List.TFAE` equivalence
  `stronglyKappaFrechetUrysohnSpace_tfae` characterizing `StronglyKappaFrechetUrysohnSpace X` via
  `KappaFrechetUrysohnSpace (X × ℕ∞)`, `KappaFrechetUrysohnSpace (X × unitInterval)`, and products
  `X × Y` with arbitrary first-countable spaces `Y`.
- **Topological groups**: every $\varkappa$-Fréchet–Urysohn topological group is unconditionally
  strongly $\varkappa$-Fréchet–Urysohn (`stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup`
  and instance `IsTopologicalGroup.toStronglyKappaFrechetUrysohnSpace`).
- **Benchmark witnesses**: `ℝ` is strongly $\varkappa$-Fréchet–Urysohn, and the sequential fan
  `SeqFan` is $\varkappa$-Fréchet–Urysohn while failing `StronglyFrechetUrysohnSpace`.

## Main declarations

- `Papers.arxiv_2610_07401.KappaFrechetUrysohnAt`,
  `Papers.arxiv_2610_07401.KappaFrechetUrysohnSpace`
- `Papers.arxiv_2610_07401.FrechetUrysohnSpace.toKappaFrechetUrysohnSpace`,
  `Papers.arxiv_2610_07401.Homeomorph.kappaFrechetUrysohnAt_iff`,
  `Papers.arxiv_2610_07401.Homeomorph.kappaFrechetUrysohnSpace_iff`,
  `Papers.arxiv_2610_07401.IsOpen.kappaFrechetUrysohnSpace`
- `Papers.arxiv_2610_07401.StronglyKappaFrechetUrysohnAt`,
  `Papers.arxiv_2610_07401.StronglyKappaFrechetUrysohnSpace`
- `Papers.arxiv_2610_07401.StronglyKappaFrechetUrysohnSpace.toKappaFrechetUrysohnSpace`,
  `Papers.arxiv_2610_07401.StronglyFrechetUrysohnSpace.toStronglyKappaFrechetUrysohnSpace`,
  `Papers.arxiv_2610_07401.Homeomorph.stronglyKappaFrechetUrysohnAt_iff`,
  `Papers.arxiv_2610_07401.Homeomorph.stronglyKappaFrechetUrysohnSpace_iff`,
  `Papers.arxiv_2610_07401.IsOpen.stronglyKappaFrechetUrysohnSpace`
- `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnAt_iff_exists_strictMono`,
  `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono`
- `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_tfae`,
  `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_iff_prod_enat`,
  `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_iff_prod_unitInterval`,
  `Papers.arxiv_2610_07401.kappaFrechetUrysohnSpace_prod_of_firstCountable`,
  `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_prod_of_firstCountable`
- `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup`,
  `Papers.arxiv_2610_07401.IsTopologicalGroup.toStronglyKappaFrechetUrysohnSpace`
- `Papers.arxiv_2610_07401.stronglyKappaFrechetUrysohnSpace_real`,
  `Papers.arxiv_2610_07401.kappaFrechetUrysohnSpace_seqFan`

## Source correspondence

- `GR-ArX.tex`, Introduction (lines 80–87):
  `KappaFrechetUrysohnSpace`, `FrechetUrysohnSpace.toKappaFrechetUrysohnSpace`.
- `GR-ArX.tex`, Section 2 (`\label{sec:kfu}`, lines 156–278):
  - Definition 2.1 (lines 164–170): `StronglyKappaFrechetUrysohnSpace`,
    `StronglyKappaFrechetUrysohnSpace.toKappaFrechetUrysohnSpace`.
  - Proposition 2.2 (`\label{p1}`, lines 177–205):
    `stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono`.
  - Proposition 2.3 (`\label{p2}`, lines 214–268):
    `stronglyKappaFrechetUrysohnSpace_tfae`,
    `stronglyKappaFrechetUrysohnSpace_iff_prod_enat`,
    `stronglyKappaFrechetUrysohnSpace_iff_prod_unitInterval`,
    `kappaFrechetUrysohnSpace_prod_of_firstCountable`,
    `stronglyKappaFrechetUrysohnSpace_prod_of_firstCountable`.
  - Theorem 2.4 (`\label{t1}`, lines 274–277):
    `stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup`,
    `IsTopologicalGroup.toStronglyKappaFrechetUrysohnSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07401

open Filter Function Set Topology
open PaperLib (FrechetUrysohnAt StronglyFrechetUrysohnAt StronglyFrechetUrysohnSpace SeqFan)

/-! ### $\varkappa$-Fréchet–Urysohn spaces -/

section KappaFrechetUrysohn

/-- A topological space $X$ is **$\varkappa$-Fréchet–Urysohn at $x \in X$** if every open subset
$U \subseteq X$ with $x \in \overline{U}$ contains a sequence converging to $x$. -/
def KappaFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ closure U → ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `KappaFrechetUrysohnAt`. -/
theorem kappaFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    KappaFrechetUrysohnAt X x =
      (∀ U : Set X, IsOpen U → x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x)) :=
  rfl

/-- Characterization of `KappaFrechetUrysohnAt`. -/
@[simp, grind =]
theorem kappaFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    KappaFrechetUrysohnAt X x ↔
      ∀ U : Set X, IsOpen U → x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is **$\varkappa$-Fréchet–Urysohn** if every point in the closure of an
open subset $U \subseteq X$ is the limit of a sequence of points of $U$. -/
class KappaFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point in the closure of an open set lies in its sequential closure. -/
  mem_seqClosure_of_isOpen :
    ∀ (U : Set X), IsOpen U → ∀ ⦃x : X⦄, x ∈ closure U →
      ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x)

/-- Characterization of `KappaFrechetUrysohnSpace`. -/
@[simp, grind =]
theorem kappaFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    KappaFrechetUrysohnSpace X ↔
      ∀ (U : Set X), IsOpen U → ∀ ⦃x : X⦄, x ∈ closure U →
        ∃ u : ℕ → X, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.mem_seqClosure_of_isOpen, fun h ↦ ⟨h⟩⟩

/-- In a `KappaFrechetUrysohnSpace`, every point satisfies `KappaFrechetUrysohnAt`. -/
theorem KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt {X : Type*} [TopologicalSpace X]
    [KappaFrechetUrysohnSpace X] (x : X) : KappaFrechetUrysohnAt X x :=
  fun U hU hx ↦ KappaFrechetUrysohnSpace.mem_seqClosure_of_isOpen U hU hx

/-- A space is `KappaFrechetUrysohnSpace` iff it satisfies `KappaFrechetUrysohnAt` at every
point. -/
theorem kappaFrechetUrysohnSpace_iff_forall_kappaFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    KappaFrechetUrysohnSpace X ↔ ∀ x : X, KappaFrechetUrysohnAt X x :=
  ⟨fun h x ↦ h.kappaFrechetUrysohnAt x, fun h ↦ ⟨fun U hU x hx ↦ h x U hU hx⟩⟩

/-- `FrechetUrysohnAt` implies `KappaFrechetUrysohnAt`. -/
theorem kappaFrechetUrysohnAt_of_frechetUrysohnAt {X : Type*} [TopologicalSpace X] {x : X}
    (hx : FrechetUrysohnAt X x) : KappaFrechetUrysohnAt X x :=
  fun U _ hxU ↦ PaperLib.frechetUrysohnAt_iff.mp hx U hxU

/-- Every Fréchet–Urysohn space is $\varkappa$-Fréchet–Urysohn. -/
instance (priority := 100) FrechetUrysohnSpace.toKappaFrechetUrysohnSpace
    {X : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X] : KappaFrechetUrysohnSpace X :=
  ⟨fun U _ _ hx ↦ FrechetUrysohnSpace.closure_subset_seqClosure U hx⟩

/-- An open embedding pulls back `KappaFrechetUrysohnAt`. -/
theorem Topology.IsOpenEmbedding.kappaFrechetUrysohnAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) {x : X}
    (hx : KappaFrechetUrysohnAt Y (f x)) : KappaFrechetUrysohnAt X x := by
  intro U hU hxU
  have hmem : f x ∈ closure (f '' U) :=
    image_closure_subset_closure_image hf.continuous ⟨x, hxU, rfl⟩
  obtain ⟨v, hv_mem, hv_lim⟩ := hx (f '' U) (hf.isOpenMap U hU) hmem
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.isInducing.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- An open embedding pulls back `KappaFrechetUrysohnSpace`. -/
theorem Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [KappaFrechetUrysohnSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) :
    KappaFrechetUrysohnSpace X :=
  kappaFrechetUrysohnSpace_iff_forall_kappaFrechetUrysohnAt.mpr fun x ↦
    Topology.IsOpenEmbedding.kappaFrechetUrysohnAt hf
      (KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (f x))

/-- Homeomorphisms preserve `KappaFrechetUrysohnAt`. -/
theorem Homeomorph.kappaFrechetUrysohnAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    KappaFrechetUrysohnAt X x ↔ KappaFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ Topology.IsOpenEmbedding.kappaFrechetUrysohnAt e.symm.isOpenEmbedding (x := e x)
      (by simpa only [e.symm_apply_apply] using hx),
    fun hy ↦ Topology.IsOpenEmbedding.kappaFrechetUrysohnAt e.isOpenEmbedding hy⟩

/-- Homeomorphisms preserve `KappaFrechetUrysohnSpace`. -/
theorem Homeomorph.kappaFrechetUrysohnSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    KappaFrechetUrysohnSpace X ↔ KappaFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace e.symm.isOpenEmbedding,
    fun _ ↦ Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace e.isOpenEmbedding⟩

/-- Any open subspace of a $\varkappa$-Fréchet–Urysohn space is $\varkappa$-Fréchet–Urysohn. -/
theorem IsOpen.kappaFrechetUrysohnSpace {X : Type*} [TopologicalSpace X]
    [KappaFrechetUrysohnSpace X] {s : Set X} (hs : IsOpen s) : KappaFrechetUrysohnSpace s :=
  Topology.IsOpenEmbedding.kappaFrechetUrysohnSpace hs.isOpenEmbedding_subtypeVal

end KappaFrechetUrysohn

/-! ### Strongly $\varkappa$-Fréchet–Urysohn spaces -/

section StronglyKappaFrechetUrysohn

/-- A topological space $X$ is **strongly $\varkappa$-Fréchet–Urysohn at $x \in X$** if for every
antitone sequence $(U_n)_{n \in \mathbb{N}}$ of open subsets of $X$ with
$x \in \bigcap_{n \in \mathbb{N}} \overline{U_n}$, there exists a sequence
$(u_n)_{n \in \mathbb{N}}$ converging to $x$ such that $u_n \in U_n$ for all $n \in \mathbb{N}$. -/
def StronglyKappaFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : ℕ → Set X, Antitone U → (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
    ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `StronglyKappaFrechetUrysohnAt`. -/
theorem stronglyKappaFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    StronglyKappaFrechetUrysohnAt X x =
      (∀ U : ℕ → Set X, Antitone U → (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x)) :=
  rfl

/-- Characterization of `StronglyKappaFrechetUrysohnAt`. -/
@[simp, grind =]
theorem stronglyKappaFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    StronglyKappaFrechetUrysohnAt X x ↔
      ∀ U : ℕ → Set X, Antitone U → (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is **strongly $\varkappa$-Fréchet–Urysohn** if it satisfies
`StronglyKappaFrechetUrysohnAt` at every point. -/
class StronglyKappaFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ satisfies `StronglyKappaFrechetUrysohnAt`. -/
  stronglyKappaFrechetUrysohnAt : ∀ x : X, StronglyKappaFrechetUrysohnAt X x

/-- A space is `StronglyKappaFrechetUrysohnSpace` iff it satisfies
`StronglyKappaFrechetUrysohnAt` at every point. -/
theorem stronglyKappaFrechetUrysohnSpace_iff_forall_stronglyKappaFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔ ∀ x : X, StronglyKappaFrechetUrysohnAt X x :=
  ⟨fun h ↦ h.stronglyKappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of `StronglyKappaFrechetUrysohnSpace`. -/
@[simp, grind =]
theorem stronglyKappaFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔
      ∀ (x : X) (U : ℕ → Set X), Antitone U → (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ U n) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.stronglyKappaFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- `StronglyKappaFrechetUrysohnAt` implies `KappaFrechetUrysohnAt`. -/
theorem StronglyKappaFrechetUrysohnAt.kappaFrechetUrysohnAt {X : Type*} [TopologicalSpace X]
    {x : X} (hx : StronglyKappaFrechetUrysohnAt X x) : KappaFrechetUrysohnAt X x :=
  fun U hU hxU ↦ hx (fun _ ↦ U) antitone_const (fun _ ↦ hU) (fun _ ↦ hxU)

/-- Every strongly $\varkappa$-Fréchet–Urysohn space is $\varkappa$-Fréchet–Urysohn. -/
instance (priority := 100) StronglyKappaFrechetUrysohnSpace.toKappaFrechetUrysohnSpace
    {X : Type*} [TopologicalSpace X] [StronglyKappaFrechetUrysohnSpace X] :
    KappaFrechetUrysohnSpace X :=
  kappaFrechetUrysohnSpace_iff_forall_kappaFrechetUrysohnAt.mpr fun x ↦
    (StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt x).kappaFrechetUrysohnAt

/-- `StronglyFrechetUrysohnAt` implies `StronglyKappaFrechetUrysohnAt`. -/
theorem stronglyKappaFrechetUrysohnAt_of_stronglyFrechetUrysohnAt {X : Type*} [TopologicalSpace X]
    {x : X} (hx : StronglyFrechetUrysohnAt X x) : StronglyKappaFrechetUrysohnAt X x :=
  fun U hU_anti _ hxU ↦ PaperLib.stronglyFrechetUrysohnAt_iff.mp hx U hU_anti hxU

/-- Every strongly Fréchet–Urysohn space is strongly $\varkappa$-Fréchet–Urysohn. -/
instance (priority := 100) StronglyFrechetUrysohnSpace.toStronglyKappaFrechetUrysohnSpace
    {X : Type*} [TopologicalSpace X] [StronglyFrechetUrysohnSpace X] :
    StronglyKappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ stronglyKappaFrechetUrysohnAt_of_stronglyFrechetUrysohnAt
    (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt x)⟩

/-- An open embedding pulls back `StronglyKappaFrechetUrysohnAt`. -/
theorem Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) {x : X}
    (hx : StronglyKappaFrechetUrysohnAt Y (f x)) : StronglyKappaFrechetUrysohnAt X x := by
  intro U hU_anti hU_open hxU
  obtain ⟨v, hv_mem, hv_lim⟩ := hx (fun n ↦ f '' U n)
    (fun _ _ hmn ↦ image_mono (hU_anti hmn))
    (fun n ↦ hf.isOpenMap (U n) (hU_open n))
    (fun n ↦ image_closure_subset_closure_image hf.continuous ⟨x, hxU n, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.isInducing.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- An open embedding pulls back `StronglyKappaFrechetUrysohnSpace`. -/
theorem Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [StronglyKappaFrechetUrysohnSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) : StronglyKappaFrechetUrysohnSpace X :=
  ⟨fun x ↦ Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnAt hf
    (StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt (f x))⟩

/-- Homeomorphisms preserve `StronglyKappaFrechetUrysohnAt`. -/
theorem Homeomorph.stronglyKappaFrechetUrysohnAt_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    StronglyKappaFrechetUrysohnAt X x ↔ StronglyKappaFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnAt e.symm.isOpenEmbedding
      (x := e x) (by simpa only [e.symm_apply_apply] using hx),
    fun hy ↦ Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnAt e.isOpenEmbedding hy⟩

/-- Homeomorphisms preserve `StronglyKappaFrechetUrysohnSpace`. -/
theorem Homeomorph.stronglyKappaFrechetUrysohnSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    StronglyKappaFrechetUrysohnSpace X ↔ StronglyKappaFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace e.symm.isOpenEmbedding,
    fun _ ↦ Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace e.isOpenEmbedding⟩

/-- Any open subspace of a strongly $\varkappa$-Fréchet–Urysohn space is strongly
$\varkappa$-Fréchet–Urysohn. -/
theorem IsOpen.stronglyKappaFrechetUrysohnSpace {X : Type*} [TopologicalSpace X]
    [StronglyKappaFrechetUrysohnSpace X] {s : Set X} (hs : IsOpen s) :
    StronglyKappaFrechetUrysohnSpace s :=
  Topology.IsOpenEmbedding.stronglyKappaFrechetUrysohnSpace hs.isOpenEmbedding_subtypeVal

/-! ### Subsequence index characterization -/

/-- Helper extracting a strictly increasing index sequence `j : ℕ → ℕ` along which `m ∘ j` is also
strictly increasing whenever `m : ℕ → ℕ` tends to `atTop`. -/
private theorem exists_strictMono_comp_of_tendsto_atTop {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ StrictMono (m ∘ j) := by
  have hstep : ∀ (a b : ℕ), ∃ k : ℕ, a < k ∧ b < m k := fun a b ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hm.eventually_gt_atTop b)
    exact ⟨max (a + 1) N, Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _),
      hN _ (le_max_right _ _)⟩
  choose nxt hnxt_idx hnxt_val using hstep
  let j : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev (m prev)
  refine ⟨j, strictMono_nat_of_lt_succ fun k ↦ hnxt_idx (j k) (m (j k)),
    strictMono_nat_of_lt_succ fun k ↦ hnxt_val (j k) (m (j k))⟩

/-- Pointwise characterization of `StronglyKappaFrechetUrysohnAt` without assuming that the sequence
of open sets is decreasing, up to passing to a strictly increasing sequence of indices. -/
theorem stronglyKappaFrechetUrysohnAt_iff_exists_strictMono {X : Type*} [TopologicalSpace X]
    {x : X} :
    StronglyKappaFrechetUrysohnAt X x ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
        ∃ (u : ℕ → X) (n : ℕ → ℕ), StrictMono n ∧ (∀ k, u k ∈ U (n k)) ∧
          Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hx U hU_open hxU ↦ ?_, fun h U hU_anti hU_open hxU ↦ ?_⟩
  · let W : ℕ → Set X := fun n ↦ ⋃ k ≥ n, U k
    have hW_anti : Antitone W := fun a b hab y hy ↦ by
      obtain ⟨k, hkb, hyk⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨k, hab.trans hkb, hyk⟩
    have hW_open : ∀ n, IsOpen (W n) := fun n ↦
      isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hU_open k
    have hxW : ∀ n, x ∈ closure (W n) := fun n ↦
      closure_mono (subset_iUnion₂ (s := fun k (_ : k ≥ n) ↦ U k) n le_rfl) (hxU n)
    obtain ⟨y, hyW, hy_lim⟩ := hx W hW_anti hW_open hxW
    have hex : ∀ n, ∃ m ≥ n, y n ∈ U m := fun n ↦ by
      simpa only [W, mem_iUnion, exists_prop] using hyW n
    choose m hmn hym using hex
    let j : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (m prev + 1)
    have hj : StrictMono j := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (j k)) (le_max_left _ _)
    have hmj : StrictMono (m ∘ j) := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (m (j k)))
        ((le_max_right (j k + 1) (m (j k) + 1)).trans (hmn (j (k + 1))))
    exact ⟨y ∘ j, m ∘ j, hmj, fun k ↦ hym (j k), hy_lim.comp hj.tendsto_atTop⟩
  · obtain ⟨u, n, hn, hu_mem, hu_lim⟩ := h U hU_open hxU
    exact ⟨u, fun k ↦ hU_anti (hn.id_le k) (hu_mem k), hu_lim⟩

/-- Characterization of `StronglyKappaFrechetUrysohnSpace` via arbitrary sequences of open sets with
$x \in \bigcap_{n \in \mathbb{N}} \overline{U_n}$ and strictly increasing index subsequences. -/
theorem stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔
      ∀ (x : X) (U : ℕ → Set X), (∀ n, IsOpen (U n)) → (∀ n, x ∈ closure (U n)) →
        ∃ (u : ℕ → X) (n : ℕ → ℕ), StrictMono n ∧ (∀ k, u k ∈ U (n k)) ∧
          Tendsto u atTop (𝓝 x) := by
  simp_rw [stronglyKappaFrechetUrysohnSpace_iff_forall_stronglyKappaFrechetUrysohnAt,
    stronglyKappaFrechetUrysohnAt_iff_exists_strictMono]

end StronglyKappaFrechetUrysohn

/-! ### Product characterizations -/

section ProductCharacterizations

/-- If `X` is strongly $\varkappa$-Fréchet–Urysohn and `Y` is first-countable, then `X × Y` is
$\varkappa$-Fréchet–Urysohn. -/
theorem kappaFrechetUrysohnSpace_prod_of_firstCountable (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [StronglyKappaFrechetUrysohnSpace X] [FirstCountableTopology Y] :
    KappaFrechetUrysohnSpace (X × Y) := by
  refine kappaFrechetUrysohnSpace_iff_forall_kappaFrechetUrysohnAt.mpr fun ⟨x, y⟩ U hU hxyU ↦ ?_
  obtain ⟨V, hV_prop, hV_basis⟩ := (nhds_basis_opens y).exists_antitone_subbasis
  let W : ℕ → Set X := fun n ↦ Prod.fst '' (U ∩ Prod.snd ⁻¹' V n)
  have hW_anti : Antitone W := fun m n hmn ↦
    image_mono (inter_subset_inter_right U (preimage_mono (hV_basis.antitone hmn)))
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    isOpenMap_fst _ (hU.inter ((hV_prop n).2.preimage continuous_snd))
  have hxW : ∀ n, x ∈ closure (W n) := fun n ↦ by
    rw [mem_closure_iff]
    intro S hS hxS
    have hopen : IsOpen (S ×ˢ V n) := hS.prod (hV_prop n).2
    have hmem : (x, y) ∈ S ×ˢ V n := ⟨hxS, (hV_prop n).1⟩
    obtain ⟨⟨x', y'⟩, ⟨hx'S, hy'V⟩, hxy'U⟩ := mem_closure_iff.mp hxyU (S ×ˢ V n) hopen hmem
    exact ⟨x', hx'S, ⟨(x', y'), ⟨hxy'U, hy'V⟩, rfl⟩⟩
  obtain ⟨u, huW, hu_lim⟩ :=
    StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt x W hW_anti hW_open hxW
  have hex : ∀ n, ∃ v : Y, v ∈ V n ∧ (u n, v) ∈ U := fun n ↦ by
    rcases huW n with ⟨⟨x', v⟩, ⟨hU', hvV⟩, hxeq⟩
    dsimp only at hxeq
    subst hxeq
    exact ⟨v, hvV, hU'⟩
  choose v hvV huvU using hex
  have hv_lim : Tendsto v atTop (𝓝 y) :=
    hV_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      eventually_atTop.mpr ⟨n, fun k hk ↦ hV_basis.antitone hk (hvV k)⟩
  exact ⟨fun n ↦ (u n, v n), huvU, hu_lim.prodMk_nhds hv_lim⟩

/-- `KappaFrechetUrysohnSpace (X × ℕ∞)` implies `StronglyKappaFrechetUrysohnSpace X`. -/
private theorem stronglyKappaFrechetUrysohnSpace_of_prod_enat {X : Type*} [TopologicalSpace X]
    [KappaFrechetUrysohnSpace (X × ℕ∞)] : StronglyKappaFrechetUrysohnSpace X := by
  rw [stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono]
  intro x U hU_open hxU
  let O : Set (X × ℕ∞) := ⋃ n : ℕ, U n ×ˢ ({(n : ℕ∞)} : Set ℕ∞)
  have hO_open : IsOpen O := isOpen_iUnion fun n ↦
    (hU_open n).prod (ENat.isOpen_singleton (ENat.natCast_ne_top n))
  have hxO : (x, (⊤ : ℕ∞)) ∈ closure O := by
    rw [mem_closure_iff_nhds]
    intro S hS
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hS
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ENat.tendsto_natCast_nhds_top hB)
    obtain ⟨z, hzA, hzU⟩ := mem_closure_iff_nhds.mp (hxU N) A hA
    exact ⟨(z, (N : ℕ∞)), hAB ⟨hzA, hN N le_rfl⟩, mem_iUnion.mpr ⟨N, hzU, rfl⟩⟩
  obtain ⟨w, hwO, hw_lim⟩ :=
    KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (x, (⊤ : ℕ∞)) O hO_open hxO
  have hex : ∀ j, ∃ m : ℕ, (w j).1 ∈ U m ∧ (w j).2 = (m : ℕ∞) := fun j ↦ by
    obtain ⟨m, hwm, hw2⟩ := mem_iUnion.mp (hwO j)
    exact ⟨m, hwm, mem_singleton_iff.mp hw2⟩
  choose m hwm hw2 using hex
  have hm_top : Tendsto (fun j ↦ (m j : ℕ∞)) atTop (𝓝 (⊤ : ℕ∞)) := by
    simpa only [Function.comp_def, hw2] using continuous_snd.continuousAt.tendsto.comp hw_lim
  have hm_atTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop]
    intro b
    rcases eq_or_ne b 0 with rfl | hb0
    · exact Eventually.of_forall fun _ ↦ Nat.zero_le _
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      have hlt := ENat.tendsto_nhds_top_iff_natCast_lt.mp hm_top b'
      filter_upwards [hlt] with j hj
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hj)
  obtain ⟨j, hj, hmj⟩ := exists_strictMono_comp_of_tendsto_atTop hm_atTop
  have hy_lim : Tendsto (fun k ↦ (w (j k)).1) atTop (𝓝 x) :=
    (continuous_fst.continuousAt.tendsto.comp hw_lim).comp hj.tendsto_atTop
  exact ⟨fun k ↦ (w (j k)).1, m ∘ j, hmj, fun k ↦ hwm (j k), hy_lim⟩

/-- `KappaFrechetUrysohnSpace (X × unitInterval)` implies `StronglyKappaFrechetUrysohnSpace X`. -/
private theorem stronglyKappaFrechetUrysohnSpace_of_prod_unitInterval {X : Type*}
    [TopologicalSpace X] [KappaFrechetUrysohnSpace (X × unitInterval)] :
    StronglyKappaFrechetUrysohnSpace X := by
  rw [stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono]
  intro x U hU_open hxU
  let J : ℕ → Set unitInterval := fun n ↦
    Subtype.val ⁻¹' Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hJ_open : ∀ n, IsOpen (J n) := fun n ↦ isOpen_Ioo.preimage continuous_subtype_val
  let O : Set (X × unitInterval) := ⋃ n : ℕ, U n ×ˢ J n
  have hO_open : IsOpen O := isOpen_iUnion fun n ↦ (hU_open n).prod (hJ_open n)
  have hmid_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 3 / 2)) ∈ unitInterval := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
    refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let midPt : ℕ → unitInterval := fun n ↦ ⟨1 / ((n : ℝ) + 3 / 2), hmid_mem n⟩
  have hmid_J : ∀ n : ℕ, midPt n ∈ J n := fun n ↦ by
    change (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 3 / 2) ∧
      (1 : ℝ) / ((n : ℝ) + 3 / 2) < 1 / ((n : ℝ) + 1)
    refine ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hmid_lim : Tendsto midPt atTop (𝓝 (0 : unitInterval)) := by
    refine IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
      tendsto_atTop_atTop_of_monotone Nat.mono_cast fun r ↦
        let ⟨n, hn⟩ := exists_nat_ge r
        ⟨n, hn⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3 / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop ((3 : ℝ) / 2) hnat
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3 / 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop hden
    exact hdiv
  have hxO : (x, (0 : unitInterval)) ∈ closure O := by
    rw [mem_closure_iff_nhds]
    intro S hS
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hS
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmid_lim hB)
    obtain ⟨z, hzA, hzU⟩ := mem_closure_iff_nhds.mp (hxU N) A hA
    exact ⟨(z, midPt N), hAB ⟨hzA, hN N le_rfl⟩, mem_iUnion.mpr ⟨N, hzU, hmid_J N⟩⟩
  obtain ⟨w, hwO, hw_lim⟩ :=
    KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (x, (0 : unitInterval)) O hO_open hxO
  have hex : ∀ j, ∃ m : ℕ, (w j).1 ∈ U m ∧ (w j).2 ∈ J m := fun j ↦ by
    obtain ⟨m, hwm1, hwm2⟩ := mem_iUnion.mp (hwO j)
    exact ⟨m, hwm1, hwm2⟩
  choose m hwm1 hwm2 using hex
  have ht_lim : Tendsto (fun j ↦ ((w j).2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h2 : Tendsto (fun j ↦ (w j).2) atTop (𝓝 (0 : unitInterval)) :=
      continuous_snd.continuousAt.tendsto.comp hw_lim
    exact continuous_subtype_val.continuousAt.tendsto.comp h2
  have hm_atTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hpos : (0 : ℝ) < 1 / ((b : ℝ) + 2) := by positivity
    have hev : ∀ᶠ j in atTop, ((w j).2 : ℝ) < 1 / ((b : ℝ) + 2) :=
      ht_lim (Iio_mem_nhds hpos)
    filter_upwards [hev] with j hj
    have hgt : 1 / ((m j : ℝ) + 2) < ((w j).2 : ℝ) := (hwm2 j).1
    have hlt_div : 1 / ((m j : ℝ) + 2) < 1 / ((b : ℝ) + 2) := hgt.trans hj
    have hlt_den : (b : ℝ) + 2 < (m j : ℝ) + 2 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hlt_div
    have hlt_nat : b < m j := by exact_mod_cast (by linarith : (b : ℝ) < (m j : ℝ))
    exact hlt_nat.le
  obtain ⟨j, hj, hmj⟩ := exists_strictMono_comp_of_tendsto_atTop hm_atTop
  have hy_lim : Tendsto (fun k ↦ (w (j k)).1) atTop (𝓝 x) :=
    (continuous_fst.continuousAt.tendsto.comp hw_lim).comp hj.tendsto_atTop
  exact ⟨fun k ↦ (w (j k)).1, m ∘ j, hmj, fun k ↦ hwm1 (j k), hy_lim⟩

/-- Characterizations of strongly $\varkappa$-Fréchet–Urysohn spaces via products with `ℕ∞`
($\omega + 1$), `unitInterval` ($[0, 1]$), and arbitrary first-countable spaces. -/
theorem stronglyKappaFrechetUrysohnSpace_tfae.{u, v} (X : Type u) [TopologicalSpace X] :
    List.TFAE
      [StronglyKappaFrechetUrysohnSpace X,
       KappaFrechetUrysohnSpace (X × ℕ∞),
       KappaFrechetUrysohnSpace (X × unitInterval),
       ∀ (Y : Type v) [TopologicalSpace Y] [FirstCountableTopology Y],
         KappaFrechetUrysohnSpace (X × Y),
       ∀ (Y : Type v) [TopologicalSpace Y] [FirstCountableTopology Y],
         StronglyKappaFrechetUrysohnSpace (X × Y)] := by
  tfae_have 1 → 4
  | hX, Y, _, _ => kappaFrechetUrysohnSpace_prod_of_firstCountable X Y
  tfae_have 4 → 5
  | h, Y, _, _ => by
    let Z : Type v := Y × ULift.{v} ℕ∞
    have hfc_ulift : FirstCountableTopology (ULift.{v} ℕ∞) :=
      IsEmbedding.uliftDown.firstCountableTopology
    have hprod : KappaFrechetUrysohnSpace (X × Z) := h Z
    let e : (X × Y) × ℕ∞ ≃ₜ X × Z :=
      ((Homeomorph.refl (X × Y)).prodCongr Homeomorph.ulift.symm).trans
        (Homeomorph.prodAssoc X Y (ULift.{v} ℕ∞))
    have hkfu : KappaFrechetUrysohnSpace ((X × Y) × ℕ∞) :=
      (Homeomorph.kappaFrechetUrysohnSpace_iff e).mpr hprod
    exact stronglyKappaFrechetUrysohnSpace_of_prod_enat
  tfae_have 5 → 1
  | h => by
    have hfc : FirstCountableTopology (ULift.{v} PUnit) :=
      IsEmbedding.uliftDown.firstCountableTopology
    have hprod : StronglyKappaFrechetUrysohnSpace (X × ULift.{v} PUnit) := h (ULift.{v} PUnit)
    let e : X ≃ₜ X × ULift.{v} PUnit :=
      { toFun := fun x ↦ (x, ULift.up PUnit.unit)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨⟨⟩⟩⟩ ↦ rfl
        continuous_toFun := continuous_id.prodMk continuous_const
        continuous_invFun := continuous_fst }
    exact (Homeomorph.stronglyKappaFrechetUrysohnSpace_iff e).mpr hprod
  tfae_have 1 → 2
  | _ => kappaFrechetUrysohnSpace_prod_of_firstCountable X ℕ∞
  tfae_have 2 → 1
  | _ => stronglyKappaFrechetUrysohnSpace_of_prod_enat
  tfae_have 1 → 3
  | _ => kappaFrechetUrysohnSpace_prod_of_firstCountable X unitInterval
  tfae_have 3 → 1
  | _ => stronglyKappaFrechetUrysohnSpace_of_prod_unitInterval
  tfae_finish

/-- A space `X` is strongly $\varkappa$-Fréchet–Urysohn iff `X × ℕ∞` is
$\varkappa$-Fréchet–Urysohn. -/
theorem stronglyKappaFrechetUrysohnSpace_iff_prod_enat {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔ KappaFrechetUrysohnSpace (X × ℕ∞) :=
  (stronglyKappaFrechetUrysohnSpace_tfae.{_, 0} X).out 1 2

/-- A space `X` is strongly $\varkappa$-Fréchet–Urysohn iff `X × unitInterval` is
$\varkappa$-Fréchet–Urysohn. -/
theorem stronglyKappaFrechetUrysohnSpace_iff_prod_unitInterval {X : Type*} [TopologicalSpace X] :
    StronglyKappaFrechetUrysohnSpace X ↔ KappaFrechetUrysohnSpace (X × unitInterval) :=
  (stronglyKappaFrechetUrysohnSpace_tfae.{_, 0} X).out 1 3

/-- If `X` is strongly $\varkappa$-Fréchet–Urysohn and `Y` is first-countable, then `X × Y` is
strongly $\varkappa$-Fréchet–Urysohn. -/
theorem stronglyKappaFrechetUrysohnSpace_prod_of_firstCountable.{u, v} (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [StronglyKappaFrechetUrysohnSpace X]
    [FirstCountableTopology Y] : StronglyKappaFrechetUrysohnSpace (X × Y) := by
  have h := (stronglyKappaFrechetUrysohnSpace_tfae.{u, v} X).out 1 5
  exact h.mp ‹StronglyKappaFrechetUrysohnSpace X› Y

end ProductCharacterizations

/-! ### $\varkappa$-Fréchet–Urysohn topological groups are strongly $\varkappa$-Fréchet–Urysohn -/

section TopologicalGroups

/-- In a regular space, any point `y ∉ closure s` admits an open neighborhood `M` whose closure is
disjoint from `s` (in particular, no point of `s` lies in `closure M`). -/
private theorem exists_isOpen_mem_disjoint_closure {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {s : Set X} {y : X} (hy : y ∉ closure s) :
    ∃ M : Set X, IsOpen M ∧ y ∈ M ∧ Disjoint (closure M) s := by
  have hd : Disjoint (𝓝ˢ (closure s)) (𝓝 y) :=
    RegularSpace.regular isClosed_closure hy
  obtain ⟨N, ⟨hNo, hsN⟩, M, ⟨hyM, hMo⟩, hNM⟩ :=
    ((hasBasis_nhdsSet (closure s)).disjoint_iff (nhds_basis_opens y)).mp hd
  refine ⟨M, hMo, hyM, ?_⟩
  have hclM : closure M ⊆ Nᶜ :=
    closure_minimal (disjoint_left.mp hNM.symm) hNo.isClosed_compl
  exact disjoint_left.mpr fun z hzM hzs ↦ hclM hzM (hsN (subset_closure hzs))

/-- Finite stage of an inductive construction choosing strictly increasing indices
`idx : Fin (k + 1) → ℕ` and pairwise-disjoint open sets `W : Fin (k + 1) → Set X` with
`a (idx i) ∈ W i` and `x₀ ∉ closure (W i)` along a sequence `a → x₀` outside `closure {x₀}`. -/
private structure DisjointOpenStage {X : Type*} [TopologicalSpace X] (x₀ : X) (a : ℕ → X)
    (k : ℕ) where
  idx : Fin (k + 1) → ℕ
  W : Fin (k + 1) → Set X
  strictMono_idx : StrictMono idx
  isOpen_W : ∀ i, IsOpen (W i)
  mem_W : ∀ i, a (idx i) ∈ W i
  notMem_closure_W : ∀ i, x₀ ∉ closure (W i)
  pairwise_disjoint : Pairwise (Disjoint on W)

private noncomputable def buildDisjointOpenStage {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) : ∀ k : ℕ, DisjointOpenStage x₀ a k
  | 0 =>
    let hex := exists_isOpen_mem_disjoint_closure (ha_out 0)
    let M : Set X := Classical.choose hex
    let hM := Classical.choose_spec hex
    { idx := fun _ ↦ 0
      W := fun _ ↦ M
      strictMono_idx := fun i j hij ↦ by
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        subst hi0; subst hj0
        exact False.elim (Nat.lt_irrefl 0 hij)
      isOpen_W := fun _ ↦ hM.1
      mem_W := fun _ ↦ hM.2.1
      notMem_closure_W := fun _ hx₀ ↦ disjoint_left.mp hM.2.2 hx₀ rfl
      pairwise_disjoint := fun i j hij ↦ by
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        subst hi0; subst hj0
        exact False.elim (hij rfl) }
  | k + 1 =>
    let prev := buildDisjointOpenStage ha_out ha_lim k
    let C : Set X := ⋃ i : Fin (k + 1), closure (prev.W i)
    have hC_closed : IsClosed C := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hx₀_notMem_C : x₀ ∉ C := by
      simp only [C, mem_iUnion, not_exists]
      exact prev.notMem_closure_W
    have hev : ∃ n : ℕ, prev.idx (Fin.last k) < n ∧ a n ∈ Cᶜ := by
      have hnhds : Cᶜ ∈ 𝓝 x₀ := hC_closed.isOpen_compl.mem_nhds hx₀_notMem_C
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_lim hnhds)
      refine ⟨max (prev.idx (Fin.last k) + 1) N,
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
        hN _ (le_max_right _ _)⟩
    let nextIdx : ℕ := Classical.choose hev
    have hnext := Classical.choose_spec hev
    let hexM := exists_isOpen_mem_disjoint_closure (ha_out nextIdx)
    let M : Set X := Classical.choose hexM
    have hM := Classical.choose_spec hexM
    let W_new : Set X := M ∩ Cᶜ
    { idx := Fin.snoc prev.idx nextIdx
      W := Fin.snoc prev.W W_new
      strictMono_idx := by
        intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact False.elim (Nat.lt_irrefl _ hij)
          | cast j' => exact False.elim (Nat.not_lt.mpr (Nat.le_of_lt j'.isLt) hij)
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rcases eq_or_lt_of_le (Fin.le_last i') with rfl | hlt
            · exact hnext.1
            · exact (prev.strictMono_idx hlt).trans hnext.1
          | cast j' =>
            simp only [Fin.snoc_castSucc]
            exact prev.strictMono_idx hij
      isOpen_W := fun i ↦ by
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact hM.1.inter hC_closed.isOpen_compl
        | cast i' =>
          simp only [Fin.snoc_castSucc]
          exact prev.isOpen_W i'
      mem_W := fun i ↦ by
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          exact ⟨hM.2.1, hnext.2⟩
        | cast i' =>
          simp only [Fin.snoc_castSucc]
          exact prev.mem_W i'
      notMem_closure_W := fun i ↦ by
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          intro hx₀
          exact disjoint_left.mp hM.2.2 (closure_mono inter_subset_left hx₀) rfl
        | cast i' =>
          simp only [Fin.snoc_castSucc]
          exact prev.notMem_closure_W i'
      pairwise_disjoint := fun i j hij ↦ by
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact False.elim (hij rfl)
          | cast j' =>
            simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
            refine disjoint_left.mpr fun z hz_new hzj ↦ hz_new.2 ?_
            exact mem_iUnion.mpr ⟨j', subset_closure hzj⟩
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            simp only [Function.onFun, Fin.snoc_castSucc, Fin.snoc_last]
            refine disjoint_left.mpr fun z hzi hz_new ↦ hz_new.2 ?_
            exact mem_iUnion.mpr ⟨i', subset_closure hzi⟩
          | cast j' =>
            simp only [Function.onFun, Fin.snoc_castSucc]
            exact prev.pairwise_disjoint fun hEq ↦ hij (congrArg Fin.castSucc hEq) }

private theorem stage_idx_castSucc {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) (k : ℕ) (i : Fin (k + 1)) :
    (buildDisjointOpenStage ha_out ha_lim (k + 1)).idx i.castSucc =
      (buildDisjointOpenStage ha_out ha_lim k).idx i := by
  simp [buildDisjointOpenStage]

private theorem stage_W_castSucc {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) (k : ℕ) (i : Fin (k + 1)) :
    (buildDisjointOpenStage ha_out ha_lim (k + 1)).W i.castSucc =
      (buildDisjointOpenStage ha_out ha_lim k).W i := by
  simp [buildDisjointOpenStage]

private theorem stage_idx_stable {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) {k m : ℕ} (hkm : k ≤ m) :
    (buildDisjointOpenStage ha_out ha_lim m).idx ⟨k, Nat.lt_succ_of_le hkm⟩ =
      (buildDisjointOpenStage ha_out ha_lim k).idx (Fin.last k) := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkm)⟩ : Fin (m + 2)) =
        (⟨k, Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast, stage_idx_castSucc, ih]

private theorem stage_W_stable {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) {k m : ℕ} (hkm : k ≤ m) :
    (buildDisjointOpenStage ha_out ha_lim m).W ⟨k, Nat.lt_succ_of_le hkm⟩ =
      (buildDisjointOpenStage ha_out ha_lim k).W (Fin.last k) := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hkm)⟩ : Fin (m + 2)) =
        (⟨k, Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)).castSucc := rfl
    rw [hcast, stage_W_castSucc, ih]

/-- Infinite extraction of a strictly increasing index sequence `idx : ℕ → ℕ` and pairwise-disjoint
open neighborhoods `W k` of `a (idx k)` whose closures avoid `x₀`. -/
private theorem exists_strictMono_pairwise_disjoint_open {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {x₀ : X} {a : ℕ → X} (ha_out : ∀ n, a n ∉ closure ({x₀} : Set X))
    (ha_lim : Tendsto a atTop (𝓝 x₀)) :
    ∃ (idx : ℕ → ℕ) (W : ℕ → Set X),
      StrictMono idx ∧ (∀ k, IsOpen (W k)) ∧ (∀ k, a (idx k) ∈ W k) ∧
        (∀ k, x₀ ∉ closure (W k)) ∧ Pairwise (Disjoint on W) := by
  let idx : ℕ → ℕ := fun k ↦ (buildDisjointOpenStage ha_out ha_lim k).idx (Fin.last k)
  let W : ℕ → Set X := fun k ↦ (buildDisjointOpenStage ha_out ha_lim k).W (Fin.last k)
  refine ⟨idx, W, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m hkm
    have hle : k ≤ m := hkm.le
    rw [show idx k = (buildDisjointOpenStage ha_out ha_lim m).idx ⟨k, Nat.lt_succ_of_le hle⟩ from
      (stage_idx_stable ha_out ha_lim hle).symm]
    exact (buildDisjointOpenStage ha_out ha_lim m).strictMono_idx (Fin.mk_lt_mk.mpr hkm)
  · intro k
    exact (buildDisjointOpenStage ha_out ha_lim k).isOpen_W (Fin.last k)
  · intro k
    exact (buildDisjointOpenStage ha_out ha_lim k).mem_W (Fin.last k)
  · intro k
    exact (buildDisjointOpenStage ha_out ha_lim k).notMem_closure_W (Fin.last k)
  · intro k m hkm
    change Disjoint (W k) (W m)
    let N := max k m
    have hkN : k ≤ N := le_max_left k m
    have hmN : m ≤ N := le_max_right k m
    rw [show W k = (buildDisjointOpenStage ha_out ha_lim N).W ⟨k, Nat.lt_succ_of_le hkN⟩ from
          (stage_W_stable ha_out ha_lim hkN).symm,
        show W m = (buildDisjointOpenStage ha_out ha_lim N).W ⟨m, Nat.lt_succ_of_le hmN⟩ from
          (stage_W_stable ha_out ha_lim hmN).symm]
    exact (buildDisjointOpenStage ha_out ha_lim N).pairwise_disjoint fun hEq ↦
      hkm (Fin.mk.inj_iff.mp hEq)

/-- Every $\varkappa$-Fréchet–Urysohn topological group is strongly
$\varkappa$-Fréchet–Urysohn. -/
@[to_additive /-- Every $\varkappa$-Fréchet–Urysohn additive topological group is strongly
$\varkappa$-Fréchet–Urysohn. -/]
theorem stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [KappaFrechetUrysohnSpace G] :
    StronglyKappaFrechetUrysohnSpace G := by
  suffices h1 : StronglyKappaFrechetUrysohnAt G 1 by
    refine stronglyKappaFrechetUrysohnSpace_iff_forall_stronglyKappaFrechetUrysohnAt.mpr fun x ↦ ?_
    have hx := (Homeomorph.stronglyKappaFrechetUrysohnAt_iff (Homeomorph.mulLeft x) 1).mp h1
    simpa only [Homeomorph.coe_mulLeft, mul_one] using hx
  rw [stronglyKappaFrechetUrysohnAt_iff_exists_strictMono]
  intro U hU_open h1U
  let H : Set G := closure ({(1 : G)} : Set G)
  by_cases hcase : (1 : G) ∈ closure (Hᶜ)
  · have hHc_open : IsOpen (Hᶜ) := isClosed_closure.isOpen_compl
    obtain ⟨a, ha_mem, ha_lim⟩ :=
      KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (1 : G) (Hᶜ) hHc_open hcase
    have ha_out : ∀ n, a n ∉ closure ({(1 : G)} : Set G) := ha_mem
    obtain ⟨idx, W, hidx, hW_open, haW, h1_not_clW, _⟩ :=
      exists_strictMono_pairwise_disjoint_open ha_out ha_lim
    let b : ℕ → G := a ∘ idx
    have hb_lim : Tendsto b atTop (𝓝 (1 : G)) := ha_lim.comp hidx.tendsto_atTop
    let O : ℕ → Set G := fun k ↦ W k ∩ (Homeomorph.mulLeft (b k) '' U k)
    have hO_open : ∀ k, IsOpen (O k) := fun k ↦
      (hW_open k).inter ((Homeomorph.mulLeft (b k)).isOpenMap (U k) (hU_open k))
    have hb_clO : ∀ k, b k ∈ closure (O k) := fun k ↦ by
      have hb_img : b k ∈ closure (Homeomorph.mulLeft (b k) '' U k) := by
        rw [← (Homeomorph.mulLeft (b k)).image_closure]
        exact ⟨1, h1U k, by simp⟩
      exact (hW_open k).inter_closure ⟨haW k, hb_img⟩
    let O_all : Set G := ⋃ k : ℕ, O k
    have hO_all_open : IsOpen O_all := isOpen_iUnion hO_open
    have h1_clO_all : (1 : G) ∈ closure O_all :=
      isClosed_closure.mem_of_tendsto hb_lim
        (Eventually.of_forall fun k ↦ closure_mono (subset_iUnion O k) (hb_clO k))
    obtain ⟨z, hz_mem, hz_lim⟩ :=
      KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt (1 : G) O_all hO_all_open h1_clO_all
    choose m hzm using fun j ↦ mem_iUnion.mp (hz_mem j)
    have hm_atTop : Tendsto m atTop atTop := by
      rw [tendsto_atTop]
      intro M
      let C_M : Set G := ⋃ k ∈ Set.Iic M, closure (W k)
      have hC_M_closed : IsClosed C_M :=
        (Set.finite_Iic M).isClosed_biUnion fun k _ ↦ isClosed_closure
      have h1_notMem : (1 : G) ∉ C_M := by
        simp only [C_M, mem_iUnion, exists_prop, not_exists, not_and]
        intro k _
        exact h1_not_clW k
      have hev : ∀ᶠ j in atTop, z j ∈ C_Mᶜ :=
        hz_lim (hC_M_closed.isOpen_compl.mem_nhds h1_notMem)
      filter_upwards [hev] with j hj
      by_contra hlt
      have hle : m j ≤ M := Nat.le_of_not_ge hlt
      apply hj
      exact mem_iUnion₂.mpr ⟨m j, hle, subset_closure (hzm j).1⟩
    obtain ⟨φ, hφ, hmφ⟩ := exists_strictMono_comp_of_tendsto_atTop hm_atTop
    let nseq : ℕ → ℕ := m ∘ φ
    let u : ℕ → G := fun r ↦ (b (nseq r))⁻¹ * z (φ r)
    have hu_mem : ∀ r, u r ∈ U (nseq r) := fun r ↦ by
      obtain ⟨y, hyU, hyEq⟩ := (hzm (φ r)).2
      have hEq : u r = y := by
        dsimp only [u, nseq]
        rw [← hyEq, Homeomorph.coe_mulLeft]
        exact inv_mul_cancel_left (b (m (φ r))) y
      exact hEq ▸ hyU
    have hb_sub_inv : Tendsto (fun r ↦ (b (nseq r))⁻¹) atTop (𝓝 (1 : G)) := by
      have hinv : Tendsto (fun r ↦ (b (nseq r))⁻¹) atTop (𝓝 (1 : G)⁻¹) :=
        (hb_lim.comp hmφ.tendsto_atTop).inv
      simpa only [inv_one] using hinv
    have hz_sub : Tendsto (fun r ↦ z (φ r)) atTop (𝓝 (1 : G)) :=
      hz_lim.comp hφ.tendsto_atTop
    have hu_lim : Tendsto u atTop (𝓝 (1 : G)) := by
      simpa only [mul_one] using hb_sub_inv.mul hz_sub
    exact ⟨u, nseq, hmφ, hu_mem, hu_lim⟩
  · have hV_open : IsOpen ((closure (Hᶜ))ᶜ) := isClosed_closure.isOpen_compl
    have h1V : (1 : G) ∈ (closure (Hᶜ))ᶜ := hcase
    have h1_in_U : ∀ n, (1 : G) ∈ U n := fun n ↦ by
      obtain ⟨y, ⟨hyV, hyU⟩⟩ :=
        mem_closure_iff.mp (h1U n) ((closure (Hᶜ))ᶜ) hV_open h1V
      have hyH : y ∈ H := by
        by_contra hy_notH
        exact hyV (subset_closure hy_notH)
      obtain ⟨w, hwU, hw1⟩ := mem_closure_iff.mp hyH (U n) (hU_open n) hyU
      rwa [mem_singleton_iff.mp hw1] at hwU
    exact ⟨fun _ ↦ 1, id, strictMono_id, fun k ↦ h1_in_U k, tendsto_const_nhds⟩

/-- Every $\varkappa$-Fréchet–Urysohn topological group is an instance of
`StronglyKappaFrechetUrysohnSpace`. -/
instance (priority := 100) IsTopologicalGroup.toStronglyKappaFrechetUrysohnSpace
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [KappaFrechetUrysohnSpace G] :
    StronglyKappaFrechetUrysohnSpace G :=
  stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup G

/-- Every $\varkappa$-Fréchet–Urysohn additive topological group is an instance of
`StronglyKappaFrechetUrysohnSpace`. -/
instance (priority := 100) IsTopologicalAddGroup.toStronglyKappaFrechetUrysohnSpace
    (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [KappaFrechetUrysohnSpace G] :
    StronglyKappaFrechetUrysohnSpace G :=
  stronglyKappaFrechetUrysohnSpace_of_isTopologicalAddGroup G

end TopologicalGroups

/-! ### Concrete benchmark witnesses -/

section Benchmarks

/-- The real line `ℝ` is strongly $\varkappa$-Fréchet–Urysohn. -/
theorem stronglyKappaFrechetUrysohnSpace_real : StronglyKappaFrechetUrysohnSpace ℝ :=
  inferInstance

/-- The extended natural numbers `ℕ∞` ($\omega + 1$ with the order topology) form a strongly
$\varkappa$-Fréchet–Urysohn space. -/
theorem stronglyKappaFrechetUrysohnSpace_enat : StronglyKappaFrechetUrysohnSpace ℕ∞ :=
  inferInstance

/-- The unit interval `[0, 1]` (`unitInterval`) is strongly $\varkappa$-Fréchet–Urysohn. -/
theorem stronglyKappaFrechetUrysohnSpace_unitInterval :
    StronglyKappaFrechetUrysohnSpace unitInterval :=
  inferInstance

/-- The sequential fan `SeqFan` is $\varkappa$-Fréchet–Urysohn. -/
theorem kappaFrechetUrysohnSpace_seqFan : KappaFrechetUrysohnSpace SeqFan :=
  inferInstance

end Benchmarks

end Papers.arxiv_2610_07401
