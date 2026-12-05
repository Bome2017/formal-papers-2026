module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, "Shadowing
   property and transitivity of a set-valued map and its inverse limit", arXiv:2607.17325,
   https://arxiv.org/abs/2607.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Set-Valued Dynamical Systems and Generalized Inverse Limits: Definitions

Core definitions, canonical carrier bridges, and foundational API lemmas for set-valued maps
$F : X \to 2^X$, their iterates $F^k$, inverse set-valued maps $\underleftarrow{F}$, generalized
(Mahavier) inverse limit spaces $\underleftarrow{\lim} F$ equipped with the discounted metric
$\rho(x, y) = \sup_{i \in \mathbb{N}} d(x_i, y_i) / (i + 1)$ and shift $\sigma$, and dynamical
properties (shadowing, topological transitivity, weak mixing, topological mixing, chain
transitivity, chain mixing, total transitivity, and specification).

## Main declarations

- `IsNonemptyClosedValued`, `HasClosedGraph`: nonempty closed values (`2^X`) and closedness of the
  graph of a set-valued map, with equivalences to Mathlib's `UpperHemicontinuous` on compact
  metric spaces.
- `setValuedIter`, `setValuedImageIter`, `invSetValued`: forward iterates and inverse set-valued
  map.
- `MahavierLimit`, `mahavierShift`, `mahavierDist`: generalized inverse limit space, shift map,
  and discounted metric structure.
- `IsSetValuedOrbit`, `IsSetValuedFiniteOrbit`, `IsSetValuedDeltaPseudoOrbit`,
  `IsSetValuedDeltaChain`, `SetValuedHasShadowing`: set-valued orbits, pseudo-orbits, chains, and
  shadowing.
- `SetValuedIsTopologicallyTransitive`, `SetValuedIsChainTransitive`, `SetValuedIsChainMixing`,
  `SetValuedIsWeaklyMixing`, `SetValuedIsTopologicallyMixing`, `SetValuedIsTotallyTransitive`,
  `SetValuedHasSpecification`, `IsWeaklyMixingSeq`, `IsChainTransitive`: transitivity, mixing,
  chain, and specification properties.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2607.17325`, Sections 1–2):
- `\label{def-cts-svm-all}`: Mathlib's `UpperHemicontinuousAt`, `LowerHemicontinuousAt`,
  `UpperHemicontinuous`, `LowerHemicontinuous`.
- Section 1 (`setValuedIter`, `invSetValued`, `MahavierLimit`, `mahavierShift`, `mahavierDist`).
- Section 2 (`IsSetValuedOrbit`, `IsSetValuedDeltaPseudoOrbit`, `SetValuedHasShadowing`,
  `SetValuedIsTopologicallyTransitive`, `SetValuedIsChainTransitive`, `SetValuedIsChainMixing`,
  `SetValuedIsWeaklyMixing`, `SetValuedIsTopologicallyMixing`).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2607_17325

open Filter PaperLib Set Topology
open scoped ENNReal

/-! ### Regularity, closed graph, and iterates of set-valued maps -/

section SetValuedMaps

/-- A set-valued map `F : X → Set X` takes values in the hyperspace `2^X` of nonempty closed
subsets of `X`. -/
def IsNonemptyClosedValued {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop :=
  ∀ x : X, (F x).Nonempty ∧ IsClosed (F x)

lemma isNonemptyClosedValued_def {X : Type*} [TopologicalSpace X] (F : X → Set X) :
    IsNonemptyClosedValued F = ∀ x : X, (F x).Nonempty ∧ IsClosed (F x) := rfl

@[simp]
lemma isNonemptyClosedValued_iff {X : Type*} [TopologicalSpace X] {F : X → Set X} :
    IsNonemptyClosedValued F ↔ ∀ x : X, (F x).Nonempty ∧ IsClosed (F x) := Iff.rfl

/-- Closedness of the graph `{(x, y) | y ∈ F x}` of a set-valued map `F : X → Set Y`. -/
def HasClosedGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) : Prop :=
  IsClosed {p : X × Y | p.2 ∈ F p.1}

lemma hasClosedGraph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) :
    HasClosedGraph F = IsClosed {p : X × Y | p.2 ∈ F p.1} := rfl

@[simp]
lemma hasClosedGraph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} :
    HasClosedGraph F ↔ IsClosed {p : X × Y | p.2 ∈ F p.1} := Iff.rfl

/-- An upper hemicontinuous closed-valued map into a regular space has a closed graph. -/
theorem hasClosedGraph_of_upperHemicontinuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {F : X → Set Y}
    (hF : UpperHemicontinuous F) (hcl : ∀ x : X, IsClosed (F x)) :
    HasClosedGraph F := by
  rw [hasClosedGraph_iff, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hy
  simp only [mem_compl_iff, mem_ofPred_eq] at hy
  obtain ⟨s, hs, t, ht, hst⟩ :=
    Filter.disjoint_iff.mp (RegularSpace.regular (hcl x) hy)
  obtain ⟨U, hU, hFxU, hUs⟩ := mem_nhdsSet_iff_exists.mp hs
  obtain ⟨V, hVt, hV, hyV⟩ := mem_nhds_iff.mp ht
  have hUV : Disjoint U V := hst.mono hUs hVt
  have hW : IsOpen {x' : X | F x' ⊆ U} := by
    rw [isOpen_iff_mem_nhds]
    intro x' hx'
    exact (upperHemicontinuous_iff_forall_isOpen.mp hF) x' U hU hx'
  refine Filter.mem_of_superset ((hW.prod hV).mem_nhds ⟨hFxU, hyV⟩) ?_
  rintro ⟨x', y'⟩ ⟨hx'U, hy'V⟩ hy'F
  exact Set.disjoint_left.mp hUV (hx'U hy'F) hy'V

/-- A map into a compact space with a closed graph is upper hemicontinuous. -/
theorem upperHemicontinuous_of_hasClosedGraph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {F : X → Set Y}
    (hG : HasClosedGraph F) : UpperHemicontinuous F := by
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  intro K hK
  have heq : (F ⁻¹' Iic Kᶜ)ᶜ = Prod.fst '' ({p : X × Y | p.2 ∈ F p.1} ∩ (Set.univ ×ˢ K)) := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_Iic, subset_compl_iff_disjoint_right,
      Set.not_disjoint_iff, mem_image, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and,
      Prod.exists, exists_and_right, exists_eq_right]
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hK))

/-- Each value `F x` of a closed-graph set-valued map is closed. -/
lemma HasClosedGraph.isClosed_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} (hG : HasClosedGraph F) (x : X) : IsClosed (F x) :=
  hG.preimage (continuous_const.prodMk continuous_id)

/-- Sequential/filter closed-graph property. -/
lemma HasClosedGraph.mem_of_tendsto {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} (hG : HasClosedGraph F) {l : Filter ι} [l.NeBot] {u : ι → X} {v : ι → Y}
    {x : X} {y : Y} (hu : Filter.Tendsto u l (𝓝 x)) (hv : Filter.Tendsto v l (𝓝 y))
    (hmem : ∀ i, v i ∈ F (u i)) : y ∈ F x :=
  IsClosed.mem_of_tendsto (s := {p : X × Y | p.2 ∈ F p.1}) hG
    (hu.prodMk_nhds hv) (Eventually.of_forall hmem)

/-- Pointwise metric upper hemicontinuity: if `F` is upper hemicontinuous at `x`, then for every
`ε > 0` there exists `δ > 0` such that `dist t x < δ` implies `Metric.infDist w (F x) < ε`
for all `w ∈ F t`. -/
theorem upperHemicontinuousAt_exists_dist_lt {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hF : UpperHemicontinuous F) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : X, dist t x < δ → ∀ w ∈ F t, Metric.infDist w (F x) < ε := by
  have hopen : IsOpen {w : X | Metric.infDist w (F x) < ε} :=
    isOpen_lt (Metric.continuous_infDist_pt (F x)) continuous_const
  have hsub : F x ⊆ {w : X | Metric.infDist w (F x) < ε} := fun w hw ↦ by
    simpa [Metric.infDist_zero_of_mem hw] using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((upperHemicontinuous_iff_forall_isOpen.mp hF) x _ hopen hsub)
  exact ⟨δ, hδ, fun t ht w hw ↦ hball ht hw⟩

/-- Forward `n`-th iterate `F^n : X → Set X` of a set-valued map `F`. -/
def setValuedIter {X : Type*} (F : X → Set X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => ⋃ y ∈ setValuedIter F n x, F y

@[simp]
lemma setValuedIter_zero {X : Type*} (F : X → Set X) (x : X) :
    setValuedIter F 0 x = {x} := rfl

@[simp]
lemma setValuedIter_succ {X : Type*} (F : X → Set X) (n : ℕ) (x : X) :
    setValuedIter F (n + 1) x = ⋃ y ∈ setValuedIter F n x, F y := rfl

lemma setValuedIter_one {X : Type*} (F : X → Set X) (x : X) :
    setValuedIter F 1 x = F x := by
  simp

lemma mem_setValuedIter_succ_iff {X : Type*} {F : X → Set X} {n : ℕ} {x z : X} :
    z ∈ setValuedIter F (n + 1) x ↔ ∃ y ∈ setValuedIter F n x, z ∈ F y := by
  simp

/-- Membership `y ∈ F^n(x)` is equivalent to the existence of a finite orbit segment of length
`n + 1` from `x` to `y`. -/
lemma mem_setValuedIter_iff_exists_chain {X : Type*} {F : X → Set X} {n : ℕ} {x y : X} :
    y ∈ setValuedIter F n x ↔
      ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ ∀ i < n, z (i + 1) ∈ F (z i) := by
  induction n generalizing y with
  | zero =>
    simp only [setValuedIter_zero, mem_singleton_iff, not_lt_zero, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨fun hy ↦ ⟨fun _ ↦ x, rfl, hy.symm⟩, ?_⟩
    rintro ⟨z, hz0, hzn⟩
    exact hzn.symm.trans hz0
  | succ n ih =>
    rw [mem_setValuedIter_succ_iff]
    constructor
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨z, hz0, hzn, hz⟩ := ih.mp hw
      refine ⟨fun i ↦ if i ≤ n then z i else y, ?_, ?_, fun i hi ↦ ?_⟩
      · simp [hz0]
      · simp
      · dsimp only
        by_cases hin : i < n
        · rw [ite_eq_left (Nat.le_of_lt hin), ite_eq_left (Nat.succ_le_of_lt hin)]
          exact hz i hin
        · have hieq : i = n := by omega
          subst hieq
          simp [hzn, hyw]
    · rintro ⟨z, hz0, hzn, hz⟩
      refine ⟨z n, ih.mpr ⟨z, hz0, rfl, fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)⟩, ?_⟩
      simpa [hzn] using hz n (Nat.lt_succ_self n)

/-- Image `F^n(U) = ⋃_{x ∈ U} F^n(x)` of a subset `U ⊆ X` under the `n`-th iterate of `F`. -/
def setValuedImageIter {X : Type*} (F : X → Set X) (n : ℕ) (U : Set X) : Set X :=
  ⋃ x ∈ U, setValuedIter F n x

lemma mem_setValuedImageIter_iff {X : Type*} {F : X → Set X} {n : ℕ} {U : Set X} {y : X} :
    y ∈ setValuedImageIter F n U ↔ ∃ x ∈ U, y ∈ setValuedIter F n x := by
  simp [setValuedImageIter]

/-- If `X` is compact Hausdorff and `F` has closed graph, then every iterate `F^n` has closed
graph. -/
theorem hasClosedGraph_setValuedIter {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {F : X → Set X} (hG : HasClosedGraph F) (n : ℕ) :
    HasClosedGraph (setValuedIter F n) := by
  induction n with
  | zero =>
    rw [hasClosedGraph_iff]
    have heq : {p : X × X | p.2 ∈ setValuedIter F 0 p.1} = {p : X × X | p.1 = p.2} := by
      ext p; simp [eq_comm]
    rw [heq]
    exact isClosed_eq continuous_fst continuous_snd
  | succ n ih =>
    rw [hasClosedGraph_iff]
    let e : (X × X) × X ≃ₜ X × (X × X) :=
      { toFun := fun q ↦ (q.1.2, (q.1.1, q.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let π : (X × X) × X → X × X := fun q ↦ (q.1.1, q.2)
    have hπ : IsClosedMap π := by
      have hcomp : π = Prod.snd ∘ e := rfl
      rw [hcomp]
      exact isClosedMap_snd_of_compactSpace.comp e.isClosedMap
    let S : Set ((X × X) × X) :=
      {q | q.1.2 ∈ setValuedIter F n q.1.1} ∩ {q | q.2 ∈ F q.1.2}
    have hS : IsClosed S := by
      refine IsClosed.inter ?_ ?_
      · exact ih.preimage continuous_fst
      · exact hG.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have himg : π '' S = {p : X × X | p.2 ∈ setValuedIter F (n + 1) p.1} := by
      ext ⟨x, z⟩
      simp only [mem_image, S, mem_inter_iff, mem_ofPred_eq, π, Prod.exists, Prod.mk.injEq,
        mem_setValuedIter_succ_iff]
      constructor
      · rintro ⟨a, y, c, ⟨hy, hz⟩, rfl, rfl⟩
        exact ⟨y, hy, hz⟩
      · rintro ⟨y, hy, hz⟩
        exact ⟨x, y, z, ⟨hy, hz⟩, rfl, rfl⟩
    rw [← himg]
    exact hπ S hS

/-- Iterates of a closed-graph nonempty-valued map on a compact Hausdorff space are again
nonempty-closed-valued. -/
theorem isNonemptyClosedValued_setValuedIter {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {F : X → Set X} (hG : HasClosedGraph F) (hne : ∀ x : X, (F x).Nonempty)
    (n : ℕ) :
    IsNonemptyClosedValued (setValuedIter F n) := by
  intro x
  refine ⟨?_, (hasClosedGraph_setValuedIter hG n).isClosed_apply x⟩
  induction n with
  | zero => exact ⟨x, mem_singleton x⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := hne y
    exact ⟨z, mem_setValuedIter_succ_iff.mpr ⟨y, hy, hz⟩⟩

/-- Inverse set-valued map `\underleftarrow{F}(x) = {y ∈ X | x ∈ F(y)}`. -/
def invSetValued {X : Type*} (F : X → Set X) (x : X) : Set X :=
  {y : X | x ∈ F y}

@[simp]
lemma mem_invSetValued_iff {X : Type*} {F : X → Set X} {x y : X} :
    y ∈ invSetValued F x ↔ x ∈ F y := Iff.rfl

@[simp]
lemma invSetValued_invSetValued {X : Type*} (F : X → Set X) :
    invSetValued (invSetValued F) = F := by
  ext x y; rfl

lemma invSetValued_nonempty_iff_surjective {X : Type*} {F : X → Set X} :
    (∀ x : X, (invSetValued F x).Nonempty) ↔ ∀ x : X, ∃ y : X, x ∈ F y := Iff.rfl

theorem hasClosedGraph_invSetValued {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hG : HasClosedGraph F) : HasClosedGraph (invSetValued F) := by
  rw [hasClosedGraph_iff]
  have heq : {p : X × X | p.2 ∈ invSetValued F p.1} = Prod.swap ⁻¹' {p : X × X | p.2 ∈ F p.1} := by
    ext p; rfl
  rw [heq]
  exact hG.preimage continuous_swap

theorem upperHemicontinuous_invSetValued {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → Set X} (hG : HasClosedGraph F) : UpperHemicontinuous (invSetValued F) :=
  upperHemicontinuous_of_hasClosedGraph (hasClosedGraph_invSetValued hG)

theorem isNonemptyClosedValued_invSetValued {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hG : HasClosedGraph F) (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) :
    IsNonemptyClosedValued (invSetValued F) := fun x ↦
  ⟨hsurj x, (hasClosedGraph_invSetValued hG).isClosed_apply x⟩

/-- Duality between iterates of `F` and iterates of `\underleftarrow{F}`:
`x ∈ (\underleftarrow{F})^n(y) ↔ y ∈ F^n(x)`. -/
theorem mem_setValuedIter_invSetValued_iff {X : Type*} {F : X → Set X} {n : ℕ} {x y : X} :
    x ∈ setValuedIter (invSetValued F) n y ↔ y ∈ setValuedIter F n x := by
  rw [mem_setValuedIter_iff_exists_chain, mem_setValuedIter_iff_exists_chain]
  constructor
  · rintro ⟨z, hz0, hzn, hz⟩
    refine ⟨fun i ↦ z (n - i), by simp [hzn], by simp [hz0], fun i hi ↦ ?_⟩
    have h1 : n - (i + 1) < n := by omega
    have h2 : n - (i + 1) + 1 = n - i := by omega
    simpa [h2] using hz (n - (i + 1)) h1
  · rintro ⟨z, hz0, hzn, hz⟩
    refine ⟨fun i ↦ z (n - i), by simp [hzn], by simp [hz0], fun i hi ↦ ?_⟩
    have h1 : n - (i + 1) < n := by omega
    have h2 : n - (i + 1) + 1 = n - i := by omega
    simpa [h2] using hz (n - (i + 1)) h1

end SetValuedMaps

/-! ### Generalized (Mahavier) inverse limit space and shift -/

section MahavierInverseLimit

/-- Generalized (Mahavier) inverse limit
`\underleftarrow{\lim} F = {(x_i) ∈ X^ℕ | x_i ∈ F(x_{i+1})}` induced by `F : X → Set X`. -/
@[ext]
structure MahavierLimit {X : Type*} (F : X → Set X) where
  /-- Coordinate sequence `(x_0, x_1, ...)` in `X^ℕ`. -/
  seq : ℕ → X
  /-- Bonding condition `x_i ∈ F(x_{i+1})` for every `i : ℕ`. -/
  mem : ∀ i : ℕ, seq i ∈ F (seq (i + 1))

/-- Left shift map `σ(x_0, x_1, ...) = (x_1, x_2, ...)` on `MahavierLimit F`. -/
def mahavierShift {X : Type*} {F : X → Set X} (x : MahavierLimit F) : MahavierLimit F where
  seq := fun i ↦ x.seq (i + 1)
  mem := fun i ↦ x.mem (i + 1)

@[simp]
lemma mahavierShift_seq {X : Type*} {F : X → Set X} (x : MahavierLimit F) (i : ℕ) :
    (mahavierShift x).seq i = x.seq (i + 1) := rfl

@[simp]
lemma mahavierShift_iterate_seq {X : Type*} {F : X → Set X} (n : ℕ) (x : MahavierLimit F)
    (i : ℕ) :
    ((mahavierShift (F := F))^[n] x).seq i = x.seq (i + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, mahavierShift_seq]
    congr 1

/-- Every point `x₀ : X` extends to an element of `MahavierLimit F` starting at `x₀` whenever
`F` is surjective (`∀ x, ∃ y, x ∈ F y`). -/
theorem exists_mahavierLimit_seq_zero {X : Type*} {F : X → Set X}
    (hsurj : ∀ x : X, ∃ y : X, x ∈ F y) (x₀ : X) :
    ∃ x : MahavierLimit F, x.seq 0 = x₀ := by
  choose g hg using hsurj
  let u : ℕ → X := Nat.rec x₀ (fun _ prev ↦ g prev)
  refine ⟨⟨u, fun i ↦ hg (u i)⟩, rfl⟩

/-- Whenever every value `F x` is nonempty, `mahavierShift` is surjective on `MahavierLimit F`. -/
theorem surjective_mahavierShift {X : Type*} {F : X → Set X}
    (hne : ∀ x : X, (F x).Nonempty) :
    Function.Surjective (mahavierShift (F := F)) := by
  intro y
  obtain ⟨z₀, hz₀⟩ := hne (y.seq 0)
  refine ⟨⟨fun | 0 => z₀ | i + 1 => y.seq i, fun i ↦ ?_⟩, ?_⟩
  · cases i with
    | zero => exact hz₀
    | succ i => exact y.mem i
  · ext i
    rfl

/-- Discounted sup-metric `ρ(x, y) = sup_{i ∈ ℕ} d(x_i, y_i) / (i + 1)` on `MahavierLimit F`. -/
noncomputable def mahavierDist {X : Type*} [PseudoMetricSpace X] {F : X → Set X}
    (x y : MahavierLimit F) : ℝ :=
  ⨆ i : ℕ, dist (x.seq i) (y.seq i) / ((i : ℝ) + 1)

section MetricMahavier

variable {X : Type*} [MetricSpace X] {F : X → Set X}

private lemma mahavierDist_bddAbove [CompactSpace X] (x y : MahavierLimit F) :
    BddAbove (Set.range fun i : ℕ ↦ dist (x.seq i) (y.seq i) / ((i : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.isBounded.subset_closedBall (x.seq 0)
  refine ⟨2 * max C 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 : dist (x.seq i) (y.seq i) ≤ 2 * max C 0 := by
    have hx := Metric.mem_closedBall.mp (hC (mem_univ (x.seq i)))
    have hy := Metric.mem_closedBall.mp (hC (mem_univ (y.seq i)))
    linarith [dist_triangle_right (x.seq i) (y.seq i) (x.seq 0), le_max_left C 0]
  have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  exact (div_le_self (by positivity) hi).trans h1

lemma mahavierDist_term_le [CompactSpace X] (x y : MahavierLimit F) (i : ℕ) :
    dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) ≤ mahavierDist x y :=
  le_ciSup (mahavierDist_bddAbove x y) i

lemma mahavierDist_nonneg [CompactSpace X] (x y : MahavierLimit F) : 0 ≤ mahavierDist x y :=
  le_trans (by positivity) (mahavierDist_term_le x y 0)

lemma mahavierDist_self (x : MahavierLimit F) : mahavierDist x x = 0 := by
  apply le_antisymm _ (by simp [mahavierDist])
  exact ciSup_le fun i ↦ by simp

lemma mahavierDist_comm (x y : MahavierLimit F) : mahavierDist x y = mahavierDist y x := by
  simp only [mahavierDist, dist_comm]

lemma mahavierDist_triangle [CompactSpace X] (x y z : MahavierLimit F) :
    mahavierDist x z ≤ mahavierDist x y + mahavierDist y z := by
  refine ciSup_le fun i ↦ ?_
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  calc dist (x.seq i) (z.seq i) / ((i : ℝ) + 1)
      ≤ (dist (x.seq i) (y.seq i) + dist (y.seq i) (z.seq i)) / ((i : ℝ) + 1) :=
        div_le_div_of_nonneg_right (dist_triangle _ _ _) hi.le
    _ = dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) +
        dist (y.seq i) (z.seq i) / ((i : ℝ) + 1) := add_div _ _ _
    _ ≤ mahavierDist x y + mahavierDist y z :=
        add_le_add (mahavierDist_term_le x y i) (mahavierDist_term_le y z i)

lemma eq_of_mahavierDist_eq_zero [CompactSpace X] {x y : MahavierLimit F}
    (h : mahavierDist x y = 0) : x = y := by
  ext i
  have hle : dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) ≤ 0 := h ▸ mahavierDist_term_le x y i
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h0 : dist (x.seq i) (y.seq i) ≤ 0 := by
    have := (div_le_iff₀ hpos).mp hle
    linarith
  exact dist_le_zero.mp h0

noncomputable instance instMetricSpaceMahavierLimit [CompactSpace X] :
    MetricSpace (MahavierLimit F) where
  dist := mahavierDist
  dist_self := mahavierDist_self
  dist_comm := mahavierDist_comm
  dist_triangle := mahavierDist_triangle
  edist_dist x y := rfl
  eq_of_dist_eq_zero := eq_of_mahavierDist_eq_zero

lemma dist_mahavierLimit_def [CompactSpace X] (x y : MahavierLimit F) :
    dist x y = ⨆ i : ℕ, dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) := rfl

lemma dist_seq_div_le_dist [CompactSpace X] (x y : MahavierLimit F) (i : ℕ) :
    dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) ≤ dist x y :=
  mahavierDist_term_le x y i

lemma dist_seq_zero_le_dist [CompactSpace X] (x y : MahavierLimit F) :
    dist (x.seq 0) (y.seq 0) ≤ dist x y := by
  simpa using dist_seq_div_le_dist x y 0

/-- When `diam(X) ≤ 1`, the `i`-th coordinate contribution to `dist x y` is at most
`1 / (i + 1)`. -/
lemma dist_seq_div_le_inv_of_diam_le_one [CompactSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    (x y : MahavierLimit F) (i : ℕ) :
    dist (x.seq i) (y.seq i) / ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
  have hd : dist (x.seq i) (y.seq i) ≤ 1 :=
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans hdiam
  exact div_le_div_of_nonneg_right hd (by positivity)

/-- If `diam(X) ≤ 1`, `1 / (M + 2) < ε`, and `dist (x.seq j) (y.seq j) / (j + 1) < ε` for all
`j ≤ M`, then `dist x y < ε`. -/
lemma dist_mahavierLimit_lt_of_bound [CompactSpace X]
    (hdiam : Metric.diam (Set.univ : Set X) ≤ 1)
    {x y : MahavierLimit F} {ε : ℝ} {M : ℕ} (hM : 1 / ((M : ℝ) + 2) < ε)
    (hfin : ∀ j ≤ M, dist (x.seq j) (y.seq j) / ((j : ℝ) + 1) < ε) :
    dist x y < ε := by
  let S := Finset.Iic M
  have hS : S.Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
  let m : ℝ := S.sup' hS (fun j ↦ dist (x.seq j) (y.seq j) / ((j : ℝ) + 1))
  have hm_lt : m < ε := by
    simp only [m, Finset.sup'_lt_iff]
    intro j hj
    exact hfin j (Finset.mem_Iic.mp hj)
  have hub : dist x y ≤ max m (1 / ((M : ℝ) + 2)) := by
    refine ciSup_le fun j ↦ ?_
    by_cases hj : j ≤ M
    · refine le_max_of_le_left ?_
      exact Finset.le_sup' (fun k ↦ dist (x.seq k) (y.seq k) / ((k : ℝ) + 1))
        (Finset.mem_Iic.mpr hj)
    · refine le_max_of_le_right ?_
      have hge : (M : ℝ) + 2 ≤ (j : ℝ) + 1 := by
        exact_mod_cast (show M + 2 ≤ j + 1 by omega)
      calc dist (x.seq j) (y.seq j) / ((j : ℝ) + 1)
          ≤ 1 / ((j : ℝ) + 1) := dist_seq_div_le_inv_of_diam_le_one hdiam x y j
        _ ≤ 1 / ((M : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) hge
  exact lt_of_le_of_lt hub (max_lt hm_lt hM)

/-- Cylinder sets `{x : MahavierLimit F | x.seq 0 ∈ U}` are open when `U` is open in `X`. -/
lemma isOpen_mahavierLimit_seq_zero [CompactSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen {x : MahavierLimit F | x.seq 0 ∈ U} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (x.seq 0) hx
  refine ⟨r, hr, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  exact lt_of_le_of_lt (dist_seq_zero_le_dist y x) hy

/-- The left shift `mahavierShift` on `MahavierLimit F` is 2-Lipschitz, hence continuous. -/
theorem continuous_mahavierShift [CompactSpace X] :
    Continuous (mahavierShift (F := F)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  have hle : dist (mahavierShift x) (mahavierShift y) ≤ 2 * dist x y := by
    refine ciSup_le fun i ↦ ?_
    rw [mahavierShift_seq, mahavierShift_seq]
    have hterm : dist (x.seq (i + 1)) (y.seq (i + 1)) / ((i : ℝ) + 2) ≤ dist x y := by
      have hdiv := dist_seq_div_le_dist x y (i + 1)
      have heq : (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 := by
        push_cast
        ring
      rwa [heq] at hdiv
    have hhi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hhi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hratio : ((i : ℝ) + 2) / ((i : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hhi]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    calc dist (x.seq (i + 1)) (y.seq (i + 1)) / ((i : ℝ) + 1)
        = (((i : ℝ) + 2) / ((i : ℝ) + 1)) *
            (dist (x.seq (i + 1)) (y.seq (i + 1)) / ((i : ℝ) + 2)) := by
          field_simp [hhi.ne', hhi2.ne']
      _ ≤ 2 * dist x y := mul_le_mul hratio hterm (by positivity) (by norm_num)
  rw [dist_comm] at hy
  rw [dist_comm (mahavierShift y)]
  linarith

end MetricMahavier

end MahavierInverseLimit

/-! ### Dynamical definitions for set-valued maps and shifts -/

section DynamicalDefinitions

/-- An infinite orbit `(z_i)_{i=0}^∞` of a set-valued map `F`: `z_{i+1} ∈ F(z_i)` for all `i`. -/
def IsSetValuedOrbit {X : Type*} (F : X → Set X) (z : ℕ → X) : Prop :=
  ∀ i : ℕ, z (i + 1) ∈ F (z i)

/-- A finite orbit segment `(z_0, ..., z_k)` of `F` of length `k + 1`. -/
def IsSetValuedFiniteOrbit {X : Type*} (F : X → Set X) (k : ℕ) (z : ℕ → X) : Prop :=
  ∀ i < k, z (i + 1) ∈ F (z i)

/-- A `δ`-pseudo-orbit `(x_i)_{i=0}^∞` of `F`: `d(F(x_i), x_{i+1}) < δ` for all `i : ℕ`. -/
def IsSetValuedDeltaPseudoOrbit {X : Type*} [PseudoMetricSpace X] (F : X → Set X) (δ : ℝ)
    (x : ℕ → X) : Prop :=
  ∀ i : ℕ, Metric.infDist (x (i + 1)) (F (x i)) < δ

/-- A finite `δ`-chain `(x_0, ..., x_k)` of `F` of length `k + 1` (`k` steps). -/
def IsSetValuedDeltaChain {X : Type*} [PseudoMetricSpace X] (F : X → Set X) (δ : ℝ) (k : ℕ)
    (x : ℕ → X) : Prop :=
  ∀ i < k, Metric.infDist (x (i + 1)) (F (x i)) < δ

/-- Shadowing property for a set-valued map `F`: for every `ε > 0` there exists `δ > 0` such that
every `δ`-pseudo-orbit `(x_i)` is `ε`-shadowed by an orbit `(z_i)` of `F`. -/
def SetValuedHasShadowing {X : Type*} [PseudoMetricSpace X] (F : X → Set X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsSetValuedDeltaPseudoOrbit F δ x →
    ∃ z : ℕ → X, IsSetValuedOrbit F z ∧ ∀ i : ℕ, dist (z i) (x i) < ε

/-- Topological transitivity of a set-valued map `F`: for any nonempty open `U, V ⊆ X`, there exists
`n : ℕ` with `F^n(U) ∩ V ≠ ∅`. -/
def SetValuedIsTopologicallyTransitive {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, (setValuedImageIter F n U ∩ V).Nonempty

/-- Chain transitivity of a set-valued map `F`: for any `x, y ∈ X` and `δ > 0`, there is a
`δ`-chain of `F` from `x` to `y` of `k ≥ 1` steps. -/
def SetValuedIsChainTransitive {X : Type*} [PseudoMetricSpace X] (F : X → Set X) : Prop :=
  ∀ x y : X, ∀ δ > 0, ∃ k ≥ 1, ∃ z : ℕ → X, z 0 = x ∧ z k = y ∧ IsSetValuedDeltaChain F δ k z

/-- Chain mixing of a set-valued map `F`: for any `x, y ∈ X` and `δ > 0`, there exists `N : ℕ`
such that for all `n ≥ N` (`n ≥ 1`), there is a `δ`-chain of `F` from `x` to `y` of `n` steps. -/
def SetValuedIsChainMixing {X : Type*} [PseudoMetricSpace X] (F : X → Set X) : Prop :=
  ∀ x y : X, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
    ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ IsSetValuedDeltaChain F δ n z

/-- Weak mixing of a set-valued map `F`: for any nonempty open `U, V ⊆ X`, `N_F(U, V)` contains
arbitrarily long runs `{s_i, s_i + 1, ..., s_i + i}` for a strictly increasing `s : ℕ → ℕ`. -/
def SetValuedIsWeaklyMixing {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ≥ 1, ∀ j ≤ i, (setValuedImageIter F (s i + j) U ∩ V).Nonempty

/-- Topological mixing of a set-valued map `F`: for any nonempty open `U, V ⊆ X`, there exists
`M : ℕ` such that `F^n(U) ∩ V ≠ ∅` for all `n ≥ M`. -/
def SetValuedIsTopologicallyMixing {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ M : ℕ, ∀ n ≥ M, (setValuedImageIter F n U ∩ V).Nonempty

/-- Total transitivity of a set-valued map `F`: for every `k ≥ 1`, `F^k` is topologically
transitive. -/
def SetValuedIsTotallyTransitive {X : Type*} [TopologicalSpace X] (F : X → Set X) : Prop :=
  ∀ k ≥ 1, SetValuedIsTopologicallyTransitive (setValuedIter F k)

/-- Specification property of a set-valued map `F`: for every `ε > 0`, there exists a gap `M : ℕ`
such that any finite family of orbit segments `(x_j)` indexed on `[a_j, b_j]` with
`b_j + M ≤ a_{j+1}` is `ε`-shadowed by a single orbit `z` of `F`. -/
def SetValuedHasSpecification {X : Type*} [PseudoMetricSpace X] (F : X → Set X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → ℕ → X),
    (∀ j : Fin k, IsSetValuedOrbit F (x j)) →
    ∀ (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
    (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
    ∃ z : ℕ → X, IsSetValuedOrbit F z ∧
      ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j → dist (z i) (x j (i - a j)) < ε

/-- Weak mixing for a single-valued map `f : X → X` via arbitrarily long runs in `N(U, V)`. -/
def IsWeaklyMixingSeq {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ≥ 1, ∀ j ≤ i, (f^[s i + j] '' U ∩ V).Nonempty

/-- Chain transitivity for a single-valued map `f : X → X`. -/
def IsChainTransitive {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, ∀ δ > 0, ∃ k ≥ 1, ∃ z : ℕ → X,
    z 0 = x ∧ z k = y ∧ ∀ i < k, dist (f (z i)) (z (i + 1)) < δ

lemma isChainTransitive_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsChainTransitive f =
      (∀ x y : X, ∀ δ > 0, ∃ k ≥ 1, ∃ z : ℕ → X,
        z 0 = x ∧ z k = y ∧ ∀ i < k, dist (f (z i)) (z (i + 1)) < δ) := rfl

@[simp]
lemma isChainTransitive_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsChainTransitive f ↔
      ∀ x y : X, ∀ δ > 0, ∃ k ≥ 1, ∃ z : ℕ → X,
        z 0 = x ∧ z k = y ∧ ∀ i < k, dist (f (z i)) (z (i + 1)) < δ := Iff.rfl

/-- Pointwise strict-step chain mixing for a single-valued map `f : X → X`: for any `x, y ∈ X`
and `δ > 0`, there exists `N : ℕ` such that for all `n ≥ N` (`1 ≤ n`), there is a `δ`-chain of
`f` from `x` to `y` of `n` steps. -/
def IsChainMixing {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
    ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ ∀ i < n, dist (f (z i)) (z (i + 1)) < δ

lemma isChainMixing_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsChainMixing f =
      (∀ x y : X, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
        ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ ∀ i < n, dist (f (z i)) (z (i + 1)) < δ) := rfl

@[simp]
lemma isChainMixing_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsChainMixing f ↔
      ∀ x y : X, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
        ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ ∀ i < n, dist (f (z i)) (z (i + 1)) < δ := Iff.rfl

/-- Uniform non-strict chain mixing (`Dynamics.IsChainMixing`) implies pointwise strict-step chain
mixing (`IsChainMixing`). -/
theorem isChainMixing_of_dynamics_isChainMixing {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Dynamics.IsChainMixing f) : IsChainMixing f := by
  intro x y δ hδ
  obtain ⟨M, _, hchain⟩ := (Dynamics.isChainMixing_iff.mp hf) (δ / 2) (half_pos hδ)
  refine ⟨M, fun n hn _ ↦ ?_⟩
  obtain ⟨z, hz0, hzn, hz⟩ := hchain x y n hn
  exact ⟨z, hz0, hzn, fun i hi ↦
    lt_of_le_of_lt ((Dynamics.isFiniteDeltaChain_iff.mp hz) i hi) (half_lt_self hδ)⟩

/-- Triangle inequality for `Metric.infDist` onto a nonempty set. -/
lemma infDist_le_dist_add_infDist {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : s.Nonempty) (x y : X) :
    Metric.infDist x s ≤ dist x y + Metric.infDist y s := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff hs).mp (lt_add_of_pos_right _ hε)
  calc Metric.infDist x s
      ≤ dist x z := Metric.infDist_le_dist_of_mem hz
    _ ≤ dist x y + dist y z := dist_triangle x y z
    _ < dist x y + (Metric.infDist y s + ε) := add_lt_add_right hyz _
    _ = dist x y + Metric.infDist y s + ε := (add_assoc _ _ _).symm

/-- Concatenating two finite `δ`-chains `w₁` (`m₁` steps) and `w₂` (`m₂` steps) with shared
junction `w₁ m₁ = w₂ 0` produces a `δ`-chain of `m₁ + m₂` steps. -/
lemma IsSetValuedDeltaChain.append {X : Type*} [PseudoMetricSpace X] {F : X → Set X} {δ : ℝ}
    {m₁ m₂ : ℕ} {w₁ w₂ : ℕ → X} (h₁ : IsSetValuedDeltaChain F δ m₁ w₁)
    (h₂ : IsSetValuedDeltaChain F δ m₂ w₂) (hjoin : w₁ m₁ = w₂ 0) :
    let w : ℕ → X := fun i ↦ if i ≤ m₁ then w₁ i else w₂ (i - m₁)
    w 0 = w₁ 0 ∧ w (m₁ + m₂) = w₂ m₂ ∧ IsSetValuedDeltaChain F δ (m₁ + m₂) w := by
  intro w
  refine ⟨ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.zero_le m₁))), ?_, fun i hi ↦ ?_⟩
  · by_cases hm₂ : m₂ = 0
    · subst hm₂
      simp [w, hjoin]
    · have hnot : ¬ m₁ + m₂ ≤ m₁ := by omega
      simp [w, hnot]
  · by_cases hi1 : i < m₁
    · have hwi : w i = w₁ i := ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi1.le))
      have hwi1 : w (i + 1) = w₁ (i + 1) :=
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.succ_le_of_lt hi1)))
      rw [hwi, hwi1]
      exact h₁ i hi1
    · have hwi : w i = w₂ (i - m₁) := by
        by_cases heq : i = m₁
        · subst heq
          have hif : w i = w₁ i := ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))
          simp [hif, hjoin]
        · exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
      have hwi1 : w (i + 1) = w₂ ((i - m₁) + 1) := by
        have hif : w (i + 1) = w₂ (i + 1 - m₁) :=
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
        rw [hif, show i + 1 - m₁ = (i - m₁) + 1 by omega]
      rw [hwi, hwi1]
      exact h₂ (i - m₁) (by omega)

private lemma mod_eq_zero_of_add_mod {x y a : ℕ} (hx : x < a) (hy : y < a)
    (h : (x + y) % a = x) : y = 0 := by
  by_cases hlt : x + y < a
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hsub : x + y - a < a := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h
    omega

/-- Frobenius/Schur coin lemma: if `S ⊆ ℕ` is closed under addition and contains two positive
coprime integers `a, b` with `1 ≤ a`, then every integer `n ≥ a * b` belongs to `S`. -/
lemma exists_forall_ge_mem_of_coprime {S : Set ℕ}
    (hadd : ∀ {u v : ℕ}, u ∈ S → v ∈ S → u + v ∈ S)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (ha1 : 1 ≤ a)
    (hcop : Nat.Coprime a b) :
    ∀ n ≥ a * b, n ∈ S := by
  have hmul_a : ∀ k : ℕ, 1 ≤ k → k * a ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using ha
      · rw [Nat.succ_mul]
        exact hadd (ih hkpos) ha
  have hmul_b : ∀ k : ℕ, 1 ≤ k → k * b ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hb
      · rw [Nat.succ_mul]
        exact hadd (ih hkpos) hb
  intro n hn
  have hmod_ex : ∃ r < a, (r * b) % a = n % a := by
    let f : ℕ → ℕ := fun i ↦ (i * b) % a
    have hinj : Set.InjOn f (Finset.range a) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hmod0 : ((i₂ - i₁) * b) % a = 0 := by
          have hsub : i₂ * b = i₁ * b + (i₂ - i₁) * b := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hlt.le]
          dsimp only [f] at heq
          have haddm : (i₁ * b + (i₂ - i₁) * b) % a =
              ((i₁ * b) % a + ((i₂ - i₁) * b) % a) % a := Nat.add_mod _ _ _
          rw [← hsub, ← heq] at haddm
          exact mod_eq_zero_of_add_mod (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
            haddm.symm
        have hdvd : a ∣ (i₂ - i₁) * b := Nat.dvd_of_mod_eq_zero hmod0
        have hdvd' : a ∣ i₂ - i₁ := hcop.dvd_of_dvd_mul_right hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd'
        omega
      · rfl
      · have hmod0 : ((i₁ - i₂) * b) % a = 0 := by
          have hsub : i₁ * b = i₂ * b + (i₁ - i₂) * b := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hgt.le]
          dsimp only [f] at heq
          have haddm : (i₂ * b + (i₁ - i₂) * b) % a =
              ((i₂ * b) % a + ((i₁ - i₂) * b) % a) % a := Nat.add_mod _ _ _
          rw [← hsub, heq] at haddm
          exact mod_eq_zero_of_add_mod (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
            haddm.symm
        have hdvd : a ∣ (i₁ - i₂) * b := Nat.dvd_of_mod_eq_zero hmod0
        have hdvd' : a ∣ i₁ - i₂ := hcop.dvd_of_dvd_mul_right hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd'
        omega
    have hsub : Finset.image f (Finset.range a) ⊆ Finset.range a := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hcard : (Finset.range a).card ≤ (Finset.image f (Finset.range a)).card := by
      rw [Finset.card_image_of_injOn hinj]
    have himg : Finset.image f (Finset.range a) = Finset.range a :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hn_mem : n % a ∈ Finset.image f (Finset.range a) := by
      rw [himg]
      exact Finset.mem_range.mpr (Nat.mod_lt n (by omega))
    obtain ⟨r, hr, hfr⟩ := Finset.mem_image.mp hn_mem
    exact ⟨r, Finset.mem_range.mp hr, hfr⟩
  obtain ⟨r, hra, hrmod⟩ := hmod_ex
  let r' : ℕ := if r = 0 then a else r
  have hr'1 : 1 ≤ r' := by
    dsimp only [r']
    split_ifs with hr0 <;> omega
  have hr'le : r' ≤ a := by
    dsimp only [r']
    split_ifs with hr0 <;> omega
  have hr'mod : (r' * b) % a = n % a := by
    dsimp only [r']
    split_ifs with hr0
    · subst hr0
      simp only [Nat.zero_mul, Nat.zero_mod] at hrmod
      rw [Nat.mul_mod_right, ← hrmod]
    · exact hrmod
  have hr'b_le : r' * b ≤ n := le_trans (Nat.mul_le_mul_right b hr'le) hn
  have hmod_sub : (n - r' * b) % a = 0 := by
    have haddm : (n - r' * b + r' * b) % a = ((n - r' * b) % a + (r' * b) % a) % a :=
      Nat.add_mod _ _ _
    rw [Nat.sub_add_cancel hr'b_le, hr'mod, Nat.add_comm] at haddm
    exact mod_eq_zero_of_add_mod (Nat.mod_lt n (by omega)) (Nat.mod_lt _ (by omega)) haddm.symm
  have hdiv : a ∣ (n - r' * b) := Nat.dvd_of_mod_eq_zero hmod_sub
  obtain ⟨q, hq⟩ := hdiv
  have hsum : q * a + r' * b = n := by
    have hmul : a * q = q * a := Nat.mul_comm a q
    omega
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [← hsum]
    simpa using hmul_b r' hr'1
  · rw [← hsum]
    exact hadd (hmul_a q hqpos) (hmul_b r' hr'1)

end DynamicalDefinitions

end Papers.arxiv_2607_17325
