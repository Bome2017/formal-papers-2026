module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Separation.Hausdorff

/-!
# Definitions for Admissible Grid Deformations in Lagrangian and ALE Methods

This module defines the geometric and analytical objects underlying the grid-deformation
isomorphism criterion of Zhen, Zhu, and Mao (`arXiv:2609.18308`) under standard Lean axioms:
compact regular domains $\Omega \subseteq \mathbb{R}^d$, finite closed-element grid decompositions
$K = \{K_i\}_{i \in \iota}$, grid skeletons, stratified grid regularity in dimensions $d \le 3$
(non-tangency of distinct faces, edges, and non-incident face-edge pairs), and
boundary-preserving piecewise-smooth deformations $\phi : \mathbb{R} \times \Omega \to \Omega$
with positive elementwise Jacobian determinant.

## Main declarations

- `Papers.arxiv_2609_18308.IsCompactDomain`: compact connected domain
  $\Omega \subseteq \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ equal to the closure
  of its connected interior.
- `Papers.arxiv_2609_18308.GridDecomposition`: finite cover of $\Omega$ by compact
  regular-closed elements $K_i$ with pairwise disjoint interiors.
- `Papers.arxiv_2609_18308.GridDecomposition.skeleton`: union $\bigcup_i \partial K_i$ of
  element frontiers.
- `Papers.arxiv_2609_18308.HasNullSkeleton`: Lipschitz $(d - 1)$-dimensional coverability of the
  grid skeleton.
- `Papers.arxiv_2609_18308.IsRegularGrid`: stratified local coordinate regularity and
  non-tangency of faces, edges, and vertices in dimensions $d \le 3$.
- `Papers.arxiv_2609_18308.IsGridDeformation`: time-dependent grid deformation
  $\phi(s, x)$ obtained by gluing elementwise smooth maps $\phi_i(s, \cdot)$ across shared
  element boundaries, preserving $\partial\Omega$, starting at $\mathrm{id}_\Omega$, and having
  strictly positive Jacobian determinant on every closed element $K_i$ at $s_0 > 0$.

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`):

- Section 1 (`\label{thm: criterion}`, lines 128–137): `IsCompactDomain`, `GridDecomposition`,
  `IsGridDeformation`.
- Section 2 (`Assumption on the regularity of K`, line 186): `HasNullSkeleton`,
  `IsInteriorInterfacePoint`, `IsBoundaryFacePoint`, `IsInteriorEdgePoint3D`,
  `IsBoundaryEdgePoint3D`, `IsRegularGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric

/-- Ambient $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Cylindrical point $(t, r \cos \theta, r \sin \theta) \in \mathbb{R}^3$. -/
noncomputable def cylindricalPoint (t r θ : ℝ) : Euc 3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    if j = 0 then t else if j = 1 then r * Real.cos θ else r * Real.sin θ

/-- Definitional unfolding of `cylindricalPoint`. -/
theorem cylindricalPoint_def (t r θ : ℝ) :
    cylindricalPoint t r θ =
      WithLp.toLp 2 fun j : Fin 3 ↦
        if j = 0 then t else if j = 1 then r * Real.cos θ else r * Real.sin θ := by
  rfl

@[simp, grind =]
theorem cylindricalPoint_apply_zero (t r θ : ℝ) :
    cylindricalPoint t r θ 0 = t := by
  rfl

@[simp, grind =]
theorem cylindricalPoint_apply_one (t r θ : ℝ) :
    cylindricalPoint t r θ 1 = r * Real.cos θ := by
  rfl

@[simp, grind =]
theorem cylindricalPoint_apply_two (t r θ : ℝ) :
    cylindricalPoint t r θ 2 = r * Real.sin θ := by
  rfl

/-- Cylindrical domain $(-\eta, \eta) \times D_\epsilon \subseteq \mathbb{R}^3$. -/
def cylindricalDomain (η ε : ℝ) : Set (Euc 3) :=
  {p : Euc 3 | |p 0| < η ∧ p 1 ^ 2 + p 2 ^ 2 < ε ^ 2}

/-- Definitional unfolding of `cylindricalDomain`. -/
theorem cylindricalDomain_def (η ε : ℝ) :
    cylindricalDomain η ε = {p : Euc 3 | |p 0| < η ∧ p 1 ^ 2 + p 2 ^ 2 < ε ^ 2} := by
  rfl

@[simp, grind =]
theorem mem_cylindricalDomain_iff {η ε : ℝ} {p : Euc 3} :
    p ∈ cylindricalDomain η ε ↔ |p 0| < η ∧ p 1 ^ 2 + p 2 ^ 2 < ε ^ 2 := by
  rfl

/-- Cylindrical axis segment $(-\eta, \eta) \times \{(0, 0)\} \subseteq \mathbb{R}^3$. -/
def cylindricalAxis (η : ℝ) : Set (Euc 3) :=
  {p : Euc 3 | |p 0| < η ∧ p 1 = 0 ∧ p 2 = 0}

/-- Definitional unfolding of `cylindricalAxis`. -/
theorem cylindricalAxis_def (η : ℝ) :
    cylindricalAxis η = {p : Euc 3 | |p 0| < η ∧ p 1 = 0 ∧ p 2 = 0} := by
  rfl

@[simp, grind =]
theorem mem_cylindricalAxis_iff {η : ℝ} {p : Euc 3} :
    p ∈ cylindricalAxis η ↔ |p 0| < η ∧ p 1 = 0 ∧ p 2 = 0 := by
  rfl

/-- A compact connected domain $\Omega \subseteq \mathbb{R}^d$ that equals the closure of its
connected interior (so $\Omega$ and $\mathrm{int}(\Omega)$ are nonempty and connected, and
$\mathrm{frontier}(\Omega)$ is its topological boundary). -/
structure IsCompactDomain {d : ℕ} (Ω : Set (Euc d)) : Prop where
  /-- $\Omega$ is compact. -/
  isCompact : IsCompact Ω
  /-- The interior of $\Omega$ is connected (and nonempty). -/
  isConnected_interior : IsConnected (interior Ω)
  /-- $\Omega$ is the closure of its interior. -/
  closure_interior : closure (interior Ω) = Ω

/-- Definitional characterization of `IsCompactDomain`. -/
theorem isCompactDomain_iff {d : ℕ} {Ω : Set (Euc d)} :
    IsCompactDomain Ω ↔ IsCompact Ω ∧ IsConnected (interior Ω) ∧ closure (interior Ω) = Ω :=
  ⟨fun h ↦ ⟨h.isCompact, h.isConnected_interior, h.closure_interior⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A compact domain $\Omega$ is connected. -/
theorem IsCompactDomain.isConnected {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompactDomain Ω) :
    IsConnected Ω :=
  hΩ.closure_interior ▸ hΩ.isConnected_interior.closure

/-- The interior of a compact domain $\Omega$ is nonempty. -/
theorem IsCompactDomain.nonempty_interior {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompactDomain Ω) :
    (interior Ω).Nonempty :=
  hΩ.isConnected_interior.nonempty

/-- The topological boundary `frontier Ω` of a compact domain equals `Ω \ interior Ω`. -/
theorem IsCompactDomain.frontier_eq_diff_interior {d : ℕ} {Ω : Set (Euc d)}
    (hΩ : IsCompactDomain Ω) :
    frontier Ω = Ω \ interior Ω := by
  rw [frontier, hΩ.isCompact.isClosed.closure_eq]

/-- A finite decomposition of $\Omega \subseteq \mathbb{R}^d$ into closed grid elements
$\{K_i\}_{i \in \iota}$ such that each $K_i$ is compact and equals the closure of its interior,
element interiors are pairwise disjoint, and $\bigcup_{i \in \iota} K_i = \Omega$. -/
structure GridDecomposition (d : ℕ) (Ω : Set (Euc d)) (ι : Type*) [Finite ι] where
  /-- The closed grid elements $K_i$. -/
  elem : ι → Set (Euc d)
  /-- Each closed element $K_i$ is compact. -/
  isCompact_elem : ∀ i, IsCompact (elem i)
  /-- Each element $K_i$ is the closure of its interior. -/
  closure_interior_elem : ∀ i, closure (interior (elem i)) = elem i
  /-- Interiors of distinct grid elements are pairwise disjoint. -/
  pairwiseDisjoint_interior : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (elem i))
  /-- The closed elements cover $\Omega$. -/
  iUnion_elem : (⋃ i, elem i) = Ω

namespace GridDecomposition

variable {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι] (K : GridDecomposition d Ω ι)

/-- The union $\Omega$ of compact grid elements is compact. -/
theorem isCompact_domain (K : GridDecomposition d Ω ι) : IsCompact Ω := by
  rw [← K.iUnion_elem]
  exact isCompact_iUnion K.isCompact_elem

/-- Each closed grid element $K_i$ is contained in $\Omega$. -/
theorem elem_subset (i : ι) : K.elem i ⊆ Ω := by
  have h := K.iUnion_elem
  exact (subset_iUnion K.elem i).trans h.subset

/-- The interior of each grid element $K_i$ is contained in $\mathrm{int}(\Omega)$. -/
theorem interior_elem_subset_interior (i : ι) : interior (K.elem i) ⊆ interior Ω :=
  interior_mono (K.elem_subset i)

/-- The frontier of each closed grid element $K_i$ equals
$K_i \setminus \mathrm{int}(K_i)$. -/
theorem frontier_elem_eq (i : ι) : frontier (K.elem i) = K.elem i \ interior (K.elem i) := by
  rw [frontier, (K.isCompact_elem i).isClosed.closure_eq]

/-- The grid skeleton $\bigcup_{i \in \iota} \partial K_i$, i.e., the union of element
frontiers. -/
def skeleton : Set (Euc d) :=
  ⋃ i, frontier (K.elem i)

/-- Definitional unfolding of `GridDecomposition.skeleton`. -/
theorem skeleton_def : K.skeleton = ⋃ i, frontier (K.elem i) := by
  rfl

/-- Membership characterization for `GridDecomposition.skeleton`. -/
@[simp, grind =]
theorem mem_skeleton_iff {x : Euc d} : x ∈ K.skeleton ↔ ∃ i, x ∈ frontier (K.elem i) := by
  rw [skeleton_def, mem_iUnion]

/-- The grid skeleton is a compact subset of $\Omega$. -/
theorem isCompact_skeleton : IsCompact K.skeleton := by
  classical
  have hfin : (Set.univ : Set ι).Finite := Set.finite_univ
  rw [skeleton_def, ← biUnion_univ]
  refine hfin.isCompact_biUnion fun i _ ↦ ?_
  rw [K.frontier_elem_eq i]
  exact (K.isCompact_elem i).diff isOpen_interior

/-- The grid skeleton is contained in $\Omega$. -/
theorem skeleton_subset : K.skeleton ⊆ Ω := by
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  have hcl : x ∈ K.elem i := by
    have h := hxi.1
    rwa [(K.isCompact_elem i).isClosed.closure_eq] at h
  exact K.elem_subset i hcl

/-- The topological boundary $\partial\Omega = \mathrm{frontier}(\Omega)$ is contained in
the grid skeleton. -/
theorem frontier_subset_skeleton (hΩ : IsCompactDomain Ω) : frontier Ω ⊆ K.skeleton := by
  intro x hx
  rw [hΩ.frontier_eq_diff_interior] at hx
  have hxΩ : x ∈ ⋃ i, K.elem i := by
    rw [K.iUnion_elem]
    exact hx.1
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxΩ
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [K.frontier_elem_eq i]
  exact ⟨hxi, fun hxin ↦ hx.2 (K.interior_elem_subset_interior i hxin)⟩

/-- Every point of $\Omega \setminus K.\mathrm{skeleton}$ belongs to $\mathrm{int}(K_i)$
for a unique element index $i \in \iota$. -/
theorem existsUnique_mem_interior_of_notMem_skeleton {x : Euc d} (hxΩ : x ∈ Ω)
    (hxS : x ∉ K.skeleton) : ∃! i : ι, x ∈ interior (K.elem i) := by
  have hxU : x ∈ ⋃ i, K.elem i := by
    rw [K.iUnion_elem]
    exact hxΩ
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
  have hxin : x ∈ interior (K.elem i) := by
    by_contra hnot
    apply hxS
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [K.frontier_elem_eq i]
    exact ⟨hxi, hnot⟩
  refine ⟨i, hxin, fun j hxj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp
    (K.pairwiseDisjoint_interior (mem_univ i) (mem_univ j) (Ne.symm hji)) hxin hxj

end GridDecomposition

/-- A grid $K$ has a null skeleton if `K.skeleton` is covered by finitely many Lipschitz images of
subsets of $(d - 1)$-dimensional Euclidean space (or is empty when $d = 0$). -/
def HasNullSkeleton {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) : Prop :=
  match d with
  | 0 => K.skeleton = ∅
  | m + 1 =>
    ∃ (κ : Type) (_ : Finite κ) (S : κ → Set (Euc m)) (g : κ → Euc m → Euc (m + 1))
      (C : NNReal), (∀ k, LipschitzOnWith C (g k) (S k)) ∧ K.skeleton ⊆ ⋃ k, g k '' S k

/-- Definitional unfolding of `HasNullSkeleton`. -/
theorem hasNullSkeleton_def {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) :
    HasNullSkeleton K =
      match d with
      | 0 => K.skeleton = ∅
      | m + 1 =>
        ∃ (κ : Type) (_ : Finite κ) (S : κ → Set (Euc m)) (g : κ → Euc m → Euc (m + 1))
          (C : NNReal), (∀ k, LipschitzOnWith C (g k) (S k)) ∧ K.skeleton ⊆ ⋃ k, g k '' S k := by
  rfl

@[simp, grind =]
theorem hasNullSkeleton_zero_iff {Ω : Set (Euc 0)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 0 Ω ι} :
    HasNullSkeleton K ↔ K.skeleton = ∅ := by
  rfl

@[simp, grind =]
theorem hasNullSkeleton_succ_iff {m : ℕ} {Ω : Set (Euc (m + 1))} {ι : Type*} [Finite ι]
    {K : GridDecomposition (m + 1) Ω ι} :
    HasNullSkeleton K ↔
      ∃ (κ : Type) (_ : Finite κ) (S : κ → Set (Euc m)) (g : κ → Euc m → Euc (m + 1))
        (C : NNReal), (∀ k, LipschitzOnWith C (g k) (S k)) ∧ K.skeleton ⊆ ⋃ k, g k '' S k := by
  rfl

/-- Local interior codimension-1 interface chart at $x \in \mathrm{int}(\Omega)$ between two
distinct grid elements $K_i$ and $K_j$. -/
def IsInteriorInterfacePoint {d : ℕ} [NeZero d] {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) (x : Euc d) : Prop :=
  ∃ (i j : ι) (ε : ℝ) (U : Set (Euc d)) (Φ : Euc d → Euc d),
    i ≠ j ∧ 0 < ε ∧ IsOpen U ∧ U ⊆ interior Ω ∧ x ∈ U ∧
    Set.BijOn Φ (Metric.ball 0 ε) U ∧
    ContDiffOn ℝ 1 Φ (Metric.ball 0 ε) ∧
    (∀ u ∈ Metric.ball 0 ε, (fderiv ℝ Φ u).det ≠ 0) ∧
    Φ 0 = x ∧
    (∀ u ∈ Metric.ball 0 ε, 0 < u 0 → Φ u ∈ interior (K.elem i)) ∧
    (∀ u ∈ Metric.ball 0 ε, u 0 < 0 → Φ u ∈ interior (K.elem j)) ∧
    (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → Φ u ∈ K.elem i ∩ K.elem j)

@[simp, grind =]
theorem isInteriorInterfacePoint_iff {d : ℕ} [NeZero d] {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {x : Euc d} :
    IsInteriorInterfacePoint K x ↔
      ∃ (i j : ι) (ε : ℝ) (U : Set (Euc d)) (Φ : Euc d → Euc d),
        i ≠ j ∧ 0 < ε ∧ IsOpen U ∧ U ⊆ interior Ω ∧ x ∈ U ∧
        Set.BijOn Φ (Metric.ball 0 ε) U ∧
        ContDiffOn ℝ 1 Φ (Metric.ball 0 ε) ∧
        (∀ u ∈ Metric.ball 0 ε, (fderiv ℝ Φ u).det ≠ 0) ∧
        Φ 0 = x ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 → Φ u ∈ interior (K.elem i)) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 < 0 → Φ u ∈ interior (K.elem j)) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → Φ u ∈ K.elem i ∩ K.elem j) := by
  rfl

/-- Local half-space boundary chart at a boundary-face point $x \in \mathrm{frontier}(\Omega)$
on a single grid element $K_i$. -/
def IsBoundaryFacePoint {d : ℕ} [NeZero d] {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) (x : Euc d) : Prop :=
  ∃ (i : ι) (ε : ℝ) (U : Set (Euc d)) (Φ : Euc d → Euc d),
    0 < ε ∧ IsOpen U ∧ x ∈ U ∧
    Set.BijOn Φ (Metric.ball 0 ε) U ∧
    ContinuousOn Φ (Metric.ball 0 ε) ∧
    Φ 0 = x ∧
    (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
    (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ K.elem i) ∧
    (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior (K.elem i)) ∧
    (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω)

@[simp, grind =]
theorem isBoundaryFacePoint_iff {d : ℕ} [NeZero d] {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {x : Euc d} :
    IsBoundaryFacePoint K x ↔
      ∃ (i : ι) (ε : ℝ) (U : Set (Euc d)) (Φ : Euc d → Euc d),
        0 < ε ∧ IsOpen U ∧ x ∈ U ∧
        Set.BijOn Φ (Metric.ball 0 ε) U ∧
        ContinuousOn Φ (Metric.ball 0 ε) ∧
        Φ 0 = x ∧
        (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ K.elem i) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior (K.elem i)) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) := by
  rfl

/-- Local cylindrical coordinate regularity at an interior edge point
$x \in \mathrm{int}(\Omega)$ in dimension $3$, where elements $K_{\mathrm{idx}(0)}, \dots,
K_{\mathrm{idx}(L)}$ share the edge segment $\Phi(\mathrm{cylindricalAxis}(\eta))$. -/
def IsInteriorEdgePoint3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (K : GridDecomposition 3 Ω ι) (x : Euc 3) : Prop :=
  x ∈ interior Ω ∧ ∃ (L : ℕ) (idx : Fin (L + 1) → ι) (η ε : ℝ)
    (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3) (θ : Fin (L + 1) → ℝ),
    2 ≤ L ∧ 0 < η ∧ 0 < ε ∧ IsOpen U ∧ U ⊆ interior Ω ∧ x ∈ U ∧
    U ⊆ (⋃ k, K.elem (idx k)) ∧
    Set.BijOn Φ (cylindricalDomain η ε) U ∧
    ContDiffOn ℝ 1 Φ (cylindricalDomain η ε) ∧
    (∀ p ∈ cylindricalDomain η ε, (fderiv ℝ Φ p).det ≠ 0) ∧
    Φ 0 = x ∧
    θ 0 = 0 ∧ StrictMono θ ∧ (∀ k, θ k < 2 * Real.pi) ∧
    (∀ p ∈ cylindricalDomain η ε \ cylindricalAxis η,
      (∃ i, Φ p ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ p)) ∧
    (∀ (k : Fin (L + 1)) (t r : ℝ),
      t ∈ Set.Ioo (-η) η → r ∈ Set.Ioo 0 ε →
      Φ (cylindricalPoint t r (θ k)) ∈ K.elem (idx k))

@[simp, grind =]
theorem isInteriorEdgePoint3D_iff {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 3 Ω ι} {x : Euc 3} :
    IsInteriorEdgePoint3D K x ↔
      x ∈ interior Ω ∧ ∃ (L : ℕ) (idx : Fin (L + 1) → ι) (η ε : ℝ)
        (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3) (θ : Fin (L + 1) → ℝ),
        2 ≤ L ∧ 0 < η ∧ 0 < ε ∧ IsOpen U ∧ U ⊆ interior Ω ∧ x ∈ U ∧
        U ⊆ (⋃ k, K.elem (idx k)) ∧
        Set.BijOn Φ (cylindricalDomain η ε) U ∧
        ContDiffOn ℝ 1 Φ (cylindricalDomain η ε) ∧
        (∀ p ∈ cylindricalDomain η ε, (fderiv ℝ Φ p).det ≠ 0) ∧
        Φ 0 = x ∧
        θ 0 = 0 ∧ StrictMono θ ∧ (∀ k, θ k < 2 * Real.pi) ∧
        (∀ p ∈ cylindricalDomain η ε \ cylindricalAxis η,
          (∃ i, Φ p ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ p)) ∧
        (∀ (k : Fin (L + 1)) (t r : ℝ),
          t ∈ Set.Ioo (-η) η → r ∈ Set.Ioo 0 ε →
          Φ (cylindricalPoint t r (θ k)) ∈ K.elem (idx k)) := by
  rfl

/-- Local half-space chart at a boundary edge point $x \in \mathrm{frontier}(\Omega)$ in
dimension $3$, where every grid element containing $x$ contains the local boundary edge
$\{\Phi(u) \mid u_0 = 0 \land u_1 = 0\}$. -/
def IsBoundaryEdgePoint3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (K : GridDecomposition 3 Ω ι) (x : Euc 3) : Prop :=
  x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3),
    0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
    ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
    (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
    (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
    (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
    (∀ i, x ∈ K.elem i → ∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u 1 = 0 → Φ u ∈ K.elem i) ∧
    (∀ u ∈ Metric.ball 0 ε, 0 < u 0 →
      (∃ i, Φ u ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ u)) ∧
    (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u 1 ≠ 0 → IsBoundaryFacePoint K (Φ u))

@[simp, grind =]
theorem isBoundaryEdgePoint3D_iff {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 3 Ω ι} {x : Euc 3} :
    IsBoundaryEdgePoint3D K x ↔
      x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3),
        0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
        ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
        (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
        (∀ i, x ∈ K.elem i → ∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u 1 = 0 → Φ u ∈ K.elem i) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 →
          (∃ i, Φ u ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ u)) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u 1 ≠ 0 → IsBoundaryFacePoint K (Φ u)) := by
  rfl

/-- Stratified local coordinate regularity and non-tangency of faces, edges, and vertices for a
grid $K$ on $\Omega \subseteq \mathbb{R}^d$ with $d \le 3$. -/
def IsRegularGrid {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) : Prop :=
  HasNullSkeleton K ∧
  match d with
  | 0 => True
  | 1 =>
    (∀ x ∈ Ω,
      (∃ i, x ∈ interior (K.elem i)) ∨
      IsInteriorInterfacePoint K x ∨
      IsBoundaryFacePoint K x)
  | 2 =>
    (∀ x ∈ Ω,
      (∃ i, x ∈ interior (K.elem i)) ∨
      IsInteriorInterfacePoint K x ∨
      IsBoundaryFacePoint K x ∨
      (x ∈ interior Ω ∧ ∃ r > 0, Metric.closedBall x r ⊆ interior Ω ∧
        ∀ z ∈ Metric.ball x r \ {x},
          (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z) ∨
      (x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 2)) (Φ : Euc 2 → Euc 2),
        0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
        ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
        (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
        ∀ z ∈ (U ∩ Ω) \ {x},
          (∃ i, z ∈ interior (K.elem i)) ∨
          IsInteriorInterfacePoint K z ∨
          IsBoundaryFacePoint K z))
  | 3 =>
    (∀ x ∈ Ω,
      (∃ i, x ∈ interior (K.elem i)) ∨
      IsInteriorInterfacePoint K x ∨
      IsBoundaryFacePoint K x ∨
      IsInteriorEdgePoint3D K x ∨
      IsBoundaryEdgePoint3D K x ∨
      (x ∈ interior Ω ∧ ∃ r > 0, Metric.closedBall x r ⊆ interior Ω ∧
        ∀ z ∈ Metric.ball x r \ {x},
          (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z ∨
          IsInteriorEdgePoint3D K z) ∨
      (x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3),
        0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
        ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
        (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
        (∀ u ∈ Metric.ball 0 ε, 0 < u 0 →
          (∃ i, Φ u ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ u) ∨
          IsInteriorEdgePoint3D K (Φ u)) ∧
        (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u ≠ 0 →
          IsBoundaryFacePoint K (Φ u) ∨ IsBoundaryEdgePoint3D K (Φ u))))
  | _ + 4 => False

/-- Any regular grid has a null skeleton. -/
theorem IsRegularGrid.hasNullSkeleton {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} (hReg : IsRegularGrid K) : HasNullSkeleton K :=
  hReg.1

@[simp, grind =]
theorem isRegularGrid_zero_iff {Ω : Set (Euc 0)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 0 Ω ι} :
    IsRegularGrid K ↔ HasNullSkeleton K := by
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

/-- Definitional characterization of `IsRegularGrid` in dimension $1$. -/
theorem isRegularGrid_one_iff {Ω : Set (Euc 1)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 1 Ω ι} :
    IsRegularGrid K ↔ HasNullSkeleton K ∧
      ∀ x ∈ Ω,
        (∃ i, x ∈ interior (K.elem i)) ∨
        IsInteriorInterfacePoint K x ∨
        IsBoundaryFacePoint K x := by
  rfl

/-- Definitional characterization of `IsRegularGrid` in dimension $2$. -/
theorem isRegularGrid_two_iff {Ω : Set (Euc 2)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 2 Ω ι} :
    IsRegularGrid K ↔ HasNullSkeleton K ∧
      ∀ x ∈ Ω,
        (∃ i, x ∈ interior (K.elem i)) ∨
        IsInteriorInterfacePoint K x ∨
        IsBoundaryFacePoint K x ∨
        (x ∈ interior Ω ∧ ∃ r > 0, Metric.closedBall x r ⊆ interior Ω ∧
          ∀ z ∈ Metric.ball x r \ {x},
            (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z) ∨
        (x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 2)) (Φ : Euc 2 → Euc 2),
          0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
          ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
          (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
          (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
          (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
          ∀ z ∈ (U ∩ Ω) \ {x},
            (∃ i, z ∈ interior (K.elem i)) ∨
            IsInteriorInterfacePoint K z ∨
            IsBoundaryFacePoint K z) := by
  rfl

/-- Definitional characterization of `IsRegularGrid` in dimension $3$. -/
theorem isRegularGrid_three_iff {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    {K : GridDecomposition 3 Ω ι} :
    IsRegularGrid K ↔ HasNullSkeleton K ∧
      ∀ x ∈ Ω,
        (∃ i, x ∈ interior (K.elem i)) ∨
        IsInteriorInterfacePoint K x ∨
        IsBoundaryFacePoint K x ∨
        IsInteriorEdgePoint3D K x ∨
        IsBoundaryEdgePoint3D K x ∨
        (x ∈ interior Ω ∧ ∃ r > 0, Metric.closedBall x r ⊆ interior Ω ∧
          ∀ z ∈ Metric.ball x r \ {x},
            (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z ∨
            IsInteriorEdgePoint3D K z) ∨
        (x ∈ frontier Ω ∧ ∃ (ε : ℝ) (U : Set (Euc 3)) (Φ : Euc 3 → Euc 3),
          0 < ε ∧ IsOpen U ∧ x ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
          ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = x ∧
          (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
          (∀ u ∈ Metric.ball 0 ε, 0 < u 0 ↔ Φ u ∈ interior Ω) ∧
          (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) ∧
          (∀ u ∈ Metric.ball 0 ε, 0 < u 0 →
            (∃ i, Φ u ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ u) ∨
            IsInteriorEdgePoint3D K (Φ u)) ∧
          (∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u ≠ 0 →
            IsBoundaryFacePoint K (Φ u) ∨ IsBoundaryEdgePoint3D K (Φ u))) := by
  rfl

/-- Every regular grid has ambient dimension at most $3$. -/
theorem IsRegularGrid.not_add_four {n : ℕ} {Ω : Set (Euc (n + 4))} {ι : Type*} [Finite ι]
    {K : GridDecomposition (n + 4) Ω ι} (hReg : IsRegularGrid K) : False :=
  hReg.2

/-- Extract a local topological half-space boundary chart around any boundary point
$y \in \mathrm{frontier}(\Omega)$ of a regular grid $K$. -/
theorem IsRegularGrid.exists_boundary_chart {d : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {ι : Type*} [Finite ι] {K : GridDecomposition d Ω ι} (hReg : IsRegularGrid K)
    {y : Euc d} (hy_fr : y ∈ frontier Ω) :
    ∃ (ε : ℝ) (U : Set (Euc d)) (Φ : Euc d → Euc d),
      0 < ε ∧ IsOpen U ∧ y ∈ U ∧ Set.BijOn Φ (Metric.ball 0 ε) U ∧
      ContinuousOn Φ (Metric.ball 0 ε) ∧ Φ 0 = y ∧
      (∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω) ∧
      (∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω) := by
  have hyΩ : y ∈ Ω := K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hy_fr
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rcases m with _ | _ | _ | m'
    · rcases (isRegularGrid_one_iff.mp hReg).2 y hyΩ with ⟨i, hyi⟩ | hIntf | hFace
      · exact (hy_fr.2 (K.interior_elem_subset_interior i hyi)).elim
      · obtain ⟨_, _, _, U, _, _, _, _, hU_int, hyU, _⟩ := hIntf
        exact (hy_fr.2 (hU_int hyU)).elim
      · obtain ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, _, hfr_iff⟩ := hFace
        exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
    · rcases (isRegularGrid_two_iff.mp hReg).2 y hyΩ with ⟨i, hyi⟩ | hIntf | hFace | ⟨hy_int, _⟩ |
        ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, hfr_iff, _⟩
      · exact (hy_fr.2 (K.interior_elem_subset_interior i hyi)).elim
      · obtain ⟨_, _, _, U, _, _, _, _, hU_int, hyU, _⟩ := hIntf
        exact (hy_fr.2 (hU_int hyU)).elim
      · obtain ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, _, hfr_iff⟩ := hFace
        exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
      · exact (hy_fr.2 hy_int).elim
      · exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
    · rcases (isRegularGrid_three_iff.mp hReg).2 y hyΩ with ⟨i, hyi⟩ | hIntf | hFace |
        ⟨hy_int, _⟩ | ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, hfr_iff, _⟩ |
        ⟨hy_int, _⟩ | ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, hfr_iff, _⟩
      · exact (hy_fr.2 (K.interior_elem_subset_interior i hyi)).elim
      · obtain ⟨_, _, _, U, _, _, _, _, hU_int, hyU, _⟩ := hIntf
        exact (hy_fr.2 (hU_int hyU)).elim
      · obtain ⟨_, ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, _, _, hfr_iff⟩ := hFace
        exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
      · exact (hy_fr.2 hy_int).elim
      · exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
      · exact (hy_fr.2 hy_int).elim
      · exact ⟨ε, U, Φ, hε, hU, hyU, hbij, hcont, h0, hΩ_iff, hfr_iff⟩
    · exact hReg.not_add_four.elim

/-- A boundary-preserving piecewise-smooth grid deformation $\phi(s, x)$ on $[0, s_0] \times \Omega$
built by gluing elementwise smooth extensions $\phi_i(s, \cdot)$ with positive Jacobian determinant
at $s_0$. -/
structure IsGridDeformation {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) (s₀ : ℝ)
    (ϕ : ℝ → Euc d → Euc d) (ϕElem : ι → ℝ → Euc d → Euc d) : Prop where
  /-- Target time $s_0$ is strictly positive. -/
  s₀_pos : 0 < s₀
  /-- Each elementwise map $\phi_i(s_0, \cdot)$ extends $C^1$-smoothly to an open neighborhood
  $W_i$ of the closed element $K_i$. -/
  elem_open_nbhd : ∀ i, ∃ W : Set (Euc d), IsOpen W ∧ K.elem i ⊆ W ∧
    ContDiffOn ℝ 1 (ϕElem i s₀) W
  /-- The global deformation $\phi(s, \cdot)$ agrees with $\phi_i(s, \cdot)$ on each $K_i$. -/
  agrees_on_elem : ∀ i, ∀ s ∈ Set.Icc 0 s₀, ∀ x ∈ K.elem i, ϕ s x = ϕElem i s x
  /-- $\phi$ is jointly continuous on $[0, s_0] \times \Omega$ (piecewise-smooth in $s$). -/
  continuousOn_homotopy : ContinuousOn (Function.uncurry ϕ) (Set.Icc 0 s₀ ×ˢ Ω)
  /-- $\phi(s, \cdot)$ maps $\Omega$ into $\Omega$ for every $s \in [0, s_0]$. -/
  mapsTo_domain : ∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) Ω Ω
  /-- $\phi(s, \cdot)$ maps the boundary $\partial\Omega = \mathrm{frontier}(\Omega)$ into
  itself for every $s \in [0, s_0]$. -/
  mapsTo_frontier : ∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) (frontier Ω) (frontier Ω)
  /-- The Jacobian determinant of $\phi_i(s_0, \cdot)$ is strictly positive at every point of the
  closed element $K_i$. -/
  det_fderiv_pos : ∀ i, ∀ x ∈ K.elem i, 0 < (fderiv ℝ (ϕElem i s₀) x).det
  /-- At $s = 0$, $\phi(0, \cdot)$ is the identity map on $\Omega$. -/
  id_at_zero : ∀ x ∈ Ω, ϕ 0 x = x

/-- Definitional characterization of `IsGridDeformation`. -/
theorem isGridDeformation_iff {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ}
    {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d} :
    IsGridDeformation K s₀ ϕ ϕElem ↔
      0 < s₀ ∧
      (∀ i, ∃ W : Set (Euc d), IsOpen W ∧ K.elem i ⊆ W ∧ ContDiffOn ℝ 1 (ϕElem i s₀) W) ∧
      (∀ i, ∀ s ∈ Set.Icc 0 s₀, ∀ x ∈ K.elem i, ϕ s x = ϕElem i s x) ∧
      ContinuousOn (Function.uncurry ϕ) (Set.Icc 0 s₀ ×ˢ Ω) ∧
      (∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) Ω Ω) ∧
      (∀ s ∈ Set.Icc 0 s₀, Set.MapsTo (ϕ s) (frontier Ω) (frontier Ω)) ∧
      (∀ i, ∀ x ∈ K.elem i, 0 < (fderiv ℝ (ϕElem i s₀) x).det) ∧
      (∀ x ∈ Ω, ϕ 0 x = x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace IsGridDeformation

/-- At $s_0$, $\phi(s_0, \cdot)$ is continuous on $\Omega$. -/
theorem continuousOn_s₀ {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    ContinuousOn (ϕ s₀) Ω := by
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr (le_of_lt hϕ.s₀_pos)
  exact hϕ.continuousOn_homotopy.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ ⟨hs₀, hx⟩

/-- At $s_0$, $\phi(s_0, \cdot)$ maps $\Omega$ into $\Omega$. -/
theorem mapsTo_domain_s₀ {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    Set.MapsTo (ϕ s₀) Ω Ω :=
  hϕ.mapsTo_domain s₀ (Set.right_mem_Icc.mpr (le_of_lt hϕ.s₀_pos))

/-- At $s_0$, $\phi(s_0, \cdot)$ maps `frontier Ω` into `frontier Ω`. -/
theorem mapsTo_frontier_s₀ {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    Set.MapsTo (ϕ s₀) (frontier Ω) (frontier Ω) :=
  hϕ.mapsTo_frontier s₀ (Set.right_mem_Icc.mpr (le_of_lt hϕ.s₀_pos))

/-- Elementwise maps $\phi_i(s, \cdot)$ and $\phi_j(s, \cdot)$ coincide on $K_i \cap K_j$. -/
theorem elem_eqOn_inter {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    (i j : ι) {s : ℝ} (hs : s ∈ Set.Icc 0 s₀) :
    Set.EqOn (ϕElem i s) (ϕElem j s) (K.elem i ∩ K.elem j) := fun x hx ↦ by
  rw [← hϕ.agrees_on_elem i s hs x hx.1, hϕ.agrees_on_elem j s hs x hx.2]

end IsGridDeformation

end Papers.arxiv_2609_18308
