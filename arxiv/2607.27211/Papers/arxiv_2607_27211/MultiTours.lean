module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_27211.Fillings
public import Papers.arxiv_2607_27211.BinaryTrees
public import Mathlib.Data.ZMod.Basic

/-!
# Multi-Cyclic Orders, Multi-Tours, and Semiperimeters (`arXiv:2607.27211`)

Formalization under standard Lean axioms of the multi-cyclic order, multi-tour, semiperimeter,
boundary-path traversal, multi-tour algebra, and moustache-pruning theory from Sections 2.2 and 3
of A. O. Ivanov and A. A. Tuzhilin, *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra*
(`arXiv:2607.27211`):

1. **Multi-cyclic orders (`MultiCyclicOrder`)**: mappings `π : ZMod (n * k) → M` (`n = |M|`) with
   `π j ≠ π (j + 1)` for all `j` and every fiber `{j | π j = m}` of cardinality `k`, together
   with origin shifts `MultiCyclicOrder.shift` and the edge-multiplicity vector
   `multiCyclicOrderVec`.
2. **Multi-tours (`IsMultiTour`) and semiperimeters (`semiperimeter`)**: multi-cyclic orders
   crossing every edge cut of a binary tree `(G, ι)` exactly `2 * k` times, and the linear duality
   expression of `semiperimeter` in terms of `multiCyclicOrderVec`.
3. **Boundary-path characterizations**:
   - Equivalence between crossing the edge cut `hG.edgeCut e` and edge traversal of the unique tree
     path `hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))`
     (`isMultiTour_iff_forall_edge_mem_uniquePath`).
   - Exact `k`-fold traversal of every pair of incident edges at a degree-`3` vertex and of every
     moustache leaf pair (`ncard_boundaryPaths_through_pair_of_degree_three`,
     `multiCyclicOrderVec_moustache_eq`).
4. **Equivalence, addition by sequential passing, scalar multiples, and irreducibility**:
   `MultiTourEquiv`, `MultiTour.exists_concat`, `MultiTour.exists_nsmul`, and
   `IsIrreducibleMultiTour`.

## Main declarations

- `MultiCyclicOrder`, `MultiCyclicOrder.shift`, `MultiCyclicOrder.cast`, `edgeDist`,
  `multiCyclicOrderVec`, `multiCyclicOrderVec_nonneg`, `sum_multiCyclicOrderVec`,
  `multiCyclicOrderVec_shift`.
- `IsMultiTour`, `isMultiTour_def`, `isMultiTour_iff`, `IsMultiTour.shift`, `semiperimeter`,
  `semiperimeter_eq_half_sum_multiCyclicOrderVec`, `semiperimeter_nonneg`, `semiperimeter_shift`,
  `multiplicity_eq_of_multiCyclicOrderVec_eq`, `semiperimeter_eq_of_multiCyclicOrderVec_eq`.
- `isMultiTour_iff_forall_edge_mem_uniquePath`,
  `ncard_boundaryPaths_through_pair_of_degree_three`, `multiCyclicOrderVec_moustache_eq`.
- `MultiTourEquiv`, `MultiTour.exists_concat`, `MultiTour.exists_nsmul`, `IsIrreducibleMultiTour`.

## Source correspondence

Corresponds to `T-poly-art-eng.tex`:
- Section 2.2 (lines 165–178): `MultiCyclicOrder`, `multiCyclicOrderVec`, `IsMultiTour`,
  `semiperimeter`.
- `\label{prop:mult_tour_edges}` (lines 191–193): `isMultiTour_iff_forall_edge_mem_uniquePath`.
- `\label{prop:mult_tour_edges_pairs}` (lines 199–201):
  `ncard_boundaryPaths_through_pair_of_degree_three`, `multiCyclicOrderVec_moustache_eq`.
- Section 2.2 (lines 203–207): `MultiCyclicOrder.shift`, `MultiTourEquiv`,
  `MultiTour.exists_concat`, `MultiTour.exists_nsmul`, `IsIrreducibleMultiTour`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27211

open SimpleGraph

/-! ### Multi-Cyclic Orders and Edge-Multiplicity Vectors -/

section MultiCyclicOrder

/-- A *multi-cyclic order of multiplicity `k`* on a finite set `M` (`n = Fintype.card M`) is a
mapping `π : ZMod (n * k) → M` with distinct consecutive values `π j ≠ π (j + 1)` and each
preimage `{j | π j = m}` of cardinality `k`. -/
@[ext]
structure MultiCyclicOrder (M : Type*) [Fintype M] (k : ℕ)
    [NeZero (Fintype.card M * k)] where
  /-- The underlying cyclic sequence `ZMod (|M| * k) → M`. -/
  toFun : ZMod (Fintype.card M * k) → M
  /-- Consecutive elements in the cyclic order are distinct. -/
  step_ne : ∀ j : ZMod (Fintype.card M * k), toFun j ≠ toFun (j + 1)
  /-- Each element of `M` appears `k` times in the cyclic order. -/
  ncard_fiber : ∀ m : M, {j : ZMod (Fintype.card M * k) | toFun j = m}.ncard = k

/-- Coercion from a `MultiCyclicOrder M k` to its underlying cyclic map `ZMod (|M| * k) → M`. -/
instance instCoeFunMultiCyclicOrder {M : Type*} [Fintype M] {k : ℕ}
    [NeZero (Fintype.card M * k)] :
    CoeFun (MultiCyclicOrder M k) (fun _ ↦ ZMod (Fintype.card M * k) → M) where
  coe := MultiCyclicOrder.toFun

section Props
variable {M : Type*} [Fintype M] {k : ℕ} [NeZero (Fintype.card M * k)]

private lemma ncard_eq_of_bijOn {α β : Type*} {s : Set α} {t : Set β} {f : α → β}
    (hf : Set.BijOn f s t) : s.ncard = t.ncard :=
  Set.ncard_congr (fun a _ ↦ f a) (fun _ ha ↦ hf.mapsTo ha)
    (fun _ _ ha hb h ↦ hf.injOn ha hb h) (fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := hf.surjOn hb; exact ⟨a, ha, rfl⟩)

/-- Every multi-cyclic order has positive multiplicity `1 ≤ k`. -/
theorem MultiCyclicOrder.one_le_multiplicity (π : MultiCyclicOrder M k) : 1 ≤ k := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (ZMod (Fintype.card M * k)))
  have hpos : 0 < {j : ZMod (Fintype.card M * k) | π j = π j₀}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨j₀, rfl⟩
  rw [π.ncard_fiber (π j₀)] at hpos
  exact hpos

/-- Every type carrying a multi-cyclic order has at least two elements. -/
theorem MultiCyclicOrder.two_le_card (π : MultiCyclicOrder M k) : 2 ≤ Fintype.card M := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (ZMod (Fintype.card M * k)))
  exact Fintype.one_lt_card_iff.mpr ⟨π j₀, π (j₀ + 1), π.step_ne j₀⟩

/-- Transporting a `MultiCyclicOrder` along an equality of multiplicities. -/
def MultiCyclicOrder.cast {k₁ k₂ : ℕ} [NeZero (Fintype.card M * k₁)]
    [NeZero (Fintype.card M * k₂)] (hk : k₁ = k₂) (π : MultiCyclicOrder M k₁) :
    MultiCyclicOrder M k₂ := by
  subst hk; exact π

@[simp]
theorem MultiCyclicOrder.cast_rfl (π : MultiCyclicOrder M k) :
    π.cast rfl = π :=
  rfl

/-- Shifting the origin of a multi-cyclic order `π` by `p : ZMod (|M| * k)`. -/
def MultiCyclicOrder.shift (π : MultiCyclicOrder M k) (p : ZMod (Fintype.card M * k)) :
    MultiCyclicOrder M k where
  toFun j := π (j + p)
  step_ne j := by
    have h := π.step_ne (j + p)
    rwa [add_right_comm]
  ncard_fiber m := by
    have hbij : Set.BijOn (fun j : ZMod (Fintype.card M * k) ↦ j + p)
        {j | π (j + p) = m} {j | π j = m} :=
      ⟨fun _ hj ↦ hj, fun _ _ _ _ h ↦ add_right_cancel h,
        fun j hj ↦ ⟨j - p, by simpa using hj, sub_add_cancel j p⟩⟩
    rw [ncard_eq_of_bijOn hbij, π.ncard_fiber m]

@[simp]
theorem MultiCyclicOrder.shift_apply (π : MultiCyclicOrder M k)
    (p j : ZMod (Fintype.card M * k)) :
    π.shift p j = π (j + p) :=
  rfl

/-- The edge of the complete graph `K(M)` traversed at step `j` of a multi-cyclic order `π`. -/
def MultiCyclicOrder.stepEdge (π : MultiCyclicOrder M k) (j : ZMod (Fintype.card M * k)) :
    (⊤ : SimpleGraph M).edgeSet :=
  ⟨s(π j, π (j + 1)), by simp [π.step_ne j]⟩

@[simp]
theorem MultiCyclicOrder.val_stepEdge (π : MultiCyclicOrder M k)
    (j : ZMod (Fintype.card M * k)) :
    (π.stepEdge j).1 = s(π j, π (j + 1)) :=
  rfl

/-- The vector `w^π ∈ ℝ^E(K_M)` counting the number of occurrences of each edge of `K(M)` in the
cyclic route generated by `π`. -/
noncomputable def multiCyclicOrderVec (π : MultiCyclicOrder M k)
    (e : (⊤ : SimpleGraph M).edgeSet) : ℝ :=
  ({j : ZMod (Fintype.card M * k) | s(π j, π (j + 1)) = e.1}.ncard : ℝ)

theorem multiCyclicOrderVec_def (π : MultiCyclicOrder M k)
    (e : (⊤ : SimpleGraph M).edgeSet) :
    multiCyclicOrderVec π e =
      ({j : ZMod (Fintype.card M * k) | s(π j, π (j + 1)) = e.1}.ncard : ℝ) :=
  rfl

@[simp]
theorem multiCyclicOrderVec_cast {k₁ k₂ : ℕ} [NeZero (Fintype.card M * k₁)]
    [NeZero (Fintype.card M * k₂)] (hk : k₁ = k₂) (π : MultiCyclicOrder M k₁) :
    multiCyclicOrderVec (π.cast hk) = multiCyclicOrderVec π := by
  subst hk; rfl

/-- Every coordinate of `multiCyclicOrderVec π` is nonnegative. -/
theorem multiCyclicOrderVec_nonneg (π : MultiCyclicOrder M k)
    (e : (⊤ : SimpleGraph M).edgeSet) :
    0 ≤ multiCyclicOrderVec π e := by
  rw [multiCyclicOrderVec_def]
  exact Nat.cast_nonneg _

/-- Summing a function `f` on `E(K_M)` weighted by `multiCyclicOrderVec π` equals the sum of
`f (π.stepEdge j)` over all `j : ZMod (|M| * k)`. -/
theorem sum_multiCyclicOrderVec_mul [Fintype (⊤ : SimpleGraph M).edgeSet]
    (π : MultiCyclicOrder M k) (f : (⊤ : SimpleGraph M).edgeSet → ℝ) :
    (∑ e : (⊤ : SimpleGraph M).edgeSet, multiCyclicOrderVec π e * f e) =
      ∑ j : ZMod (Fintype.card M * k), f (π.stepEdge j) := by
  classical
  have hfib : ∀ e : (⊤ : SimpleGraph M).edgeSet,
      multiCyclicOrderVec π e * f e =
        ∑ j ∈ Finset.univ.filter (fun j : ZMod (Fintype.card M * k) ↦ π.stepEdge j = e),
          f (π.stepEdge j) := by
    intro e
    have hset : {j : ZMod (Fintype.card M * k) | s(π j, π (j + 1)) = e.1} =
        ((Finset.univ.filter fun j : ZMod (Fintype.card M * k) ↦ π.stepEdge j = e) : Set _) := by
      ext j
      simp [MultiCyclicOrder.stepEdge, Subtype.ext_iff]
    rw [multiCyclicOrderVec_def, hset, Set.ncard_coe_finset, Finset.sum_filter]
    have hite :
        (∑ j : ZMod (Fintype.card M * k), if π.stepEdge j = e then f (π.stepEdge j) else 0) =
          ∑ j : ZMod (Fintype.card M * k), if π.stepEdge j = e then f e else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h <;> simp [h]
    rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  exact Finset.sum_fiberwise Finset.univ π.stepEdge (fun j ↦ f (π.stepEdge j))

/-- The sum of all coordinates of `multiCyclicOrderVec π` equals `Fintype.card M * k`. -/
theorem sum_multiCyclicOrderVec [Fintype (⊤ : SimpleGraph M).edgeSet]
    (π : MultiCyclicOrder M k) :
    (∑ e : (⊤ : SimpleGraph M).edgeSet, multiCyclicOrderVec π e) =
      ((Fintype.card M * k : ℕ) : ℝ) := by
  have h := sum_multiCyclicOrderVec_mul π (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  exact h

/-- Shifting the origin of a multi-cyclic order preserves `multiCyclicOrderVec`. -/
@[simp]
theorem multiCyclicOrderVec_shift (π : MultiCyclicOrder M k)
    (p : ZMod (Fintype.card M * k)) :
    multiCyclicOrderVec (π.shift p) = multiCyclicOrderVec π := by
  ext e
  rw [multiCyclicOrderVec_def, multiCyclicOrderVec_def]
  congr 1
  have hbij : Set.BijOn (fun j : ZMod (Fintype.card M * k) ↦ j + p)
      {j | s(π (j + p), π (j + 1 + p)) = e.1} {j | s(π j, π (j + 1)) = e.1} :=
    ⟨fun _ hj ↦ by simpa [add_right_comm] using hj,
      fun _ _ _ _ h ↦ add_right_cancel h,
      fun j hj ↦ ⟨j - p, by simpa [add_right_comm] using hj, sub_add_cancel j p⟩⟩
  exact ncard_eq_of_bijOn hbij

/-- For any 2-cut `q` of `M`, the sum of `multiCyclicOrderVec π e` over edges `e` crossing `q`
equals the number of steps `j` where `q.Crosses (π j) (π (j + 1))`. -/
theorem sum_crossing_multiCyclicOrderVec [Fintype (⊤ : SimpleGraph M).edgeSet]
    (π : MultiCyclicOrder M k) (q : TwoCut M) [DecidablePred q.CrossesEdge] :
    (∑ e : (⊤ : SimpleGraph M).edgeSet,
        if q.CrossesEdge e then multiCyclicOrderVec π e else 0) =
      ({j : ZMod (Fintype.card M * k) | q.Crosses (π j) (π (j + 1))}.ncard : ℝ) := by
  classical
  have h1 :
      (∑ e : (⊤ : SimpleGraph M).edgeSet,
          if q.CrossesEdge e then multiCyclicOrderVec π e else 0) =
        ∑ e : (⊤ : SimpleGraph M).edgeSet,
          multiCyclicOrderVec π e * (if q.CrossesEdge e then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [h1, sum_multiCyclicOrderVec_mul]
  have h2 :
      (∑ j : ZMod (Fintype.card M * k),
          if q.CrossesEdge (π.stepEdge j) then (1 : ℝ) else 0) =
        ∑ j : ZMod (Fintype.card M * k),
          if q.Crosses (π j) (π (j + 1)) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : q.CrossesEdge (π.stepEdge j) ↔ q.Crosses (π j) (π (j + 1)) := Iff.rfl
    simp [hiff]
  have hset : {j : ZMod (Fintype.card M * k) | q.Crosses (π j) (π (j + 1))} =
      ((Finset.univ.filter fun j : ZMod (Fintype.card M * k) ↦
        q.Crosses (π j) (π (j + 1))) : Set _) := by
    ext j; simp
  rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hset,
    Set.ncard_coe_finset]

end Props

end MultiCyclicOrder

/-! ### Edge Distances, Multi-Tours, and Semiperimeters -/

section MultiTours

/-- The distance between the endpoints of an edge of the complete graph `(⊤ : SimpleGraph M)` in
a pseudometric space `M`. -/
def edgeDist {M : Type*} [PseudoMetricSpace M] (e : (⊤ : SimpleGraph M).edgeSet) : ℝ :=
  Sym2.lift ⟨Dist.dist, fun _ _ ↦ dist_comm _ _⟩ e.1

@[simp, grind =]
theorem edgeDist_mk {M : Type*} [PseudoMetricSpace M] {u v : M}
    (huv : s(u, v) ∈ (⊤ : SimpleGraph M).edgeSet) :
    edgeDist ⟨s(u, v), huv⟩ = Dist.dist u v :=
  rfl

theorem edgeDist_nonneg {M : Type*} [PseudoMetricSpace M] (e : (⊤ : SimpleGraph M).edgeSet) :
    0 ≤ edgeDist e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ u v => exact dist_nonneg

/-- A multi-cyclic order `π` of multiplicity `k` on `M` is a *multi-tour* of a binary tree
`(G, ι)` if for every edge `e` of `G`, there are exactly `2 * k` steps `j` such that `π j` and
`π (j + 1)` lie in different parts of `hG.edgeCut e`. -/
def IsMultiTour {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {k : ℕ} [NeZero (Fintype.card M * k)]
    (π : MultiCyclicOrder M k) : Prop :=
  ∀ e : G.edgeSet,
    {j : ZMod (Fintype.card M * k) | (hG.edgeCut e).Crosses (π j) (π (j + 1))}.ncard = 2 * k

theorem isMultiTour_def {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {k : ℕ} [NeZero (Fintype.card M * k)]
    (π : MultiCyclicOrder M k) :
    IsMultiTour hG π = ∀ e : G.edgeSet,
      {j : ZMod (Fintype.card M * k) | (hG.edgeCut e).Crosses (π j) (π (j + 1))}.ncard = 2 * k :=
  rfl

@[simp, grind =]
theorem isMultiTour_iff {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    {hG : IsBinaryTree G ι} {k : ℕ} [NeZero (Fintype.card M * k)]
    {π : MultiCyclicOrder M k} :
    IsMultiTour hG π ↔ ∀ e : G.edgeSet,
      {j : ZMod (Fintype.card M * k) | (hG.edgeCut e).Crosses (π j) (π (j + 1))}.ncard = 2 * k :=
  Iff.rfl

theorem isMultiTour_cast {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    {hG : IsBinaryTree G ι} {k₁ k₂ : ℕ} [NeZero (Fintype.card M * k₁)]
    [NeZero (Fintype.card M * k₂)] (hk : k₁ = k₂) (π : MultiCyclicOrder M k₁) :
    IsMultiTour hG (π.cast hk) ↔ IsMultiTour hG π := by
  subst hk; rfl

/-- Shifting the origin of a multi-tour yields a multi-tour. -/
theorem IsMultiTour.shift {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    {hG : IsBinaryTree G ι} {k : ℕ} [NeZero (Fintype.card M * k)]
    {π : MultiCyclicOrder M k} (hπ : IsMultiTour hG π) (p : ZMod (Fintype.card M * k)) :
    IsMultiTour hG (π.shift p) := by
  rw [isMultiTour_iff] at hπ ⊢
  intro e
  have hbij : Set.BijOn (fun j : ZMod (Fintype.card M * k) ↦ j + p)
      {j | (hG.edgeCut e).Crosses (π.shift p j) (π.shift p (j + 1))}
      {j | (hG.edgeCut e).Crosses (π j) (π (j + 1))} :=
    ⟨fun _ hj ↦ by simpa [MultiCyclicOrder.shift_apply, add_right_comm] using hj,
      fun _ _ _ _ h ↦ add_right_cancel h,
      fun j hj ↦ ⟨j - p, by simpa [MultiCyclicOrder.shift_apply, add_right_comm] using hj,
        sub_add_cancel j p⟩⟩
  rw [ncard_eq_of_bijOn hbij]
  exact hπ e

/-- The *semiperimeter* `|π|_M` of a multi-cyclic order `π` of multiplicity `k` on a pseudometric
space `M`. -/
noncomputable def semiperimeter {M : Type*} [Fintype M] [PseudoMetricSpace M] {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k) : ℝ :=
  (1 / (2 * (k : ℝ))) * ∑ j : ZMod (Fintype.card M * k), Dist.dist (π j) (π (j + 1))

theorem semiperimeter_def {M : Type*} [Fintype M] [PseudoMetricSpace M] {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k) :
    semiperimeter π =
      (1 / (2 * (k : ℝ))) * ∑ j : ZMod (Fintype.card M * k), Dist.dist (π j) (π (j + 1)) :=
  rfl

/-- Expressing the semiperimeter `|π|_M` as `(1 / (2k)) ∑_e w^π_e |e|`. -/
theorem semiperimeter_eq_half_sum_multiCyclicOrderVec {M : Type*} [Fintype M]
    [PseudoMetricSpace M] [Fintype (⊤ : SimpleGraph M).edgeSet] {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k) :
    semiperimeter π =
      (1 / (2 * (k : ℝ))) *
        ∑ e : (⊤ : SimpleGraph M).edgeSet, multiCyclicOrderVec π e * edgeDist e := by
  rw [semiperimeter_def, sum_multiCyclicOrderVec_mul]
  rfl

/-- The semiperimeter of any multi-cyclic order is nonnegative. -/
theorem semiperimeter_nonneg {M : Type*} [Fintype M] [PseudoMetricSpace M] {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k) :
    0 ≤ semiperimeter π := by
  rw [semiperimeter_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- Shifting the origin of a multi-cyclic order preserves its semiperimeter. -/
@[simp]
theorem semiperimeter_shift {M : Type*} [Fintype M] [PseudoMetricSpace M] {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k)
    (p : ZMod (Fintype.card M * k)) :
    semiperimeter (π.shift p) = semiperimeter π := by
  classical
  rw [semiperimeter_eq_half_sum_multiCyclicOrderVec, semiperimeter_eq_half_sum_multiCyclicOrderVec,
    multiCyclicOrderVec_shift]

/-- Multi-cyclic orders with the same edge-multiplicity vector have equal multiplicities. -/
theorem multiplicity_eq_of_multiCyclicOrderVec_eq {M : Type*} [Fintype M] {k₁ k₂ : ℕ}
    [NeZero (Fintype.card M * k₁)] [NeZero (Fintype.card M * k₂)]
    {π₁ : MultiCyclicOrder M k₁} {π₂ : MultiCyclicOrder M k₂}
    (hvec : multiCyclicOrderVec π₁ = multiCyclicOrderVec π₂) :
    k₁ = k₂ := by
  classical
  have hsum := congrArg (fun w ↦ ∑ e : (⊤ : SimpleGraph M).edgeSet, w e) hvec
  rw [sum_multiCyclicOrderVec, sum_multiCyclicOrderVec] at hsum
  have hnat : Fintype.card M * k₁ = Fintype.card M * k₂ := Nat.cast_injective hsum
  have hpos : 0 < Fintype.card M := by have := π₁.two_le_card; omega
  exact Nat.eq_of_mul_eq_mul_left hpos hnat

/-- Multi-cyclic orders with the same edge-multiplicity vector have equal semiperimeters. -/
theorem semiperimeter_eq_of_multiCyclicOrderVec_eq {M : Type*} [Fintype M]
    [PseudoMetricSpace M] {k₁ k₂ : ℕ}
    [NeZero (Fintype.card M * k₁)] [NeZero (Fintype.card M * k₂)]
    {π₁ : MultiCyclicOrder M k₁} {π₂ : MultiCyclicOrder M k₂}
    (hvec : multiCyclicOrderVec π₁ = multiCyclicOrderVec π₂) :
    semiperimeter π₁ = semiperimeter π₂ := by
  classical
  obtain rfl := multiplicity_eq_of_multiCyclicOrderVec_eq hvec
  rw [semiperimeter_eq_half_sum_multiCyclicOrderVec, semiperimeter_eq_half_sum_multiCyclicOrderVec,
    hvec]

end MultiTours

/-! ### Boundary-Path Characterizations of Multi-Tours -/

section BoundaryPaths

/-- **Boundary-path characterization of multi-tours.** A multi-cyclic order `π` of multiplicity
`k` is a multi-tour of a binary tree `(G, ι)` if and only if every edge `e` of `G` belongs to the
unique tree path `hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))` for exactly `2 * k` steps `j`.
-/
theorem isMultiTour_iff_forall_edge_mem_uniquePath {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] (π : MultiCyclicOrder M k) :
    IsMultiTour hG π ↔
      ∀ e : G.edgeSet,
        {j : ZMod (Fintype.card M * k) |
          e.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard = 2 * k := by
  rw [isMultiTour_iff]
  refine forall_congr' fun e ↦ ?_
  have hset :
      {j : ZMod (Fintype.card M * k) | (hG.edgeCut e).Crosses (π j) (π (j + 1))} =
      {j : ZMod (Fintype.card M * k) |
        e.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} := by
    ext j
    exact hG.crosses_edgeCut_iff_mem_edges_uniquePath e (π j) (π (j + 1))
  rw [hset]

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) {v : V} (hv : v ∈ e) :
    v ∈ p.support := by
  induction e using Sym2.inductionOn with | _ x y =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges p he
    · exact Walk.snd_mem_support_of_mem_edges p he

private lemma card_edges_containing_vertex_le_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    (p.edges.filter (fun e ↦ v ∈ e)).length ≤ 2 := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    obtain ⟨hq, hx_notMem⟩ := (Walk.cons_isPath_iff hadj q).mp hp
    have hq_no_x : ∀ e ∈ q.edges, x ∉ e := fun e he hxe ↦
      hx_notMem (mem_support_of_mem_edges q he hxe)
    by_cases hvx : v = x
    · subst hvx
      have hfilt : (q.edges.filter (fun e ↦ v ∈ e)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by simpa using hq_no_x e he
      simp [Walk.edges_cons, hfilt]
    · by_cases hvy : v = y
      · subst hvy
        have hq_le_one : (q.edges.filter (fun e ↦ v ∈ e)).length ≤ 1 := by
          cases q with
          | nil => simp
          | @cons u' w z' hadj₂ q₂ =>
            obtain ⟨_, hu'_notMem⟩ := (Walk.cons_isPath_iff hadj₂ q₂).mp hq
            have hq₂_nil : (q₂.edges.filter (fun e ↦ v ∈ e)) = [] :=
              List.filter_eq_nil_iff.mpr fun e he ↦ by
                simpa using fun hve ↦ hu'_notMem (mem_support_of_mem_edges q₂ he hve)
            simp [Walk.edges_cons, hq₂_nil]
        simp only [Walk.edges_cons, List.filter_cons, Sym2.mem_mk_right, decide_true,
          ↓reduceIte, List.length_cons]
        omega
      · have hnot : v ∉ s(x, y) := by simp [hvx, hvy]
        simp only [Walk.edges_cons, List.filter_cons, decide_eq_true_eq, hnot, ↓reduceIte]
        exact ih hq

private lemma not_all_three_edges_mem_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (hv₁ : v ∈ e₁.1) (hv₂ : v ∈ e₂.1) (hv₃ : v ∈ e₃.1)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    ¬(e₁.1 ∈ p.edges ∧ e₂.1 ∈ p.edges ∧ e₃.1 ∈ p.edges) := by
  classical
  rintro ⟨hm₁, hm₂, hm₃⟩
  have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Sym2 V)) ⊆
      (p.edges.filter (fun e ↦ v ∈ e)).toFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases he with rfl | rfl | rfl
    exacts [⟨hm₁, hv₁⟩, ⟨hm₂, hv₂⟩, ⟨hm₃, hv₃⟩]
  have hcard3 : ({e₁.1, e₂.1, e₃.1} : Finset (Sym2 V)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ h23 (Subtype.ext h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ h12 (Subtype.ext h), fun h ↦ h13 (Subtype.ext h)⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 := List.toFinset_card_le (p.edges.filter (fun e ↦ v ∈ e))
  have hle3 := card_edges_containing_vertex_le_two hp v
  omega

private lemma exists_other_endpoint_of_mem {V : Type*} {e : Sym2 V} {v : V} (hv : v ∈ e) :
    ∃ w : V, e = s(v, w) := by
  induction e using Sym2.inductionOn with | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

private lemma exists_two_edges_at_internal_vertex_aux {V : Type*} {G : SimpleGraph V}
    {x y v : V} {p : G.Walk x y} (hp : p.IsPath) (hvx : v ≠ x) (hvy : v ≠ y)
    (hsupp : v ∈ p.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ s(v, w₁) ∈ p.edges ∧ s(v, w₂) ∈ p.edges := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hsupp
    exact False.elim (hvx hsupp)
  | @cons u c d hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hsupp
    rcases hsupp with rfl | hsupp_q
    · exact False.elim (hvx rfl)
    · by_cases hvc : v = c
      · subst hvc
        cases q with
        | nil => exact False.elim (hvy rfl)
        | @cons c w d hadj₂ q₂ =>
          obtain ⟨_, hu_notMem⟩ := (Walk.cons_isPath_iff hadj (Walk.cons hadj₂ q₂)).mp hp
          have huw : u ≠ w := fun h ↦ hu_notMem (by simp [h])
          refine ⟨u, w, huw, ?_, ?_⟩
          · simp [Walk.edges_cons, Sym2.eq_swap]
          · simp [Walk.edges_cons]
      · obtain ⟨w₁, w₂, hw_ne, h1, h2⟩ := ih hp.of_cons hvc hvy hsupp_q
        exact ⟨w₁, w₂, hw_ne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private lemma even_three_edges_mem_uniquePath {M V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {v : V} (hv_int : v ∉ Set.range ι)
    {e₁ e₂ e₃ : G.edgeSet} (hv₁ : v ∈ e₁.1) (hv₂ : v ∈ e₂.1) (hv₃ : v ∈ e₃.1)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (a b : M) :
    (e₁.1 ∈ (hG.isTree.uniquePath (ι a) (ι b)).edges →
      e₂.1 ∈ (hG.isTree.uniquePath (ι a) (ι b)).edges ∨
      e₃.1 ∈ (hG.isTree.uniquePath (ι a) (ι b)).edges) := by
  classical
  let _ := Fintype.ofFinite V
  intro hm₁
  obtain ⟨o₁, ho₁⟩ := exists_other_endpoint_of_mem hv₁
  obtain ⟨o₂, ho₂⟩ := exists_other_endpoint_of_mem hv₂
  obtain ⟨o₃, ho₃⟩ := exists_other_endpoint_of_mem hv₃
  let p := hG.isTree.uniquePath (ι a) (ι b)
  obtain ⟨w₁, w₂, hw_ne, hpw₁, hpw₂⟩ := exists_two_edges_at_internal_vertex_aux
    (hG.isTree.uniquePath_isPath (ι a) (ι b))
    (fun h ↦ hv_int ⟨a, h.symm⟩) (fun h ↦ hv_int ⟨b, h.symm⟩)
    (mem_support_of_mem_edges p hm₁ hv₁)
  have hdeg3 : G.degree v = 3 := hG.degree_eq_three_of_notMem hv_int
  have hfin : (G.neighborFinset v).card = 3 := by rwa [card_neighborFinset_eq_degree]
  have ho₁_mem : o₁ ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; change s(v, o₁) ∈ G.edgeSet; rw [← ho₁]; exact e₁.2
  have ho₂_mem : o₂ ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; change s(v, o₂) ∈ G.edgeSet; rw [← ho₂]; exact e₂.2
  have ho₃_mem : o₃ ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; change s(v, o₃) ∈ G.edgeSet; rw [← ho₃]; exact e₃.2
  have htri : ({o₁, o₂, o₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; apply h23; apply Subtype.ext; rw [ho₂, ho₃, h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · apply h12; apply Subtype.ext; rw [ho₁, ho₂, h]
      · apply h13; apply Subtype.ext; rw [ho₁, ho₃, h]
  have heq_set : ({o₁, o₂, o₃} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le (fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [ho₁_mem, ho₂_mem, ho₃_mem]) (by omega)
  have hw₁_adj : G.Adj v w₁ := p.adj_of_mem_edges hpw₁
  have hw₂_adj : G.Adj v w₂ := p.adj_of_mem_edges hpw₂
  have hw₁_mem : w₁ ∈ ({o₁, o₂, o₃} : Finset V) :=
    heq_set ▸ (mem_neighborFinset G v w₁).mpr hw₁_adj
  have hw₂_mem : w₂ ∈ ({o₁, o₂, o₃} : Finset V) :=
    heq_set ▸ (mem_neighborFinset G v w₂).mpr hw₂_adj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem hw₂_mem
  have hor : w₁ = o₂ ∨ w₁ = o₃ ∨ w₂ = o₂ ∨ w₂ = o₃ := by
    rcases hw₁_mem with h1 | h1 | h1 <;> rcases hw₂_mem with h2 | h2 | h2
    · exact False.elim (hw_ne (h1.trans h2.symm))
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
  rcases hor with h | h | h | h
  · left; rw [ho₂, ← h]; exact hpw₁
  · right; rw [ho₃, ← h]; exact hpw₁
  · left; rw [ho₂, ← h]; exact hpw₂
  · right; rw [ho₃, ← h]; exact hpw₂

/-- **Pair-traversal property of multi-tours at degree-`3` vertices.** Let `π` be a multi-tour of
multiplicity `k` of a binary tree `(G, ι)`, and let `e₁, e₂, e₃` be the three distinct edges
incident to an internal vertex `v`. Then exactly `k` boundary paths of `π` pass through both `e₁`
and `e₂`. -/
theorem ncard_boundaryPaths_through_pair_of_degree_three {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] {π : MultiCyclicOrder M k} (hπ : IsMultiTour hG π)
    {v : V} (hv_int : v ∉ Set.range ι) {e₁ e₂ e₃ : G.edgeSet}
    (hv₁ : v ∈ e₁.1) (hv₂ : v ∈ e₂.1) (hv₃ : v ∈ e₃.1)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    {j : ZMod (Fintype.card M * k) |
      e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
      e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard = k := by
  have hedge := (isMultiTour_iff_forall_edge_mem_uniquePath hG π).mp hπ
  have hsplit : ∀ (A B C : G.edgeSet), A ≠ B → A ≠ C → B ≠ C →
      v ∈ A.1 → v ∈ B.1 → v ∈ C.1 →
      {j : ZMod (Fintype.card M * k) |
        A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard =
      {j : ZMod (Fintype.card M * k) |
        A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        B.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard +
      {j : ZMod (Fintype.card M * k) |
        A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        C.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard := by
    intro A B C hAB hAC hBC hA hB hC
    have hunion :
        {j : ZMod (Fintype.card M * k) |
          A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} =
        {j : ZMod (Fintype.card M * k) |
          A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
          B.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} ∪
        {j : ZMod (Fintype.card M * k) |
          A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
          C.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun hpA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases even_three_edges_mem_uniquePath hG hv_int hA hB hC hAB hAC hBC (π j) (π (j + 1)) hpA
        with hpB | hpC
      exacts [Or.inl ⟨hpA, hpB⟩, Or.inr ⟨hpA, hpC⟩]
    have hdisj : Disjoint
        {j : ZMod (Fintype.card M * k) |
          A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
          B.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}
        {j : ZMod (Fintype.card M * k) |
          A.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
          C.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} := by
      rw [Set.disjoint_left]
      intro j h1 h2
      exact not_all_three_edges_mem_isPath
        (hG.isTree.uniquePath_isPath (ι (π j)) (ι (π (j + 1)))) hA hB hC hAB hAC hBC
        ⟨h1.1, h1.2, h2.2⟩
    rw [hunion, Set.ncard_union_eq hdisj]
  have hS₁ := hedge e₁
  have hS₂ := hedge e₂
  have hS₃ := hedge e₃
  have hc1 := hsplit e₁ e₂ e₃ h12 h13 h23 hv₁ hv₂ hv₃
  have hc2 := hsplit e₂ e₁ e₃ h12.symm h23 h13 hv₂ hv₁ hv₃
  have hc3 := hsplit e₃ e₁ e₂ h13.symm h23.symm h12 hv₃ hv₁ hv₂
  have hcomm12 :
      {j : ZMod (Fintype.card M * k) |
        e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard =
      {j : ZMod (Fintype.card M * k) |
        e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard := by
    congr 1; ext j; simp [and_comm]
  have hcomm13 :
      {j : ZMod (Fintype.card M * k) |
        e₃.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard =
      {j : ZMod (Fintype.card M * k) |
        e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₃.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard := by
    congr 1; ext j; simp [and_comm]
  have hcomm23 :
      {j : ZMod (Fintype.card M * k) |
        e₃.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard =
      {j : ZMod (Fintype.card M * k) |
        e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₃.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges}.ncard := by
    congr 1; ext j; simp [and_comm]
  omega

/-- **Moustache multiplicity identity.** If `(u, m₁, m₂)` is a moustache of a binary tree `(G, ι)`,
then every multi-tour `π` of multiplicity `k` traverses the edge `{m₁, m₂}` of `K(M)` exactly `k`
times (`multiCyclicOrderVec π ⟨s(m₁, m₂), _⟩ = k`). -/
theorem multiCyclicOrderVec_moustache_eq {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] {π : MultiCyclicOrder M k} (hπ : IsMultiTour hG π)
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    multiCyclicOrderVec π ⟨s(m₁, m₂), by simp [hm.ne]⟩ = (k : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  let e₁ : G.edgeSet := ⟨s(ι m₁, u), hm.adj_left⟩
  let e₂ : G.edgeSet := ⟨s(ι m₂, u), hm.adj_right⟩
  have hdeg3 : G.degree u = 3 := by simpa [ncard_neighborSet] using hm.ncard_neighborSet
  have hsub_card : ((G.neighborFinset u) \ {ι m₁, ι m₂}).card = 1 := by
    have hsub : ({ι m₁, ι m₂} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [(mem_neighborFinset G u _).mpr hm.adj_left.symm,
        (mem_neighborFinset G u _).mpr hm.adj_right.symm]
    have hpair : ({ι m₁, ι m₂} : Finset V).card = 2 :=
      Finset.card_pair (fun h ↦ hm.ne (ι.injective h))
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hdeg3, hpair]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsub_card
  have hw_mem : w ∈ (G.neighborFinset u) \ {ι m₁, ι m₂} := by simp [hw]
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    at hw_mem
  let e₃ : G.edgeSet := ⟨s(w, u), hw_mem.1.symm⟩
  have h12 : e₁ ≠ e₂ := fun h ↦ by
    have := congrArg Subtype.val h
    simp only [e₁, e₂, Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩
    · exact hm.ne (ι.injective h')
    · exact hm.adj_left.ne h'
  have h13 : e₁ ≠ e₃ := fun h ↦ by
    have := congrArg Subtype.val h
    simp only [e₁, e₃, Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩
    · exact hw_mem.2.1 h'.symm
    · exact hm.adj_left.ne h'
  have h23 : e₂ ≠ e₃ := fun h ↦ by
    have := congrArg Subtype.val h
    simp only [e₂, e₃, Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩
    · exact hw_mem.2.2 h'.symm
    · exact hm.adj_right.ne h'
  have hpair_card := ncard_boundaryPaths_through_pair_of_degree_three hG hπ (hm.notMem_range hG)
    (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) h12 h13 h23
  have hset_eq :
      {j : ZMod (Fintype.card M * k) | s(π j, π (j + 1)) = s(m₁, m₂)} =
      {j : ZMod (Fintype.card M * k) |
        e₁.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges ∧
        e₂.1 ∈ (hG.isTree.uniquePath (ι (π j)) (ι (π (j + 1)))).edges} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    rw [← hG.crosses_edgeCut_iff_mem_edges_uniquePath e₁,
      ← hG.crosses_edgeCut_iff_mem_edges_uniquePath e₂,
      hG.crosses_edgeCut_of_mem_edge (Sym2.mem_mk_left _ _),
      hG.crosses_edgeCut_of_mem_edge (Sym2.mem_mk_left _ _)]
    simp only [Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, hm.ne.symm⟩, Or.inr ⟨rfl, hm.ne⟩⟩
      · exact ⟨Or.inr ⟨rfl, hm.ne.symm⟩, Or.inl ⟨rfl, hm.ne⟩⟩
    · rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact False.elim (hm.ne rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hm.ne rfl)
  rw [multiCyclicOrderVec_def, hset_eq, hpair_card]

end BoundaryPaths

/-! ### Equivalence, Addition, Scalar Multiples, and Irreducibility -/

section Algebra

/-- Two multi-cyclic orders `α` and `β` on `M` are *equivalent* if they induce the same edge
multiplicity vector `multiCyclicOrderVec α = multiCyclicOrderVec β`. -/
def MultiTourEquiv {M : Type*} [Fintype M] {k₁ k₂ : ℕ}
    [NeZero (Fintype.card M * k₁)] [NeZero (Fintype.card M * k₂)]
    (α : MultiCyclicOrder M k₁) (β : MultiCyclicOrder M k₂) : Prop :=
  multiCyclicOrderVec α = multiCyclicOrderVec β

private def zmodSumEquiv (n k l : ℕ) [NeZero (n * k)] [NeZero (n * l)]
    [NeZero (n * (k + l))] :
    ZMod (n * k) ⊕ ZMod (n * l) ≃ ZMod (n * (k + l)) where
  toFun := Sum.elim (fun i ↦ ((i.val : ℕ) : ZMod (n * (k + l))))
    (fun i ↦ ((n * k + i.val : ℕ) : ZMod (n * (k + l))))
  invFun j :=
    if j.val < n * k then .inl ((j.val : ℕ) : ZMod (n * k))
    else .inr (((j.val - n * k : ℕ) : ZMod (n * l)))
  left_inv s := by
    cases s with
    | inl i =>
      dsimp only
      have hi : i.val < n * k := ZMod.val_lt i
      have hv : (((i.val : ℕ) : ZMod (n * (k + l)))).val = i.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]
      split_ifs with h
      · simp only [Sum.elim_inl] at h ⊢
        rw [hv, ZMod.natCast_zmod_val]
      · simp only [Sum.elim_inl] at h
        omega
    | inr i =>
      dsimp only
      have hi : i.val < n * l := ZMod.val_lt i
      have hv : (((n * k + i.val : ℕ) : ZMod (n * (k + l)))).val = n * k + i.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]
      split_ifs with h
      · simp only [Sum.elim_inr] at h
        omega
      · simp only [Sum.elim_inr] at h ⊢
        rw [hv, Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
  right_inv j := by
    dsimp only
    have hj : j.val < n * (k + l) := ZMod.val_lt j
    split_ifs with h
    · simp only [Sum.elim_inl]
      have hv : (((j.val : ℕ) : ZMod (n * k))).val = j.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
      rw [hv, ZMod.natCast_zmod_val]
    · simp only [Sum.elim_inr]
      have hmul : n * (k + l) = n * k + n * l := Nat.mul_add n k l
      have hsub : j.val - n * k < n * l := by omega
      have hv : (((j.val - n * k : ℕ) : ZMod (n * l))).val = j.val - n * k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsub]
      have hadd : n * k + (j.val - n * k) = j.val := by omega
      rw [hv, hadd, ZMod.natCast_zmod_val]

private lemma zmodSumEquiv_inl_val {n k l : ℕ} [NeZero (n * k)] [NeZero (n * l)]
    [NeZero (n * (k + l))] (i : ZMod (n * k)) :
    (zmodSumEquiv n k l (.inl i)).val = i.val := by
  have hi : i.val < n * k := ZMod.val_lt i
  change (((i.val : ℕ) : ZMod (n * (k + l)))).val = i.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]

private lemma zmodSumEquiv_inr_val {n k l : ℕ} [NeZero (n * k)] [NeZero (n * l)]
    [NeZero (n * (k + l))] (i : ZMod (n * l)) :
    (zmodSumEquiv n k l (.inr i)).val = n * k + i.val := by
  have hi : i.val < n * l := ZMod.val_lt i
  change (((n * k + i.val : ℕ) : ZMod (n * (k + l)))).val = n * k + i.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]

private lemma zmod_val_one_of_one_lt (m : ℕ) (hm : 1 < m) :
    (1 : ZMod m).val = 1 := by
  have h1 : (1 : ZMod m) = ((1 : ℕ) : ZMod m) := Nat.cast_one.symm
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hm]

private lemma zmodSumEquiv_inl_add_one {n k l : ℕ} [NeZero (n * k)] [NeZero (n * l)]
    [NeZero (n * (k + l))] (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 2 ≤ n) (i : ZMod (n * k)) :
    zmodSumEquiv n k l (.inl i) + 1 =
      if i.val + 1 < n * k then zmodSumEquiv n k l (.inl (i + 1))
      else zmodSumEquiv n k l (.inr 0) := by
  have hnk2 : 2 ≤ n * k := by nlinarith
  have hnl2 : 2 ≤ n * l := by nlinarith
  have hnkl2 : 2 ≤ n * (k + l) := by nlinarith
  have hlt := ZMod.val_lt i
  apply ZMod.val_injective
  rw [ZMod.val_add, zmod_val_one_of_one_lt _ (by omega), zmodSumEquiv_inl_val]
  split_ifs with h
  · rw [zmodSumEquiv_inl_val, ZMod.val_add, zmod_val_one_of_one_lt _ (by omega),
      Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]
  · have hlast : i.val + 1 = n * k := by omega
    rw [zmodSumEquiv_inr_val, ZMod.val_zero, add_zero, hlast,
      Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega)]

private lemma zmodSumEquiv_inr_add_one {n k l : ℕ} [NeZero (n * k)] [NeZero (n * l)]
    [NeZero (n * (k + l))] (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 2 ≤ n) (i : ZMod (n * l)) :
    zmodSumEquiv n k l (.inr i) + 1 =
      if i.val + 1 < n * l then zmodSumEquiv n k l (.inr (i + 1))
      else zmodSumEquiv n k l (.inl 0) := by
  have hnk2 : 2 ≤ n * k := by nlinarith
  have hnl2 : 2 ≤ n * l := by nlinarith
  have hnkl2 : 2 ≤ n * (k + l) := by nlinarith
  have hlt := ZMod.val_lt i
  apply ZMod.val_injective
  rw [ZMod.val_add, zmod_val_one_of_one_lt _ (by omega), zmodSumEquiv_inr_val]
  split_ifs with h
  · rw [zmodSumEquiv_inr_val, ZMod.val_add, zmod_val_one_of_one_lt _ (by omega),
      Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by rw [Nat.mul_add]; omega), add_assoc]
  · have hlast : i.val + 1 = n * l := by omega
    have hsum : n * k + i.val + 1 = n * (k + l) := by rw [Nat.mul_add]; omega
    rw [zmodSumEquiv_inl_val, ZMod.val_zero, hsum, Nat.mod_self]

/-- Sequential concatenation of two multi-tours `α` (of multiplicity `k`) and `β` (of multiplicity
`l`) after shifting `α` so that `α(0) = β(0)`, producing a multi-tour `γ` of multiplicity `k + l`
with `multiCyclicOrderVec γ = multiCyclicOrderVec α + multiCyclicOrderVec β`. -/
theorem MultiTour.exists_concat {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k l : ℕ}
    [NeZero (Fintype.card M * k)] [NeZero (Fintype.card M * l)]
    [NeZero (Fintype.card M * (k + l))]
    {α : MultiCyclicOrder M k} (hα : IsMultiTour hG α)
    {β : MultiCyclicOrder M l} (hβ : IsMultiTour hG β) :
    ∃ γ : MultiCyclicOrder M (k + l),
      IsMultiTour hG γ ∧ multiCyclicOrderVec γ = multiCyclicOrderVec α + multiCyclicOrderVec β := by
  classical
  have hk_pos : 1 ≤ k := α.one_le_multiplicity
  have hl_pos : 1 ≤ l := β.one_le_multiplicity
  have hn_pos : 2 ≤ Fintype.card M := α.two_le_card
  have hfib_pos : 0 < {j : ZMod (Fintype.card M * k) | α j = β 0}.ncard := by
    rw [α.ncard_fiber (β 0)]; omega
  obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite _)).mp hfib_pos
  let α' : MultiCyclicOrder M k := α.shift p
  have h0 : α' 0 = β 0 := by simpa [α'] using hp
  let φ := zmodSumEquiv (Fintype.card M) k l
  let toFun : ZMod (Fintype.card M * (k + l)) → M := fun j ↦ Sum.elim α' β (φ.symm j)
  have hstep : ∀ s : ZMod (Fintype.card M * k) ⊕ ZMod (Fintype.card M * l),
      (toFun (φ s), toFun (φ s + 1)) =
        Sum.elim (fun i ↦ (α' i, α' (i + 1))) (fun i ↦ (β i, β (i + 1))) s := by
    intro s
    cases s with
    | inl i =>
      have h1 : toFun (φ (.inl i)) = α' i := by simp [toFun]
      refine Prod.ext h1 ?_
      change toFun (zmodSumEquiv (Fintype.card M) k l (.inl i) + 1) = α' (i + 1)
      rw [zmodSumEquiv_inl_add_one hk_pos hl_pos hn_pos i]
      split_ifs with h
      · simp [toFun, φ]
      · have hlast : i.val + 1 = Fintype.card M * k := by have := ZMod.val_lt i; omega
        have hnk2 : 2 ≤ Fintype.card M * k := by nlinarith
        have hi0 : i + 1 = 0 := by
          apply ZMod.val_injective
          rw [ZMod.val_add, zmod_val_one_of_one_lt _ (by omega), hlast, Nat.mod_self,
            ZMod.val_zero]
        simp [toFun, φ, hi0, h0]
    | inr i =>
      have h1 : toFun (φ (.inr i)) = β i := by simp [toFun]
      refine Prod.ext h1 ?_
      change toFun (zmodSumEquiv (Fintype.card M) k l (.inr i) + 1) = β (i + 1)
      rw [zmodSumEquiv_inr_add_one hk_pos hl_pos hn_pos i]
      split_ifs with h
      · simp [toFun, φ]
      · have hlast : i.val + 1 = Fintype.card M * l := by have := ZMod.val_lt i; omega
        have hnl2 : 2 ≤ Fintype.card M * l := by nlinarith
        have hi0 : i + 1 = 0 := by
          apply ZMod.val_injective
          rw [ZMod.val_add, zmod_val_one_of_one_lt _ (by omega), hlast, Nat.mod_self,
            ZMod.val_zero]
        simp [toFun, φ, hi0, h0]
  have hncard_sum :
      ∀ (P : ZMod (Fintype.card M * k) → Prop) (Q : ZMod (Fintype.card M * l) → Prop),
        {s : ZMod (Fintype.card M * k) ⊕ ZMod (Fintype.card M * l) | Sum.elim P Q s}.ncard =
          {i | P i}.ncard + {i | Q i}.ncard := by
    intro P Q
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    have heq :
        ({s : ZMod (Fintype.card M * k) ⊕ ZMod (Fintype.card M * l) | Sum.elim P Q s}.toFinset) =
        (Finset.univ.filter (fun i ↦ P i)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter (fun i ↦ Q i)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext s; cases s <;> simp
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i ↦ P i)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun i ↦ Q i)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; exact Sum.inl_ne_inr h.symm
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    congr 1 <;> [congr 1; congr 1] <;> ext i <;> simp
  let γ : MultiCyclicOrder M (k + l) :=
    { toFun := toFun
      step_ne := fun j ↦ by
        obtain ⟨s, rfl⟩ := φ.surjective j
        have hs := hstep s
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, Prod.mk.injEq] at hs
          rw [hs.1, hs.2]; exact α'.step_ne i
        | inr i =>
          simp only [Sum.elim_inr, Prod.mk.injEq] at hs
          rw [hs.1, hs.2]; exact β.step_ne i
      ncard_fiber := fun m ↦ by
        have hbij : Set.BijOn φ.symm
            {j : ZMod (Fintype.card M * (k + l)) | toFun j = m}
            {s : ZMod (Fintype.card M * k) ⊕ ZMod (Fintype.card M * l) |
              Sum.elim (fun i ↦ α' i = m) (fun i ↦ β i = m) s} :=
          ⟨fun _ hj ↦ by cases h : φ.symm _ <;> simp_all [toFun],
            fun _ _ _ _ h ↦ φ.symm.injective h,
            fun s hs ↦ ⟨φ s, by cases s <;> simpa [toFun] using hs, φ.symm_apply_apply s⟩⟩
        rw [ncard_eq_of_bijOn hbij, hncard_sum, α'.ncard_fiber m, β.ncard_fiber m] }
  have hvec : multiCyclicOrderVec γ = multiCyclicOrderVec α + multiCyclicOrderVec β := by
    ext e
    simp only [Pi.add_apply, multiCyclicOrderVec_def]
    have hbij : Set.BijOn φ.symm
        {j : ZMod (Fintype.card M * (k + l)) | s(γ j, γ (j + 1)) = e.1}
        {s : ZMod (Fintype.card M * k) ⊕ ZMod (Fintype.card M * l) |
          Sum.elim (fun i ↦ s(α' i, α' (i + 1)) = e.1)
            (fun i ↦ s(β i, β (i + 1)) = e.1) s} :=
      ⟨fun j hj ↦ by
        obtain ⟨s, rfl⟩ := φ.surjective j
        simp only [Set.mem_ofPred_eq, φ.symm_apply_apply] at hj ⊢
        have hs := hstep s
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, Prod.mk.injEq] at hs
          have h1 : γ (φ (.inl i)) = α' i := hs.1
          have h2 : γ (φ (.inl i) + 1) = α' (i + 1) := hs.2
          rw [h1, h2] at hj; exact hj
        | inr i =>
          simp only [Sum.elim_inr, Prod.mk.injEq] at hs
          have h1 : γ (φ (.inr i)) = β i := hs.1
          have h2 : γ (φ (.inr i) + 1) = β (i + 1) := hs.2
          rw [h1, h2] at hj; exact hj,
       fun _ _ _ _ h ↦ φ.symm.injective h,
       fun s hs ↦ ⟨φ s, by
        simp only [Set.mem_ofPred_eq] at hs ⊢
        have hs' := hstep s
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, Prod.mk.injEq] at hs'
          have h1 : γ (φ (.inl i)) = α' i := hs'.1
          have h2 : γ (φ (.inl i) + 1) = α' (i + 1) := hs'.2
          rw [h1, h2]; exact hs
        | inr i =>
          simp only [Sum.elim_inr, Prod.mk.injEq] at hs'
          have h1 : γ (φ (.inr i)) = β i := hs'.1
          have h2 : γ (φ (.inr i) + 1) = β (i + 1) := hs'.2
          rw [h1, h2]; exact hs,
        φ.symm_apply_apply s⟩⟩
    have hα'_vec :
        {i : ZMod (Fintype.card M * k) | s(α' i, α' (i + 1)) = e.1}.ncard =
        {i : ZMod (Fintype.card M * k) | s(α i, α (i + 1)) = e.1}.ncard := by
      have hv := congrFun (multiCyclicOrderVec_shift α p) e
      rw [multiCyclicOrderVec_def, multiCyclicOrderVec_def] at hv
      exact Nat.cast_injective hv
    rw [ncard_eq_of_bijOn hbij, hncard_sum, hα'_vec, Nat.cast_add]
  refine ⟨γ, ?_, hvec⟩
  rw [isMultiTour_iff]
  intro e
  have hsum_cut := congrArg (fun w ↦
    ∑ f : (⊤ : SimpleGraph M).edgeSet, if (hG.edgeCut e).CrossesEdge f then w f else 0) hvec
  have hdistrib :
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (hG.edgeCut e).CrossesEdge f then
          (multiCyclicOrderVec α + multiCyclicOrderVec β) f else 0) =
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (hG.edgeCut e).CrossesEdge f then multiCyclicOrderVec α f else 0) +
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (hG.edgeCut e).CrossesEdge f then multiCyclicOrderVec β f else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  rw [hdistrib, sum_crossing_multiCyclicOrderVec γ, sum_crossing_multiCyclicOrderVec α,
    sum_crossing_multiCyclicOrderVec β] at hsum_cut
  rw [isMultiTour_iff] at hα hβ
  rw [hα e, hβ e, ← Nat.cast_add] at hsum_cut
  have hnat :
      {j : ZMod (Fintype.card M * (k + l)) |
        (hG.edgeCut e).Crosses (γ j) (γ (j + 1))}.ncard = 2 * k + 2 * l :=
    Nat.cast_injective hsum_cut
  omega

/-- Positive integer multiples of a multi-tour `α` of multiplicity `k` exist as multi-tours of
multiplicity `m * k` with edge-multiplicity vector `m • multiCyclicOrderVec α`. -/
theorem MultiTour.exists_nsmul {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] {α : MultiCyclicOrder M k} (hα : IsMultiTour hG α) :
    ∀ (m : ℕ), 1 ≤ m → ∀ [NeZero (Fintype.card M * (m * k))],
      ∃ γ : MultiCyclicOrder M (m * k),
        IsMultiTour hG γ ∧ multiCyclicOrderVec γ = (m : ℝ) • multiCyclicOrderVec α
  | 0, hm, _ => by omega
  | 1, _, _ => by
    refine ⟨α.cast (one_mul k).symm, ?_, ?_⟩
    · rw [isMultiTour_cast]; exact hα
    · rw [multiCyclicOrderVec_cast]; simp
  | m + 2, _, _ => by
    have hk_pos : 1 ≤ k := α.one_le_multiplicity
    have hn_pos : 2 ≤ Fintype.card M := α.two_le_card
    have : NeZero (Fintype.card M * ((m + 1) * k)) :=
      ⟨(Nat.mul_pos (by omega) (Nat.mul_pos (by omega : 1 ≤ m + 1) hk_pos)).ne'⟩
    have hmk_eq : (m + 1) * k + k = (m + 2) * k := by ring
    have : NeZero (Fintype.card M * ((m + 1) * k + k)) := by
      rw [hmk_eq]; infer_instance
    obtain ⟨γ₀, hγ₀, hvec₀⟩ := MultiTour.exists_nsmul hG hα (m + 1) (by omega)
    obtain ⟨γ₁, hγ₁, hvec₁⟩ := MultiTour.exists_concat hG hγ₀ hα
    refine ⟨γ₁.cast hmk_eq, ?_, ?_⟩
    · rw [isMultiTour_cast]; exact hγ₁
    · rw [multiCyclicOrderVec_cast, hvec₁, hvec₀]
      ext e
      simp
      ring

/-- A multi-tour `μ` of a binary tree `(G, ι)` is *irreducible* if any decomposition
`m • w^μ = w^{π₁} + w^{π₂}` (`m ≥ 1`) into multi-tours `π₁, π₂` of `G` forces `w^{π₁} = r • w^μ`
and `w^{π₂} = (m - r) • w^μ` for some `r ≤ m`. -/
def IsIrreducibleMultiTour {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] (μ : MultiCyclicOrder M k) : Prop :=
  IsMultiTour hG μ ∧
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (k₁ k₂ : ℕ) [NeZero (Fintype.card M * k₁)] [NeZero (Fintype.card M * k₂)]
        (π₁ : MultiCyclicOrder M k₁) (π₂ : MultiCyclicOrder M k₂),
        IsMultiTour hG π₁ → IsMultiTour hG π₂ →
        (m : ℝ) • multiCyclicOrderVec μ = multiCyclicOrderVec π₁ + multiCyclicOrderVec π₂ →
        ∃ r : ℕ, r ≤ m ∧
          multiCyclicOrderVec π₁ = (r : ℝ) • multiCyclicOrderVec μ ∧
          multiCyclicOrderVec π₂ = ((m - r : ℕ) : ℝ) • multiCyclicOrderVec μ

end Algebra

end Papers.arxiv_2607_27211
