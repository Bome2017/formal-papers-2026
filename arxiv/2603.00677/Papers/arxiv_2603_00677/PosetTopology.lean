module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Poset Closure, Mouth, and Alexandroff $T_0$ Duality

This module formalizes the order-topological foundations of combinatorial multivector fields on
preorders and partial orders, establishing:

1. Downward poset closure `Papers.arxiv_2603_00677.posetClosure` and poset mouth
   `Papers.arxiv_2603_00677.posetMouth`, together with monotonicity, idempotence, and lower-set
   characterizations.
2. Identification of the upper-set Alexandroff topology `Topology.upperSet X` with downward
   poset closure (`Papers.arxiv_2603_00677.closure_upperSet_eq_posetClosure`), and the
   equivalence between local closedness and order-convexity
   (`Papers.arxiv_2603_00677.isLocallyClosed_upperSet_iff_ordConnected`).
3. Specialization partial order `Papers.arxiv_2603_00677.t0SpecializationPartialOrder` of a
   $T_0$ topology and Alexandroff's finite bijection
   `Papers.arxiv_2603_00677.finiteT0TopologyEquivPartialOrder` between $T_0$ topologies and
   partial orders on a finite type.

## Main declarations

- `Papers.arxiv_2603_00677.posetClosure`,
  `Papers.arxiv_2603_00677.posetClosure_def`,
  `Papers.arxiv_2603_00677.mem_posetClosure_iff`,
  `Papers.arxiv_2603_00677.posetClosure_eq_self_iff_isLowerSet`:
  downward poset closure $\mathrm{cl}(A)$ and its lower-set API.
- `Papers.arxiv_2603_00677.posetMouth`,
  `Papers.arxiv_2603_00677.posetMouth_def`,
  `Papers.arxiv_2603_00677.mem_posetMouth_iff`,
  `Papers.arxiv_2603_00677.posetMouth_union_self`:
  poset mouth $\mathrm{mo}(A) = \mathrm{cl}(A) \setminus A$ and decomposition of $\mathrm{cl}(A)$.
- `Papers.arxiv_2603_00677.isOpen_upperSet_iff`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_iff`,
  `Papers.arxiv_2603_00677.closure_upperSet_eq_posetClosure`,
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_iff_isClosed_posetMouth`,
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_iff_ordConnected`:
  Alexandroff upper-set topology, closure, and local closedness vs. `OrdConnected`.
- `Papers.arxiv_2603_00677.t0Space_upperSet`,
  `Papers.arxiv_2603_00677.t0SpecializationPartialOrder`,
  `Papers.arxiv_2603_00677.t0SpecializationPartialOrder_le_iff`,
  `Papers.arxiv_2603_00677.finiteT0TopologyEquivPartialOrder`:
  specialization partial order and finite Alexandroff $T_0$ duality.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- Definition (Finite poset, lines 398--410):
  `Papers.arxiv_2603_00677.posetClosure`, `Papers.arxiv_2603_00677.posetMouth`.
- `\label{thm:finite_top}` (Alexandroff $T_0$ correspondence, lines 412--422):
  `Papers.arxiv_2603_00677.isOpen_upperSet_iff`,
  `Papers.arxiv_2603_00677.isClosed_upperSet_iff`,
  `Papers.arxiv_2603_00677.closure_upperSet_eq_posetClosure`,
  `Papers.arxiv_2603_00677.t0Space_upperSet`,
  `Papers.arxiv_2603_00677.t0SpecializationPartialOrder`,
  `Papers.arxiv_2603_00677.finiteT0TopologyEquivPartialOrder`.
- Definition (Locally closed set, lines 424--432):
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_iff_isClosed_posetMouth`,
  `Papers.arxiv_2603_00677.isLocallyClosed_upperSet_iff_ordConnected`.
-/

public section

namespace Papers.arxiv_2603_00677

open Set

section PosetClosureAndMouth
variable {X : Type*}

section LE
variable [LE X]

/-- Downward poset closure $\mathrm{cl}(A) = \{x \in X \mid \exists a \in A,\ x \le a\}$. -/
def posetClosure (A : Set X) : Set X := {x : X | ∃ a ∈ A, x ≤ a}

/-- Definitional equation for `posetClosure`. -/
theorem posetClosure_def (A : Set X) :
    posetClosure A = {x : X | ∃ a ∈ A, x ≤ a} := by rfl

/-- Membership characterization of `posetClosure`. -/
@[simp, grind =] theorem mem_posetClosure_iff {A : Set X} {x : X} :
    x ∈ posetClosure A ↔ ∃ a ∈ A, x ≤ a := by rfl

/-- The downward poset closure of the empty set is empty. -/
@[simp] theorem posetClosure_empty : posetClosure (∅ : Set X) = ∅ := by ext; simp

/-- `posetClosure` distributes over binary unions. -/
@[simp] theorem posetClosure_union (A B : Set X) :
    posetClosure (A ∪ B) = posetClosure A ∪ posetClosure B := by
  ext; simp [or_and_right, exists_or]

/-- `posetClosure` is monotone under set inclusion. -/
@[gcongr, mono] theorem posetClosure_mono : Monotone (posetClosure (X := X)) :=
  fun _ _ hAB _ ⟨a, ha, hxa⟩ ↦ ⟨a, hAB ha, hxa⟩

/-- Poset mouth $\mathrm{mo}(A) = \mathrm{cl}(A) \setminus A$. -/
def posetMouth (A : Set X) : Set X := posetClosure A \ A

/-- Definitional equation for `posetMouth`. -/
theorem posetMouth_def (A : Set X) :
    posetMouth A = posetClosure A \ A := by rfl

/-- Membership characterization of `posetMouth`. -/
@[simp, grind =] theorem mem_posetMouth_iff {A : Set X} {x : X} :
    x ∈ posetMouth A ↔ x ∈ posetClosure A ∧ x ∉ A := by rfl

/-- The poset mouth of the empty set is empty. -/
@[simp] theorem posetMouth_empty : posetMouth (∅ : Set X) = ∅ := by ext; simp

/-- The mouth of `A` is contained in `posetClosure A`. -/
theorem posetMouth_subset_posetClosure (A : Set X) : posetMouth A ⊆ posetClosure A :=
  Set.sdiff_subset

/-- Every subset `A` is disjoint from its mouth `posetMouth A`. -/
theorem disjoint_posetMouth (A : Set X) : Disjoint A (posetMouth A) := disjoint_sdiff_self_right

end LE

section Preorder
variable [Preorder X]

/-- Every subset `A` is contained in `posetClosure A`. -/
theorem subset_posetClosure (A : Set X) : A ⊆ posetClosure A := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- The downward poset closure of a singleton `{a}` is `Set.Iic a`. -/
@[simp] theorem posetClosure_singleton (a : X) : posetClosure ({a} : Set X) = Iic a := by
  ext; simp

/-- The downward poset closure of `Set.univ` is `Set.univ`. -/
@[simp] theorem posetClosure_univ : posetClosure (univ : Set X) = univ :=
  eq_univ_of_subset (subset_posetClosure univ) rfl

/-- `posetClosure A` is always a lower set. -/
theorem isLowerSet_posetClosure (A : Set X) : IsLowerSet (posetClosure A) :=
  fun _ _ hxy ⟨a, ha, hxa⟩ ↦ ⟨a, ha, hxy.trans hxa⟩

/-- `posetClosure` is idempotent on any preorder. -/
@[simp] theorem posetClosure_idem (A : Set X) :
    posetClosure (posetClosure A) = posetClosure A :=
  Subset.antisymm (fun _ ⟨_, ⟨a, ha, hya⟩, hxy⟩ ↦ ⟨a, ha, hxy.trans hya⟩)
    (subset_posetClosure _)

/-- `posetClosure A = A` holds if and only if `A` is a lower set. -/
theorem posetClosure_eq_self_iff_isLowerSet {A : Set X} : posetClosure A = A ↔ IsLowerSet A :=
  ⟨fun h ↦ h ▸ isLowerSet_posetClosure A,
    fun h ↦ Subset.antisymm (fun _ ⟨_, ha, hxa⟩ ↦ h hxa ha) (subset_posetClosure A)⟩

/-- The poset mouth of `Set.univ` is empty. -/
@[simp] theorem posetMouth_univ : posetMouth (univ : Set X) = ∅ := by ext; simp

/-- Unioning `posetMouth A` with `A` recovers `posetClosure A`. -/
@[simp] theorem posetMouth_union_self (A : Set X) : posetMouth A ∪ A = posetClosure A :=
  Set.sdiff_union_of_subset (subset_posetClosure A)

/-- Unioning `A` with `posetMouth A` recovers `posetClosure A`. -/
@[simp] theorem self_union_posetMouth (A : Set X) : A ∪ posetMouth A = posetClosure A := by
  rw [union_comm, posetMouth_union_self]

/-- In `Topology.upperSet X`, open sets are upper sets. -/
theorem isOpen_upperSet_iff {U : Set X} :
    @IsOpen X (Topology.upperSet X) U ↔ IsUpperSet U := .rfl

/-- In `Topology.upperSet X`, closed sets are lower sets. -/
theorem isClosed_upperSet_iff {C : Set X} :
    @IsClosed X (Topology.upperSet X) C ↔ IsLowerSet C := by
  let _ : TopologicalSpace X := Topology.upperSet X
  exact Topology.IsUpperSet.isClosed_iff_isLower

/-- Topological closure in `Topology.upperSet X` coincides with `posetClosure`. -/
theorem closure_upperSet_eq_posetClosure (A : Set X) :
    @closure X (Topology.upperSet X) A = posetClosure A := by
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [Topology.IsUpperSet.closure_eq_lowerClosure]; ext; simp [mem_lowerClosure]

/-- In `Topology.upperSet X`, `A` is locally closed iff `posetMouth A` is closed. -/
theorem isLocallyClosed_upperSet_iff_isClosed_posetMouth {A : Set X} :
    @IsLocallyClosed X (Topology.upperSet X) A ↔
      @IsClosed X (Topology.upperSet X) (posetMouth A) := by
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff,
    closure_upperSet_eq_posetClosure]
  rfl

/-- In `Topology.upperSet X`, `A` is locally closed iff `A` is order-convex (`OrdConnected`). -/
theorem isLocallyClosed_upperSet_iff_ordConnected {A : Set X} :
    @IsLocallyClosed X (Topology.upperSet X) A ↔ OrdConnected A := by
  rw [isLocallyClosed_upperSet_iff_isClosed_posetMouth, isClosed_upperSet_iff]
  refine ⟨fun h ↦ ⟨fun x hx z hz y ⟨hxy, hyz⟩ ↦ ?_⟩,
    fun h z y hyz ⟨⟨a, ha, hza⟩, hzA⟩ ↦
      ⟨⟨a, ha, hyz.trans hza⟩, fun hyA ↦ hzA (h.out hyA ha ⟨hyz, hza⟩)⟩⟩
  by_contra hyA; exact (h hxy ⟨⟨z, hz, hyz⟩, hyA⟩).2 hx

/-- `∅` is locally closed in `Topology.upperSet X`. -/
theorem isLocallyClosed_upperSet_empty :
    @IsLocallyClosed X (Topology.upperSet X) (∅ : Set X) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr ordConnected_empty

/-- `Set.univ` is locally closed in `Topology.upperSet X`. -/
theorem isLocallyClosed_upperSet_univ :
    @IsLocallyClosed X (Topology.upperSet X) (univ : Set X) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr ordConnected_univ

/-- Binary intersections of locally closed sets in `Topology.upperSet X` are locally closed. -/
theorem isLocallyClosed_upperSet_inter {A B : Set X}
    (hA : @IsLocallyClosed X (Topology.upperSet X) A)
    (hB : @IsLocallyClosed X (Topology.upperSet X) B) :
    @IsLocallyClosed X (Topology.upperSet X) (A ∩ B) := by
  let _ : TopologicalSpace X := Topology.upperSet X; exact hA.inter hB

end Preorder

section PartialOrder

/-- For any partial order on `X`, `Topology.upperSet X` is a $T_0$ space. -/
theorem t0Space_upperSet [PartialOrder X] : @T0Space X (Topology.upperSet X) := by
  let _ : TopologicalSpace X := Topology.upperSet X
  rw [t0Space_iff_inseparable]; intro x y hxy
  rw [inseparable_iff_specializes_and, Topology.IsUpperSet.specializes_iff_le,
    Topology.IsUpperSet.specializes_iff_le] at hxy
  exact le_antisymm hxy.2 hxy.1

/-- Every singleton `{x}` in a poset is locally closed in `Topology.upperSet X`. -/
theorem isLocallyClosed_upperSet_singleton [PartialOrder X] (x : X) :
    @IsLocallyClosed X (Topology.upperSet X) ({x} : Set X) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr ordConnected_singleton

/-- Specialization partial order of a $T_0$ topology `t`. -/
@[expose, instance_reducible]
def t0SpecializationPartialOrder (t : TopologicalSpace X) [ht : @T0Space X t] :
    PartialOrder X where
  le x y := x ∈ @closure X t {y}
  le_refl x := by let _ : TopologicalSpace X := t; exact subset_closure (Set.mem_singleton x)
  le_trans _ _ _ hxy hyz := by
    let _ : TopologicalSpace X := t
    exact closure_minimal (Set.singleton_subset_iff.mpr hyz) isClosed_closure hxy
  le_antisymm _ _ hxy hyx := by
    let _ : TopologicalSpace X := t
    exact (inseparable_iff_specializes_and.mpr
      ⟨specializes_iff_mem_closure.mpr hyx, specializes_iff_mem_closure.mpr hxy⟩).eq

/-- Characterization of `(t0SpecializationPartialOrder t).le` via singleton closures. -/
@[simp, grind =] theorem t0SpecializationPartialOrder_le_iff (t : TopologicalSpace X)
    [ht : @T0Space X t] {x y : X} :
    (t0SpecializationPartialOrder t).le x y ↔ x ∈ @closure X t {y} := .rfl

/-- **Alexandroff's correspondence on finite sets**: $T_0$ topologies on a finite type `X`
are in bijection with partial orders on `X` via `t0SpecializationPartialOrder` and
`Topology.upperSet`. -/
@[expose] def finiteT0TopologyEquivPartialOrder (X : Type*) [Finite X] :
    {t : TopologicalSpace X // @T0Space X t} ≃ PartialOrder X where
  toFun t := @t0SpecializationPartialOrder X t.1 t.2
  invFun p := ⟨@Topology.upperSet X p.toPreorder, @t0Space_upperSet X p⟩
  left_inv := by
    rintro ⟨t, ht⟩; apply Subtype.ext
    let p : PartialOrder X := @t0SpecializationPartialOrder X t ht
    apply TopologicalSpace.ext; ext U
    change @IsUpperSet X p.toPreorder.toLE U ↔ @IsOpen X t U
    let _ : TopologicalSpace X := t
    refine ⟨fun hU ↦ isClosed_compl_iff.mp ?_, fun hU _ _ hxy hxU ↦ ?_⟩
    · have hcov : Uᶜ = ⋃ y ∈ Uᶜ, closure {y} := by
        ext x; simp only [mem_compl_iff, mem_iUnion, exists_prop]
        exact ⟨fun hx ↦ ⟨x, hx, subset_closure (Set.mem_singleton x)⟩,
          fun ⟨_, hy, hxy⟩ hxU ↦ hy (hU hxy hxU)⟩
      rw [hcov]; exact (toFinite Uᶜ).isClosed_biUnion fun _ _ ↦ isClosed_closure
    · by_contra hyU
      exact closure_minimal (Set.singleton_subset_iff.mpr hyU) hU.isClosed_compl hxy hxU
  right_inv p := by
    ext x y; let _ : PartialOrder X := p
    change x ∈ @closure X (Topology.upperSet X) {y} ↔ x ≤ y
    rw [closure_upperSet_eq_posetClosure, posetClosure_singleton, Set.mem_Iic]

/-- Forward application of `finiteT0TopologyEquivPartialOrder` returns
`t0SpecializationPartialOrder`. -/
@[simp] theorem finiteT0TopologyEquivPartialOrder_apply [Finite X]
    (t : {t : TopologicalSpace X // @T0Space X t}) :
    finiteT0TopologyEquivPartialOrder X t = @t0SpecializationPartialOrder X t.1 t.2 := rfl

/-- Underlying topology of `(finiteT0TopologyEquivPartialOrder X).symm p` is
`Topology.upperSet`. -/
@[simp] theorem finiteT0TopologyEquivPartialOrder_symm_apply_coe [Finite X]
    (p : PartialOrder X) :
    ((finiteT0TopologyEquivPartialOrder X).symm p).1 = @Topology.upperSet X p.toPreorder := rfl

end PartialOrder
end PosetClosureAndMouth
end Papers.arxiv_2603_00677
