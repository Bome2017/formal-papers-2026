module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeBox
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deterministic Ballistic Deposition and Next-Arrival Lattice Dynamics

This module defines the discrete spatial graph neighborhoods and deterministic update operators
for continuous-time ballistic deposition and its autonomous next-arrival process on finite lattice
boxes `Λ ⊂ ℤ^d` and general locally finite adjacency maps:

* `boxAdj`, `subBoxAdj`: finite-box restrictions of nearest-neighbor adjacency on `Fin d → ℤ`.
* `nextArrivalSurface`, `bdUpdate`, `naUpdate`: single-clock ballistic deposition update,
  next-arrival surface height, and autonomous next-arrival update.
* `nextArrivalSurface_bdUpdate`: Proposition 2.1 (`prop:next_arrival_markov`) in deterministic
  update form for arbitrary initial configurations.
* `applyUpdates`, `applyBDUpdates`, and their monotonicity, prefix-monotonicity, supremum, and
  constant-shift identities.

## Main declarations

* `Papers.«arxiv-2609.24056».boxAdj`, `Papers.«arxiv-2609.24056».subBoxAdj`
* `Papers.«arxiv-2609.24056».nextArrivalSurface`, `Papers.«arxiv-2609.24056».bdUpdate`,
  `Papers.«arxiv-2609.24056».naUpdate`, `Papers.«arxiv-2609.24056».nextArrivalSurface_bdUpdate`
* `Papers.«arxiv-2609.24056».applyUpdates`, `Papers.«arxiv-2609.24056».applyBDUpdates`,
  `Papers.«arxiv-2609.24056».nextArrivalSurface_applyBDUpdates`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- `eq:ballistic_deposition_update` (L31–34), `eq:next_arrival_surface` (L71–74),
  `eq:next_arrival_height_autonomous_dynamics` (L96–102)
- `prop:next_arrival_markov` (L135–155), `U_x` monotonicity (L199–203).
-/

public section

open SimpleGraph Combinatorics.Grid ProbabilityTheory

namespace Papers.arxiv_2609_24056

/-! ### Finite-box neighbor structure on `ℤ^d` -/

section BoxAdjacency

/-- Finite-box nearest neighbors of `x` inside `Λ : Finset (Fin d → ℤ)`. For `x ∉ Λ`, this is
empty so updates outside `Λ` are inert when restricted to `Λ`. -/
def boxAdj {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  if x ∈ Λ then (intLatticeNeighbors x).filter (· ∈ Λ) else ∅

/-- Definitional expansion of `boxAdj`. -/
theorem boxAdj_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    boxAdj Λ x = if x ∈ Λ then (intLatticeNeighbors x).filter (· ∈ Λ) else ∅ := by rfl

/-- Membership characterization for `boxAdj`. -/
@[simp, grind =]
theorem mem_boxAdj_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)} {x y : Fin d → ℤ} :
    y ∈ boxAdj Λ x ↔ x ∈ Λ ∧ y ∈ Λ ∧ (intLatticeGraph d).Adj x y := by
  by_cases hx : x ∈ Λ
  · simp [boxAdj, hx, and_comm]
  · simp [boxAdj, hx]

/-- No lattice site is in its own `boxAdj` neighborhood. -/
theorem self_not_mem_boxAdj {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    x ∉ boxAdj Λ x := by
  simp [SimpleGraph.irrefl]

/-- `boxAdj Λ` is symmetric on `Fin d → ℤ`. -/
theorem boxAdj_symm {d : ℕ} (Λ : Finset (Fin d → ℤ)) {x y : Fin d → ℤ} :
    y ∈ boxAdj Λ x ↔ x ∈ boxAdj Λ y := by
  simp only [mem_boxAdj_iff]
  exact ⟨fun ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩, fun ⟨hy, hx, hadj⟩ ↦ ⟨hx, hy, hadj.symm⟩⟩

/-- Every site in `boxAdj Λ x` belongs to `Λ`. -/
theorem mem_of_mem_boxAdj {d : ℕ} {Λ : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (h : y ∈ boxAdj Λ x) : y ∈ Λ := (mem_boxAdj_iff.mp h).2.1

/-- Every site in `boxAdj Λ x` is a nearest neighbor of `x` in `intLatticeGraph d`. -/
theorem adj_of_mem_boxAdj {d : ℕ} {Λ : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (h : y ∈ boxAdj Λ x) : (intLatticeGraph d).Adj x y := (mem_boxAdj_iff.mp h).2.2

/-- `boxAdj` is monotone with respect to box inclusion `Λ₁ ⊆ Λ₂`. -/
theorem boxAdj_subset_of_subset {d : ℕ} {Λ₁ Λ₂ : Finset (Fin d → ℤ)} (h : Λ₁ ⊆ Λ₂)
    (x : Fin d → ℤ) : boxAdj Λ₁ x ⊆ boxAdj Λ₂ x := by
  intro y hy
  rcases mem_boxAdj_iff.mp hy with ⟨hx, hy', hadj⟩
  exact mem_boxAdj_iff.mpr ⟨h hx, h hy', hadj⟩

/-- Restriction of `boxAdj Λ` to the finite subtype `↥Λ`. -/
def subBoxAdj {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : ↥Λ) : Finset ↥Λ :=
  (boxAdj Λ x.1).attach.map ⟨fun y ↦ ⟨y.1, mem_of_mem_boxAdj y.2⟩,
    fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ by cases hab; rfl⟩

/-- Definitional expansion of `subBoxAdj`. -/
theorem subBoxAdj_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : ↥Λ) :
    subBoxAdj Λ x = (boxAdj Λ x.1).attach.map ⟨fun y ↦ ⟨y.1, mem_of_mem_boxAdj y.2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ by cases hab; rfl⟩ := by rfl

/-- Membership characterization for `subBoxAdj`. -/
@[simp, grind =]
theorem mem_subBoxAdj_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)} {x y : ↥Λ} :
    y ∈ subBoxAdj Λ x ↔ (intLatticeGraph d).Adj x.1 y.1 := by
  constructor
  · intro hy
    rw [subBoxAdj_def, Finset.mem_map] at hy
    rcases hy with ⟨w, hw, hweq⟩
    have hw' := (mem_boxAdj_iff.mp w.2).2.2
    have hval : w.1 = y.1 := congrArg Subtype.val hweq
    exact hval ▸ hw'
  · intro h
    rw [subBoxAdj_def, Finset.mem_map]
    exact ⟨⟨y.1, mem_boxAdj_iff.mpr ⟨x.2, y.2, h⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- No site in `↥Λ` is its own `subBoxAdj` neighbor. -/
theorem self_not_mem_subBoxAdj {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : ↥Λ) :
    x ∉ subBoxAdj Λ x := by
  simp [SimpleGraph.irrefl]

/-- `subBoxAdj Λ` is symmetric on `↥Λ`. -/
theorem subBoxAdj_symm {d : ℕ} (Λ : Finset (Fin d → ℤ)) {x y : ↥Λ} :
    y ∈ subBoxAdj Λ x ↔ x ∈ subBoxAdj Λ y := by
  simp only [mem_subBoxAdj_iff, (intLatticeGraph d).adj_comm]

/-- Cardinality of `(subBoxAdj Λ x)` is at most `2 * d`. -/
theorem card_subBoxAdj_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : ↥Λ) :
    (subBoxAdj Λ x).card ≤ 2 * d := by
  rw [subBoxAdj_def, Finset.card_map, Finset.card_attach, boxAdj_def, ite_eq_left x.2]
  exact (Finset.card_filter_le _ _).trans_eq (card_intLatticeNeighbors x.1)

/-- Cardinality of `(boxAdj Λ x)` is at most `2 * d`. -/
theorem card_boxAdj_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    (boxAdj Λ x).card ≤ 2 * d := by
  by_cases hx : x ∈ Λ
  · rw [boxAdj_def, ite_eq_left hx]
    exact (Finset.card_filter_le _ _).trans_eq (card_intLatticeNeighbors x)
  · simp [boxAdj_def, hx]

/-- Every site in `Fin d → ℤ` has `siteInfNorm x ≤ intL1Norm x`. -/
theorem siteInfNorm_le_intL1Norm {d : ℕ} (x : Fin d → ℤ) : siteInfNorm x ≤ intL1Norm x := by
  rw [siteInfNorm_le_iff, intL1Norm_def]
  intro i
  exact Finset.single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- A site with `intL1Norm x < L` belongs to `latticeBox d (L - 1)` when `1 ≤ L`. -/
theorem mem_latticeBox_sub_one_of_intL1Norm_lt {d L : ℕ} {x : Fin d → ℤ}
    (hx : intL1Norm x < L) : x ∈ latticeBox d (L - 1) := by
  rw [mem_latticeBox_iff]
  have h1 := siteInfNorm_le_intL1Norm x
  omega

/-- A site inside the strict interior of `latticeBox d L` has all its lattice neighbors inside
`latticeBox d L`. -/
theorem intLatticeNeighbors_subset_latticeBox {d L : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBox d (L - 1)) (hL : 1 ≤ L) :
    intLatticeNeighbors x ⊆ latticeBox d L := by
  intro y hy
  rw [mem_intLatticeNeighbors] at hy
  rw [mem_latticeBox_iff] at hx ⊢
  obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hy
  have hinf : siteInfNorm y ≤ siteInfNorm x + 1 := by
    rw [siteInfNorm_le_iff]
    intro j
    have hx_le := natAbs_le_siteInfNorm x j
    by_cases hj : j = i
    · subst hj
      have hcases : x j - y j = 1 ∨ x j - y j = -1 := (abs_eq zero_le_one).mp habs
      omega
    · rw [← heq j hj]; omega
  omega

/-- Every `x ∈ latticeBox d (L - 1)` has `boxAdj (latticeBox d L) x = intLatticeNeighbors x`. -/
theorem boxAdj_latticeBox_eq {d L : ℕ} {x : Fin d → ℤ} (hx : x ∈ latticeBox d (L - 1))
    (hL : 1 ≤ L) : boxAdj (latticeBox d L) x = intLatticeNeighbors x := by
  ext y
  rw [mem_boxAdj_iff, mem_intLatticeNeighbors]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  have hxL : x ∈ latticeBox d L := latticeBox_mono (Nat.sub_le L 1) hx
  have hyL : y ∈ latticeBox d L :=
    intLatticeNeighbors_subset_latticeBox hx hL (mem_intLatticeNeighbors.mpr h)
  exact ⟨hxL, hyL, h⟩

end BoxAdjacency

/-! ### Ballistic deposition, next-arrival surface, and autonomous update maps -/

section DeterministicUpdates

variable {V : Type*} {α : Type*}

/-- The next-arrival height surface `η(x) = max (ξ(x) + 1) (max_{y ~ x} ξ(y))` associated with a
ballistic deposition configuration `ξ : V → WithBot α`. -/
def nextArrivalSurface [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (ξ : V → WithBot α) (x : V) : WithBot α :=
  max (ξ x + 1) ((adj x).sup ξ)

/-- Definitional expansion of `nextArrivalSurface`. -/
theorem nextArrivalSurface_def [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (ξ : V → WithBot α) (x : V) :
    nextArrivalSurface adj ξ x = max (ξ x + 1) ((adj x).sup ξ) := by rfl

/-- Self-inequality `a ≤ a + 1` in `WithBot α` when `0 ≤ (1 : α)`. -/
theorem self_le_add_one [AddMonoid α] [One α] [LinearOrder α] [AddLeftMono α] (h01 : (0 : α) ≤ 1)
    (a : WithBot α) : a ≤ a + 1 := by
  cases a with
  | bot => simp
  | coe k =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]
    exact le_add_of_nonneg_right h01

/-- Every ballistic deposition height is bounded above by its next-arrival surface height. -/
theorem le_nextArrivalSurface [AddMonoid α] [One α] [LinearOrder α] [AddLeftMono α]
    (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (ξ : V → WithBot α) (x : V) :
    ξ x ≤ nextArrivalSurface adj ξ x :=
  (self_le_add_one h01 (ξ x)).trans (le_max_left _ _)

section WithDecidableV

variable [DecidableEq V]

/-- Single ballistic deposition update at site `x₀`:
`f(x₀) ↦ max (f(x₀) + 1) (max_{y ~ x₀} f(y))`, leaving all other sites unchanged. -/
def bdUpdate [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (ξ : V → WithBot α) (z : V) : WithBot α :=
  if z = x₀ then nextArrivalSurface adj ξ x₀ else ξ z

/-- Definitional expansion of `bdUpdate`. -/
theorem bdUpdate_def [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (ξ : V → WithBot α) (z : V) :
    bdUpdate adj x₀ ξ z = if z = x₀ then nextArrivalSurface adj ξ x₀ else ξ z := by rfl

/-- Evaluation of `bdUpdate` at the updated site `x₀`. -/
@[simp, grind =]
theorem bdUpdate_self [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (ξ : V → WithBot α) :
    bdUpdate adj x₀ ξ x₀ = nextArrivalSurface adj ξ x₀ := by
  rw [bdUpdate_def, ite_eq_left rfl]

/-- Evaluation of `bdUpdate` at a distinct site `z ≠ x₀`. -/
@[simp]
theorem bdUpdate_of_ne [Add α] [One α] [LinearOrder α] (adj : V → Finset V) {x₀ z : V}
    (hz : z ≠ x₀) (ξ : V → WithBot α) :
    bdUpdate adj x₀ ξ z = ξ z := by
  rw [bdUpdate_def, ite_eq_right hz]

/-- Single autonomous next-arrival update `U_{x₀}` at site `x₀`:
`(U_{x₀} η)(x₀) = η(x₀) + 1`, `(U_{x₀} η)(y) = max (η(y)) (η(x₀))` for `y ~ x₀`, and unchanged
elsewhere. -/
def naUpdate [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (η : V → WithBot α) (z : V) : WithBot α :=
  if z = x₀ then η x₀ + 1
  else if z ∈ adj x₀ then max (η z) (η x₀)
  else η z

/-- Definitional expansion of `naUpdate`. -/
theorem naUpdate_def [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (η : V → WithBot α) (z : V) :
    naUpdate adj x₀ η z =
      if z = x₀ then η x₀ + 1 else if z ∈ adj x₀ then max (η z) (η x₀) else η z := by rfl

/-- Evaluation of `naUpdate` at the ring site `x₀`. -/
@[simp, grind =]
theorem naUpdate_self [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V)
    (η : V → WithBot α) :
    naUpdate adj x₀ η x₀ = η x₀ + 1 := by
  rw [naUpdate_def, ite_eq_left rfl]

/-- Evaluation of `naUpdate` at a neighbor `y ∈ adj x₀` (assuming irreflexivity `x₀ ∉ adj x₀`). -/
theorem naUpdate_of_mem [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) {x₀ y : V} (hy : y ∈ adj x₀) (η : V → WithBot α) :
    naUpdate adj x₀ η y = max (η y) (η x₀) := by
  have hne : y ≠ x₀ := fun h ↦ hirr x₀ (h ▸ hy)
  simp [naUpdate, hne, hy]

/-- Evaluation of `naUpdate` at a site `z ∉ insert x₀ (adj x₀)`. -/
theorem naUpdate_of_notMem [Add α] [One α] [LinearOrder α] (adj : V → Finset V) {x₀ z : V}
    (hne : z ≠ x₀) (hnot : z ∉ adj x₀) (η : V → WithBot α) :
    naUpdate adj x₀ η z = η z := by
  simp [naUpdate, hne, hnot]

/-- Updating the all-`⊥` profile leaves it equal to `⊥`. -/
@[simp]
theorem naUpdate_bot [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x₀ : V) :
    naUpdate (α := α) adj x₀ ⊥ = ⊥ := by
  ext z
  by_cases hzx : z = x₀
  · subst hzx; simp
  · by_cases hadj : z ∈ adj x₀
    · simp [naUpdate, hzx, hadj]
    · simp [naUpdate, hzx, hadj]

/-- Monotonicity of `bdUpdate` with respect to enlarging the neighbor sets `adj`. -/
theorem bdUpdate_mono_adj [Add α] [One α] [LinearOrder α] {adj₁ adj₂ : V → Finset V}
    (hadj : ∀ x, adj₁ x ⊆ adj₂ x) (x₀ : V) (ξ : V → WithBot α) :
    bdUpdate adj₁ x₀ ξ ≤ bdUpdate adj₂ x₀ ξ := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz
    simp only [bdUpdate_self, nextArrivalSurface]
    exact max_le_max le_rfl (Finset.sup_mono (hadj z))
  · simp [hz]

/-- Monotonicity of `naUpdate` with respect to enlarging the neighbor sets `adj`. -/
theorem naUpdate_mono_adj [Add α] [One α] [LinearOrder α] {adj₁ adj₂ : V → Finset V}
    (hadj : ∀ x, adj₁ x ⊆ adj₂ x) (x₀ : V) (η : V → WithBot α) :
    naUpdate adj₁ x₀ η ≤ naUpdate adj₂ x₀ η := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz; simp
  · by_cases h1 : z ∈ adj₁ x₀
    · have h2 : z ∈ adj₂ x₀ := hadj x₀ h1
      simp [naUpdate, hz, h1, h2]
    · by_cases h2 : z ∈ adj₂ x₀
      · simp [naUpdate, hz, h1, h2]
      · simp [naUpdate, hz, h1, h2]

/-- Sequential application of `naUpdate` along a list of clock-ring sites in chronological
order. -/
def applyUpdates [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (xs : List V)
    (η : V → WithBot α) : V → WithBot α :=
  xs.foldl (fun curr x ↦ naUpdate adj x curr) η

/-- Sequential application of `bdUpdate` along a list of clock-ring sites in chronological
order. -/
def applyBDUpdates [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (xs : List V)
    (ξ : V → WithBot α) : V → WithBot α :=
  xs.foldl (fun curr x ↦ bdUpdate adj x curr) ξ

/-- `applyUpdates` on the empty list is the identity. -/
@[simp, grind =]
theorem applyUpdates_nil [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (η : V → WithBot α) : applyUpdates adj [] η = η := by rfl

/-- `applyUpdates` on `x :: xs` applies `naUpdate adj x` first, then `xs`. -/
@[simp, grind =]
theorem applyUpdates_cons [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x : V)
    (xs : List V) (η : V → WithBot α) :
    applyUpdates adj (x :: xs) η = applyUpdates adj xs (naUpdate adj x η) := by rfl

/-- `applyUpdates` on `xs ++ [x]` applies `xs`, then `naUpdate adj x`. -/
theorem applyUpdates_concat [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (xs : List V)
    (x : V) (η : V → WithBot α) :
    applyUpdates adj (xs ++ [x]) η = naUpdate adj x (applyUpdates adj xs η) := by
  rw [applyUpdates, applyUpdates, List.foldl_concat]

/-- `applyUpdates` splits over list concatenation. -/
theorem applyUpdates_append [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (xs ys : List V) (η : V → WithBot α) :
    applyUpdates adj (xs ++ ys) η = applyUpdates adj ys (applyUpdates adj xs η) := by
  rw [applyUpdates, applyUpdates, applyUpdates, List.foldl_append]

/-- `applyBDUpdates` on the empty list is the identity. -/
@[simp, grind =]
theorem applyBDUpdates_nil [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (ξ : V → WithBot α) : applyBDUpdates adj [] ξ = ξ := by rfl

/-- `applyBDUpdates` on `x :: xs` applies `bdUpdate adj x` first, then `xs`. -/
@[simp, grind =]
theorem applyBDUpdates_cons [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (x : V)
    (xs : List V) (ξ : V → WithBot α) :
    applyBDUpdates adj (x :: xs) ξ = applyBDUpdates adj xs (bdUpdate adj x ξ) := by rfl

/-- `applyBDUpdates` on `xs ++ [x]` applies `xs`, then `bdUpdate adj x`. -/
theorem applyBDUpdates_concat [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (xs : List V)
    (x : V) (ξ : V → WithBot α) :
    applyBDUpdates adj (xs ++ [x]) ξ = bdUpdate adj x (applyBDUpdates adj xs ξ) := by
  rw [applyBDUpdates, applyBDUpdates, List.foldl_concat]

/-- `applyBDUpdates` splits over list concatenation. -/
theorem applyBDUpdates_append [Add α] [One α] [LinearOrder α] (adj : V → Finset V)
    (xs ys : List V) (ξ : V → WithBot α) :
    applyBDUpdates adj (xs ++ ys) ξ = applyBDUpdates adj ys (applyBDUpdates adj xs ξ) := by
  rw [applyBDUpdates, applyBDUpdates, applyBDUpdates, List.foldl_append]

/-- `applyUpdates` preserves the all-`⊥` profile. -/
@[simp]
theorem applyUpdates_bot [Add α] [One α] [LinearOrder α] (adj : V → Finset V) (xs : List V) :
    applyUpdates (α := α) adj xs ⊥ = ⊥ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [applyUpdates_cons, naUpdate_bot, ih]

section RightMonoProperties

variable [Add α] [One α] [LinearOrder α] [AddRightMono α]

/-- Ballistic deposition updates preserve pointwise ordering of profiles. -/
theorem bdUpdate_mono (adj : V → Finset V) (x₀ : V) {ξ₁ ξ₂ : V → WithBot α} (h : ξ₁ ≤ ξ₂) :
    bdUpdate adj x₀ ξ₁ ≤ bdUpdate adj x₀ ξ₂ := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz
    simp only [bdUpdate_self, nextArrivalSurface]
    exact max_le_max (add_le_add_left (h z) 1) (Finset.sup_mono_fun fun y _ ↦ h y)
  · simp [hz, h z]

/-- Next-arrival updates `U_{x₀}` preserve pointwise ordering of profiles. -/
theorem naUpdate_mono (adj : V → Finset V) (x₀ : V) {η₁ η₂ : V → WithBot α} (h : η₁ ≤ η₂) :
    naUpdate adj x₀ η₁ ≤ naUpdate adj x₀ η₂ := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz; simp only [naUpdate_self]; exact add_le_add_left (h z) 1
  · by_cases hadj : z ∈ adj x₀
    · simp only [naUpdate, hz, hadj, ↓reduceIte]
      exact max_le_max (h z) (h x₀)
    · simp [naUpdate, hz, hadj, h z]

/-- `naUpdate` distributes over binary pointwise supremum `⊔`. -/
theorem naUpdate_sup (adj : V → Finset V) (x₀ : V) (η₁ η₂ : V → WithBot α) :
    naUpdate adj x₀ (η₁ ⊔ η₂) = naUpdate adj x₀ η₁ ⊔ naUpdate adj x₀ η₂ := by
  ext z
  by_cases hz : z = x₀
  · subst hz
    simp only [naUpdate_self, Pi.sup_apply]
    cases η₁ z <;> cases η₂ z <;> simp [max_add_add_right]
  · by_cases hadj : z ∈ adj x₀
    · simp only [naUpdate, hz, hadj, ↓reduceIte, Pi.sup_apply, max_def]
      split_ifs <;> order
    · simp [naUpdate, hz, hadj]

/-- `naUpdate` distributes over finite suprema `s.sup f`. -/
theorem naUpdate_finset_sup {ι : Type*} (adj : V → Finset V) (x₀ : V) (s : Finset ι)
    (f : ι → V → WithBot α) :
    naUpdate adj x₀ (s.sup f) = s.sup fun i ↦ naUpdate adj x₀ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, naUpdate_sup, ih]

/-- `applyUpdates` preserves pointwise ordering. -/
theorem applyUpdates_mono (adj : V → Finset V) (xs : List V) {η₁ η₂ : V → WithBot α}
    (h : η₁ ≤ η₂) : applyUpdates adj xs η₁ ≤ applyUpdates adj xs η₂ := by
  induction xs generalizing η₁ η₂ with
  | nil => exact h
  | cons x xs ih => exact ih (naUpdate_mono adj x h)

/-- `applyBDUpdates` preserves pointwise ordering. -/
theorem applyBDUpdates_mono (adj : V → Finset V) (xs : List V) {ξ₁ ξ₂ : V → WithBot α}
    (h : ξ₁ ≤ ξ₂) : applyBDUpdates adj xs ξ₁ ≤ applyBDUpdates adj xs ξ₂ := by
  induction xs generalizing ξ₁ ξ₂ with
  | nil => exact h
  | cons x xs ih => exact ih (bdUpdate_mono adj x h)

/-- `applyUpdates` is monotone with respect to enlarging `adj`. -/
theorem applyUpdates_mono_adj {adj₁ adj₂ : V → Finset V} (hadj : ∀ x, adj₁ x ⊆ adj₂ x)
    (xs : List V) {η₁ η₂ : V → WithBot α} (h : η₁ ≤ η₂) :
    applyUpdates adj₁ xs η₁ ≤ applyUpdates adj₂ xs η₂ := by
  induction xs generalizing η₁ η₂ with
  | nil => exact h
  | cons x xs ih =>
    exact ih ((naUpdate_mono_adj hadj x η₁).trans (naUpdate_mono adj₂ x h))

/-- `applyBDUpdates` is monotone with respect to enlarging `adj`. -/
theorem applyBDUpdates_mono_adj {adj₁ adj₂ : V → Finset V} (hadj : ∀ x, adj₁ x ⊆ adj₂ x)
    (xs : List V) {ξ₁ ξ₂ : V → WithBot α} (h : ξ₁ ≤ ξ₂) :
    applyBDUpdates adj₁ xs ξ₁ ≤ applyBDUpdates adj₂ xs ξ₂ := by
  induction xs generalizing ξ₁ ξ₂ with
  | nil => exact h
  | cons x xs ih =>
    exact ih ((bdUpdate_mono_adj hadj x ξ₁).trans (bdUpdate_mono adj₂ x h))

/-- `applyUpdates` distributes over binary pointwise supremum `⊔`. -/
theorem applyUpdates_sup (adj : V → Finset V) (xs : List V) (η₁ η₂ : V → WithBot α) :
    applyUpdates adj xs (η₁ ⊔ η₂) = applyUpdates adj xs η₁ ⊔ applyUpdates adj xs η₂ := by
  induction xs generalizing η₁ η₂ with
  | nil => rfl
  | cons x xs ih => simp only [applyUpdates_cons, naUpdate_sup, ih]

/-- `applyUpdates` distributes over finite suprema `s.sup f`. -/
theorem applyUpdates_finset_sup {ι : Type*} (adj : V → Finset V) (xs : List V) (s : Finset ι)
    (f : ι → V → WithBot α) :
    applyUpdates adj xs (s.sup f) = s.sup fun i ↦ applyUpdates adj xs (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sup_insert, applyUpdates_sup, ih]

end RightMonoProperties

section AddConstProperties

variable [AddCommMonoid α] [One α] [LinearOrder α] [AddRightMono α]

/-- `naUpdate` commutes with adding a constant `c : WithBot α` to every coordinate. -/
theorem naUpdate_add_const (adj : V → Finset V) (x₀ : V) (c : WithBot α)
    (η : V → WithBot α) :
    naUpdate adj x₀ (fun z ↦ η z + c) = fun z ↦ naUpdate adj x₀ η z + c := by
  ext z
  by_cases hz : z = x₀
  · subst hz
    simp only [naUpdate_self]
    rw [add_right_comm]
  · by_cases hadj : z ∈ adj x₀
    · simp only [naUpdate, hz, hadj, ↓reduceIte]
      cases η z <;> cases η x₀ <;> cases c <;> try simp
      rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_max, ← WithBot.coe_max,
        ← WithBot.coe_add, WithBot.coe_eq_coe]
      exact max_add_add_right _ _ _
    · simp [naUpdate, hz, hadj]

/-- `applyUpdates` commutes with adding a constant `c : WithBot α`. -/
theorem applyUpdates_add_const (adj : V → Finset V) (xs : List V) (c : WithBot α)
    (η : V → WithBot α) :
    applyUpdates adj xs (fun z ↦ η z + c) = fun z ↦ applyUpdates adj xs η z + c := by
  induction xs generalizing η with
  | nil => rfl
  | cons x xs ih => simp only [applyUpdates_cons, naUpdate_add_const, ih]

end AddConstProperties

section OrderProperties

variable [AddMonoid α] [One α] [LinearOrder α] [AddLeftMono α]

/-- A ballistic deposition update is non-decreasing (`ξ ≤ bdUpdate adj x₀ ξ`) when `0 ≤ 1`. -/
theorem le_bdUpdate (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (x₀ : V) (ξ : V → WithBot α) :
    ξ ≤ bdUpdate adj x₀ ξ := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz; simp [le_nextArrivalSurface h01]
  · simp [hz]

/-- An autonomous next-arrival update is non-decreasing (`η ≤ naUpdate adj x₀ η`) when `0 ≤ 1`. -/
theorem le_naUpdate (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (x₀ : V) (η : V → WithBot α) :
    η ≤ naUpdate adj x₀ η := fun z ↦ by
  by_cases hz : z = x₀
  · subst hz; simp [self_le_add_one h01]
  · by_cases hadj : z ∈ adj x₀
    · simp [naUpdate, hz, hadj]
    · simp [naUpdate, hz, hadj]

/-- **Proposition 2.1 (`prop:next_arrival_markov`)**: for any symmetric irreflexive neighbor
relation `adj` and any ballistic deposition configuration `ξ`, updating `ξ` by `bdUpdate` at `x₀`
updates its next-arrival surface `nextArrivalSurface adj ξ` by the autonomous rule `naUpdate`. -/
theorem nextArrivalSurface_bdUpdate (h01 : (0 : α) ≤ 1) (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) (hsymm : ∀ x y, y ∈ adj x ↔ x ∈ adj y)
    (x₀ : V) (ξ : V → WithBot α) :
    nextArrivalSurface adj (bdUpdate adj x₀ ξ) = naUpdate adj x₀ (nextArrivalSurface adj ξ) := by
  ext z
  by_cases hzx : z = x₀
  · subst hzx
    rw [naUpdate_self, nextArrivalSurface_def, bdUpdate_self]
    have hsup_eq : (adj z).sup (bdUpdate adj z ξ) = (adj z).sup ξ :=
      Finset.sup_congr rfl fun y hy ↦ bdUpdate_of_ne adj (by rintro rfl; exact hirr y hy) ξ
    have hle : (adj z).sup ξ ≤ nextArrivalSurface adj ξ z + 1 :=
      (le_max_right (ξ z + 1) _).trans (self_le_add_one h01 _)
    rw [hsup_eq, max_eq_left hle]
  · by_cases hadj : z ∈ adj x₀
    · rw [naUpdate_of_mem adj hirr hadj, nextArrivalSurface_def, bdUpdate_of_ne adj hzx]
      have hx₀_mem : x₀ ∈ adj z := (hsymm x₀ z).mp hadj
      have hsup_eq : (adj z).sup (bdUpdate adj x₀ ξ) =
          max (nextArrivalSurface adj ξ x₀) ((adj z).sup ξ) := by
        apply le_antisymm
        · refine Finset.sup_le fun w hw ↦ ?_
          by_cases hwx : w = x₀
          · subst hwx; rw [bdUpdate_self]; exact le_max_left _ _
          · rw [bdUpdate_of_ne adj hwx]; exact (Finset.le_sup hw).trans (le_max_right _ _)
        · refine max_le ?_ ?_
          · calc nextArrivalSurface adj ξ x₀ = bdUpdate adj x₀ ξ x₀ := (bdUpdate_self _ _ _).symm
              _ ≤ (adj z).sup (bdUpdate adj x₀ ξ) := Finset.le_sup hx₀_mem
          · refine Finset.sup_le fun w hw ↦ ?_
            exact (le_bdUpdate h01 adj x₀ ξ w).trans (Finset.le_sup hw)
      rw [hsup_eq]
      simp only [nextArrivalSurface_def]
      ac_rfl
    · have hx₀_not : x₀ ∉ adj z := fun h ↦ hadj ((hsymm z x₀).mp h)
      rw [naUpdate_of_notMem adj hzx hadj, nextArrivalSurface_def, nextArrivalSurface_def,
        bdUpdate_of_ne adj hzx]
      have hsup_eq : (adj z).sup (bdUpdate adj x₀ ξ) = (adj z).sup ξ :=
        Finset.sup_congr rfl fun w hw ↦ bdUpdate_of_ne adj (by rintro rfl; exact hx₀_not hw) ξ
      rw [hsup_eq]

/-- `applyUpdates` is non-decreasing in the starting configuration when `0 ≤ 1`. -/
theorem le_applyUpdates (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (xs : List V)
    (η : V → WithBot α) : η ≤ applyUpdates adj xs η := by
  induction xs generalizing η with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_naUpdate h01 adj x η).trans (ih _)

/-- `applyBDUpdates` is non-decreasing in the starting configuration when `0 ≤ 1`. -/
theorem le_applyBDUpdates (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (xs : List V)
    (ξ : V → WithBot α) : ξ ≤ applyBDUpdates adj xs ξ := by
  induction xs generalizing ξ with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_bdUpdate h01 adj x ξ).trans (ih _)

/-- Appending updates can only increase `applyUpdates`. -/
theorem applyUpdates_prefix_le (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (xs ys : List V)
    (η : V → WithBot α) : applyUpdates adj xs η ≤ applyUpdates adj (xs ++ ys) η := by
  rw [applyUpdates_append]
  exact le_applyUpdates h01 adj ys _

/-- Appending updates can only increase `applyBDUpdates`. -/
theorem applyBDUpdates_prefix_le (h01 : (0 : α) ≤ 1) (adj : V → Finset V) (xs ys : List V)
    (ξ : V → WithBot α) : applyBDUpdates adj xs ξ ≤ applyBDUpdates adj (xs ++ ys) ξ := by
  rw [applyBDUpdates_append]
  exact le_applyBDUpdates h01 adj ys _

/-- Sequential `Proposition 2.1` (`prop:next_arrival_markov`): `nextArrivalSurface` intertwines
`applyBDUpdates` and `applyUpdates`. -/
theorem nextArrivalSurface_applyBDUpdates (h01 : (0 : α) ≤ 1) (adj : V → Finset V)
    (hirr : ∀ x, x ∉ adj x) (hsymm : ∀ x y, y ∈ adj x ↔ x ∈ adj y)
    (xs : List V) (ξ : V → WithBot α) :
    nextArrivalSurface adj (applyBDUpdates adj xs ξ) =
      applyUpdates adj xs (nextArrivalSurface adj ξ) := by
  induction xs generalizing ξ with
  | nil => rfl
  | cons x xs ih =>
    rw [applyBDUpdates_cons, applyUpdates_cons, ih,
      nextArrivalSurface_bdUpdate h01 adj hirr hsymm x ξ]

end OrderProperties

end WithDecidableV

end DeterministicUpdates

end Papers.arxiv_2609_24056
