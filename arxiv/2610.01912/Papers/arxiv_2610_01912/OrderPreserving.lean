module

public import PaperLib.GroupTheory.Semigroup.OrderTransformation
public import PaperLib.GroupTheory.Semigroup.PermutationMatching
public import Mathlib.Order.Hom.PowersetCard

/-!
# Order-Preserving Transformations on Finite Chains, Interval Partitions, and Transversals

This module formalizes the semigroup-theoretic and combinatorial structure of the monoid
$\mathcal{O}_n$ of order-preserving self-maps on `Fin n`, its rank-$r$ $\mathcal{D}$-classes
$D_r$, ordered interval partitions $P_r$, $r$-subsets $Q_r$, the cut-point bijection, the
egg-box bijection $D_r \simeq P_r \times Q_r$, the transversal relation $A \mathrel{R} D$, and
the identification of the structure matrix of $D_r$ with the transversal relation.

## Main declarations

- `Semigroup.BalancedMatching.OrderPreservingMonoid`,
  `Semigroup.BalancedMatching.OrderPreservingMonoidFun`: $\mathcal{O}_n$ in diagram and
  composition orders.
- `Semigroup.BalancedMatching.opRank`, `Semigroup.BalancedMatching.rankDClass`: rank of an
  element of $\mathcal{O}_n$ and the rank-$r$ locus $D_r$.
- `Semigroup.BalancedMatching.orderPreservingMonoid_isRegular`,
  `Semigroup.BalancedMatching.orderPreservingMonoid_isCombinatorial`,
  `Semigroup.BalancedMatching.orderPreservingMonoid_greenR_iff_ker_eq`,
  `Semigroup.BalancedMatching.orderPreservingMonoid_greenL_iff_range_eq`,
  `Semigroup.BalancedMatching.rankDClass_nonempty`,
  `Semigroup.BalancedMatching.rankDClass_eq_greenDClass`,
  `Semigroup.BalancedMatching.greenDClass_orderPreservingMonoid_eq_greenJClass`: regularity,
  combinatoriality, Green's relations, and $\mathcal{D}$-classes on $\mathcal{O}_n$.
- `Semigroup.BalancedMatching.OrderedIntervalPartition`,
  `Semigroup.BalancedMatching.cutPointsEmb`, `Semigroup.BalancedMatching.cutPointFinset`,
  `Semigroup.BalancedMatching.orderedIntervalPartitionEquivCutPoints`,
  `Semigroup.BalancedMatching.card_orderedIntervalPartition`: ordered interval partitions $P_r$,
  cut-point bijection, and cardinality $\binom{n - 1}{r - 1}$.
- `Semigroup.BalancedMatching.RSubset`, `Semigroup.BalancedMatching.card_rSubset`,
  `Semigroup.BalancedMatching.rSubsetEmb`: $r$-subsets $Q_r$, cardinality $\binom{n}{r}$, and
  strictly increasing enumeration.
- `Semigroup.BalancedMatching.kerPartition`, `Semigroup.BalancedMatching.imRSubset`,
  `Semigroup.BalancedMatching.mapOfPartitionRSubset`,
  `Semigroup.BalancedMatching.rankDClassEquivProd`,
  `Semigroup.BalancedMatching.orderedIntervalPartitionEquivGreenRD`,
  `Semigroup.BalancedMatching.rSubsetEquivGreenLD`: kernel/image bijection $D_r \simeq P_r \times
  Q_r$ and identifications with $D_r / \mathcal{R}$ and $D_r / \mathcal{L}$.
- `Semigroup.BalancedMatching.IsTransversal`,
  `Semigroup.BalancedMatching.isTransversal_iff_forall_card_inter_eq_one`,
  `Semigroup.BalancedMatching.isIdempotentElem_iff_isTransversal`,
  `Semigroup.BalancedMatching.isIdempotentElem_rankDClassEquivProd_symm_iff`,
  `Semigroup.BalancedMatching.dClassIdemRel_iff_isTransversal`: transversal relation,
  singleton-intersection criterion, idempotent characterization, and structure-matrix
  correspondence.
- `Semigroup.BalancedMatching.fin3PartZero`, `Semigroup.BalancedMatching.fin3PartZeroOne`,
  `Semigroup.BalancedMatching.fin3Subset01`,
  `Semigroup.BalancedMatching.nontrivial_orderedIntervalPartition_fin3`,
  `Semigroup.BalancedMatching.fin3_transversal_and_not_transversal_witness`: `Fin 3` (`n = 3,
  r = 2`) witnesses.

## Source correspondence

- `main.tex` (Section 3, lines 259–273):
  - $\mathcal{O}_n$, $D_r$, Green's relations, regularity, combinatoriality:
    `OrderPreservingMonoid`, `opRank`, `rankDClass`, `orderPreservingMonoid_isRegular`,
    `orderPreservingMonoid_isCombinatorial`, `orderPreservingMonoid_greenR_iff_ker_eq`,
    `orderPreservingMonoid_greenL_iff_range_eq`, `rankDClass_nonempty`, `rankDClass_eq_greenDClass`,
    `greenDClass_orderPreservingMonoid_eq_greenJClass`.
  - $P_r$, cut points, $Q_r$, and cardinalities: `OrderedIntervalPartition`, `cutPointsEmb`,
    `cutPointFinset`, `orderedIntervalPartitionEquivCutPoints`, `card_orderedIntervalPartition`,
    `RSubset`, `card_rSubset`, `rSubsetEmb`.
  - $D_r \simeq P_r \times Q_r$: `kerPartition`, `imRSubset`, `mapOfPartitionRSubset`,
    `rankDClassEquivProd`, `orderedIntervalPartitionEquivGreenRD`, `rSubsetEquivGreenLD`.
  - Definition 3.1 and line 270: `IsTransversal`, `isTransversal_iff_forall_card_inter_eq_one`.
  - Line 268 and Remark `\label{rem:trans}`: `isIdempotentElem_iff_isTransversal`,
    `isIdempotentElem_rankDClassEquivProd_symm_iff`, `dClassIdemRel_iff_isTransversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Semigroup.BalancedMatching

/-! ### 1. The Monoid $\mathcal{O}_n$ and Rank-$r$ $\mathcal{D}$-Classes -/

section OrderPreservingMonoid

/-- The monoid $\mathcal{O}_n$ of order-preserving transformations on `Fin n` in diagram order. -/
abbrev OrderPreservingMonoid (n : ℕ) := orderPreserving (Fin n)

/-- The monoid of order-preserving transformations on `Fin n` in function-composition order. -/
abbrev OrderPreservingMonoidFun (n : ℕ) := orderPreservingFun (Fin n)

/-- The rank of `α : OrderPreservingMonoid n`, defined as the cardinality of its image finset. -/
def opRank {n : ℕ} (α : OrderPreservingMonoid n) : ℕ :=
  (Finset.image (α.1.unop : Fin n → Fin n) Finset.univ).card

/-- Definitional unfolding of `Semigroup.BalancedMatching.opRank`. -/
lemma opRank_def {n : ℕ} (α : OrderPreservingMonoid n) :
    opRank α = (Finset.image (α.1.unop : Fin n → Fin n) Finset.univ).card :=
  rfl

/-- Relating `Set.ncard (Set.range α.1.unop)` to `opRank α`. -/
@[simp, grind =] theorem ncard_range_eq_opRank {n : ℕ} (α : OrderPreservingMonoid n) :
    (Set.range α.1.unop).ncard = opRank α := by
  let f : Fin n → Fin n := α.1.unop
  change (Set.range f).ncard = (Finset.image f Finset.univ).card
  rw [← Set.ncard_coe_finset (Finset.image f Finset.univ), Finset.coe_image,
    Finset.coe_univ, Set.image_univ]

/-- Expressing `opRank α` in terms of `Set.ncard (Set.range α.1.unop)`. -/
theorem opRank_eq_ncard_range {n : ℕ} (α : OrderPreservingMonoid n) :
    opRank α = (Set.range α.1.unop).ncard :=
  (ncard_range_eq_opRank α).symm

/-- The identity transformation in `OrderPreservingMonoid n` has rank `n`. -/
@[simp, grind =] theorem opRank_one (n : ℕ) : opRank (1 : OrderPreservingMonoid n) = n := by
  rw [opRank_def]
  let f : Fin n → Fin n := (1 : OrderPreservingMonoid n).1.unop
  have himg : Finset.image f Finset.univ = Finset.univ := by
    ext x; rw [Finset.mem_image]
    exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ⟨x, Finset.mem_univ x, rfl⟩⟩
  change (Finset.image f Finset.univ).card = n
  rw [himg, Finset.card_univ, Fintype.card_fin]

/-- Upper rank bound `opRank α ≤ n` for `α : OrderPreservingMonoid n`. -/
theorem opRank_le {n : ℕ} (α : OrderPreservingMonoid n) : opRank α ≤ n :=
  (opRank_def α ▸ Finset.card_image_le).trans (Finset.card_fin n).le

/-- Lower rank bound `1 ≤ opRank α` for `α : OrderPreservingMonoid n` when `1 ≤ n`. -/
theorem one_le_opRank {n : ℕ} (hn : 1 ≤ n) (α : OrderPreservingMonoid n) : 1 ≤ opRank α :=
  Finset.card_pos.mpr ⟨α.1.unop ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The set $D_r$ of elements of `OrderPreservingMonoid n` having rank `r`. -/
def rankDClass (n r : ℕ) : Set (OrderPreservingMonoid n) := {α | opRank α = r}

/-- Definitional unfolding of `Semigroup.BalancedMatching.rankDClass`. -/
lemma rankDClass_def (n r : ℕ) :
    rankDClass n r = {α : OrderPreservingMonoid n | opRank α = r} := rfl

/-- Membership characterization for `Semigroup.BalancedMatching.rankDClass`. -/
@[simp, grind =] theorem mem_rankDClass_iff {n r : ℕ} {α : OrderPreservingMonoid n} :
    α ∈ rankDClass n r ↔ opRank α = r := Iff.rfl

/-- Decidability of membership in `Semigroup.BalancedMatching.rankDClass`. -/
instance instDecidablePredMemRankDClass (n r : ℕ) : DecidablePred (· ∈ rankDClass n r) :=
  fun α ↦ decidable_of_iff (opRank α = r) mem_rankDClass_iff.symm

/-- For every `n`, the monoid `OrderPreservingMonoid n` is von Neumann regular. -/
theorem orderPreservingMonoid_isRegular (n : ℕ) : IsRegular (OrderPreservingMonoid n) :=
  isRegular_orderPreserving (Fin n)

/-- For every `n`, the monoid `OrderPreservingMonoid n` is combinatorial ($\mathcal{H}$-trivial). -/
theorem orderPreservingMonoid_isCombinatorial (n : ℕ) :
    IsCombinatorial (OrderPreservingMonoid n) :=
  isCombinatorial_orderPreserving (Fin n)

/-- Two elements of `OrderPreservingMonoid n` are $\mathcal{R}$-related iff they have the same
kernel equivalence relation. -/
theorem orderPreservingMonoid_greenR_iff_ker_eq {n : ℕ} {α β : OrderPreservingMonoid n} :
    GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop :=
  orderPreserving_greenR_iff_ker_eq

/-- Two elements of `OrderPreservingMonoid n` are $\mathcal{L}$-related iff they have the same
range. -/
theorem orderPreservingMonoid_greenL_iff_range_eq {n : ℕ} {α β : OrderPreservingMonoid n} :
    GreenL α β ↔ Set.range α.1.unop = Set.range β.1.unop :=
  orderPreserving_greenL_iff_range_eq

/-- Two elements of `OrderPreservingMonoid n` are $\mathcal{D}$-related iff they have the same
rank. -/
theorem orderPreservingMonoid_greenD_iff_opRank_eq {n : ℕ} {α β : OrderPreservingMonoid n} :
    GreenD α β ↔ opRank α = opRank β := by
  rw [orderPreserving_greenD_iff_ncard_range_eq, ncard_range_eq_opRank, ncard_range_eq_opRank]

/-- Two elements of `OrderPreservingMonoid n` are $\mathcal{J}$-related iff they have the same
rank. -/
theorem orderPreservingMonoid_greenJ_iff_opRank_eq {n : ℕ} {α β : OrderPreservingMonoid n} :
    GreenJ α β ↔ opRank α = opRank β :=
  orderPreserving_greenD_iff_greenJ.symm.trans orderPreservingMonoid_greenD_iff_opRank_eq

/-- Whenever `1 ≤ r` and `r ≤ n`, the rank-$r$ locus `rankDClass n r` is nonempty. -/
theorem rankDClass_nonempty {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (rankDClass n r).Nonempty := by
  let f : Fin n → Fin n := fun x ↦ ⟨min x.val (r - 1), by omega⟩
  let α : OrderPreservingMonoid n := ⟨MulOpposite.op f, fun _ _ h ↦ min_le_min_right (r - 1) h⟩
  refine ⟨α, mem_rankDClass_iff.mpr ?_⟩
  rw [opRank_def]
  let g : Fin n → Fin n := α.1.unop
  change (Finset.image g Finset.univ).card = r
  have himg : Finset.image g Finset.univ = Finset.univ.filter (fun y : Fin n ↦ y.val < r) := by
    ext y; rw [Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun hy ↦ ⟨y, Finset.mem_univ y, Fin.ext (by
      change min y.val (r - 1) = y.val; have hyr : y.val < r := hy.2; omega)⟩⟩
    rintro ⟨x, -, rfl⟩
    exact ⟨Finset.mem_univ _, by change min x.val (r - 1) < r; omega⟩
  have hcard : (Finset.univ.filter (fun y : Fin n ↦ y.val < r)).card =
      Fintype.card {y : Fin n // y.val < r} := (Fintype.card_subtype _).symm
  rw [himg, hcard]
  let e : Fin r ≃ {y : Fin n // y.val < r} :=
    ⟨fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hrn⟩, i.isLt⟩, fun y ↦ ⟨y.1.val, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin r)

/-- Any element `α₀ ∈ rankDClass n r` has `rankDClass n r = greenDClass α₀`. -/
theorem rankDClass_eq_greenDClass {n r : ℕ} {α₀ : OrderPreservingMonoid n}
    (hα₀ : α₀ ∈ rankDClass n r) : rankDClass n r = greenDClass α₀ := by
  ext α
  rw [mem_rankDClass_iff, mem_greenDClass_iff, orderPreservingMonoid_greenD_iff_opRank_eq,
    mem_rankDClass_iff.mp hα₀]

/-- In `OrderPreservingMonoid n`, every $\mathcal{D}$-class equals its $\mathcal{J}$-class. -/
theorem greenDClass_orderPreservingMonoid_eq_greenJClass {n : ℕ} (α : OrderPreservingMonoid n) :
    greenDClass α = greenJClass α :=
  greenDClass_orderPreserving_eq_greenJClass α

end OrderPreservingMonoid

/-! ### 2. Ordered Interval Partitions $P_r$, Cut Points, and $r$-Subsets $Q_r$ -/

section OrderedIntervalPartitions

/-- An ordered partition $A = (A_0 < \cdots < A_{r-1})$ of `Fin n` into $r$ nonempty,
strictly ordered blocks (hence contiguous intervals). -/
@[ext] structure OrderedIntervalPartition (n r : ℕ) where
  /-- The ordered family of blocks `A.blocks i ⊆ Fin n`. -/
  blocks : Fin r → Finset (Fin n)
  /-- Every block is nonempty. -/
  nonempty : ∀ i : Fin r, (blocks i).Nonempty
  /-- Blocks are strictly ordered: elements of earlier blocks precede elements of later ones. -/
  strictOrdered : ∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ blocks i, ∀ y ∈ blocks j, x < y
  /-- The blocks cover `Fin n`. -/
  covers : ∀ x : Fin n, ∃ i : Fin r, x ∈ blocks i
  deriving DecidableEq

/-- Computable `Fintype` instance on `OrderedIntervalPartition n r`. -/
instance instFintypeOrderedIntervalPartition (n r : ℕ) :
    Fintype (OrderedIntervalPartition n r) :=
  Fintype.ofEquiv
    { f : Fin r → Finset (Fin n) //
        (∀ i : Fin r, (f i).Nonempty) ∧
        (∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ f i, ∀ y ∈ f j, x < y) ∧
        (∀ x : Fin n, ∃ i : Fin r, x ∈ f i) }
    ⟨fun ⟨f, h1, h2, h3⟩ ↦ ⟨f, h1, h2, h3⟩,
      fun A ↦ ⟨A.blocks, A.nonempty, A.strictOrdered, A.covers⟩,
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩

namespace OrderedIntervalPartition

variable {n r : ℕ}

/-- Distinct blocks of an `OrderedIntervalPartition` are disjoint. -/
theorem blocks_disjoint (A : OrderedIntervalPartition n r) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (A.blocks i) (A.blocks j) := by
  rw [Finset.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (A.strictOrdered h x hxi x hxj).false
  · exact (A.strictOrdered h x hxj x hxi).false

/-- Every element of `Fin n` belongs to at most one block of `A`. -/
theorem mem_blocks_unique (A : OrderedIntervalPartition n r) {i j : Fin r} {x : Fin n}
    (hi : x ∈ A.blocks i) (hj : x ∈ A.blocks j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (A.blocks_disjoint hne) hi hj

/-- Every element of `Fin n` belongs to a unique block of `A`. -/
theorem existsUnique_mem_blocks (A : OrderedIntervalPartition n r) (x : Fin n) :
    ∃! i : Fin r, x ∈ A.blocks i := by
  obtain ⟨i, hi⟩ := A.covers x
  exact ⟨i, hi, fun j hj ↦ A.mem_blocks_unique hj hi⟩

/-- Membership in `A.blocks` respects the order on `Fin n` and `Fin r`. -/
theorem le_of_mem_blocks (A : OrderedIntervalPartition n r) {i j : Fin r} {x y : Fin n}
    (hx : x ∈ A.blocks i) (hy : y ∈ A.blocks j) (hxy : x ≤ y) : i ≤ j := by
  by_contra hji
  exact not_lt_of_ge hxy (A.strictOrdered (lt_of_not_ge hji) y hy x hx)

/-- Every block of an `OrderedIntervalPartition` is order-connected (`Set.OrdConnected`). -/
theorem blocks_ordConnected (A : OrderedIntervalPartition n r) (i : Fin r) :
    Set.OrdConnected (A.blocks i : Set (Fin n)) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨k, hk⟩ := A.covers z
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · exact (not_lt_of_ge hz.1 (A.strictOrdered hlt z hk x hx)).elim
  · exact hk
  · exact (not_lt_of_ge hz.2 (A.strictOrdered hgt y hy z hk)).elim

/-- Every block of `A` is the closed interval from its minimum element to its maximum element. -/
theorem blocks_eq_Icc (A : OrderedIntervalPartition n r) (i : Fin r) :
    A.blocks i =
      Finset.Icc ((A.blocks i).min' (A.nonempty i)) ((A.blocks i).max' (A.nonempty i)) := by
  ext z; rw [Finset.mem_Icc]
  refine ⟨fun hz ↦ ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩, fun hz ↦ ?_⟩
  exact (A.blocks_ordConnected i).out (Finset.min'_mem _ (A.nonempty i))
    (Finset.max'_mem _ (A.nonempty i)) hz

/-- Existence of an `OrderedIntervalPartition n r` implies `r ≤ n`. -/
theorem le_of_orderedIntervalPartition (A : OrderedIntervalPartition n r) : r ≤ n := by
  let f : Fin r → Fin n := fun i ↦ (A.blocks i).min' (A.nonempty i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hmem : f i ∈ A.blocks j := hij ▸ Finset.min'_mem _ (A.nonempty j)
    exact A.mem_blocks_unique (Finset.min'_mem _ (A.nonempty i)) hmem
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- Existence of an `OrderedIntervalPartition n r` with `1 ≤ r` implies `1 ≤ n`. -/
theorem one_le_of_orderedIntervalPartition (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) :
    1 ≤ n :=
  hr.trans A.le_of_orderedIntervalPartition

/-- The minimum element of the first block has `.val = 0` when `1 ≤ r`. -/
theorem val_min'_zero_eq_zero (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) :
    ((A.blocks ⟨0, hr⟩).min' (A.nonempty ⟨0, hr⟩)).val = 0 := by
  let z0 : Fin n := ⟨0, A.one_le_of_orderedIntervalPartition hr⟩
  obtain ⟨k, hk⟩ := A.covers z0
  have hk0 : k = ⟨0, hr⟩ := by
    by_contra hne
    have hlt : ⟨0, hr⟩ < k := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
    exact (Nat.not_lt_zero _
      (A.strictOrdered hlt _ (Finset.min'_mem _ (A.nonempty ⟨0, hr⟩)) z0 hk)).elim
  exact Nat.eq_zero_of_le_zero (Finset.min'_le _ z0 (hk0 ▸ hk))

/-- The minimum element of the first block is `⟨0, _⟩` when `1 ≤ r`. -/
theorem min'_zero_eq_zero (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) :
    (A.blocks ⟨0, hr⟩).min' (A.nonempty ⟨0, hr⟩) =
      ⟨0, A.one_le_of_orderedIntervalPartition hr⟩ :=
  Fin.ext (A.val_min'_zero_eq_zero hr)

/-- The maximum element of the last block has `.val = n - 1` when `1 ≤ r`. -/
theorem val_max'_last_eq_sub_one (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) :
    ((A.blocks ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).max' (A.nonempty _)).val = n - 1 := by
  have hn : 1 ≤ n := A.one_le_of_orderedIntervalPartition hr
  let zn : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  obtain ⟨k, hk⟩ := A.covers zn
  have hklast : k = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
    by_contra hne
    have hklt : k < ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
      rw [Fin.lt_def]; have hk_le := k.isLt; have hne_val : k.val ≠ r - 1 := fun h ↦ hne (Fin.ext h)
      change k.val < r - 1; omega
    have hmax := A.strictOrdered hklt zn hk _ (Finset.max'_mem _ (A.nonempty _))
    have hmax_lt := Fin.isLt
      ((A.blocks ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).max' (A.nonempty _))
    change zn.val < _ at hmax; dsimp only [zn] at hmax; omega
  have hle := Finset.le_max' _ zn (hklast ▸ hk)
  have hlt := Fin.isLt ((A.blocks ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).max' (A.nonempty _))
  change zn.val ≤ _ at hle; dsimp only [zn] at hle; omega

/-- The maximum element of the last block is `⟨n - 1, _⟩` when `1 ≤ r`. -/
theorem max'_last_eq_last (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) :
    (A.blocks ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).max' (A.nonempty _) =
      ⟨n - 1, Nat.sub_lt (A.one_le_of_orderedIntervalPartition hr) Nat.zero_lt_one⟩ :=
  Fin.ext (A.val_max'_last_eq_sub_one hr)

/-- The maximum of block `i.castSucc` is strictly less than the minimum of block `i.succ`. -/
theorem max'_lt_min'_succ (A : OrderedIntervalPartition n r) (hr : 1 ≤ r) (i : Fin (r - 1)) :
    (A.blocks (i.castSucc.cast (Nat.sub_add_cancel hr))).max' (A.nonempty _) <
      (A.blocks (i.succ.cast (Nat.sub_add_cancel hr))).min' (A.nonempty _) :=
  A.strictOrdered (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
    _ (Finset.max'_mem _ (A.nonempty _)) _ (Finset.min'_mem _ (A.nonempty _))

/-- Contiguity of adjacent blocks: the minimum of block `i.succ` is one plus the maximum of
block `i.castSucc`. -/
theorem min'_succ_eq_max'_add_one (A : OrderedIntervalPartition n r) (hr : 1 ≤ r)
    (i : Fin (r - 1)) :
    ((A.blocks (i.castSucc.cast (Nat.sub_add_cancel hr))).max' (A.nonempty _)).val + 1 =
      ((A.blocks (i.succ.cast (Nat.sub_add_cancel hr))).min' (A.nonempty _)).val := by
  let j0 : Fin r := i.castSucc.cast (Nat.sub_add_cancel hr)
  let j1 : Fin r := i.succ.cast (Nat.sub_add_cancel hr)
  let m0 := (A.blocks j0).max' (A.nonempty j0)
  let m1 := (A.blocks j1).min' (A.nonempty j1)
  have hlt : m0 < m1 := A.max'_lt_min'_succ hr i
  by_contra hne
  have hm_lt : m0.val + 1 < m1.val := Nat.lt_of_le_of_ne hlt hne
  let z : Fin n := ⟨m0.val + 1, lt_trans hm_lt m1.isLt⟩
  obtain ⟨k, hk⟩ := A.covers z
  have hk_gt : j0 < k := by
    by_contra hk_le; rcases lt_or_eq_of_le (le_of_not_gt hk_le) with hk_lt | rfl
    · have hzm := A.strictOrdered hk_lt z hk m0 (Finset.max'_mem _ (A.nonempty j0))
      change m0.val + 1 < m0.val at hzm; omega
    · have hzm : z ≤ m0 := Finset.le_max' _ z hk; change m0.val + 1 ≤ m0.val at hzm; omega
  have hk_lt : k < j1 := by
    by_contra hk_ge; rcases lt_or_eq_of_le (le_of_not_gt hk_ge) with hk_gt' | rfl
    · have hmz := A.strictOrdered hk_gt' m1 (Finset.min'_mem _ (A.nonempty j1)) z hk
      change m1.val < m0.val + 1 at hmz; omega
    · have hmz : m1 ≤ z := Finset.min'_le _ z hk; change m1.val ≤ m0.val + 1 at hmz; omega
  rw [Fin.lt_def, show j0.val = i.val from rfl] at hk_gt
  rw [Fin.lt_def, show j1.val = i.val + 1 from rfl] at hk_lt
  omega

/-- Two `OrderedIntervalPartition`s inducing the same equivalence relation on `Fin n` are equal. -/
theorem eq_of_forall_same_block_iff {A B : OrderedIntervalPartition n r}
    (h : ∀ x y : Fin n,
      (∃ i : Fin r, x ∈ A.blocks i ∧ y ∈ A.blocks i) ↔
        (∃ i : Fin r, x ∈ B.blocks i ∧ y ∈ B.blocks i)) :
    A = B := by
  have hblocks : ∀ (k : ℕ) (hk : k < r), A.blocks ⟨k, hk⟩ = B.blocks ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; let i : Fin r := ⟨k, hk⟩
      let x := (A.blocks i).min' (A.nonempty i); let y := (B.blocks i).min' (B.nonempty i)
      have hmin_ge : ∀ (P Q : OrderedIntervalPartition n r),
          (∀ j : Fin r, j.val < k → P.blocks j = Q.blocks j) →
          ∀ j : Fin r, (P.blocks i).min' (P.nonempty i) ∈ Q.blocks j → i ≤ j := by
        intro P Q hPQ j hj; by_contra hji
        have heq := hPQ j (lt_of_not_ge hji)
        exact hji (le_of_eq (P.mem_blocks_unique (Finset.min'_mem _ (P.nonempty i)) (heq ▸ hj)))
      have hPQ_lt : ∀ j : Fin r, j.val < k → A.blocks j = B.blocks j := fun j hj ↦ by
        have heq := ih j.val hj j.isLt
        have hj_eta : (⟨j.val, j.isLt⟩ : Fin r) = j := Fin.ext rfl
        rwa [hj_eta] at heq
      obtain ⟨jx, hjx⟩ := B.covers x; obtain ⟨jy, hjy⟩ := A.covers y
      have hyx : y ≤ x := by
        rcases eq_or_lt_of_le (hmin_ge A B hPQ_lt jx hjx) with rfl | hlt
        · exact Finset.min'_le _ x hjx
        · exact (B.strictOrdered hlt y (Finset.min'_mem _ (B.nonempty i)) x hjx).le
      have hxy : x ≤ y := by
        rcases eq_or_lt_of_le (hmin_ge B A (fun j hj ↦ (hPQ_lt j hj).symm) jy hjy) with rfl | hlt
        · exact Finset.min'_le _ y hjy
        · exact (A.strictOrdered hlt x (Finset.min'_mem _ (A.nonempty i)) y hjy).le
      have hx_in_Bi : x ∈ B.blocks i := (le_antisymm hxy hyx) ▸ Finset.min'_mem _ (B.nonempty i)
      ext z
      have hA : z ∈ A.blocks i ↔ ∃ m : Fin r, x ∈ A.blocks m ∧ z ∈ A.blocks m :=
        ⟨fun hz ↦ ⟨i, Finset.min'_mem _ (A.nonempty i), hz⟩, fun ⟨m, hxm, hzm⟩ ↦
          (A.mem_blocks_unique (Finset.min'_mem _ (A.nonempty i)) hxm) ▸ hzm⟩
      have hB : z ∈ B.blocks i ↔ ∃ m : Fin r, x ∈ B.blocks m ∧ z ∈ B.blocks m :=
        ⟨fun hz ↦ ⟨i, hx_in_Bi, hz⟩, fun ⟨m, hxm, hzm⟩ ↦ (B.mem_blocks_unique hx_in_Bi hxm) ▸ hzm⟩
      rw [hA, hB, h x z]
  exact OrderedIntervalPartition.ext (funext fun i ↦ hblocks i.val i.isLt)

/-- The unique block index `i : Fin r` containing `x : Fin n`. -/
def blockIndex (A : OrderedIntervalPartition n r) (x : Fin n) : Fin r :=
  (Finset.univ.filter fun i : Fin r ↦ x ∈ A.blocks i).min'
    (let ⟨i, hi⟩ := A.covers x; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Definitional unfolding of `OrderedIntervalPartition.blockIndex`. -/
lemma blockIndex_def (A : OrderedIntervalPartition n r) (x : Fin n) :
    A.blockIndex x =
      (Finset.univ.filter fun i : Fin r ↦ x ∈ A.blocks i).min'
        (let ⟨i, hi⟩ := A.covers x; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) :=
  rfl

/-- Every `x : Fin n` lies in `A.blocks (A.blockIndex x)`. -/
theorem mem_blocks_blockIndex (A : OrderedIntervalPartition n r) (x : Fin n) :
    x ∈ A.blocks (A.blockIndex x) :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin r ↦ x ∈ A.blocks i) _)).2

/-- Characterization of `A.blockIndex x = i` via block membership. -/
@[simp] theorem blockIndex_eq_iff {A : OrderedIntervalPartition n r} {x : Fin n} {i : Fin r} :
    A.blockIndex x = i ↔ x ∈ A.blocks i :=
  ⟨fun h ↦ h ▸ A.mem_blocks_blockIndex x, fun h ↦ A.mem_blocks_unique (A.mem_blocks_blockIndex x) h⟩

/-- `A.blockIndex` is monotone from `Fin n` to `Fin r`. -/
theorem monotone_blockIndex (A : OrderedIntervalPartition n r) : Monotone A.blockIndex :=
  fun x y hxy ↦ A.le_of_mem_blocks (A.mem_blocks_blockIndex x) (A.mem_blocks_blockIndex y) hxy

end OrderedIntervalPartition

end OrderedIntervalPartitions

/-! ### 3. Cut Points and $r$-Subsets $Q_r$ -/

section CutPointsAndRSubsets

/-- The strictly increasing `OrderEmbedding` `Fin (r - 1) ↪o Fin (n - 1)` sending `i` to the
right-hand cut point `(A.blocks i).max'` of the $i$-th block of `A`. -/
def cutPointsEmb {n r : ℕ} (A : OrderedIntervalPartition n r) : Fin (r - 1) ↪o Fin (n - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦
      let j0 : Fin r := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩
      let j1 : Fin r := ⟨i.val + 1, by omega⟩
      have hlt : (A.blocks j0).max' (A.nonempty j0) < (A.blocks j1).min' (A.nonempty j1) :=
        A.strictOrdered (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
          _ (Finset.max'_mem _ (A.nonempty j0)) _ (Finset.min'_mem _ (A.nonempty j1))
      ⟨((A.blocks j0).max' (A.nonempty j0)).val, by
        have h01 := Fin.lt_def.mp hlt; have h1 := Fin.isLt ((A.blocks j1).min' (A.nonempty j1))
        omega⟩)
    (fun i₁ i₂ h₁₂ ↦
      Fin.lt_def.mpr (Fin.lt_def.mp (A.strictOrdered (Fin.lt_def.mpr h₁₂)
        _ (Finset.max'_mem _ (A.nonempty ⟨i₁.val, Nat.lt_of_lt_of_le i₁.isLt (Nat.sub_le r 1)⟩))
        _ (Finset.max'_mem _ (A.nonempty ⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt (Nat.sub_le r 1)⟩)))))

/-- Definitional evaluation of `cutPointsEmb` on `i : Fin (r - 1)`. -/
lemma cutPointsEmb_def {n r : ℕ} (A : OrderedIntervalPartition n r) (i : Fin (r - 1)) :
    (cutPointsEmb A i).val =
      ((A.blocks ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩).max' (A.nonempty _)).val :=
  rfl

/-- Natural-number value of the $i$-th cut point `cutPointsEmb A i`. -/
@[simp, grind =] theorem cutPointsEmb_apply_val {n r : ℕ} (A : OrderedIntervalPartition n r)
    (i : Fin (r - 1)) :
    (cutPointsEmb A i).val =
      ((A.blocks ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩).max' (A.nonempty _)).val :=
  rfl

/-- Casting `cutPointsEmb A i` into `Fin n` recovers `(A.blocks i).max'`. -/
@[simp, grind =] theorem castLE_cutPointsEmb {n r : ℕ} (A : OrderedIntervalPartition n r)
    (i : Fin (r - 1)) :
    Fin.castLE (Nat.sub_le n 1) (cutPointsEmb A i) =
      (A.blocks ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩).max' (A.nonempty _) :=
  Fin.ext rfl

/-- The minimum of the `(i + 1)`-th block has `.val = (cutPointsEmb A i).val + 1`. -/
theorem val_min'_succ_eq_cutPointsEmb_add_one {n r : ℕ} (A : OrderedIntervalPartition n r)
    (hr : 1 ≤ r) (i : Fin (r - 1)) :
    ((A.blocks (i.succ.cast (Nat.sub_add_cancel hr))).min' (A.nonempty _)).val =
      (cutPointsEmb A i).val + 1 :=
  (A.min'_succ_eq_max'_add_one hr i).symm

/-- The `(r - 1)`-element finset of right-hand cut points of `A` in `Fin (n - 1)`. -/
def cutPointFinset {n r : ℕ} (A : OrderedIntervalPartition n r) :
    Set.powersetCard (Fin (n - 1)) (r - 1) :=
  Set.powersetCard.ofFinEmbEquiv (cutPointsEmb A)

/-- Definitional unfolding of `Semigroup.BalancedMatching.cutPointFinset`. -/
lemma cutPointFinset_def {n r : ℕ} (A : OrderedIntervalPartition n r) :
    cutPointFinset A = Set.powersetCard.ofFinEmbEquiv (cutPointsEmb A) := rfl

/-- Membership characterization for `Semigroup.BalancedMatching.cutPointFinset`. -/
@[simp, grind =] theorem mem_cutPointFinset_iff {n r : ℕ} (A : OrderedIntervalPartition n r)
    (x : Fin (n - 1)) :
    x ∈ cutPointFinset A ↔ x ∈ Set.range (cutPointsEmb A) :=
  Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range (cutPointsEmb A) x

/-- Recovering `cutPointsEmb A` from `cutPointFinset A` via `Finset.orderEmbOfFin`. -/
@[simp, grind =] theorem orderEmbOfFin_cutPointFinset {n r : ℕ}
    (A : OrderedIntervalPartition n r) :
    (cutPointFinset A).1.orderEmbOfFin (cutPointFinset A).2 = cutPointsEmb A :=
  Set.powersetCard.ofFinEmbEquiv.left_inv (cutPointsEmb A)

/-- Bijection between `OrderedIntervalPartition n r` and `(r - 1)`-element cut-point subsets of
`Fin (n - 1)` when `1 ≤ r` and `r ≤ n`. -/
def orderedIntervalPartitionEquivCutPoints {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    OrderedIntervalPartition n r ≃ Set.powersetCard (Fin (n - 1)) (r - 1) :=
  let hn : 1 ≤ n := hr.trans hrn
  let lo (s : Set.powersetCard (Fin (n - 1)) (r - 1)) (j : Fin r) : Fin n :=
    if hj : j.val = 0 then ⟨0, hn⟩
    else ⟨((Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.val - 1, by
        have hjr := j.isLt; omega⟩).val) + 1, by
      have hlt := Fin.isLt (Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.val - 1, by
        have hjr := j.isLt; omega⟩)
      omega⟩
  let hi (s : Set.powersetCard (Fin (n - 1)) (r - 1)) (j : Fin r) : Fin n :=
    if hj : j.val + 1 < r then
      ⟨(Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.val, by omega⟩).val, by
        have hlt := Fin.isLt (Set.powersetCard.ofFinEmbEquiv.symm s ⟨j.val, by omega⟩)
        omega⟩
    else ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hlo_le_hi : ∀ s (j : Fin r), lo s j ≤ hi s j := fun s j ↦ by
    by_cases hj0 : j.val = 0 <;> by_cases hjr : j.val + 1 < r
    · simp only [lo, hi, hj0, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
    · simp only [lo, hi, hj0, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
    · simp only [lo, hi, hj0, hjr, ↓reduceDIte]
      exact Fin.le_def.mpr (Fin.lt_def.mp ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
        (Fin.lt_def.mpr (by change j.val - 1 < j.val; omega))))
    · simp only [lo, hi, hj0, hjr, ↓reduceDIte]
      have hlt := Fin.isLt (Set.powersetCard.ofFinEmbEquiv.symm s
        ⟨j.val - 1, by have hjlt := j.isLt; omega⟩)
      exact Fin.le_def.mpr (by
        change (Set.powersetCard.ofFinEmbEquiv.symm s _).val + 1 ≤ n - 1; omega)
  let inv (s : Set.powersetCard (Fin (n - 1)) (r - 1)) : OrderedIntervalPartition n r :=
    { blocks := fun j ↦ Finset.Icc (lo s j) (hi s j)
      nonempty := fun j ↦ ⟨lo s j, Finset.mem_Icc.mpr ⟨le_rfl, hlo_le_hi s j⟩⟩
      strictOrdered := fun {i j} hij x hx y hy ↦ by
        have hij_val := Fin.lt_def.mp hij; have hj_lt := j.isLt
        have hir : i.val + 1 < r := by omega
        have hj0 : j.val ≠ 0 := by omega
        have hhi_lt_lo : hi s i < lo s j := by
          simp only [hi, lo, hir, hj0, ↓reduceDIte]
          exact Fin.lt_def.mpr (Nat.lt_succ_of_le (Fin.le_def.mp
            ((Set.powersetCard.ofFinEmbEquiv.symm s).monotone
              (Fin.le_def.mpr (by change i.val ≤ j.val - 1; omega)))))
        exact lt_of_le_of_lt (Finset.mem_Icc.mp hx).2
          (lt_of_lt_of_le hhi_lt_lo (Finset.mem_Icc.mp hy).1)
      covers := fun x ↦ by
        let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ x ≤ hi s j)
        have hlast : ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ∈ S := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hnot : ¬ ((r - 1) + 1 < r) := by omega
          simp only [hi, hnot, ↓reduceDIte]
          exact Fin.le_def.mpr (by have hxlt := x.isLt; change x.val ≤ n - 1; omega)
        let j := S.min' ⟨_, hlast⟩
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem S _)).2⟩⟩
        by_cases hj0 : j.val = 0
        · simp only [lo, hj0, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
        · have hj_lt := j.isLt; let jprev : Fin r := ⟨j.val - 1, by omega⟩
          have hjprev_lt : jprev < j := Fin.lt_def.mpr (by change j.val - 1 < j.val; omega)
          have hnot : jprev ∉ S := fun h ↦ not_lt_of_ge (Finset.min'_le S jprev h) hjprev_lt
          rw [Finset.mem_filter] at hnot
          have hx_gt : hi s jprev < x := lt_of_not_ge (fun h ↦ hnot ⟨Finset.mem_univ _, h⟩)
          have hjprev_r : jprev.val + 1 < r := by
            have hv : jprev.val = j.val - 1 := rfl; rw [hv]; omega
          simp only [lo, hj0, ↓reduceDIte]; simp only [hi, hjprev_r, ↓reduceDIte] at hx_gt
          exact Fin.le_def.mpr (Fin.lt_def.mp hx_gt) }
  { toFun := cutPointFinset
    invFun := inv
    left_inv := fun A ↦ by
      ext j x; change x ∈ Finset.Icc (lo (cutPointFinset A) j) (hi (cutPointFinset A) j) ↔ _
      rw [A.blocks_eq_Icc j]
      have hlo_eq : lo (cutPointFinset A) j = (A.blocks j).min' (A.nonempty j) := by
        refine Fin.ext ?_; by_cases hj0 : j.val = 0
        · simp only [lo, hj0, ↓reduceDIte]
          have hj_eq : j = ⟨0, hr⟩ := Fin.ext hj0; subst hj_eq
          exact (A.val_min'_zero_eq_zero hr).symm
        · simp only [lo, hj0, ↓reduceDIte]
          rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, orderEmbOfFin_cutPointFinset]
          have hstep := val_min'_succ_eq_cutPointsEmb_add_one A hr ⟨j.val - 1, by omega⟩
          have hj_eq : ((⟨j.val - 1, by omega⟩ : Fin (r - 1)).succ.cast
              (Nat.sub_add_cancel hr)) = j := Fin.ext (by change (j.val - 1) + 1 = j.val; omega)
          rw [hj_eq] at hstep; exact hstep.symm
      have hhi_eq : hi (cutPointFinset A) j = (A.blocks j).max' (A.nonempty j) := by
        refine Fin.ext ?_; by_cases hjr : j.val + 1 < r
        · simp only [hi, hjr, ↓reduceDIte]
          rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, orderEmbOfFin_cutPointFinset,
            cutPointsEmb_apply_val]
        · simp only [hi, hjr, ↓reduceDIte]; have hj_lt := j.isLt
          have hj_eq : j = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ :=
            Fin.ext (by change j.val = r - 1; omega)
          subst hj_eq; exact (A.val_max'_last_eq_sub_one hr).symm
      rw [hlo_eq, hhi_eq]
    right_inv := fun s ↦ by
      rw [cutPointFinset_def]
      have hemb : cutPointsEmb (inv s) = Set.powersetCard.ofFinEmbEquiv.symm s := by
        ext i; rw [cutPointsEmb_apply_val]
        have hne_i := (inv s).nonempty ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩
        have hlt : i.val + 1 < r := by omega
        have hmax_eq : ((inv s).blocks
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩).max' hne_i =
            hi s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩ :=
          le_antisymm (Finset.max'_le _ _ _ fun _ hz ↦ (Finset.mem_Icc.mp hz).2)
            (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hlo_le_hi s _, le_rfl⟩))
        rw [hmax_eq]
        simp only [hi, hlt, ↓reduceDIte]
      rw [hemb]; exact Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s }

/-- Forward evaluation of `orderedIntervalPartitionEquivCutPoints`. -/
@[simp, grind =] theorem orderedIntervalPartitionEquivCutPoints_apply {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (A : OrderedIntervalPartition n r) :
    orderedIntervalPartitionEquivCutPoints hr hrn A = cutPointFinset A := rfl

/-- Cut-point embedding of `(orderedIntervalPartitionEquivCutPoints hr hrn).symm s`. -/
@[simp, grind =] theorem cutPointsEmb_orderedIntervalPartitionEquivCutPoints_symm {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (s : Set.powersetCard (Fin (n - 1)) (r - 1)) :
    cutPointsEmb ((orderedIntervalPartitionEquivCutPoints hr hrn).symm s) =
      s.1.orderEmbOfFin s.2 := by
  have h1 := orderEmbOfFin_cutPointFinset ((orderedIntervalPartitionEquivCutPoints hr hrn).symm s)
  have h2 : cutPointFinset ((orderedIntervalPartitionEquivCutPoints hr hrn).symm s) = s :=
    (orderedIntervalPartitionEquivCutPoints hr hrn).apply_symm_apply s
  rw [← h1]
  exact DFunLike.ext' (congrArg (fun t : Set.powersetCard (Fin (n - 1)) (r - 1) ↦
    (t.1.orderEmbOfFin t.2 : Fin (r - 1) → Fin (n - 1))) h2)

/-- Cut-point finset of `(orderedIntervalPartitionEquivCutPoints hr hrn).symm s`. -/
@[simp, grind =] theorem cutPointFinset_orderedIntervalPartitionEquivCutPoints_symm {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (s : Set.powersetCard (Fin (n - 1)) (r - 1)) :
    cutPointFinset ((orderedIntervalPartitionEquivCutPoints hr hrn).symm s) = s :=
  (orderedIntervalPartitionEquivCutPoints hr hrn).apply_symm_apply s

/-- The cardinality of `OrderedIntervalPartition n r` is `Nat.choose (n - 1) (r - 1)` whenever
`1 ≤ r` and `r ≤ n`. -/
theorem card_orderedIntervalPartition {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Fintype.card (OrderedIntervalPartition n r) = Nat.choose (n - 1) (r - 1) := by
  rw [Fintype.card_congr (orderedIntervalPartitionEquivCutPoints hr hrn),
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The set $Q_r$ of $r$-element subsets of `Fin n`. -/
abbrev RSubset (n r : ℕ) := Set.powersetCard (Fin n) r

/-- The cardinality of `RSubset n r` is `Nat.choose n r`. -/
theorem card_rSubset (n r : ℕ) : Fintype.card (RSubset n r) = Nat.choose n r := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The strictly increasing order embedding `Fin r ↪o Fin n` enumerating `D : RSubset n r`. -/
def rSubsetEmb {n r : ℕ} (D : RSubset n r) : Fin r ↪o Fin n := D.1.orderEmbOfFin D.2

/-- Definitional unfolding of `Semigroup.BalancedMatching.rSubsetEmb`. -/
lemma rSubsetEmb_def {n r : ℕ} (D : RSubset n r) : rSubsetEmb D = D.1.orderEmbOfFin D.2 := rfl

/-- Every value of `rSubsetEmb D` belongs to `D`. -/
@[simp] theorem rSubsetEmb_mem {n r : ℕ} (D : RSubset n r) (i : Fin r) : rSubsetEmb D i ∈ D :=
  Finset.orderEmbOfFin_mem D.1 D.2 i

/-- The range of `rSubsetEmb D` equals `(D : Set (Fin n))`. -/
@[simp, grind =] theorem range_rSubsetEmb {n r : ℕ} (D : RSubset n r) :
    Set.range (rSubsetEmb D) = (D : Set (Fin n)) := by
  have hcard : D.1.card = r := D.2
  exact (Finset.range_orderEmbOfFin D.1 hcard).trans Set.powersetCard.coe_coe

/-- `rSubsetEmb` is injective on `RSubset n r`. -/
theorem rSubsetEmb_injective {n r : ℕ} : Function.Injective (rSubsetEmb (n := n) (r := r)) := by
  intro D₁ D₂ h; apply SetLike.coe_injective; rw [← range_rSubsetEmb D₁, ← range_rSubsetEmb D₂, h]

/-- Equality in `RSubset n r` is equivalent to equality of the enumerating embeddings. -/
theorem rSubset_eq_iff_rSubsetEmb_eq {n r : ℕ} {D₁ D₂ : RSubset n r} :
    D₁ = D₂ ↔ rSubsetEmb D₁ = rSubsetEmb D₂ :=
  rSubsetEmb_injective.eq_iff.symm

/-- `rSubsetEmb` is the left inverse of `Set.powersetCard.ofFinEmbEquiv`. -/
@[simp, grind =] theorem rSubsetEmb_ofFinEmbEquiv {n r : ℕ} (e : Fin r ↪o Fin n) :
    rSubsetEmb (Set.powersetCard.ofFinEmbEquiv e) = e :=
  Set.powersetCard.ofFinEmbEquiv.left_inv e

/-- `Set.powersetCard.ofFinEmbEquiv` is the left inverse of `rSubsetEmb`. -/
@[simp, grind =] theorem ofFinEmbEquiv_rSubsetEmb {n r : ℕ} (D : RSubset n r) :
    Set.powersetCard.ofFinEmbEquiv (rSubsetEmb D) = D :=
  Set.powersetCard.ofFinEmbEquiv.apply_symm_apply D

end CutPointsAndRSubsets

/-! ### 4. Kernel/Image Bijection $D_r \simeq P_r \times Q_r$, Transversal $A \mathrel{R} D$,
and Structure Matrix -/

section BijectionAndTransversal

/-- The image `RSubset n r` of `α : OrderPreservingMonoid n` satisfying `hr : opRank α = r`. -/
def imRSubset {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) : RSubset n r :=
  ⟨Finset.image (α.1.unop : Fin n → Fin n) Finset.univ, Set.powersetCard.mem_iff.mpr hr⟩

/-- Definitional unfolding of `Semigroup.BalancedMatching.imRSubset`. -/
lemma imRSubset_def {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) :
    imRSubset α hr =
      ⟨Finset.image (α.1.unop : Fin n → Fin n) Finset.univ, Set.powersetCard.mem_iff.mpr hr⟩ :=
  rfl

/-- Underlying `Finset` of `imRSubset α hr`. -/
@[simp, grind =] theorem val_imRSubset {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) :
    (imRSubset α hr).1 = Finset.image (α.1.unop : Fin n → Fin n) Finset.univ := rfl

/-- Underlying `Set (Fin n)` of `imRSubset α hr`. -/
theorem coe_imRSubset {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) :
    (imRSubset α hr : Set (Fin n)) = Set.range α.1.unop := by
  let f : Fin n → Fin n := α.1.unop
  change ((Finset.image f Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.range f
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Membership characterization for `imRSubset α hr`. -/
@[simp, grind =] theorem mem_imRSubset_iff {n r : ℕ} (α : OrderPreservingMonoid n)
    (hr : opRank α = r) (y : Fin n) :
    y ∈ imRSubset α hr ↔ y ∈ Set.range α.1.unop := by
  let f : Fin n → Fin n := α.1.unop
  change y ∈ Finset.image f Finset.univ ↔ y ∈ Set.range f; rw [Finset.mem_image]
  exact ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_univ x, hx⟩⟩

/-- The kernel `OrderedIntervalPartition n r` of `α : OrderPreservingMonoid n` with
`hr : opRank α = r`. -/
def kerPartition {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) :
    OrderedIntervalPartition n r where
  blocks i := Finset.univ.filter fun x : Fin n ↦
    orderPreservingEval α x =
      (Finset.image (α.1.unop : Fin n → Fin n) Finset.univ).orderEmbOfFin hr i
  nonempty i := by
    let f : Fin n → Fin n := α.1.unop
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp
      (Finset.orderEmbOfFin_mem (Finset.image f Finset.univ) hr i)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  strictOrdered {i j} hij x hx y hy := by
    have hxf := (Finset.mem_filter.mp hx).2; have hyf := (Finset.mem_filter.mp hy).2
    have hlt : α.1.unop x < α.1.unop y := by
      change (α.1.unop : Fin n → Fin n) x = _ at hxf
      change (α.1.unop : Fin n → Fin n) y = _ at hyf
      rw [hxf, hyf]
      exact ((Finset.image (α.1.unop : Fin n → Fin n) Finset.univ).orderEmbOfFin hr).strictMono
        hij
    by_contra hyx
    exact not_lt_of_ge (α.2 (le_of_not_gt hyx)) hlt
  covers x := by
    let f : Fin n → Fin n := α.1.unop; have hr' : (Finset.image f Finset.univ).card = r := hr
    have hmem : f x ∈ Set.range ((Finset.image f Finset.univ).orderEmbOfFin hr') := by
      rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi.symm⟩⟩

/-- Definitional block evaluation of `Semigroup.BalancedMatching.kerPartition`. -/
lemma kerPartition_def {n r : ℕ} (α : OrderPreservingMonoid n) (hr : opRank α = r) (i : Fin r) :
    (kerPartition α hr).blocks i =
      Finset.univ.filter (fun x : Fin n ↦
        orderPreservingEval α x = rSubsetEmb (imRSubset α hr) i) :=
  rfl

/-- Membership characterization for blocks of `kerPartition α hr`. -/
@[simp, grind =] theorem mem_kerPartition_blocks_iff {n r : ℕ} (α : OrderPreservingMonoid n)
    (hr : opRank α = r) (i : Fin r) (x : Fin n) :
    x ∈ (kerPartition α hr).blocks i ↔ α.1.unop x = rSubsetEmb (imRSubset α hr) i := by
  rw [kerPartition_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩

/-- Two elements `x, y : Fin n` share a block of `kerPartition α hr` iff `α.1.unop x = α.1.unop y`.
-/
theorem mem_kerPartition_blocks_same_iff {n r : ℕ} (α : OrderPreservingMonoid n)
    (hr : opRank α = r) (x y : Fin n) :
    (∃ i : Fin r, x ∈ (kerPartition α hr).blocks i ∧ y ∈ (kerPartition α hr).blocks i) ↔
      α.1.unop x = α.1.unop y := by
  refine ⟨fun ⟨i, hx, hy⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · rw [mem_kerPartition_blocks_iff] at hx hy; exact hx.trans hy.symm
  · obtain ⟨i, hi⟩ := (kerPartition α hr).covers x
    exact ⟨i, hi, (mem_kerPartition_blocks_iff α hr i y).mpr
      (hxy.symm.trans ((mem_kerPartition_blocks_iff α hr i x).mp hi))⟩

/-- Equality of `kerPartition` coincides with equality of kernel equivalence relations. -/
theorem kerPartition_eq_iff_ker_eq {n r : ℕ} {α β : OrderPreservingMonoid n}
    (hα : opRank α = r) (hβ : opRank β = r) :
    kerPartition α hα = kerPartition β hβ ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x y; change α.1.unop x = α.1.unop y ↔ β.1.unop x = β.1.unop y
    rw [← mem_kerPartition_blocks_same_iff α hα x y,
      ← mem_kerPartition_blocks_same_iff β hβ x y, h]
  · refine OrderedIntervalPartition.eq_of_forall_same_block_iff fun x y ↦ ?_
    rw [mem_kerPartition_blocks_same_iff α hα x y, mem_kerPartition_blocks_same_iff β hβ x y]
    exact Setoid.ext_iff.mp h x y

/-- Equality of `imRSubset` coincides with equality of ranges. -/
theorem imRSubset_eq_iff_range_eq {n r : ℕ} {α β : OrderPreservingMonoid n}
    (hα : opRank α = r) (hβ : opRank β = r) :
    imRSubset α hα = imRSubset β hβ ↔ Set.range α.1.unop = Set.range β.1.unop := by
  rw [← SetLike.coe_set_eq, coe_imRSubset, coe_imRSubset]

/-- The order-preserving map on `Fin n` sending every element of `A.blocks i` to
`rSubsetEmb D i`. -/
def mapOfPartitionRSubset {n r : ℕ} (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    OrderPreservingMonoid n :=
  ⟨MulOpposite.op (fun x : Fin n ↦ rSubsetEmb D (A.blockIndex x)),
    (rSubsetEmb D).monotone.comp A.monotone_blockIndex⟩

/-- Definitional unfolding of `Semigroup.BalancedMatching.mapOfPartitionRSubset`. -/
lemma mapOfPartitionRSubset_def {n r : ℕ} (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    mapOfPartitionRSubset A D =
      ⟨MulOpposite.op (fun x : Fin n ↦ rSubsetEmb D (A.blockIndex x)),
        (rSubsetEmb D).monotone.comp A.monotone_blockIndex⟩ := rfl

/-- Pointwise evaluation of `mapOfPartitionRSubset`. -/
@[simp, grind =] theorem mapOfPartitionRSubset_apply {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r) (x : Fin n) :
    (mapOfPartitionRSubset A D).1.unop x = rSubsetEmb D (A.blockIndex x) := rfl

/-- On any `x ∈ A.blocks i`, `mapOfPartitionRSubset A D` takes the value `rSubsetEmb D i`. -/
theorem mapOfPartitionRSubset_apply_of_mem {n r : ℕ} (A : OrderedIntervalPartition n r)
    (D : RSubset n r) {i : Fin r} {x : Fin n} (hx : x ∈ A.blocks i) :
    (mapOfPartitionRSubset A D).1.unop x = rSubsetEmb D i := by
  rw [mapOfPartitionRSubset_apply, A.blockIndex_eq_iff.mpr hx]

/-- The range of `mapOfPartitionRSubset A D` equals `(D : Set (Fin n))`. -/
@[simp, grind =] theorem range_mapOfPartitionRSubset {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    Set.range (mapOfPartitionRSubset A D).1.unop = (D : Set (Fin n)) := by
  ext y; rw [← range_rSubsetEmb D]
  change y ∈ Set.range (fun x : Fin n ↦ rSubsetEmb D (A.blockIndex x)) ↔
    y ∈ Set.range (rSubsetEmb D)
  rw [Set.mem_range, Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨A.blockIndex x, hx⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := A.nonempty i
  exact ⟨x, (mapOfPartitionRSubset_apply_of_mem A D hx).trans hi⟩

/-- The rank of `mapOfPartitionRSubset A D` is `r`. -/
@[simp, grind =] theorem opRank_mapOfPartitionRSubset {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    opRank (mapOfPartitionRSubset A D) = r := by
  rw [opRank_eq_ncard_range, range_mapOfPartitionRSubset, Set.powersetCard.ncard_eq]

/-- The image `RSubset` of `mapOfPartitionRSubset A D` is `D`. -/
@[simp, grind =] theorem imRSubset_mapOfPartitionRSubset {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r)
    (hr : opRank (mapOfPartitionRSubset A D) = r := opRank_mapOfPartitionRSubset A D) :
    imRSubset (mapOfPartitionRSubset A D) hr = D := by
  apply SetLike.coe_injective; rw [coe_imRSubset, range_mapOfPartitionRSubset]

/-- The kernel partition of `mapOfPartitionRSubset A D` is `A`. -/
@[simp, grind =] theorem kerPartition_mapOfPartitionRSubset {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r)
    (hr : opRank (mapOfPartitionRSubset A D) = r := opRank_mapOfPartitionRSubset A D) :
    kerPartition (mapOfPartitionRSubset A D) hr = A := by
  ext i x
  rw [mem_kerPartition_blocks_iff, imRSubset_mapOfPartitionRSubset, mapOfPartitionRSubset_apply,
    (rSubsetEmb D).injective.eq_iff, A.blockIndex_eq_iff]

/-- Reconstructing `α` from `kerPartition α hr` and `imRSubset α hr` recovers `α`. -/
theorem mapOfPartitionRSubset_kerPartition_imRSubset {n r : ℕ} (α : OrderPreservingMonoid n)
    (hr : opRank α = r) :
    mapOfPartitionRSubset (kerPartition α hr) (imRSubset α hr) = α := by
  refine orderPreserving_ext fun x ↦ ?_
  rw [mapOfPartitionRSubset_apply]
  exact ((mem_kerPartition_blocks_iff α hr _ x).mp
    ((kerPartition α hr).mem_blocks_blockIndex x)).symm

/-- Canonical bijection $D_r \simeq P_r \times Q_r$ identifying rank-$r$ order-preserving maps
with pairs of a kernel interval partition and an $r$-element image subset. -/
def rankDClassEquivProd (n r : ℕ) :
    rankDClass n r ≃ OrderedIntervalPartition n r × RSubset n r where
  toFun α := (kerPartition α.1 α.2, imRSubset α.1 α.2)
  invFun p := ⟨mapOfPartitionRSubset p.1 p.2, opRank_mapOfPartitionRSubset p.1 p.2⟩
  left_inv α := Subtype.ext (mapOfPartitionRSubset_kerPartition_imRSubset α.1 α.2)
  right_inv p := Prod.ext (kerPartition_mapOfPartitionRSubset p.1 p.2)
    (imRSubset_mapOfPartitionRSubset p.1 p.2)

/-- Forward evaluation of `rankDClassEquivProd`. -/
@[simp, grind =] theorem rankDClassEquivProd_apply (n r : ℕ) (α : rankDClass n r) :
    rankDClassEquivProd n r α = (kerPartition α.1 α.2, imRSubset α.1 α.2) := rfl

/-- Inverse evaluation of `rankDClassEquivProd` coerced into `OrderPreservingMonoid n`. -/
@[simp, grind =] theorem rankDClassEquivProd_symm_apply_coe (n r : ℕ)
    (p : OrderedIntervalPartition n r × RSubset n r) :
    ((rankDClassEquivProd n r).symm p).1 = mapOfPartitionRSubset p.1 p.2 := rfl

/-- Cardinality of $D_r$: $|D_r| = \binom{n - 1}{r - 1} \binom{n}{r}$ for `1 ≤ r` and `r ≤ n`. -/
theorem card_rankDClass {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Fintype.card (rankDClass n r) = Nat.choose (n - 1) (r - 1) * Nat.choose n r := by
  rw [Fintype.card_congr (rankDClassEquivProd n r), Fintype.card_prod,
    card_orderedIntervalPartition hr hrn, card_rSubset]

/-- Bijection between `OrderedIntervalPartition n r` and the $\mathcal{R}$-classes of
`greenDClass α₀`, for any `α₀ : OrderPreservingMonoid n` of rank `r`. -/
def orderedIntervalPartitionEquivGreenRD {n r : ℕ} {α₀ : OrderPreservingMonoid n}
    (hα₀ : opRank α₀ = r) :
    OrderedIntervalPartition n r ≃ Quotient (greenRDSetoid α₀) where
  toFun A := Quotient.mk (greenRDSetoid α₀)
    ⟨mapOfPartitionRSubset A (imRSubset α₀ hα₀),
      rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀) ▸
        mem_rankDClass_iff.mpr (opRank_mapOfPartitionRSubset _ _)⟩
  invFun q := Quotient.liftOn q
    (fun x ↦ kerPartition x.1 (mem_rankDClass_iff.mp
      ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ x.2)))
    (fun x y hxy ↦ (kerPartition_eq_iff_ker_eq _ _).mpr
      (orderPreservingMonoid_greenR_iff_ker_eq.mp hxy))
  left_inv A := kerPartition_mapOfPartitionRSubset A (imRSubset α₀ hα₀)
  right_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound <| by
    change GreenR _ x.1
    rw [orderPreservingMonoid_greenR_iff_ker_eq, ← kerPartition_eq_iff_ker_eq
      (opRank_mapOfPartitionRSubset _ _)
      (mem_rankDClass_iff.mp ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ x.2))]
    exact kerPartition_mapOfPartitionRSubset _ _

/-- Inverse evaluation of `orderedIntervalPartitionEquivGreenRD hα₀` on a quotient class. -/
@[simp, grind =] theorem orderedIntervalPartitionEquivGreenRD_symm_mk {n r : ℕ}
    {α₀ : OrderPreservingMonoid n} (hα₀ : opRank α₀ = r) (x : greenDClass α₀) :
    (orderedIntervalPartitionEquivGreenRD hα₀).symm (Quotient.mk (greenRDSetoid α₀) x) =
      kerPartition x.1 (mem_rankDClass_iff.mp
        ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ x.2)) := rfl

/-- Applying `orderedIntervalPartitionEquivGreenRD hα₀` to `kerPartition x.1 hx` gives the
$\mathcal{R}$-class of `x`. -/
@[simp, grind =] theorem orderedIntervalPartitionEquivGreenRD_kerPartition {n r : ℕ}
    {α₀ : OrderPreservingMonoid n} (hα₀ : opRank α₀ = r) (x : greenDClass α₀)
    (hx : opRank x.1 = r := mem_rankDClass_iff.mp
      ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ x.2)) :
    orderedIntervalPartitionEquivGreenRD hα₀ (kerPartition x.1 hx) =
      Quotient.mk (greenRDSetoid α₀) x := by
  apply (orderedIntervalPartitionEquivGreenRD hα₀).symm.injective
  rw [Equiv.symm_apply_apply, orderedIntervalPartitionEquivGreenRD_symm_mk]

/-- Bijection between `RSubset n r` and the $\mathcal{L}$-classes of `greenDClass α₀`,
for any `α₀ : OrderPreservingMonoid n` of rank `r`. -/
def rSubsetEquivGreenLD {n r : ℕ} {α₀ : OrderPreservingMonoid n} (hα₀ : opRank α₀ = r) :
    RSubset n r ≃ Quotient (greenLDSetoid α₀) where
  toFun D := Quotient.mk (greenLDSetoid α₀)
    ⟨mapOfPartitionRSubset (kerPartition α₀ hα₀) D,
      rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀) ▸
        mem_rankDClass_iff.mpr (opRank_mapOfPartitionRSubset _ _)⟩
  invFun q := Quotient.liftOn q
    (fun y ↦ imRSubset y.1 (mem_rankDClass_iff.mp
      ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ y.2)))
    (fun x y hxy ↦ (imRSubset_eq_iff_range_eq _ _).mpr
      (orderPreservingMonoid_greenL_iff_range_eq.mp hxy))
  left_inv D := imRSubset_mapOfPartitionRSubset (kerPartition α₀ hα₀) D
  right_inv q := Quotient.inductionOn q fun y ↦ Quotient.sound <| by
    change GreenL _ y.1
    rw [orderPreservingMonoid_greenL_iff_range_eq, ← imRSubset_eq_iff_range_eq
      (opRank_mapOfPartitionRSubset _ _)
      (mem_rankDClass_iff.mp ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ y.2))]
    exact imRSubset_mapOfPartitionRSubset _ _

/-- Inverse evaluation of `rSubsetEquivGreenLD hα₀` on a quotient class. -/
@[simp, grind =] theorem rSubsetEquivGreenLD_symm_mk {n r : ℕ}
    {α₀ : OrderPreservingMonoid n} (hα₀ : opRank α₀ = r) (y : greenDClass α₀) :
    (rSubsetEquivGreenLD hα₀).symm (Quotient.mk (greenLDSetoid α₀) y) =
      imRSubset y.1 (mem_rankDClass_iff.mp
        ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ y.2)) := rfl

/-- Applying `rSubsetEquivGreenLD hα₀` to `imRSubset y.1 hy` gives the $\mathcal{L}$-class of
`y`. -/
@[simp, grind =] theorem rSubsetEquivGreenLD_imRSubset {n r : ℕ}
    {α₀ : OrderPreservingMonoid n} (hα₀ : opRank α₀ = r) (y : greenDClass α₀)
    (hy : opRank y.1 = r := mem_rankDClass_iff.mp
      ((rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀)).symm ▸ y.2)) :
    rSubsetEquivGreenLD hα₀ (imRSubset y.1 hy) = Quotient.mk (greenLDSetoid α₀) y := by
  apply (rSubsetEquivGreenLD hα₀).symm.injective
  rw [Equiv.symm_apply_apply, rSubsetEquivGreenLD_symm_mk]

/-- `D : RSubset n r` is a *transversal* of `A : OrderedIntervalPartition n r` (written
$A \mathrel{R} D$) if the $i$-th smallest element of `D` belongs to the $i$-th block `A.blocks i`
for every `i : Fin r`. -/
def IsTransversal {n r : ℕ} (A : OrderedIntervalPartition n r) (D : RSubset n r) : Prop :=
  ∀ i : Fin r, rSubsetEmb D i ∈ A.blocks i

/-- Definitional unfolding of `Semigroup.BalancedMatching.IsTransversal`. -/
lemma isTransversal_def {n r : ℕ} (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    IsTransversal A D = ∀ i : Fin r, rSubsetEmb D i ∈ A.blocks i := rfl

/-- Simp characterization of `Semigroup.BalancedMatching.IsTransversal`. -/
@[simp, grind =] theorem isTransversal_iff {n r : ℕ} {A : OrderedIntervalPartition n r}
    {D : RSubset n r} :
    IsTransversal A D ↔ ∀ i : Fin r, rSubsetEmb D i ∈ A.blocks i := Iff.rfl

/-- Decidability of `Semigroup.BalancedMatching.IsTransversal`. -/
instance instDecidableIsTransversal {n r : ℕ} (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    Decidable (IsTransversal A D) :=
  decidable_of_iff (∀ i : Fin r, rSubsetEmb D i ∈ A.blocks i) isTransversal_iff.symm

/-- `D` is a transversal of `A` iff every block `A.blocks i` intersects `D` in a singleton. -/
theorem isTransversal_iff_forall_card_inter_eq_one {n r : ℕ}
    {A : OrderedIntervalPartition n r} {D : RSubset n r} :
    IsTransversal A D ↔ ∀ i : Fin r, (D.1 ∩ A.blocks i).card = 1 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hinter : D.1 ∩ A.blocks i = {rSubsetEmb D i} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hyD, hyA⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨rSubsetEmb_mem D i, h i⟩⟩
      have hy_range : y ∈ Set.range (rSubsetEmb D) := by rw [range_rSubsetEmb]; exact hyD
      obtain ⟨j, rfl⟩ := hy_range; rw [A.mem_blocks_unique hyA (h j)]
    rw [hinter, Finset.card_singleton]
  · have hex : ∀ i : Fin r, ∃ y : Fin n, y ∈ D.1 ∩ A.blocks i := fun i ↦
      Finset.card_pos.mp (by rw [h i]; exact Nat.one_pos)
    let f : Fin r → Fin n := fun i ↦ (Finset.card_eq_one.mp (h i)).choose
    have hf_mem : ∀ i : Fin r, f i ∈ D.1 ∩ A.blocks i := fun i ↦ by
      rw [(Finset.card_eq_one.mp (h i)).choose_spec]; exact Finset.mem_singleton_self _
    let g : Fin r ↪o Fin n := OrderEmbedding.ofStrictMono f fun i j hij ↦
      A.strictOrdered hij _ (Finset.mem_inter.mp (hf_mem i)).2
        _ (Finset.mem_inter.mp (hf_mem j)).2
    have hg_eq : g = rSubsetEmb D :=
      Finset.orderEmbOfFin_unique' D.2 (fun i ↦ (Finset.mem_inter.mp (hf_mem i)).1)
    intro i
    rw [congrFun (congrArg DFunLike.coe hg_eq.symm) i]
    exact (Finset.mem_inter.mp (hf_mem i)).2

/-- When `1 ≤ r`, `IsTransversal A D` holds iff the elements of `D` interlace the cut points of
`A`: `d_i ≤ a_i < d_{i+1}` for all `i : Fin (r - 1)`. -/
theorem isTransversal_iff_cutPointsEmb {n r : ℕ} (hr : 1 ≤ r)
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    IsTransversal A D ↔
      ∀ i : Fin (r - 1),
        (rSubsetEmb D (i.castSucc.cast (Nat.sub_add_cancel hr))).val ≤ (cutPointsEmb A i).val ∧
          (cutPointsEmb A i).val <
            (rSubsetEmb D (i.succ.cast (Nat.sub_add_cancel hr))).val := by
  rw [isTransversal_iff]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hleft := Finset.le_max' _ _ (h (i.castSucc.cast (Nat.sub_add_cancel hr)))
    have hright := Fin.le_def.mp (Finset.min'_le _ _ (h (i.succ.cast (Nat.sub_add_cancel hr))))
    rw [val_min'_succ_eq_cutPointsEmb_add_one A hr i] at hright
    exact ⟨Fin.le_def.mp hleft, by omega⟩
  · rw [A.blocks_eq_Icc j, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hr⟩ := Fin.ext hj0; subst hj_eq
        rw [A.min'_zero_eq_zero hr]; exact Fin.le_def.mpr (Nat.zero_le _)
      · let i : Fin (r - 1) := ⟨j.val - 1, by omega⟩
        have hj_eq : j = i.succ.cast (Nat.sub_add_cancel hr) :=
          Fin.ext (by change j.val = (j.val - 1) + 1; omega)
        rw [hj_eq]; refine Fin.le_def.mpr ?_
        rw [val_min'_succ_eq_cutPointsEmb_add_one A hr i]; exact (h i).2
    · by_cases hjr : j.val + 1 < r
      · let i : Fin (r - 1) := ⟨j.val, by omega⟩
        have hj_eq : j = i.castSucc.cast (Nat.sub_add_cancel hr) := Fin.ext rfl
        rw [hj_eq]; exact Fin.le_def.mpr (h i).1
      · have hj_lt := j.isLt
        have hj_eq : j = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ :=
          Fin.ext (by change j.val = r - 1; omega)
        subst hj_eq; rw [A.max'_last_eq_last hr]; refine Fin.le_def.mpr ?_
        have hlt := Fin.isLt (rSubsetEmb D ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩)
        change (rSubsetEmb D ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).val ≤ n - 1; omega

/-- An element `α : OrderPreservingMonoid n` of rank `r` is idempotent iff `imRSubset α hr` is a
transversal of `kerPartition α hr`. -/
theorem isIdempotentElem_iff_isTransversal {n r : ℕ} {α : OrderPreservingMonoid n}
    (hr : opRank α = r) :
    IsIdempotentElem α ↔ IsTransversal (kerPartition α hr) (imRSubset α hr) := by
  rw [orderPreserving_isIdempotentElem_iff, isTransversal_iff]
  refine ⟨fun h i ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [mem_kerPartition_blocks_iff]
    exact h _ ((mem_imRSubset_iff α hr _).mp (rSubsetEmb_mem (imRSubset α hr) i))
  · have hy_range : y ∈ Set.range (rSubsetEmb (imRSubset α hr)) := by
      rw [range_rSubsetEmb]; exact (mem_imRSubset_iff α hr y).mpr hy
    obtain ⟨i, rfl⟩ := hy_range
    exact (mem_kerPartition_blocks_iff α hr i _).mp (h i)

/-- The map `mapOfPartitionRSubset A D` is idempotent iff `D` is a transversal of `A`. -/
theorem isIdempotentElem_mapOfPartitionRSubset_iff {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    IsIdempotentElem (mapOfPartitionRSubset A D) ↔ IsTransversal A D := by
  rw [isIdempotentElem_iff_isTransversal (opRank_mapOfPartitionRSubset A D),
    kerPartition_mapOfPartitionRSubset, imRSubset_mapOfPartitionRSubset]

/-- Under the bijection `rankDClassEquivProd`, `(rankDClassEquivProd n r).symm (A, D)` is
idempotent iff `D` is a transversal of `A`. -/
theorem isIdempotentElem_rankDClassEquivProd_symm_iff {n r : ℕ}
    (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    IsIdempotentElem ((rankDClassEquivProd n r).symm (A, D)).1 ↔ IsTransversal A D := by
  rw [rankDClassEquivProd_symm_apply_coe, isIdempotentElem_mapOfPartitionRSubset_iff]

/-- The structure matrix `dClassIdemRel α₀` on $(D_r / \mathcal{R}) \times (D_r / \mathcal{L})$
corresponds under `orderedIntervalPartitionEquivGreenRD` and `rSubsetEquivGreenLD` to the
transversal relation `IsTransversal`. -/
theorem dClassIdemRel_iff_isTransversal {n r : ℕ} {α₀ : OrderPreservingMonoid n}
    (hα₀ : opRank α₀ = r) (A : OrderedIntervalPartition n r) (D : RSubset n r) :
    dClassIdemRel α₀
        (orderedIntervalPartitionEquivGreenRD hα₀ A) (rSubsetEquivGreenLD hα₀ D) ↔
      IsTransversal A D := by
  let x : greenDClass α₀ :=
    ⟨mapOfPartitionRSubset A (imRSubset α₀ hα₀),
      rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀) ▸
        mem_rankDClass_iff.mpr (opRank_mapOfPartitionRSubset _ _)⟩
  let y : greenDClass α₀ :=
    ⟨mapOfPartitionRSubset (kerPartition α₀ hα₀) D,
      rankDClass_eq_greenDClass (mem_rankDClass_iff.mpr hα₀) ▸
        mem_rankDClass_iff.mpr (opRank_mapOfPartitionRSubset _ _)⟩
  let z : OrderPreservingMonoid n := mapOfPartitionRSubset A D
  have hzRx : GreenR z x.1 := by
    rw [orderPreservingMonoid_greenR_iff_ker_eq,
      ← kerPartition_eq_iff_ker_eq (opRank_mapOfPartitionRSubset A D)
        (opRank_mapOfPartitionRSubset A (imRSubset α₀ hα₀)),
      kerPartition_mapOfPartitionRSubset, kerPartition_mapOfPartitionRSubset]
  have hzLy : GreenL z y.1 := by
    rw [orderPreservingMonoid_greenL_iff_range_eq,
      ← imRSubset_eq_iff_range_eq (opRank_mapOfPartitionRSubset A D)
        (opRank_mapOfPartitionRSubset (kerPartition α₀ hα₀) D),
      imRSubset_mapOfPartitionRSubset, imRSubset_mapOfPartitionRSubset]
  change dClassIdemRel α₀ (Quotient.mk (greenRDSetoid α₀) x) (Quotient.mk (greenLDSetoid α₀) y) ↔ _
  rw [dClassIdemRel_mk, ← isIdempotentElem_mapOfPartitionRSubset_iff A D]
  refine ⟨fun ⟨e, he, hRex, hLey⟩ ↦ ?_, fun hz ↦ ⟨z, hz, hzRx, hzLy⟩⟩
  have hez : e = z :=
    orderPreservingMonoid_isCombinatorial n ⟨hLey.trans hzLy.symm, hRex.trans hzRx.symm⟩
  change IsIdempotentElem z; rw [← hez]; exact he

end BijectionAndTransversal

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 3` (`n = 3, r = 2`) -/

section ConcreteWitness

/-- The ordered interval partition `({0}, {1, 2})` of `Fin 3`. -/
def fin3PartZero : OrderedIntervalPartition 3 2 where
  blocks i := if i = 0 then {0} else {1, 2}
  nonempty i := by fin_cases i <;> decide
  strictOrdered := by decide
  covers x := by fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]

/-- The ordered interval partition `({0, 1}, {2})` of `Fin 3`. -/
def fin3PartZeroOne : OrderedIntervalPartition 3 2 where
  blocks i := if i = 0 then {0, 1} else {2}
  nonempty i := by fin_cases i <;> decide
  strictOrdered := by decide
  covers x := by fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]

/-- The $2$-element subset `{0, 1}` of `Fin 3`. -/
def fin3Subset01 : RSubset 3 2 :=
  ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩

/-- `OrderedIntervalPartition 3 2` is nontrivial (`fin3PartZero ≠ fin3PartZeroOne`). -/
theorem nontrivial_orderedIntervalPartition_fin3 : Nontrivial (OrderedIntervalPartition 3 2) := by
  refine ⟨⟨fin3PartZero, fin3PartZeroOne, fun h ↦ ?_⟩⟩
  have h1 : (1 : Fin 3) ∈ fin3PartZero.blocks 0 := by rw [h]; decide
  revert h1; decide

/-- Concrete `Fin 3` (`n = 3, r = 2`) witness exhibiting both a transversal idempotent pair
`(fin3PartZero, fin3Subset01)` (matching `fin3OrderIdem01`) and a non-transversal non-idempotent
pair `(fin3PartZeroOne, fin3Subset01)` (matching `fin3OrderNonIdem01`). -/
theorem fin3_transversal_and_not_transversal_witness :
    IsTransversal fin3PartZero fin3Subset01 ∧
      IsIdempotentElem ((rankDClassEquivProd 3 2).symm (fin3PartZero, fin3Subset01)).1 ∧
      ((rankDClassEquivProd 3 2).symm (fin3PartZero, fin3Subset01)).1 = fin3OrderIdem01 ∧
      ¬ IsTransversal fin3PartZeroOne fin3Subset01 ∧
      ¬ IsIdempotentElem ((rankDClassEquivProd 3 2).symm (fin3PartZeroOne, fin3Subset01)).1 ∧
      ((rankDClassEquivProd 3 2).symm (fin3PartZeroOne, fin3Subset01)).1 =
        fin3OrderNonIdem01 := by
  let e : Fin 2 ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono (Fin.castLE (by decide : 2 ≤ 3)) (fun _ _ h ↦ h)
  have hemb : rSubsetEmb fin3Subset01 = e :=
    (Finset.orderEmbOfFin_unique' fin3Subset01.2 fun i ↦ by fin_cases i <;> decide).symm
  have hT1 : IsTransversal fin3PartZero fin3Subset01 := by
    rw [isTransversal_iff, hemb]; intro i; fin_cases i <;> decide
  have hT2 : ¬ IsTransversal fin3PartZeroOne fin3Subset01 := by
    intro h; have h1 := isTransversal_iff.mp h 1; rw [hemb] at h1; revert h1; decide
  have hidem1 :
      IsIdempotentElem ((rankDClassEquivProd 3 2).symm (fin3PartZero, fin3Subset01)).1 :=
    (isIdempotentElem_rankDClassEquivProd_symm_iff fin3PartZero fin3Subset01).mpr hT1
  have hnonidem2 :
      ¬ IsIdempotentElem ((rankDClassEquivProd 3 2).symm (fin3PartZeroOne, fin3Subset01)).1 := by
    rw [isIdempotentElem_rankDClassEquivProd_symm_iff]; exact hT2
  have heq1 : ((rankDClassEquivProd 3 2).symm (fin3PartZero, fin3Subset01)).1 =
      fin3OrderIdem01 := by
    refine orderPreserving_ext fun x ↦ ?_
    rw [rankDClassEquivProd_symm_apply_coe, mapOfPartitionRSubset_apply, hemb]
    fin_cases x
    · rw [(fin3PartZero.blockIndex_eq_iff (i := 0)).mpr (by decide)]; rfl
    · rw [(fin3PartZero.blockIndex_eq_iff (i := 1)).mpr (by decide)]; rfl
    · rw [(fin3PartZero.blockIndex_eq_iff (i := 1)).mpr (by decide)]; rfl
  have heq2 : ((rankDClassEquivProd 3 2).symm (fin3PartZeroOne, fin3Subset01)).1 =
      fin3OrderNonIdem01 := by
    refine orderPreserving_ext fun x ↦ ?_
    rw [rankDClassEquivProd_symm_apply_coe, mapOfPartitionRSubset_apply, hemb]
    fin_cases x
    · rw [(fin3PartZeroOne.blockIndex_eq_iff (i := 0)).mpr (by decide)]; rfl
    · rw [(fin3PartZeroOne.blockIndex_eq_iff (i := 0)).mpr (by decide)]; rfl
    · rw [(fin3PartZeroOne.blockIndex_eq_iff (i := 1)).mpr (by decide)]; rfl
  exact ⟨hT1, hidem1, heq1, hT2, hnonidem2, heq2⟩

end ConcreteWitness

end Semigroup.BalancedMatching
