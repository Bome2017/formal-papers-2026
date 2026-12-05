module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "On The Number of
   Irreducible FAT Colorings", arXiv:2606.22374, https://arxiv.org/abs/2606.22374v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22374.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Coarsening Order and Irreducible FAT Colorings

This module formalizes Section 2 of Saeed Shaebani, *On The Number of Irreducible FAT Colorings*
(`arXiv:2606.22374`): refinement/coarsening of vertex partitions, uniform block merging of FAT
colorings, the coarsening poset `FatColoring G`, irreducible and reducible FAT colorings, and the
generating-set property on finite graphs.

## Main declarations

* `Papers.arxiv_2606_22374.IsFinerPartition`: union-of-blocks refinement characterization of
  vertex partitions, proved equivalent to `≤` on `Finpartition (Set.univ : Set V)`.
* `Papers.arxiv_2606_22374.Coarsens`, `StrictlyCoarsens`: the coarsening relation `≼` and strict
  coarsening relation `≺` on vertex partitions.
* `Papers.arxiv_2606_22374.FatColoring`: bundled poset of FAT colorings of `G` under `≼`, with
  the `1`-class coloring `⊤` as minimum element (`OrderBot`).
* `Papers.arxiv_2606_22374.IsUniformMerge`, `IsFatColoringWith.uniformMerge`,
  `IsFatKColoring.uniformMerge`: preservation of FAT colorings under merging `k / ℓ` color classes
  at a time, together with the edgeless parameter-range counterexample
  `not_isFatColoringWith_edgeless_fin4_uniformMerge`.
* `Papers.arxiv_2606_22374.IsIrreducibleFatColoring`, `IsReducibleFatColoring`: maximal and
  non-maximal FAT colorings under `≼`.
* `Papers.arxiv_2606_22374.exists_isIrreducibleFatColoring_coarsens`: every FAT coloring of a
  finite graph coarsens some irreducible FAT coloring.

## Source correspondence

* `Irreducible.tex`, Lines 139–142: `IsFinerPartition`,
  `isFinerPartition_iff_le`.
* `Irreducible.tex`, Lines 147–155: `IsUniformMerge`,
  `IsFatColoringWith.uniformMerge`, `IsFatKColoring.uniformMerge`,
  `not_isFatColoringWith_edgeless_fin4_uniformMerge`.
* `Irreducible.tex`, Lines 158–164 (Definition 1): `Coarsens`,
  `StrictlyCoarsens`, `FatColoring`, `instPartialOrderFatColoring`, `instOrderBotFatColoring`.
* `Irreducible.tex`, Lines 166–170 (Definition 2):
  `IsIrreducibleFatColoring`, `IsReducibleFatColoring`, `exists_isIrreducibleFatColoring_coarsens`.

## Formalization Notes

In `Irreducible.tex`, Lines 147–155, merging `k / ℓ` color classes at a time from a FAT
`k`-coloring always produces a FAT `ℓ`-coloring (`IsFatKColoring.uniformMerge`), and the explicit
rescaled parameters `α' = (k / ℓ) α` and `β' = β + (k / ℓ - 1) α` lie in `[0, 1]` whenever `G`
possesses a vertex of positive degree (`IsFatColoringWith.uniformMerge`). On an edgeless graph
(`⊥ : SimpleGraph (Fin 4)`), `α = β = 1 ∈ [0, 1]` satisfies `IsFatColoringWith` for the singleton
`4`-coloring while `α' = (4 / 2) · 1 = 2 ∉ [0, 1]`
(`not_isFatColoringWith_edgeless_fin4_uniformMerge`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_22374

open Finset SimpleGraph

variable {V : Type*}

/-! ### Refinement and coarsening of partitions -/

/-- Partition `X` is finer than partition `Y` (equivalently, `Y` is coarser than `X`) if every
block of `Y` is the union of some subcollection of blocks of `X`. -/
def IsFinerPartition (X Y : Finpartition (Set.univ : Set V)) : Prop :=
  ∀ W ∈ Y.parts, ∃ S : Finset (Set V), S ⊆ X.parts ∧ S.sup id = W

theorem isFinerPartition_def (X Y : Finpartition (Set.univ : Set V)) :
    IsFinerPartition X Y =
      ∀ W ∈ Y.parts, ∃ S : Finset (Set V), S ⊆ X.parts ∧ S.sup id = W := by
  rfl

/-- Every block of `Y` is a union of blocks of `X` if and only if every block of `X` is contained
in some block of `Y` (`X ≤ Y` in `Finpartition`). -/
@[simp]
theorem isFinerPartition_iff_le {X Y : Finpartition (Set.univ : Set V)} :
    IsFinerPartition X Y ↔ X ≤ Y := by
  classical
  refine ⟨fun h U hU ↦ ?_, fun h W hW ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (X.ne_bot hU)
    have hv_mem : v ∈ partOf Y v := mem_partOf_self Y v
    obtain ⟨S, hSX, hsup⟩ := h (partOf Y v) (partOf_mem Y v)
    rw [← hsup, Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hv_mem
    obtain ⟨U', hU'S, hvU'⟩ := hv_mem
    have hU'X : U' ∈ X.parts := hSX (Finset.mem_coe.mp hU'S)
    have hUU' : U = U' :=
      (eq_partOf_of_mem hU hv).trans (eq_partOf_of_mem hU'X hvU').symm
    refine ⟨partOf Y v, partOf_mem Y v, ?_⟩
    rw [hUU', ← hsup]
    exact Finset.le_sup (f := id) (Finset.mem_coe.mp hU'S)
  · refine ⟨X.parts.filter (fun U ↦ U ⊆ W), Finset.filter_subset _ _, ?_⟩
    apply Set.Subset.antisymm
    · rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_subset_iff]
      intro U hU
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hU)).2
    · intro v hv
      rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
      obtain ⟨W', hW', hsub⟩ := h (partOf_mem X v)
      have hvW' : v ∈ W' := hsub (mem_partOf_self X v)
      have hWW' : W' = W :=
        (eq_partOf_of_mem hW' hvW').trans (eq_partOf_of_mem hW hv).symm
      subst hWW'
      exact ⟨partOf X v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨partOf_mem X v, hsub⟩),
        mem_partOf_self X v⟩

/-- The coarsening relation `X ≼ Y`: partition `X` is coarser than partition `Y` (equivalently,
`Y` is finer than `X`, i.e. `Y ≤ X` in `Finpartition`). -/
def Coarsens (X Y : Finpartition (Set.univ : Set V)) : Prop :=
  Y ≤ X

theorem coarsens_def (X Y : Finpartition (Set.univ : Set V)) :
    Coarsens X Y = (Y ≤ X) := by
  rfl

theorem coarsens_iff {X Y : Finpartition (Set.univ : Set V)} :
    Coarsens X Y ↔ Y ≤ X := by
  rfl

theorem coarsens_iff_isFinerPartition {X Y : Finpartition (Set.univ : Set V)} :
    Coarsens X Y ↔ IsFinerPartition Y X := by
  rw [isFinerPartition_iff_le, coarsens_iff]

/-- Strict coarsening `X ≺ Y`: `X` is strictly coarser than `Y` (`X ≼ Y` and `X ≠ Y`). -/
def StrictlyCoarsens (X Y : Finpartition (Set.univ : Set V)) : Prop :=
  Coarsens X Y ∧ X ≠ Y

theorem strictlyCoarsens_def (X Y : Finpartition (Set.univ : Set V)) :
    StrictlyCoarsens X Y = (Coarsens X Y ∧ X ≠ Y) := by
  rfl

theorem strictlyCoarsens_iff_lt {X Y : Finpartition (Set.univ : Set V)} :
    StrictlyCoarsens X Y ↔ Y < X := by
  rw [StrictlyCoarsens, Coarsens, lt_iff_le_and_ne, ne_comm]

theorem coarsens_refl (X : Finpartition (Set.univ : Set V)) : Coarsens X X :=
  le_rfl

theorem Coarsens.trans {X Y Z : Finpartition (Set.univ : Set V)}
    (hXY : Coarsens X Y) (hYZ : Coarsens Y Z) : Coarsens X Z :=
  le_trans hYZ hXY

theorem Coarsens.antisymm {X Y : Finpartition (Set.univ : Set V)}
    (hXY : Coarsens X Y) (hYX : Coarsens Y X) : X = Y :=
  le_antisymm hYX hXY

theorem top_coarsens (Y : Finpartition (Set.univ : Set V)) : Coarsens ⊤ Y := by
  classical
  exact le_top

theorem coarsens_singletonPartition [Finite V] (X : Finpartition (Set.univ : Set V)) :
    Coarsens X (singletonPartition V) :=
  singletonPartition_le X

/-! ### The coarsening poset on FAT colorings -/

/-- Bundled FAT coloring of a graph `G`, equipped with the coarsening partial order `≼` in which
finer partitions are larger. -/
@[ext]
structure FatColoring (G : SimpleGraph V) where
  /-- Underlying partition of `Set.univ : Set V` into nonempty color classes. -/
  partition : Finpartition (Set.univ : Set V)
  /-- Proof that `partition` satisfies the FAT coloring conditions on `G`. -/
  isFat : IsFatColoring G partition

/-- The coarsening partial order `≼` on the set of all FAT colorings of `G`. -/
instance instPartialOrderFatColoring (G : SimpleGraph V) : PartialOrder (FatColoring G) where
  le X Y := Coarsens X.partition Y.partition
  lt X Y := StrictlyCoarsens X.partition Y.partition
  le_refl X := coarsens_refl X.partition
  le_trans _ _ _ hXY hYZ := hXY.trans hYZ
  le_antisymm _ _ hXY hYX := FatColoring.ext (hXY.antisymm hYX)
  lt_iff_le_not_ge X Y := by
    simp only [StrictlyCoarsens, Coarsens]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (le_antisymm h3 h1)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (h3 ▸ le_rfl)⟩⟩

@[simp]
theorem FatColoring.le_iff {G : SimpleGraph V} {X Y : FatColoring G} :
    X ≤ Y ↔ Coarsens X.partition Y.partition := by
  rfl

@[simp]
theorem FatColoring.lt_iff {G : SimpleGraph V} {X Y : FatColoring G} :
    X < Y ↔ StrictlyCoarsens X.partition Y.partition := by
  rfl

/-- The unique `1`-class FAT coloring `{V(G)}` is the minimum element of the coarsening poset
`FatColoring G`. -/
noncomputable instance instOrderBotFatColoring [Nonempty V] (G : SimpleGraph V) :
    OrderBot (FatColoring G) where
  bot := ⟨⊤, isFatColoring_top G⟩
  bot_le Y := top_coarsens Y.partition

@[simp]
theorem FatColoring.partition_bot [Nonempty V] (G : SimpleGraph V) :
    (⊥ : FatColoring G).partition = ⊤ := by
  rfl

/-! ### Uniform merging of color classes -/

/-- Partition `Q` is obtained from `P` by uniformly merging `m` original color classes into each
new color class (`P ≤ Q` and every block of `Q` contains `m` blocks of `P`). -/
def IsUniformMerge (P Q : Finpartition (Set.univ : Set V)) (m : ℕ) : Prop :=
  P ≤ Q ∧ ∀ W ∈ Q.parts, {U : Set V | U ∈ P.parts ∧ U ⊆ W}.ncard = m

theorem isUniformMerge_def (P Q : Finpartition (Set.univ : Set V)) (m : ℕ) :
    IsUniformMerge P Q m =
      (P ≤ Q ∧ ∀ W ∈ Q.parts, {U : Set V | U ∈ P.parts ∧ U ⊆ W}.ncard = m) := by
  rfl

theorem isUniformMerge_iff {P Q : Finpartition (Set.univ : Set V)} {m : ℕ} :
    IsUniformMerge P Q m ↔
      P ≤ Q ∧ ∀ W ∈ Q.parts, {U : Set V | U ∈ P.parts ∧ U ⊆ W}.ncard = m := by
  rfl

private theorem card_filter_parts_subset_eq
    {P Q : Finpartition (Set.univ : Set V)} {m : ℕ} (hm : IsUniformMerge P Q m)
    {W : Set V} (hW : W ∈ Q.parts) [DecidablePred (fun U : Set V ↦ U ⊆ W)] :
    #{U ∈ P.parts | U ⊆ W} = m := by
  rw [← hm.2 W hW, ← Set.ncard_coe_finset]
  congr 1
  ext U
  simp

private theorem sum_edgeCount_filter_subset [Finite V] (G : SimpleGraph V)
    {P Q : Finpartition (Set.univ : Set V)} (hPQ : P ≤ Q) (v : V)
    {W : Set V} (hW : W ∈ Q.parts) [DecidablePred (fun U : Set V ↦ U ⊆ W)] :
    edgeCount G v W = ∑ U ∈ P.parts.filter (fun U ↦ U ⊆ W), edgeCount G v U := by
  classical
  cases nonempty_fintype V
  let S := P.parts.filter (fun U ↦ U ⊆ W)
  have hS_disj : (S : Set (Set V)).PairwiseDisjoint (fun U ↦ (G.neighborSet v ∩ U).toFinset) := by
    intro U₁ hU₁ U₂ hU₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Set.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp
      (P.disjoint (Finset.mem_filter.mp hU₁).1 (Finset.mem_filter.mp hU₂).1 hne) hx₁.2 hx₂.2
  have hS_union : S.biUnion (fun U ↦ (G.neighborSet v ∩ U).toFinset) =
      (G.neighborSet v ∩ W).toFinset := by
    ext x
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff, S, Finset.mem_filter]
    refine ⟨fun ⟨U, ⟨_, hUW⟩, hxN, hxU⟩ ↦ ⟨hxN, hUW hxU⟩, fun ⟨hxN, hxW⟩ ↦ ?_⟩
    obtain ⟨W', hW', hsub⟩ := hPQ (partOf_mem P x)
    have hxW' : x ∈ W' := hsub (mem_partOf_self P x)
    have hWW' : W' = W := (eq_partOf_of_mem hW' hxW').trans (eq_partOf_of_mem hW hxW).symm
    subst hWW'
    exact ⟨partOf P x, ⟨partOf_mem P x, hsub⟩, hxN, mem_partOf_self P x⟩
  rw [edgeCount_def, Set.ncard_eq_toFinset_card', ← hS_union, Finset.card_biUnion hS_disj]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [edgeCount_def, Set.ncard_eq_toFinset_card']

private theorem edgeCount_uniformMerge_of_notMem [Finite V] {G : SimpleGraph V}
    {P Q : Finpartition (Set.univ : Set V)} {α β : ℝ} {m : ℕ}
    (hfat : IsFatColoringWith G P α β) (hm : IsUniformMerge P Q m)
    {v : V} {W : Set V} (hW : W ∈ Q.parts) (hvW : v ∉ W) :
    (edgeCount G v W : ℝ) = ((m : ℝ) * α) * ((G.neighborSet v).ncard : ℝ) := by
  classical
  let S := P.parts.filter (fun U ↦ U ⊆ W)
  have hS_card : #S = m := card_filter_parts_subset_eq hm hW
  have hsum_nat : edgeCount G v W = ∑ U ∈ S, edgeCount G v U :=
    sum_edgeCount_filter_subset G hm.1 v hW
  have hcongr : ∀ U ∈ S, (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ) := by
    intro U hU
    obtain ⟨hUP, hUW⟩ := Finset.mem_filter.mp hU
    exact hfat.edgeCount_eq_of_notMem hUP fun hvU ↦ hvW (hUW hvU)
  calc
    (edgeCount G v W : ℝ) = ∑ U ∈ S, (edgeCount G v U : ℝ) := by
      rw [hsum_nat, Nat.cast_sum]
    _ = ∑ _U ∈ S, α * ((G.neighborSet v).ncard : ℝ) := Finset.sum_congr rfl hcongr
    _ = ((m : ℝ) * α) * ((G.neighborSet v).ncard : ℝ) := by
      rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_assoc]

private theorem edgeCount_uniformMerge_of_mem [Finite V] {G : SimpleGraph V}
    {P Q : Finpartition (Set.univ : Set V)} {α β : ℝ} {m : ℕ}
    (hfat : IsFatColoringWith G P α β) (hm : IsUniformMerge P Q m)
    {v : V} {W : Set V} (hW : W ∈ Q.parts) (hvW : v ∈ W) :
    (edgeCount G v W : ℝ) = (β + ((m : ℝ) - 1) * α) * ((G.neighborSet v).ncard : ℝ) := by
  classical
  let S := P.parts.filter (fun U ↦ U ⊆ W)
  have hS_card : #S = m := card_filter_parts_subset_eq hm hW
  obtain ⟨W', hW', hsub⟩ := hm.1 (partOf_mem P v)
  have hvW' : v ∈ W' := hsub (mem_partOf_self P v)
  have hWW' : W' = W := (eq_partOf_of_mem hW' hvW').trans (eq_partOf_of_mem hW hvW).symm
  subst hWW'
  have hpart_mem : partOf P v ∈ S := Finset.mem_filter.mpr ⟨partOf_mem P v, hsub⟩
  have hm_pos : 1 ≤ m := by
    rw [← hS_card]
    exact Finset.card_pos.mpr ⟨partOf P v, hpart_mem⟩
  have hsum_real : (edgeCount G v W' : ℝ) = ∑ U ∈ S, (edgeCount G v U : ℝ) := by
    rw [sum_edgeCount_filter_subset G hm.1 v hW, Nat.cast_sum]
  rw [hsum_real, ← Finset.sum_erase_add _ _ hpart_mem,
    hfat.edgeCount_eq_of_mem (partOf_mem P v) (mem_partOf_self P v)]
  have herase : ∀ U ∈ S.erase (partOf P v),
      (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ) := by
    intro U hU
    obtain ⟨hne, hUS⟩ := Finset.mem_erase.mp hU
    obtain ⟨hUP, -⟩ := Finset.mem_filter.mp hUS
    exact hfat.edgeCount_eq_of_notMem hUP fun hvU ↦ hne (eq_partOf_of_mem hUP hvU)
  rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem hpart_mem,
    hS_card, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
  ring

/-- If `G` possesses a vertex of positive degree and `Q` is obtained from a FAT `k`-coloring `P`
(with parameters `α, β ∈ [0, 1]`) by merging `k / ℓ` color classes into each of `ℓ` new classes
for a divisor `ℓ ∣ k` with `ℓ > 0` and `ℓ ≠ 1`, then `Q` is a FAT coloring with explicit parameters
`α' = (k / ℓ) α` and `β' = β + (k / ℓ - 1) α`. -/
theorem IsFatColoringWith.uniformMerge [Finite V] {G : SimpleGraph V}
    {P Q : Finpartition (Set.univ : Set V)} {α β : ℝ} {k ℓ : ℕ}
    (hk : #P.parts = k) (hfat : IsFatColoringWith G P α β)
    (hℓ_pos : 0 < ℓ) (hℓ_ne : ℓ ≠ 1) (hdvd : ℓ ∣ k)
    (hmerge : IsUniformMerge P Q (k / ℓ))
    (hdeg : ∃ v : V, 0 < (G.neighborSet v).ncard) :
    IsFatColoringWith G Q (((k / ℓ : ℕ) : ℝ) * α) (β + (((k / ℓ : ℕ) : ℝ) - 1) * α) := by
  obtain ⟨v₀, hv₀⟩ := hdeg
  have hid := add_sub_one_mul_eq_one_of_isFatColoringWith hfat hv₀
  rw [hk] at hid
  have hℓ_ge_two : 2 ≤ ℓ := by omega
  have hk_pos : 1 ≤ k := by
    rw [← hk]
    exact Finset.card_pos.mpr ⟨partOf P v₀, partOf_mem P v₀⟩
  have hk_eq : ℓ * (k / ℓ) = k := Nat.mul_div_cancel' hdvd
  have hm_pos : 1 ≤ k / ℓ := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, mul_zero] at hk_eq
    omega
  have hm_le : k / ℓ ≤ k - 1 := by
    have hmul : 2 * (k / ℓ) ≤ ℓ * (k / ℓ) := Nat.mul_le_mul_right (k / ℓ) hℓ_ge_two
    omega
  have hm_le_real : ((k / ℓ : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hk_pos]
    exact_mod_cast hm_le
  have hα'_nonneg : 0 ≤ ((k / ℓ : ℕ) : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hfat.alpha_nonneg
  have hα'_le_one : ((k / ℓ : ℕ) : ℝ) * α ≤ 1 := by
    have hmul_le := mul_le_mul_of_nonneg_right hm_le_real hfat.alpha_nonneg
    have hβ_nonneg := hfat.beta_nonneg
    linarith
  have hβ'_nonneg : 0 ≤ β + (((k / ℓ : ℕ) : ℝ) - 1) * α := by
    have hm1 : (0 : ℝ) ≤ ((k / ℓ : ℕ) : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (k / ℓ : ℕ) := by exact_mod_cast hm_pos
      linarith
    exact add_nonneg hfat.beta_nonneg (mul_nonneg hm1 hfat.alpha_nonneg)
  have hβ'_le_one : β + (((k / ℓ : ℕ) : ℝ) - 1) * α ≤ 1 := by
    have hsub : (((k / ℓ : ℕ) : ℝ) - 1) ≤ (k : ℝ) - 1 := by linarith
    have hmul_le := mul_le_mul_of_nonneg_right hsub hfat.alpha_nonneg
    linarith
  exact isFatColoringWith_iff.mpr ⟨hα'_nonneg, hα'_le_one, hβ'_nonneg, hβ'_le_one,
    fun v W hW ↦ ⟨fun hvW ↦ edgeCount_uniformMerge_of_mem hfat hmerge hW hvW,
      fun hvW ↦ edgeCount_uniformMerge_of_notMem hfat hmerge hW hvW⟩⟩

/-- Unconditionally on any finite nonempty graph (including edgeless graphs and `ℓ = 1`), merging
`k / ℓ` color classes at a time from a FAT `k`-coloring produces a FAT `ℓ`-coloring. -/
theorem IsFatKColoring.uniformMerge [Finite V] [Nonempty V] {G : SimpleGraph V}
    {P Q : Finpartition (Set.univ : Set V)} {k ℓ : ℕ}
    (hfat : IsFatKColoring G k P) (hℓ_pos : 0 < ℓ) (hdvd : ℓ ∣ k)
    (hmerge : IsUniformMerge P Q (k / ℓ)) :
    IsFatKColoring G ℓ Q := by
  classical
  obtain ⟨hk, α, β, hwith⟩ := isFatKColoring_iff.mp hfat
  have hcardQ : #Q.parts = ℓ := by
    have hbi : Q.parts.biUnion (fun W ↦ P.parts.filter (fun U ↦ U ⊆ W)) = P.parts := by
      ext U
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hUP, _⟩ ↦ hUP, fun hUP ↦ ?_⟩
      obtain ⟨W, hW, hUW⟩ := hmerge.1 hUP
      exact ⟨W, hW, hUP, hUW⟩
    have hdisj : (Q.parts : Set (Set V)).PairwiseDisjoint
        (fun W ↦ P.parts.filter (fun U ↦ U ⊆ W)) := by
      intro W₁ hW₁ W₂ hW₂ hne
      refine Finset.disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
      obtain ⟨hUP, hUW₁⟩ := Finset.mem_filter.mp hU₁
      obtain ⟨_, hUW₂⟩ := Finset.mem_filter.mp hU₂
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hUP)
      exact Set.disjoint_left.mp (Q.disjoint hW₁ hW₂ hne) (hUW₁ hv) (hUW₂ hv)
    have hsum : ∑ W ∈ Q.parts, #(P.parts.filter (fun U ↦ U ⊆ W)) = #P.parts := by
      rw [← Finset.card_biUnion hdisj, hbi]
    have hcongr : ∀ W ∈ Q.parts, #(P.parts.filter (fun U ↦ U ⊆ W)) = k / ℓ :=
      fun W hW ↦ card_filter_parts_subset_eq hmerge hW
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hk] at hsum
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hk_pos : 0 < k := by
      rw [← hk]
      exact Finset.card_pos.mpr ⟨partOf P v₀, partOf_mem P v₀⟩
    have hk_eq : ℓ * (k / ℓ) = k := Nat.mul_div_cancel' hdvd
    have hm_pos : 0 < k / ℓ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk_eq; omega
    exact Nat.eq_of_mul_eq_mul_right hm_pos (hsum.trans hk_eq.symm)
  refine isFatKColoring_iff.mpr ⟨hcardQ, ?_⟩
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hQtop : Q = ⊤ :=
      (Finpartition.card_parts_eq_one_iff Set.univ_nonempty.ne_empty).mp hcardQ
    subst hQtop
    exact ⟨0, 1, isFatColoringWith_top G⟩
  · by_cases hdeg : ∃ v : V, 0 < (G.neighborSet v).ncard
    · exact ⟨_, _, hwith.uniformMerge hk hℓ_pos hℓ1 hdvd hmerge hdeg⟩
    · push Not at hdeg
      refine ⟨0, 1, isFatColoringWith_iff.mpr ⟨le_rfl, zero_le_one, zero_le_one, le_rfl,
        fun v W _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩⟩
      · have hv0 : (G.neighborSet v).ncard = 0 := Nat.eq_zero_of_le_zero (hdeg v)
        have he0 : edgeCount G v W = 0 :=
          Nat.eq_zero_of_le_zero ((edgeCount_le_ncard_neighborSet G v W).trans hv0.le)
        simp [hv0, he0]
      · have hv0 : (G.neighborSet v).ncard = 0 := Nat.eq_zero_of_le_zero (hdeg v)
        have he0 : edgeCount G v W = 0 :=
          Nat.eq_zero_of_le_zero ((edgeCount_le_ncard_neighborSet G v W).trans hv0.le)
        simp [hv0, he0]

private theorem ncard_singletons_in_half_fiber (b : Fin 2) :
    {U : Set (Fin 4) |
      U ∈ (singletonPartition (Fin 4)).parts ∧
        U ⊆ (fun j : Fin 4 ↦ (⟨j.val / 2, by omega⟩ : Fin 2)) ⁻¹' {b}}.ncard = 2 := by
  let f : Fin 4 → Fin 2 := fun j ↦ ⟨j.val / 2, by omega⟩
  fin_cases b
  · have hset : {U : Set (Fin 4) | U ∈ (singletonPartition (Fin 4)).parts ∧ U ⊆ f ⁻¹' {0}} =
        {({0} : Set (Fin 4)), ({1} : Set (Fin 4))} := by
      ext U
      simp only [Set.mem_ofPred_eq, mem_parts_singletonPartition, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨v, rfl⟩, hsub⟩
        have hv := hsub (Set.mem_singleton v)
        fin_cases v <;> simp [f] at hv ⊢
      · rintro (rfl | rfl)
        · exact ⟨⟨0, rfl⟩, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
        · exact ⟨⟨1, rfl⟩, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
    change {U : Set (Fin 4) | U ∈ (singletonPartition (Fin 4)).parts ∧ U ⊆ f ⁻¹' {0}}.ncard = 2
    rw [hset, Set.ncard_pair]
    intro h01
    have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h01 ▸ Set.mem_singleton 0
    simp at this
  · have hset : {U : Set (Fin 4) | U ∈ (singletonPartition (Fin 4)).parts ∧ U ⊆ f ⁻¹' {1}} =
        {({2} : Set (Fin 4)), ({3} : Set (Fin 4))} := by
      ext U
      simp only [Set.mem_ofPred_eq, mem_parts_singletonPartition, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨v, rfl⟩, hsub⟩
        have hv := hsub (Set.mem_singleton v)
        fin_cases v <;> simp [f] at hv ⊢
      · rintro (rfl | rfl)
        · exact ⟨⟨2, rfl⟩, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
        · exact ⟨⟨3, rfl⟩, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
    change {U : Set (Fin 4) | U ∈ (singletonPartition (Fin 4)).parts ∧ U ⊆ f ⁻¹' {1}}.ncard = 2
    rw [hset, Set.ncard_pair]
    intro h23
    have : (2 : Fin 4) ∈ ({3} : Set (Fin 4)) := h23 ▸ Set.mem_singleton 2
    simp at this

/-- Counterexample showing that on the edgeless graph `⊥` on `Fin 4`, `singletonPartition (Fin 4)`
satisfies `IsFatColoringWith` with `α = 1, β = 1 ∈ [0, 1]`, whereas the uniform `2`-merge into
`{{0, 1}, {2, 3}}` does not satisfy `IsFatColoringWith` at the rescaled parameters
`α' = (4 / 2) · 1 = 2` and `β' = 1 + (4 / 2 - 1) · 1 = 2` because `α', β' ∉ [0, 1]`. -/
theorem not_isFatColoringWith_edgeless_fin4_uniformMerge :
    let G : SimpleGraph (Fin 4) := ⊥
    let P : Finpartition (Set.univ : Set (Fin 4)) := singletonPartition (Fin 4)
    let Q : Finpartition (Set.univ : Set (Fin 4)) :=
      Finpartition.ofFibers (fun i : Fin 4 ↦ (⟨i.val / 2, by omega⟩ : Fin 2))
    #P.parts = 4 ∧
      IsFatColoringWith G P 1 1 ∧
      IsUniformMerge P Q (4 / 2) ∧
      ¬ IsFatColoringWith G Q (((4 / 2 : ℕ) : ℝ) * 1) (1 + (((4 / 2 : ℕ) : ℝ) - 1) * 1) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · refine isFatColoringWith_iff.mpr ⟨zero_le_one, le_rfl, zero_le_one, le_rfl,
      fun v U _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩ <;> simp [edgeCount_def]
  · refine ⟨singletonPartition_le _, fun W hW ↦ ?_⟩
    rw [Finpartition.mem_ofFibers_parts] at hW
    obtain ⟨i, rfl⟩ := hW
    exact ncard_singletons_in_half_fiber ⟨i.val / 2, by omega⟩
  · intro hbad
    have hle := hbad.alpha_le_one
    norm_num at hle

/-! ### Irreducible and reducible FAT colorings -/

/-- A FAT coloring `P` of `G` is *irreducible* if it is maximal with respect to the coarsening
order `≼`, i.e., it is not strictly coarser than any other FAT coloring of `G`. -/
def IsIrreducibleFatColoring (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V)) : Prop :=
  IsFatColoring G P ∧
    ∀ Q : Finpartition (Set.univ : Set V), IsFatColoring G Q → Coarsens P Q → P = Q

theorem isIrreducibleFatColoring_def (G : SimpleGraph V)
    (P : Finpartition (Set.univ : Set V)) :
    IsIrreducibleFatColoring G P =
      (IsFatColoring G P ∧
        ∀ Q : Finpartition (Set.univ : Set V), IsFatColoring G Q → Coarsens P Q → P = Q) := by
  rfl

theorem isIrreducibleFatColoring_iff {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} :
    IsIrreducibleFatColoring G P ↔
      IsFatColoring G P ∧
        ∀ Q : Finpartition (Set.univ : Set V), IsFatColoring G Q → Coarsens P Q → P = Q := by
  rfl

theorem isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} :
    IsIrreducibleFatColoring G P ↔
      IsFatColoring G P ∧ ¬ ∃ Q, IsFatColoring G Q ∧ StrictlyCoarsens P Q := by
  classical
  simp only [IsIrreducibleFatColoring, StrictlyCoarsens, not_exists, not_and]
  exact ⟨fun ⟨hP, hmax⟩ ↦ ⟨hP, fun Q hQ hPQ hne ↦ hne (hmax Q hQ hPQ)⟩,
    fun ⟨hP, hno⟩ ↦ ⟨hP, fun Q hQ hPQ ↦ by_contra fun hne ↦ hno Q hQ hPQ hne⟩⟩

theorem FatColoring.isMax_iff_isIrreducibleFatColoring {G : SimpleGraph V} (X : FatColoring G) :
    IsMax X ↔ IsIrreducibleFatColoring G X.partition := by
  rw [isMax_iff_forall_not_lt, isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens]
  refine ⟨fun h ↦ ⟨X.isFat, fun ⟨Q, hQ, hlt⟩ ↦ h ⟨Q, hQ⟩ hlt⟩,
    fun ⟨_, h⟩ Y hlt ↦ h ⟨Y.partition, Y.isFat, hlt⟩⟩

/-- A FAT coloring `P` of `G` is *reducible* if it is a FAT coloring that is not irreducible. -/
def IsReducibleFatColoring (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V)) : Prop :=
  IsFatColoring G P ∧ ¬ IsIrreducibleFatColoring G P

theorem isReducibleFatColoring_def (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V)) :
    IsReducibleFatColoring G P = (IsFatColoring G P ∧ ¬ IsIrreducibleFatColoring G P) := by
  rfl

theorem isReducibleFatColoring_iff {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)} :
    IsReducibleFatColoring G P ↔ IsFatColoring G P ∧ ¬ IsIrreducibleFatColoring G P := by
  rfl

theorem isReducibleFatColoring_iff_exists_strictlyCoarsens {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} :
    IsReducibleFatColoring G P ↔
      IsFatColoring G P ∧ ∃ Q, IsFatColoring G Q ∧ StrictlyCoarsens P Q := by
  classical
  rw [IsReducibleFatColoring, isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens]
  exact ⟨fun ⟨hP, hnot⟩ ↦ ⟨hP, not_not.mp fun hno ↦ hnot ⟨hP, hno⟩⟩,
    fun ⟨hP, hex⟩ ↦ ⟨hP, fun ⟨_, hno⟩ ↦ hno hex⟩⟩

private theorem card_parts_lt_of_strictlyCoarsens {P Q : Finpartition (Set.univ : Set V)}
    (hPQ : StrictlyCoarsens P Q) : #P.parts < #Q.parts := by
  classical
  obtain ⟨hle, hne⟩ := hPQ
  have hcard_le : #P.parts ≤ #Q.parts := Finpartition.card_mono hle
  refine lt_of_le_of_ne hcard_le fun heq ↦ hne ?_
  have hbi : P.parts.biUnion (fun W ↦ Q.parts.filter (fun U ↦ U ⊆ W)) = Q.parts := by
    ext U
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hUQ, _⟩ ↦ hUQ, fun hUQ ↦ ?_⟩
    obtain ⟨W, hW, hUW⟩ := hle hUQ
    exact ⟨W, hW, hUQ, hUW⟩
  have hdisj : (P.parts : Set (Set V)).PairwiseDisjoint
      (fun W ↦ Q.parts.filter (fun U ↦ U ⊆ W)) := by
    intro W₁ hW₁ W₂ hW₂ hWne
    refine Finset.disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
    obtain ⟨hUQ, hUW₁⟩ := Finset.mem_filter.mp hU₁
    obtain ⟨_, hUW₂⟩ := Finset.mem_filter.mp hU₂
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (Q.ne_bot hUQ)
    exact Set.disjoint_left.mp (P.disjoint hW₁ hW₂ hWne) (hUW₁ hv) (hUW₂ hv)
  have hpos : ∀ W ∈ P.parts, 1 ≤ #(Q.parts.filter (fun U ↦ U ⊆ W)) := by
    intro W hW
    obtain ⟨U, hUQ, hUW⟩ := Finpartition.exists_le_of_le hle hW
    exact Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hUQ, hUW⟩⟩
  have hsum : ∑ W ∈ P.parts, #(Q.parts.filter (fun U ↦ U ⊆ W)) = ∑ _W ∈ P.parts, 1 := by
    rw [← Finset.card_biUnion hdisj, hbi, Finset.sum_const, smul_eq_mul, mul_one, heq]
  have hall_one : ∀ W ∈ P.parts, #(Q.parts.filter (fun U ↦ U ⊆ W)) = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨W₀, hW₀, hne1⟩ := hnot
    have hgt1 : 1 < #(Q.parts.filter (fun U ↦ U ⊆ W₀)) := lt_of_le_of_ne (hpos W₀ hW₀) hne1.symm
    have hlt_sum : ∑ _W ∈ P.parts, 1 < ∑ W ∈ P.parts, #(Q.parts.filter (fun U ↦ U ⊆ W)) :=
      Finset.sum_lt_sum hpos ⟨W₀, hW₀, hgt1⟩
    omega
  have hsub_parts : P.parts ⊆ Q.parts := by
    intro W hW
    obtain ⟨U, hU⟩ := Finset.card_eq_one.mp (hall_one W hW)
    have hUQ : U ∈ Q.parts := (Finset.mem_filter.mp (hU ▸ Finset.mem_singleton_self U)).1
    have hsup : (Q.parts.filter (fun U' ↦ U' ⊆ W)).sup id = W := by
      have hfiner := isFinerPartition_iff_le.mpr hle
      apply Set.Subset.antisymm
      · rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_subset_iff]
        intro U' hU'
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hU')).2
      · intro v hv
        rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
        obtain ⟨W', hW', hsub'⟩ := hle (partOf_mem Q v)
        have hvW' : v ∈ W' := hsub' (mem_partOf_self Q v)
        have hWW' : W' = W := (eq_partOf_of_mem hW' hvW').trans (eq_partOf_of_mem hW hv).symm
        subst hWW'
        exact ⟨partOf Q v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨partOf_mem Q v, hsub'⟩),
          mem_partOf_self Q v⟩
    rw [hU, Finset.sup_singleton, id_eq] at hsup
    exact hsup ▸ hUQ
  exact Finpartition.ext (Finset.eq_of_subset_of_card_le hsub_parts heq.symm.le)

/-- Every FAT coloring of a finite graph is coarser than or equal to (`≼`) some irreducible FAT
coloring of the graph (the irreducible FAT colorings form a generating set). -/
theorem exists_isIrreducibleFatColoring_coarsens [Finite V] {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} (hP : IsFatColoring G P) :
    ∃ Q : Finpartition (Set.univ : Set V), IsIrreducibleFatColoring G Q ∧ Coarsens P Q := by
  classical
  suffices ∀ n : ℕ, ∀ P : Finpartition (Set.univ : Set V),
      Nat.card V - #P.parts ≤ n → IsFatColoring G P →
      ∃ Q : Finpartition (Set.univ : Set V), IsIrreducibleFatColoring G Q ∧ Coarsens P Q from
    this (Nat.card V - #P.parts) P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hn hPfat
    refine ⟨P, isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens.mpr ⟨hPfat, ?_⟩,
      coarsens_refl P⟩
    rintro ⟨Q, -, hlt⟩
    have hcard_lt := card_parts_lt_of_strictlyCoarsens hlt
    have hcard_le := card_parts_le_natCard Q
    omega
  | succ n ih =>
    intro P hn hPfat
    by_cases hirr : IsIrreducibleFatColoring G P
    · exact ⟨P, hirr, coarsens_refl P⟩
    · have hred : IsReducibleFatColoring G P := ⟨hPfat, hirr⟩
      obtain ⟨P', hP'fat, hlt⟩ :=
        (isReducibleFatColoring_iff_exists_strictlyCoarsens.mp hred).2
      have hcard_lt := card_parts_lt_of_strictlyCoarsens hlt
      have hcard_le := card_parts_le_natCard P'
      obtain ⟨Q, hQirr, hP'Q⟩ := ih P' (by omega) hP'fat
      exact ⟨Q, hQirr, hlt.1.trans hP'Q⟩

end Papers.arxiv_2606_22374
