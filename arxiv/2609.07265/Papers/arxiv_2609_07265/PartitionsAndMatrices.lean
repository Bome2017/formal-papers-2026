module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2609_07265.MassActionDefs

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reaction Partitions, Dual-Equation Matrices, and Solvability Reconstruction

Formalization of Section 4.2 (*Partitions and matrices associated with a network*) and Lemma
`\label{lemGsolve}` of Section 4.4 of Murad Banaji, *"On the computation of fold and cusp
bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under standard Lean
axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `ReactionPartition`, `trivialReactionPartition`, `ReactionPartition.blockProj`,
  `ReactionPartition.coordSubspace`, `ReactionPartition.partMatrix`: reaction $p$-partitions and
  partition indicator matrix $\mathbf{1}_{\mathcal{P}}$.
- `SubspaceFactorsOver`, `subspaceFactorsOver_iff_isInternal`, `NetworkFactorsOver`: subspace and
  network factorization over $\mathcal{P}$.
- `augSourceMatrix`, `sourceRank`, `IsPOverdetermined`, `IsPToric`,
  `isDegenerateNetwork_of_isPOverdetermined`: augmented source matrix
  $[A \mid \mathbf{1}_{\mathcal{P}}]$, reduced source rank $s_{\mathcal{P}}$,
  $\mathcal{P}$-overdetermined degeneracy, and $\mathcal{P}$-toric networks.
- `IsSolvabilityMatrix`, `IsSourceKernelMatrix`, `IsAugGenInverse`, `topSourceKernel`,
  `botSourceKernel`, `topGenInverse`, `botGenInverse`: associated dual-equation matrices $W$, $Q$,
  $G$ and their blocks $\widehat{Q}, \widehat{G}, V$.
- `exists_part_eq_of_genInverse_add_kernel`, `existsUnique_kernel_of_genInverse_add`,
  `existsUnique_solvability_and_genInverse_add`, `solvability_and_genInverse_add_iff`:
  Lemma `\label{lemGsolve}` (i), (ii), and unique solvability consequence.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`):
  - Section 4.2 (lines 486–516): `ReactionPartition`, `SubspaceFactorsOver`, `NetworkFactorsOver`,
    `augSourceMatrix`, `sourceRank`, `IsPOverdetermined`, `IsPToric`,
    `isDegenerateNetwork_of_isPOverdetermined`, `IsSolvabilityMatrix`, `IsSourceKernelMatrix`,
    `IsAugGenInverse`, `topSourceKernel`, `topGenInverse`, `botGenInverse`.
  - Section 4.4 (lines 626–637): Lemma `\label{lemGsolve}`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Finset Matrix ODE Set
open scoped Matrix

/-! ## Reaction Partitions and Subspace Factorization -/

section Partitions

/-- A $p$-partition of `Fin m` into nonempty pairwise disjoint blocks covering `Fin m`. -/
@[ext]
structure ReactionPartition (m p : ℕ) where
  /-- Blocks $P_i \subseteq \mathrm{Fin}\,m$ for $i \in \mathrm{Fin}\,p$. -/
  blocks : Fin p → Finset (Fin m)
  /-- Distinct blocks are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- Every block is nonempty. -/
  nonempty : ∀ i, (blocks i).Nonempty
  /-- The union of all blocks is all of `Fin m`. -/
  iUnion_eq_univ : (⋃ i, (blocks i : Set (Fin m))) = Set.univ

/-- The trivial $1$-block partition of $m$ reactions when $0 < m$. -/
def trivialReactionPartition (m : ℕ) (hm : 0 < m) : ReactionPartition m 1 where
  blocks := fun _ ↦ Finset.univ
  pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  nonempty := fun _ ↦ ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  iUnion_eq_univ := by ext j; simp

@[simp, grind =] theorem trivialReactionPartition_blocks (m : ℕ) (hm : 0 < m) (i : Fin 1) :
    (trivialReactionPartition m hm).blocks i = Finset.univ := by rfl

namespace ReactionPartition

/-- Every reaction `j : Fin m` belongs to a unique block `i : Fin p`. -/
theorem exists_mem_blocks {m p : ℕ} (P : ReactionPartition m p) (j : Fin m) :
    ∃! i : Fin p, j ∈ P.blocks i := by
  have hj : j ∈ ⋃ i : Fin p, (P.blocks i : Set (Fin m)) := P.iUnion_eq_univ ▸ Set.mem_univ j
  rcases Set.mem_iUnion.mp hj with ⟨i, hi⟩; rw [Finset.mem_coe] at hi
  refine ⟨i, hi, fun i' hi' ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hi' hi

/-- Unique block index `i : Fin p` containing reaction `j : Fin m`. -/
def blockOf {m p : ℕ} (P : ReactionPartition m p) (j : Fin m) : Fin p :=
  (P.exists_mem_blocks j).choose

/-- Reaction `j` belongs to `P.blocks (P.blockOf j)`. -/
theorem mem_blocks_blockOf {m p : ℕ} (P : ReactionPartition m p) (j : Fin m) :
    j ∈ P.blocks (P.blockOf j) := (P.exists_mem_blocks j).choose_spec.1

@[simp, grind =] theorem mem_blocks_iff_blockOf_eq {m p : ℕ} (P : ReactionPartition m p)
    (i : Fin p) (j : Fin m) : j ∈ P.blocks i ↔ P.blockOf j = i :=
  ⟨fun hj ↦ ((P.exists_mem_blocks j).choose_spec.2 i hj).symm, fun h ↦ h ▸ P.mem_blocks_blockOf j⟩

/-- Number of blocks `p` is at most the number of reactions `m`. -/
theorem card_le {m p : ℕ} (P : ReactionPartition m p) : p ≤ m := by
  choose rep hrep using P.nonempty
  have hinj : Function.Injective rep := fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) (hrep i) (hij ▸ hrep j)
  simpa using Fintype.card_le_of_injective rep hinj

/-- Coordinate projection $X_{P_i}$ setting entries outside `P.blocks i` to `0`. -/
def blockProj {m p : ℕ} (P : ReactionPartition m p) (i : Fin p) (z : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if j ∈ P.blocks i then z j else 0
theorem blockProj_def {m p : ℕ} (P : ReactionPartition m p) (i : Fin p) (z : Fin m → ℝ) :
    P.blockProj i z = fun j ↦ if j ∈ P.blocks i then z j else 0 := by rfl
@[simp, grind =] theorem blockProj_apply {m p : ℕ} (P : ReactionPartition m p) (i : Fin p)
    (z : Fin m → ℝ) (j : Fin m) :
    P.blockProj i z j = if j ∈ P.blocks i then z j else 0 := by rfl

/-- Linear map bundling `ReactionPartition.blockProj i`. -/
def blockProjLinearMap {m p : ℕ} (P : ReactionPartition m p) (i : Fin p) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := P.blockProj i
  map_add' x y := by ext j; by_cases hj : j ∈ P.blocks i <;> simp [hj]
  map_smul' c x := by ext j; by_cases hj : j ∈ P.blocks i <;> simp [hj]

@[simp] theorem blockProjLinearMap_apply {m p : ℕ} (P : ReactionPartition m p) (i : Fin p)
    (z : Fin m → ℝ) : P.blockProjLinearMap i z = P.blockProj i z := by rfl

/-- Block projections sum to the identity: $\sum_i z_{P_i} = z$. -/
theorem sum_blockProj {m p : ℕ} (P : ReactionPartition m p) (z : Fin m → ℝ) :
    ∑ i : Fin p, P.blockProj i z = z := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single (P.blockOf j)]
  · simp [P.mem_blocks_blockOf j]
  · intro i _ hi; simp [P.mem_blocks_iff_blockOf_eq, hi.symm]
  · intro hj; exact absurd (Finset.mem_univ _) hj

@[simp] theorem blockProj_trivial {m : ℕ} (hm : 0 < m) (i : Fin 1) (z : Fin m → ℝ) :
    (trivialReactionPartition m hm).blockProj i z = z := by ext j; simp

/-- Coordinate subspace $(\mathbb{R}^m)_{P_i} = \{z \mid \forall j \notin P_i,\,z_j = 0\}$. -/
def coordSubspace {m p : ℕ} (P : ReactionPartition m p) (i : Fin p) : Submodule ℝ (Fin m → ℝ) where
  carrier := {z | ∀ j, j ∉ P.blocks i → z j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx j hj := by simp [hx j hj]

@[simp, grind =] theorem mem_coordSubspace_iff {m p : ℕ} (P : ReactionPartition m p) (i : Fin p)
    (z : Fin m → ℝ) : z ∈ P.coordSubspace i ↔ ∀ j, j ∉ P.blocks i → z j = 0 := Iff.rfl

/-- `P.blockProj i z` lies in `P.coordSubspace i`. -/
theorem blockProj_mem_coordSubspace {m p : ℕ} (P : ReactionPartition m p) (i : Fin p)
    (z : Fin m → ℝ) : P.blockProj i z ∈ P.coordSubspace i := fun j hj ↦ by simp [hj]

/-- `P.blockProj i` fixes elements of `P.coordSubspace i`. -/
theorem blockProj_eq_self_of_mem_coordSubspace {m p : ℕ} (P : ReactionPartition m p) (i : Fin p)
    {z : Fin m → ℝ} (hz : z ∈ P.coordSubspace i) : P.blockProj i z = z := by
  ext j; by_cases hj : j ∈ P.blocks i <;> simp [hj, hz j]

/-- `P.blockProj i` annihilates `P.coordSubspace k` for `i ≠ k`. -/
theorem blockProj_eq_zero_of_mem_coordSubspace_of_ne {m p : ℕ} (P : ReactionPartition m p)
    {i k : Fin p} (hik : i ≠ k) {z : Fin m → ℝ} (hz : z ∈ P.coordSubspace k) :
    P.blockProj i z = 0 := by
  ext j; by_cases hj : j ∈ P.blocks i
  · simp [hj, hz j (Finset.disjoint_left.mp (P.pairwise_disjoint hik) hj)]
  · simp [hj]

/-- Independence of coordinate subspaces `P.coordSubspace`. -/
theorem iSupIndep_coordSubspace {m p : ℕ} (P : ReactionPartition m p) :
    iSupIndep P.coordSubspace := by
  rw [iSupIndep_def]; intro i; rw [disjoint_iff_inf_le]; intro z ⟨hzi, hzsup⟩
  change z ∈ P.coordSubspace i at hzi
  let vanishOn : Submodule ℝ (Fin m → ℝ) :=
    { carrier := {w | ∀ k ∈ P.blocks i, w k = 0}
      add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx k hk ↦ by simp [hx k hk] }
  have hle : (⨆ j ≠ i, P.coordSubspace j) ≤ vanishOn := by
    refine iSup₂_le fun j hji w hw k hk ↦ hw k ?_
    exact Finset.disjoint_right.mp (P.pairwise_disjoint hji) hk
  have hvan : ∀ k ∈ P.blocks i, z k = 0 := hle hzsup
  ext j; by_cases hj : j ∈ P.blocks i
  · exact hvan j hj
  · exact hzi j hj

/-- Partition indicator matrix $\mathbf{1}_{\mathcal{P}} : \mathrm{Matrix}\,(\mathrm{Fin}\,m)
(\mathrm{Fin}\,p)\,\mathbb{R}$. -/
def partMatrix {m p : ℕ} (P : ReactionPartition m p) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun j i ↦ if j ∈ P.blocks i then 1 else 0
theorem partMatrix_def {m p : ℕ} (P : ReactionPartition m p) :
    P.partMatrix = Matrix.of fun j i ↦ if j ∈ P.blocks i then 1 else 0 := by rfl
@[simp, grind =] theorem partMatrix_apply {m p : ℕ} (P : ReactionPartition m p) (j : Fin m)
    (i : Fin p) : P.partMatrix j i = if j ∈ P.blocks i then 1 else 0 := by rfl

/-- Entry of `P.partMatrix *ᵥ t` at `j ∈ P.blocks i` equals `t i`. -/
theorem partMatrix_mulVec_apply_mem {m p : ℕ} (P : ReactionPartition m p) (t : Fin p → ℝ)
    {j : Fin m} {i : Fin p} (hji : j ∈ P.blocks i) : (P.partMatrix *ᵥ t) j = t i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [hji]
  · intro i' _ hi'; simp [Finset.disjoint_right.mp (P.pairwise_disjoint hi') hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem partMatrix_mulVec_apply {m p : ℕ} (P : ReactionPartition m p) (t : Fin p → ℝ)
    (j : Fin m) : (P.partMatrix *ᵥ t) j = t (P.blockOf j) :=
  P.partMatrix_mulVec_apply_mem t (P.mem_blocks_blockOf j)

/-- Block-wise scaling identity: $(\mathbf{1}_{\mathcal{P}} t) \circ z = \sum_i t_i z_{P_i}$. -/
theorem partMatrix_mulVec_mul_eq_sum_blockProj {m p : ℕ} (P : ReactionPartition m p)
    (t : Fin p → ℝ) (z : Fin m → ℝ) :
    (P.partMatrix *ᵥ t) * z = ∑ i : Fin p, t i • P.blockProj i z := by
  ext j; rw [Pi.mul_apply, P.partMatrix_mulVec_apply, Finset.sum_apply,
    Finset.sum_eq_single (P.blockOf j)]
  · simp [P.mem_blocks_blockOf j]
  · intro i _ hi; simp [P.mem_blocks_iff_blockOf_eq, hi.symm]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Entrywise product of two vectors in $\mathrm{im}\,\mathbf{1}_{\mathcal{P}}$. -/
theorem partMatrix_mulVec_mul_partMatrix_mulVec {m p : ℕ} (P : ReactionPartition m p)
    (t₁ t₂ : Fin p → ℝ) :
    (P.partMatrix *ᵥ t₁) * (P.partMatrix *ᵥ t₂) = P.partMatrix *ᵥ (t₁ * t₂) := by ext j; simp

@[simp] theorem partMatrix_mulVec_one {m p : ℕ} (P : ReactionPartition m p) :
    P.partMatrix *ᵥ (1 : Fin p → ℝ) = 1 := by ext j; simp

/-- `P.partMatrix.mulVec` is injective because each block is nonempty and pairwise disjoint. -/
theorem partMatrix_mulVec_injective {m p : ℕ} (P : ReactionPartition m p) :
    Function.Injective P.partMatrix.mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro t ht; ext i; obtain ⟨j, hj⟩ := P.nonempty i
  have hjt := congrFun ht j; rwa [P.partMatrix_mulVec_apply_mem t hj] at hjt

/-- The rank of `P.partMatrix` equals the number of blocks `p`. -/
theorem partMatrix_rank_eq {m p : ℕ} (P : ReactionPartition m p) : P.partMatrix.rank = p := by
  rw [(Matrix.rank_eq_card_iff_mulVec_injective P.partMatrix).mpr P.partMatrix_mulVec_injective,
    Fintype.card_fin]

end ReactionPartition

/-- A subspace `H ⊆ ℝ^m` factors over `P` if `P.blockProj i z ∈ H` for all `z ∈ H` and `i`. -/
def SubspaceFactorsOver {m p : ℕ} (H : Submodule ℝ (Fin m → ℝ)) (P : ReactionPartition m p) :
    Prop := ∀ z ∈ H, ∀ i : Fin p, P.blockProj i z ∈ H
theorem subspaceFactorsOver_def {m p : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (P : ReactionPartition m p) :
    SubspaceFactorsOver H P = (∀ z ∈ H, ∀ i : Fin p, P.blockProj i z ∈ H) := by rfl
@[simp, grind =] theorem subspaceFactorsOver_iff {m p : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {P : ReactionPartition m p} :
    SubspaceFactorsOver H P ↔ ∀ z ∈ H, ∀ i : Fin p, P.blockProj i z ∈ H := Iff.rfl

/-- Every subspace factors over the trivial $1$-block partition. -/
theorem subspaceFactorsOver_trivial {m : ℕ} (hm : 0 < m) (H : Submodule ℝ (Fin m → ℝ)) :
    SubspaceFactorsOver H (trivialReactionPartition m hm) :=
  subspaceFactorsOver_iff.mpr fun z hz i ↦ by simpa using hz

/-- Lattice characterization of `SubspaceFactorsOver`:
$H = \bigsqcup_i (H \sqcap (\mathbb{R}^m)_{P_i})$. -/
theorem subspaceFactorsOver_iff_iSup_inf_eq {m p : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (P : ReactionPartition m p) :
    SubspaceFactorsOver H P ↔ ⨆ i : Fin p, H ⊓ P.coordSubspace i = H := by
  rw [subspaceFactorsOver_iff]
  refine ⟨fun hfac ↦ le_antisymm (iSup_le fun _ ↦ inf_le_left) fun z hz ↦ ?_,
    fun heq z hz i ↦ ?_⟩
  · rw [← P.sum_blockProj z]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨hfac z hz i, P.blockProj_mem_coordSubspace i z⟩
  · have hz' : z ∈ ⨆ k : Fin p, H ⊓ P.coordSubspace k := heq.symm ▸ hz
    clear hz
    induction hz' using Submodule.iSup_induction' with
    | mem k x hx =>
      rcases hx with ⟨_, hxC⟩; by_cases hik : i = k
      · subst hik; rwa [P.blockProj_eq_self_of_mem_coordSubspace i hxC]
      · rw [P.blockProj_eq_zero_of_mem_coordSubspace_of_ne hik hxC]; exact H.zero_mem
    | zero => rw [show P.blockProj i 0 = 0 from (P.blockProjLinearMap i).map_zero]; exact H.zero_mem
    | add x y _ _ hx hy =>
      rw [show P.blockProj i (x + y) = P.blockProj i x + P.blockProj i y from
        (P.blockProjLinearMap i).map_add x y]
      exact H.add_mem hx hy

/-- Direct-sum decomposition equivalence: `H` factors over `P` iff `H` is the internal direct sum
of its block pieces `H_{P_i}`. -/
theorem subspaceFactorsOver_iff_isInternal {m p : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (P : ReactionPartition m p) :
    SubspaceFactorsOver H P ↔
      DirectSum.IsInternal (fun i ↦ (H ⊓ P.coordSubspace i).comap H.subtype) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    subspaceFactorsOver_iff_iSup_inf_eq]
  have hind : iSupIndep (fun i ↦ (H ⊓ P.coordSubspace i).comap H.subtype) := by
    rw [iSupIndep_def]; intro i; rw [disjoint_iff_inf_le]; intro x ⟨hxi, hxsup⟩
    have h1 : x.1 ∈ P.coordSubspace i := hxi.2
    have h2 : x.1 ∈ ⨆ j ≠ i, P.coordSubspace j := by
      have hmap : (⨆ j ≠ i, (H ⊓ P.coordSubspace j).comap H.subtype).map H.subtype ≤
          ⨆ j ≠ i, P.coordSubspace j := by
        rw [Submodule.map_iSup H.subtype]; refine iSup_le fun j ↦ ?_
        rw [Submodule.map_iSup H.subtype]
        refine iSup_le fun hji ↦ (Submodule.map_comap_le _ _).trans (inf_le_right.trans ?_)
        exact le_iSup_of_le j (le_iSup_of_le hji le_rfl)
      exact hmap (Submodule.mem_map_of_mem hxsup)
    exact Subtype.ext ((iSupIndep_def.mp P.iSupIndep_coordSubspace i).le_bot ⟨h1, h2⟩)
  have hmc (i : Fin p) : ((H ⊓ P.coordSubspace i).comap H.subtype).map H.subtype =
      H ⊓ P.coordSubspace i :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact inf_le_left)
  refine ⟨fun heq ↦ ⟨hind, ?_⟩, fun ⟨_, htop⟩ ↦ ?_⟩
  · apply Submodule.map_injective_of_injective H.injective_subtype
    rw [Submodule.map_iSup H.subtype]; simp_rw [hmc]
    rw [heq, Submodule.map_top, Submodule.range_subtype]
  · have hmap := congrArg (Submodule.map H.subtype) htop
    rw [Submodule.map_iSup H.subtype, Submodule.map_top, Submodule.range_subtype] at hmap
    simpa only [hmc] using hmap

/-- Closure under blockwise scaling: if `H` factors over `P` and `z ∈ H`, then `(1_P t) * z ∈ H`.
-/
theorem SubspaceFactorsOver.partMatrix_mulVec_mul_mem {m p : ℕ}
    {H : Submodule ℝ (Fin m → ℝ)} {P : ReactionPartition m p}
    (hfac : SubspaceFactorsOver H P) (t : Fin p → ℝ) {z : Fin m → ℝ} (hz : z ∈ H) :
    (P.partMatrix *ᵥ t) * z ∈ H := by
  rw [P.partMatrix_mulVec_mul_eq_sum_blockProj]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (subspaceFactorsOver_iff.mp hfac z hz i)

end Partitions

/-! ## Partitioned Networks, Overdeterminacy, and Associated Matrices -/

section PartitionedNetwork

variable {n m p : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R)
  (P : ReactionPartition m p)

/-- A reaction network factors over `P` when its right stoichiometric kernel `ker Γ` factors over
`P`. -/
def NetworkFactorsOver : Prop :=
  SubspaceFactorsOver (LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin) P
theorem networkFactorsOver_def :
    NetworkFactorsOver M P =
      SubspaceFactorsOver (LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin) P := by rfl
@[simp, grind =] theorem networkFactorsOver_iff :
    NetworkFactorsOver M P ↔
      SubspaceFactorsOver (LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin) P := Iff.rfl

/-- Every network factors over the trivial $1$-block partition when $0 < m$. -/
theorem networkFactorsOver_trivial (hm : 0 < m) :
    NetworkFactorsOver M (trivialReactionPartition m hm) := subspaceFactorsOver_trivial hm _

/-- If `M` factors over `P`, then block-rescaling any vector in `ker Γ` stays in `ker Γ`:
$\Gamma z = 0 \implies \Gamma((\mathbf{1}_{\mathcal{P}} t) \circ z) = 0$. -/
theorem NetworkFactorsOver.mulVec_partMatrix_mul_eq_zero
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfac : NetworkFactorsOver M P) {z : Fin m → ℝ} (t : Fin p → ℝ)
    (hz : M.stoichiometricMatrixRing ℝ *ᵥ z = 0) :
    M.stoichiometricMatrixRing ℝ *ᵥ ((P.partMatrix *ᵥ t) * z) = 0 :=
  ((networkFactorsOver_iff M P).mp hfac).partMatrix_mulVec_mul_mem t hz

/-- If `M` factors over `P` and `t ∈ PosOrthant p`, then
$\Gamma((\mathbf{1}_{\mathcal{P}} t) \circ z) = 0 \iff \Gamma z = 0$. -/
theorem NetworkFactorsOver.mulVec_partMatrix_mul_eq_zero_iff
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfac : NetworkFactorsOver M P) (z : Fin m → ℝ) {t : Fin p → ℝ} (ht : t ∈ PosOrthant p) :
    M.stoichiometricMatrixRing ℝ *ᵥ ((P.partMatrix *ᵥ t) * z) = 0 ↔
      M.stoichiometricMatrixRing ℝ *ᵥ z = 0 := by
  refine ⟨fun h ↦ ?_, hfac.mulVec_partMatrix_mul_eq_zero t⟩
  have hinv := hfac.mulVec_partMatrix_mul_eq_zero t⁻¹ h
  have hid : (P.partMatrix *ᵥ t⁻¹) * ((P.partMatrix *ᵥ t) * z) = z := by
    rw [← mul_assoc, P.partMatrix_mulVec_mul_partMatrix_mulVec]
    have ht1 : t⁻¹ * t = 1 := by ext i; simp [inv_mul_cancel₀ (posOrthant_ne_zero ht i)]
    rw [ht1, P.partMatrix_mulVec_one, one_mul]
  rwa [hid] at hinv

/-- The augmented source matrix $[A \mid \mathbf{1}_{\mathcal{P}}] :
\mathrm{Matrix}\,(\mathrm{Fin}\,m)\,(\mathrm{Fin}\,n \oplus \mathrm{Fin}\,p)\,\mathbb{R}$. -/
def augSourceMatrix : Matrix (Fin m) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromCols (exponentMatrixReal M) P.partMatrix
theorem augSourceMatrix_def :
    augSourceMatrix M P = Matrix.fromCols (exponentMatrixReal M) P.partMatrix := by rfl
@[simp, grind =] theorem augSourceMatrix_mulVec (v : Fin n ⊕ Fin p → ℝ) :
    augSourceMatrix M P *ᵥ v =
      exponentMatrixReal M *ᵥ (v ∘ Sum.inl) + P.partMatrix *ᵥ (v ∘ Sum.inr) := by
  rw [augSourceMatrix_def, Matrix.fromCols_mulVec]
@[grind =] theorem augSourceMatrix_mulVec_sumElim (z : Fin n → ℝ) (t : Fin p → ℝ) :
    augSourceMatrix M P *ᵥ Sum.elim z t = exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t := by
  rw [augSourceMatrix_def, Matrix.fromCols_mulVec_sumElim]

/-- The rank of $[A \mid \mathbf{1}_{\mathcal{P}}]$ is at least $p$. -/
theorem le_rank_augSourceMatrix : p ≤ (augSourceMatrix M P).rank := by
  have hle : LinearMap.range P.partMatrix.mulVecLin ≤
      LinearMap.range (augSourceMatrix M P).mulVecLin := by
    rintro _ ⟨t, rfl⟩; exact ⟨Sum.elim 0 t, by simp⟩
  calc p = P.partMatrix.rank := P.partMatrix_rank_eq.symm
    _ ≤ (augSourceMatrix M P).rank := Submodule.finrank_mono hle

/-- The $\mathcal{P}$-reduced source rank $s_{\mathcal{P}} = \mathrm{rank}[A \mid
\mathbf{1}_{\mathcal{P}}] - p$. -/
def sourceRank : ℕ := (augSourceMatrix M P).rank - p
theorem sourceRank_def : sourceRank M P = (augSourceMatrix M P).rank - p := by rfl

/-- `sourceRank M P + p = (augSourceMatrix M P).rank`. -/
theorem sourceRank_add_eq : sourceRank M P + p = (augSourceMatrix M P).rank := by
  rw [sourceRank_def]; exact Nat.sub_add_cancel (le_rank_augSourceMatrix M P)

/-- `s_P ≤ n`. -/
theorem sourceRank_le_species : sourceRank M P ≤ n := by
  have hle := (augSourceMatrix M P).rank_le_card_width
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← sourceRank_add_eq M P] at hle; omega

/-- `s_P + p ≤ m`. -/
theorem sourceRank_add_le_reactions : sourceRank M P + p ≤ m := by
  have hle := (augSourceMatrix M P).rank_le_card_height
  rw [Fintype.card_fin, ← sourceRank_add_eq M P] at hle; exact hle

/-- `s_P ≤ m - p`. -/
theorem sourceRank_le_reactions_sub : sourceRank M P ≤ m - p := by
  have h := sourceRank_add_le_reactions M P; omega

/-- A network is $\mathcal{P}$-overdetermined if $s_{\mathcal{P}} < r$. -/
def IsPOverdetermined : Prop := sourceRank M P < M.stoichiometricRank ℝ
theorem isPOverdetermined_def :
    IsPOverdetermined M P = (sourceRank M P < M.stoichiometricRank ℝ) := by rfl
@[simp, grind =] theorem isPOverdetermined_iff :
    IsPOverdetermined M P ↔ sourceRank M P < M.stoichiometricRank ℝ := Iff.rfl

/-- A network is $\mathcal{P}$-toric if $s_{\mathcal{P}} = r$. -/
def IsPToric : Prop := sourceRank M P = M.stoichiometricRank ℝ
theorem isPToric_def : IsPToric M P = (sourceRank M P = M.stoichiometricRank ℝ) := by rfl
@[simp, grind =] theorem isPToric_iff :
    IsPToric M P ↔ sourceRank M P = M.stoichiometricRank ℝ := Iff.rfl

/-- Every $\mathcal{P}$-overdetermined mass-action network that factors over $\mathcal{P}$ is
degenerate (hence admits no nondegenerate fold or cusp bifurcations). -/
theorem isDegenerateNetwork_of_isPOverdetermined {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} (hfac : NetworkFactorsOver M P) (hover : IsPOverdetermined M P) :
    IsDegenerateNetwork M := by
  rw [isDegenerateNetwork_iff]
  intro x₀ hx₀ k₀ hk₀ heq
  rw [isDegenerateEquilibrium_iff]; refine ⟨hx₀, hk₀, heq, ?_⟩
  let c₀ : Fin m → ℝ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hc₀ : M.stoichiometricMatrixRing ℝ *ᵥ c₀ = 0 := by
    rw [← massActionMap_eq_mulVec M x₀ k₀]; exact heq
  let K : Submodule ℝ (Fin n ⊕ Fin p → ℝ) := LinearMap.ker (augSourceMatrix M P).mulVecLin
  have hKdim : Module.finrank ℝ K = n - sourceRank M P := by
    have hrn : (augSourceMatrix M P).rank + Module.finrank ℝ K = n + p := by
      change Module.finrank ℝ (LinearMap.range (augSourceMatrix M P).mulVecLin) + _ = _
      rw [(augSourceMatrix M P).mulVecLin.finrank_range_add_finrank_ker,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [← sourceRank_add_eq M P] at hrn; exact Nat.eq_sub_of_add_eq (by omega)
  let π : (Fin n ⊕ Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ v ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective (π.domRestrict K) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ hzero
    have hv0 : v ∘ Sum.inl = 0 := hzero
    have hmul : augSourceMatrix M P *ᵥ v = 0 := hv
    rw [augSourceMatrix_mulVec M P v, hv0, Matrix.mulVec_zero, zero_add] at hmul
    have hvinr : v ∘ Sum.inr = 0 := P.partMatrix_mulVec_injective (by simpa using hmul)
    ext (i | j); exacts [congrFun hv0 i, congrFun hvinr j]
  let D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.diagonal x₀).mulVecLin
  have hD_inj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]; intro q hq; ext i
    have hqi : (Matrix.diagonal x₀ *ᵥ q) i = 0 := congrFun hq i
    rw [Matrix.mulVec_diagonal] at hqi
    exact (mul_eq_zero.mp hqi).resolve_left (posOrthant_ne_zero hx₀ i)
  let S : Submodule ℝ (Fin n → ℝ) := (K.map π).map D
  have hSdim : Module.finrank ℝ S = n - sourceRank M P := by
    have h1 : Module.finrank ℝ (K.map π) = Module.finrank ℝ K := by
      have hrange : LinearMap.range (π.domRestrict K) = K.map π := by ext y; simp
      rw [← hrange]; exact (LinearEquiv.ofInjective _ hπ_inj).finrank_eq.symm
    have h2 : Module.finrank ℝ S = Module.finrank ℝ (K.map π) := by
      have hrange : LinearMap.range (D.domRestrict (K.map π)) = S := by ext y; simp [S]
      rw [← hrange]
      exact (LinearEquiv.ofInjective _ fun a b hab ↦ Subtype.ext (hD_inj hab)).finrank_eq.symm
    rw [h2, h1, hKdim]
  have hinf_pos : 0 < Module.finrank ℝ ↥(S ⊓ M.stoichiometricSubspace ℝ) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (M.stoichiometricSubspace ℝ)
    have hsup : Module.finrank ℝ ↥(S ⊔ M.stoichiometricSubspace ℝ) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_mono
        (le_top (a := (S ⊔ M.stoichiometricSubspace ℝ : Submodule ℝ (Fin n → ℝ))))
    have hsr := sourceRank_le_species M P
    have hover' : sourceRank M P < M.stoichiometricRank ℝ := (isPOverdetermined_iff M P).mp hover
    rw [hSdim, ← MassActionNetwork.stoichiometricRank_def] at hsum; omega
  have hne : S ⊓ M.stoichiometricSubspace ℝ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨qHat, hqHat_mem, hqHat_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rcases hqHat_mem with ⟨⟨q, ⟨v, hvK, rfl⟩, hDq⟩, hqHat_im⟩
  refine ⟨⟨qHat, hqHat_im⟩, fun h0 ↦ hqHat_ne (congrArg Subtype.val h0), ?_⟩
  rw [stateJac_massActionMap M hx₀ k₀ qHat]
  have hdiv : qHat / x₀ = π v := by
    ext i; have hi : (Matrix.diagonal x₀ *ᵥ π v) i = qHat i := congrFun hDq i
    rw [Matrix.mulVec_diagonal] at hi
    rw [Pi.div_apply, ← hi, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
  have hAv : exponentMatrixReal M *ᵥ (π v) = P.partMatrix *ᵥ (-(v ∘ Sum.inr)) := by
    have hv0 : augSourceMatrix M P *ᵥ v = 0 := hvK
    rw [augSourceMatrix_mulVec M P v] at hv0
    change exponentMatrixReal M *ᵥ (π v) + P.partMatrix *ᵥ (v ∘ Sum.inr) = 0 at hv0
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero]; exact hv0
  rw [hdiv, hAv, mul_comm c₀]; exact hfac.mulVec_partMatrix_mul_eq_zero (-(v ∘ Sum.inr)) hc₀

end PartitionedNetwork

section AssociatedMatrices

variable {n m p : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R)
  (P : ReactionPartition m p)

/-- A solvability matrix `W : Matrix (Fin dW) (Fin m) ℝ` has rows forming a basis of
`ker [A | 1_P]ᵀ`. -/
def IsSolvabilityMatrix {dW : ℕ} (W : Matrix (Fin dW) (Fin m) ℝ) : Prop :=
  LinearIndependent ℝ W ∧
    Submodule.span ℝ (Set.range W) = LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin
theorem isSolvabilityMatrix_def {dW : ℕ} (W : Matrix (Fin dW) (Fin m) ℝ) :
    IsSolvabilityMatrix M P W =
      (LinearIndependent ℝ W ∧
        Submodule.span ℝ (Set.range W) = LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin) := by rfl
@[simp, grind =] theorem isSolvabilityMatrix_iff {dW : ℕ} {W : Matrix (Fin dW) (Fin m) ℝ} :
    IsSolvabilityMatrix M P W ↔
      LinearIndependent ℝ W ∧
        Submodule.span ℝ (Set.range W) = LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin := Iff.rfl

/-- Row count of a solvability matrix equals $m - p - s_{\mathcal{P}}$. -/
theorem IsSolvabilityMatrix.card_eq {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dW : ℕ} {W : Matrix (Fin dW) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) : dW = m - p - sourceRank M P := by
  rcases (isSolvabilityMatrix_iff M P).mp hW with ⟨hli, hsp⟩
  have h := card_eq_of_row_basis (augSourceMatrix M P) W hli hsp
  rw [Fintype.card_fin, ← sourceRank_add_eq M P] at h; omega

/-- Rank of a solvability matrix equals `dW`. -/
theorem IsSolvabilityMatrix.rank_eq {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dW : ℕ} {W : Matrix (Fin dW) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) : W.rank = dW := by
  rcases (isSolvabilityMatrix_iff M P).mp hW with ⟨hli, -⟩
  rw [Matrix.rank_eq_finrank_span_row]
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin dW)

/-- Existence of a solvability matrix `W` of size `(m - p - s_P) × m`. -/
theorem exists_isSolvabilityMatrix :
    ∃ W : Matrix (Fin (m - p - sourceRank M P)) (Fin m) ℝ, IsSolvabilityMatrix M P W := by
  have hrn := (augSourceMatrix M P)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, ← sourceRank_add_eq M P,
    Module.finrank_fin_fun] at hrn
  have hle := sourceRank_add_le_reactions M P
  have hdim : Module.finrank ℝ (LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin) =
      m - p - sourceRank M P := by omega
  obtain ⟨W, h1, h2⟩ := exists_row_basis_of_ker_transpose (augSourceMatrix M P) hdim
  exact ⟨W, (isSolvabilityMatrix_iff M P).mpr ⟨h1, h2⟩⟩

/-- A vector `u : Fin m → ℝ` satisfies `W *ᵥ u = 0` iff `u ∈ im [A | 1_P]`. -/
theorem IsSolvabilityMatrix.mulVec_eq_zero_iff {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dW : ℕ} {W : Matrix (Fin dW) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) (u : Fin m → ℝ) :
    W *ᵥ u = 0 ↔ u ∈ LinearMap.range (augSourceMatrix M P).mulVecLin := by
  rcases (isSolvabilityMatrix_iff M P).mp hW with ⟨hli, hsp⟩
  have hr : (augSourceMatrix M P).rank + dW = Fintype.card (Fin m) := by
    rw [← sourceRank_add_eq M P, hW.card_eq, Fintype.card_fin]
    have hle := sourceRank_add_le_reactions M P; omega
  have heq := range_eq_ker_of_row_basis (augSourceMatrix M P) W hli hsp hr
  rw [heq]; rfl

/-- `W * [A | 1_P] = 0`. -/
theorem IsSolvabilityMatrix.mul_augSourceMatrix_eq_zero
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dW : ℕ}
    {W : Matrix (Fin dW) (Fin m) ℝ} (hW : IsSolvabilityMatrix M P W) :
    W * augSourceMatrix M P = 0 := by
  ext i k; change (W *ᵥ (augSourceMatrix M P).col k) i = 0
  have hcol : (augSourceMatrix M P).col k ∈ LinearMap.range (augSourceMatrix M P).mulVecLin :=
    ⟨Pi.single k 1, by ext r; rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  rw [(hW.mulVec_eq_zero_iff _).mpr hcol, Pi.zero_apply]

/-- A source kernel matrix `Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ` has columns forming a basis of
`ker [A | 1_P]`. -/
def IsSourceKernelMatrix {dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) : Prop :=
  LinearIndependent ℝ Q.col ∧
    Submodule.span ℝ (Set.range Q.col) = LinearMap.ker (augSourceMatrix M P).mulVecLin
theorem isSourceKernelMatrix_def {dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) :
    IsSourceKernelMatrix M P Q =
      (LinearIndependent ℝ Q.col ∧
        Submodule.span ℝ (Set.range Q.col) = LinearMap.ker (augSourceMatrix M P).mulVecLin) := by
  rfl
@[simp, grind =] theorem isSourceKernelMatrix_iff {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} :
    IsSourceKernelMatrix M P Q ↔
      LinearIndependent ℝ Q.col ∧
        Submodule.span ℝ (Set.range Q.col) = LinearMap.ker (augSourceMatrix M P).mulVecLin :=
  Iff.rfl

/-- Column count of a source kernel matrix equals $n - s_{\mathcal{P}}$. -/
theorem IsSourceKernelMatrix.card_eq {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dQ : ℕ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) : dQ = n - sourceRank M P := by
  rcases (isSourceKernelMatrix_iff M P).mp hQ with ⟨hli, hsp⟩
  have hker : Module.finrank ℝ (LinearMap.ker (augSourceMatrix M P).mulVecLin) = dQ := by
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hrn := (augSourceMatrix M P).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, ← sourceRank_add_eq M P, hker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hrn; omega

/-- Existence of a source kernel matrix `Q` of size `(n + p) × (n - s_P)`. -/
theorem exists_isSourceKernelMatrix :
    ∃ Q : Matrix (Fin n ⊕ Fin p) (Fin (n - sourceRank M P)) ℝ, IsSourceKernelMatrix M P Q := by
  let K := LinearMap.ker (augSourceMatrix M P).mulVecLin
  have hrn : (augSourceMatrix M P).rank + Module.finrank ℝ K = n + p := by
    change Module.finrank ℝ (LinearMap.range (augSourceMatrix M P).mulVecLin) + _ = _
    rw [(augSourceMatrix M P).mulVecLin.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [← sourceRank_add_eq M P] at hrn
  have hle := sourceRank_le_species M P
  have hdim : Module.finrank ℝ K = n - sourceRank M P := Nat.eq_sub_of_add_eq (by omega)
  let b : Module.Basis (Fin (n - sourceRank M P)) ℝ K := Module.finBasisOfFinrankEq ℝ K hdim
  let Q : Matrix (Fin n ⊕ Fin p) (Fin (n - sourceRank M P)) ℝ :=
    Matrix.of fun i j ↦ (b j : Fin n ⊕ Fin p → ℝ) i
  refine ⟨Q, (isSourceKernelMatrix_iff M P).mpr ⟨b.linearIndependent.map' K.subtype K.ker_subtype,
    ?_⟩⟩
  change Submodule.span ℝ (Set.range (K.subtype ∘ b)) = K
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- `range Q.mulVecLin = ker [A | 1_P]`. -/
theorem IsSourceKernelMatrix.range_mulVecLin {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dQ : ℕ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) :
    LinearMap.range Q.mulVecLin = LinearMap.ker (augSourceMatrix M P).mulVecLin := by
  rw [Matrix.range_mulVecLin, ((isSourceKernelMatrix_iff M P).mp hQ).2]

/-- `Q.mulVec` is injective. -/
theorem IsSourceKernelMatrix.mulVec_injective {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} {dQ : ℕ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) : Function.Injective Q.mulVec :=
  Matrix.mulVec_injective_iff.mpr ((isSourceKernelMatrix_iff M P).mp hQ).1

/-- `[A | 1_P] * Q = 0`. -/
theorem IsSourceKernelMatrix.augSourceMatrix_mul_eq_zero
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} (hQ : IsSourceKernelMatrix M P Q) :
    augSourceMatrix M P * Q = 0 := by
  ext i j; change (augSourceMatrix M P *ᵥ Q.col j) i = 0
  have hcol : Q.col j ∈ LinearMap.ker (augSourceMatrix M P).mulVecLin :=
    ((isSourceKernelMatrix_iff M P).mp hQ).2 ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hcol; rw [hcol, Pi.zero_apply]

/-- An augmented generalized inverse `G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ` is an inner
`{1}`-inverse of `[A | 1_P]`, satisfying `[A | 1_P] * G * [A | 1_P] = [A | 1_P]`. -/
def IsAugGenInverse (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) : Prop :=
  Matrix.IsInnerInverse (augSourceMatrix M P) G
theorem isAugGenInverse_def (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    IsAugGenInverse M P G = Matrix.IsInnerInverse (augSourceMatrix M P) G := by rfl
@[simp, grind =] theorem isAugGenInverse_iff {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} :
    IsAugGenInverse M P G ↔ augSourceMatrix M P * G * augSourceMatrix M P = augSourceMatrix M P :=
  Matrix.isInnerInverse_iff

/-- Existence of an augmented generalized inverse `G` via the Moore–Penrose pseudoinverse. -/
theorem exists_isAugGenInverse :
    ∃ G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ, IsAugGenInverse M P G := by
  obtain ⟨G, hG⟩ := Matrix.exists_isMoorePenroseInverse (augSourceMatrix M P)
  exact ⟨G, hG.isInnerInverse⟩

end AssociatedMatrices

section BlockExtractors

/-- Top `n × dQ` block $\widehat{Q}$ of a source kernel matrix `Q`. -/
def topSourceKernel {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) :
    Matrix (Fin n) (Fin dQ) ℝ := Q.submatrix Sum.inl id
theorem topSourceKernel_def {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) :
    topSourceKernel Q = Q.submatrix Sum.inl id := by rfl
@[simp, grind =] theorem topSourceKernel_apply {n p dQ : ℕ}
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (i : Fin n) (j : Fin dQ) :
    topSourceKernel Q i j = Q (Sum.inl i) j := by rfl

/-- Bottom `p × dQ` block of a source kernel matrix `Q`. -/
def botSourceKernel {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) :
    Matrix (Fin p) (Fin dQ) ℝ := Q.submatrix Sum.inr id
theorem botSourceKernel_def {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) :
    botSourceKernel Q = Q.submatrix Sum.inr id := by rfl
@[simp, grind =] theorem botSourceKernel_apply {n p dQ : ℕ}
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (i : Fin p) (j : Fin dQ) :
    botSourceKernel Q i j = Q (Sum.inr i) j := by rfl

/-- Top `n × m` block $\widehat{G}$ of a generalized inverse `G`. -/
def topGenInverse {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := G.submatrix Sum.inl id
theorem topGenInverse_def {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    topGenInverse G = G.submatrix Sum.inl id := by rfl
@[simp, grind =] theorem topGenInverse_apply {n p m : ℕ}
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    topGenInverse G i j = G (Sum.inl i) j := by rfl

/-- Bottom `p × m` block $V$ of a generalized inverse `G`. -/
def botGenInverse {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin m) ℝ := G.submatrix Sum.inr id
theorem botGenInverse_def {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) :
    botGenInverse G = G.submatrix Sum.inr id := by rfl
@[simp, grind =] theorem botGenInverse_apply {n p m : ℕ}
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (i : Fin p) (j : Fin m) :
    botGenInverse G i j = G (Sum.inr i) j := by rfl

theorem topSourceKernel_mulVec {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (v : Fin dQ → ℝ) : (Q *ᵥ v) ∘ Sum.inl = topSourceKernel Q *ᵥ v := by rfl
theorem botSourceKernel_mulVec {n p dQ : ℕ} (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (v : Fin dQ → ℝ) : (Q *ᵥ v) ∘ Sum.inr = botSourceKernel Q *ᵥ v := by rfl
theorem topGenInverse_mulVec {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (u : Fin m → ℝ) : (G *ᵥ u) ∘ Sum.inl = topGenInverse G *ᵥ u := by rfl
theorem botGenInverse_mulVec {n p m : ℕ} (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (u : Fin m → ℝ) : (G *ᵥ u) ∘ Sum.inr = botGenInverse G *ᵥ u := by rfl

end BlockExtractors

/-! ## Lemma `\label{lemGsolve}`: Reconstruction and Unique Solvability -/

section LemGSolve

variable {n m p : ℕ} {κ R : Type*}

/-- The top block $\widehat{Q} = \mathrm{topSourceKernel}\,Q$ of any source kernel matrix has
injective `mulVec`. -/
theorem IsSourceKernelMatrix.topSourceKernel_mulVec_injective
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} (hQ : IsSourceKernelMatrix M P Q) :
    Function.Injective (topSourceKernel Q).mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  have hker : Q *ᵥ v ∈ LinearMap.ker (augSourceMatrix M P).mulVecLin :=
    hQ.range_mulVecLin ▸ ⟨v, rfl⟩
  have hmul : augSourceMatrix M P *ᵥ (Q *ᵥ v) = 0 := hker
  rw [augSourceMatrix_mulVec M P (Q *ᵥ v), topSourceKernel_mulVec, hv, Matrix.mulVec_zero,
    zero_add, botSourceKernel_mulVec] at hmul
  have hbot : botSourceKernel Q *ᵥ v = 0 := P.partMatrix_mulVec_injective (by simpa using hmul)
  have hQv0 : Q *ᵥ v = 0 := by ext (i | j); exacts [congrFun hv i, congrFun hbot j]
  exact hQ.mulVec_injective (by simpa using hQv0)

/-- Coupling identity $A (\widehat{Q} v) + \mathbf{1}_{\mathcal{P}} (\mathrm{botSourceKernel}\,Q\,v)
= 0$. -/
theorem IsSourceKernelMatrix.exponentMatrixReal_mulVec_top_add
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} (hQ : IsSourceKernelMatrix M P Q) (v : Fin dQ → ℝ) :
    exponentMatrixReal M *ᵥ (topSourceKernel Q *ᵥ v) +
      P.partMatrix *ᵥ (botSourceKernel Q *ᵥ v) = 0 := by
  have hmul : (augSourceMatrix M P * Q) *ᵥ v = 0 := by
    rw [hQ.augSourceMatrix_mul_eq_zero, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, augSourceMatrix_mulVec M P (Q *ᵥ v),
    topSourceKernel_mulVec, botSourceKernel_mulVec] at hmul
  exact hmul

/-- Lemma `\label{lemGsolve}`(i): if $u \in \mathrm{im}[A \mid \mathbf{1}_{\mathcal{P}}]$ and
$\widehat{G} u + \widehat{Q} v = z$, then $u = A z + \mathbf{1}_{\mathcal{P}} t$ for some
$t \in \mathbb{R}^p$. -/
theorem exists_part_eq_of_genInverse_add_kernel
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    {u : Fin m → ℝ} (hu : u ∈ LinearMap.range (augSourceMatrix M P).mulVecLin)
    {v : Fin dQ → ℝ} {z : Fin n → ℝ} (hz : topGenInverse G *ᵥ u + topSourceKernel Q *ᵥ v = z) :
    ∃ t : Fin p → ℝ, u = exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t := by
  have hInner : Matrix.IsInnerInverse (augSourceMatrix M P) G :=
    (isAugGenInverse_def M P G) ▸ hG
  have hGu : augSourceMatrix M P *ᵥ (G *ᵥ u) = u := hInner.exists_mulVec_eq_iff.mp hu
  rw [augSourceMatrix_mulVec M P (G *ᵥ u), topGenInverse_mulVec, botGenInverse_mulVec] at hGu
  have hQv := hQ.exponentMatrixReal_mulVec_top_add v
  refine ⟨botGenInverse G *ᵥ u + botSourceKernel Q *ᵥ v, ?_⟩
  rw [← hz, Matrix.mulVec_add, Matrix.mulVec_add]
  calc u
      = (exponentMatrixReal M *ᵥ (topGenInverse G *ᵥ u) + P.partMatrix *ᵥ (botGenInverse G *ᵥ u)) +
        (exponentMatrixReal M *ᵥ (topSourceKernel Q *ᵥ v) +
          P.partMatrix *ᵥ (botSourceKernel Q *ᵥ v)) := by rw [hGu, hQv, add_zero]
    _ = (exponentMatrixReal M *ᵥ (topGenInverse G *ᵥ u) +
          exponentMatrixReal M *ᵥ (topSourceKernel Q *ᵥ v)) +
        (P.partMatrix *ᵥ (botGenInverse G *ᵥ u) + P.partMatrix *ᵥ (botSourceKernel Q *ᵥ v)) := by
        abel

/-- Unique-block strengthening of `exists_part_eq_of_genInverse_add_kernel`. -/
theorem existsUnique_part_eq_of_genInverse_add_kernel
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    {u : Fin m → ℝ} (hu : u ∈ LinearMap.range (augSourceMatrix M P).mulVecLin)
    {v : Fin dQ → ℝ} {z : Fin n → ℝ} (hz : topGenInverse G *ᵥ u + topSourceKernel Q *ᵥ v = z) :
    ∃! t : Fin p → ℝ, u = exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t := by
  obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG hu hz
  refine ⟨t, ht, fun t' ht' ↦ P.partMatrix_mulVec_injective ?_⟩
  simpa [add_sub_cancel_left] using congrArg (· - exponentMatrixReal M *ᵥ z) (ht'.symm.trans ht)

/-- Lemma `\label{lemGsolve}`(ii): for any $(z, t) \in \mathbb{R}^n \times \mathbb{R}^p$, there
exists a unique $v \in \mathbb{R}^{d_Q}$ such that $\widehat{G}(A z + \mathbf{1}_{\mathcal{P}} t)
+ \widehat{Q} v = z$. -/
theorem existsUnique_kernel_of_genInverse_add
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dQ : ℕ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    (z : Fin n → ℝ) (t : Fin p → ℝ) :
    ∃! v : Fin dQ → ℝ,
      topGenInverse G *ᵥ (exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t) +
        topSourceKernel Q *ᵥ v = z := by
  let u : Fin m → ℝ := exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t
  let w : Fin n ⊕ Fin p → ℝ := Sum.elim z t - G *ᵥ u
  have hu : u = augSourceMatrix M P *ᵥ Sum.elim z t := by simp [u]
  have hw_ker : w ∈ LinearMap.ker (augSourceMatrix M P).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, ← hu]
    have hinner : augSourceMatrix M P *ᵥ (G *ᵥ u) = u := by
      rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (isAugGenInverse_iff M P).mp hG, ← hu]
    rw [hinner, sub_self]
  rw [← hQ.range_mulVecLin] at hw_ker; obtain ⟨v, hv⟩ := hw_ker
  have hv_eq : topGenInverse G *ᵥ u + topSourceKernel Q *ᵥ v = z := by
    have htop : (Q *ᵥ v) ∘ Sum.inl = w ∘ Sum.inl := congrArg (· ∘ Sum.inl) hv
    rw [topSourceKernel_mulVec] at htop
    have hw_top : w ∘ Sum.inl = z - topGenInverse G *ᵥ u := by
      ext i; simp [w, topGenInverse_apply, Matrix.mulVec]
    rw [hw_top, eq_sub_iff_add_eq', eq_comm] at htop; exact htop.symm
  refine ⟨v, hv_eq, fun v' hv' ↦ hQ.topSourceKernel_mulVec_injective ?_⟩
  simpa [u, add_sub_cancel_left] using congrArg (· - topGenInverse G *ᵥ u) (hv'.trans hv_eq.symm)

/-- Consequence in Lemma `\label{lemGsolve}`: unique solution `(u, v)` to
`W *ᵥ u = 0 ∧ Ĝ u + Q̂ v = z` with `u = A z + 1_P t`. -/
theorem existsUnique_solvability_and_genInverse_add
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dW dQ : ℕ}
    {W : Matrix (Fin dW) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    (z : Fin n → ℝ) (t : Fin p → ℝ) :
    ∃! uv : (Fin m → ℝ) × (Fin dQ → ℝ),
      W *ᵥ uv.1 = 0 ∧ topGenInverse G *ᵥ uv.1 + topSourceKernel Q *ᵥ uv.2 = z ∧
      uv.1 = exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t := by
  let u := exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t
  obtain ⟨v, hv_eq, hv_uniq⟩ := existsUnique_kernel_of_genInverse_add hQ hG z t
  have huW : W *ᵥ u = 0 := (hW.mulVec_eq_zero_iff u).mpr ⟨Sum.elim z t, by simp [u]⟩
  refine ⟨(u, v), ⟨huW, hv_eq, rfl⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨_, hv'eq, hu'eq⟩
  have hu_eq : u' = u := hu'eq; subst hu_eq; exact Prod.ext rfl (hv_uniq v' hv'eq)

/-- Complete characterization of all solutions `(u, v)` to `W *ᵥ u = 0 ∧ Ĝ u + Q̂ v = z`. -/
theorem solvability_and_genInverse_add_iff
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p} {dW dQ : ℕ}
    {W : Matrix (Fin dW) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q) (hG : IsAugGenInverse M P G)
    (u : Fin m → ℝ) (v : Fin dQ → ℝ) (z : Fin n → ℝ) :
    (W *ᵥ u = 0 ∧ topGenInverse G *ᵥ u + topSourceKernel Q *ᵥ v = z) ↔
      ∃! t : Fin p → ℝ,
        u = exponentMatrixReal M *ᵥ z + P.partMatrix *ᵥ t ∧
        topGenInverse G *ᵥ u + topSourceKernel Q *ᵥ v = z := by
  refine ⟨fun ⟨hWu, hGuv⟩ ↦ ?_, ?_⟩
  · have hu_range := (hW.mulVec_eq_zero_iff u).mp hWu
    obtain ⟨t, ht, ht_uniq⟩ := existsUnique_part_eq_of_genInverse_add_kernel hQ hG hu_range hGuv
    exact ⟨t, ⟨ht, hGuv⟩, fun t' ⟨ht', _⟩ ↦ ht_uniq t' ht'⟩
  · rintro ⟨t, ⟨hu_eq, hGuv⟩, _⟩
    exact ⟨(hW.mulVec_eq_zero_iff u).mpr ⟨Sum.elim z t, by simp [hu_eq]⟩, hGuv⟩

end LemGSolve

end Papers.arxiv_2609_07265
