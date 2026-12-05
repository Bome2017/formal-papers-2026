module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedMultipartite.DeltaSet
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Data.Sym.Basic

/-!
# Foundational Definitions for $\lambda$-Choosability and Codegree Thresholds

This module establishes under standard Lean axioms the foundational combinatorial definitions,
list-coloring bridges, partition choice parameters, and minimum codegree thresholds for
$\lambda$-choosability of finite simple graphs:

- **Integer partitions (`LambdaPartition`)**: nonempty multisets of positive integers $\lambda$
  with number of parts $q = |\lambda|_{\text{parts}}$ (`numParts`) and total size $|\lambda|$
  (`size`), tuple constructors and destructors (`ofTuple`, `exists_tuple`), single-part and
  equal-part specializations (`singlePart`, `equalParts`), and round-trip bridges to Mathlib's
  `Nat.Partition` (`toNatPartition`, `ofNatPartition`).
- **List coloring and $\lambda$-choosability**: bridges on canonical
  `SimpleGraph.Coloring.RespectsList`, `SimpleGraph.HasListColoring`, `SimpleGraph.IsListColorable`,
  and `SimpleGraph.IsChoosable`, $\lambda$-assignments partitioning the union of vertex lists into
  $q$ pairwise disjoint color pools of prescribed intersection sizes (`IsLambdaAssignment`),
  $\lambda$-choosability (`IsLambdaChoosable`), universe-polymorphic characterizations over
  arbitrary color types, isomorphism invariance, subgraph monotonicity, and bridges to ordinary
  graph coloring and choosability.
- **Partition choice number**: the $q$-partition choice number $\mathrm{ch}^{(q)}(G)$
  (`partitionChoiceNumber`) and its $q = 1$ identification with `SimpleGraph.listChromaticNumber`.
- **Minimum $t$-codegree and codegree threshold**: the minimum $t$-codegree $\delta_t(G)$
  (`minCodegree`) defined over canonical `SimpleGraph.commonNeighborsOf` / `commonNeighborsFinset`
  together with evaluations on complete and complete equipartite graphs, and the codegree threshold
  $f(\lambda) \in \mathbb{N}_\infty$ (`codegreeThreshold`) with universe-polymorphic
  characterization and lower-bound transfer lemmas.

## Main declarations

- `Papers.arxiv_2608_16740.LambdaPartition`,
  `Papers.arxiv_2608_16740.LambdaPartition.numParts`,
  `Papers.arxiv_2608_16740.LambdaPartition.size`,
  `Papers.arxiv_2608_16740.LambdaPartition.ofTuple`,
  `Papers.arxiv_2608_16740.LambdaPartition.exists_tuple`,
  `Papers.arxiv_2608_16740.singlePart`,
  `Papers.arxiv_2608_16740.equalParts`,
  `Papers.arxiv_2608_16740.LambdaPartition.toNatPartition`,
  `Papers.arxiv_2608_16740.LambdaPartition.ofNatPartition`: integer partitions $\lambda$ and
  special cases $\{k\}$, $\{k \star q\}$.
- `Papers.arxiv_2608_16740.IsLambdaAssignment`,
  `Papers.arxiv_2608_16740.IsLambdaChoosable`: $\lambda$-assignments and $\lambda$-choosability.
- `Papers.arxiv_2608_16740.partitionChoiceNumber`: $q$-partition choice number.
- `Papers.arxiv_2608_16740.minCodegree`,
  `Papers.arxiv_2608_16740.codegreeThreshold`: minimum $t$-codegree $\delta_t(G)$ and codegree
  threshold $f(\lambda)$.

## Source correspondence

- `20260818.tex`:
  - Section 1 (lines 115–158): list colorings, $k$-choosability, choice number $\mathrm{ch}(G)$,
    partitions $\lambda = \{k_1, \ldots, k_q\}$ of size $|\lambda|$, $\lambda$-assignments,
    $\lambda$-choosability, single-part $\{k\}$ and equal-part $\{a \star b\}$ specializations.
  - Section 1 (lines 172–203) and Section 2 (lines 324, 362–365): common neighborhood $N_G(S)$,
    minimum $t$-codegree $\delta_t(G)$, complete $r$-partite graph $T_r(n)$ codegree
    $\delta_p(T_r(n)) = (r - p) n$, complete graph $K_q$ choosability and codegree $\delta_q(K_q)$,
    and codegree threshold $f(\lambda)$.
  - Section 1 (lines 249–256, 304–306): $q$-partition choice number $\mathrm{ch}^{(q)}(G)$ and
    identities $\mathrm{ch}^{(1)}(G) = \mathrm{ch}(G)$, $\mathrm{ch}^{(q)}(G) = 1 \iff
    G\text{ is }q\text{-colorable}$, and $\delta_1(G) = \delta(G)$.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (commonNeighborsOf commonNeighborsFinset
  coe_commonNeighborsFinset mem_commonNeighborsOf mem_commonNeighborsFinset
  commonNeighborsOf_anti)
end SimpleGraph

namespace Papers.arxiv_2608_16740

open Finset Function Set

universe u v w

/-! ### Tuple-to-multiset helper and permutation equivalence -/

/-- Two ordered tuples `f, g : Fin n → α` generate the same multiset `(List.ofFn · : Multiset α)`
if and only if they differ by a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem coe_ofFn_eq_coe_ofFn_iff {α : Type*} {n : ℕ} {f g : Fin n → α} :
    (List.ofFn f : Multiset α) = (List.ofFn g : Multiset α) ↔
      ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  rw [← Sym.ofFn_eq_ofFn_iff, ← Sym.coe_inj, Sym.coe_ofFn, Sym.coe_ofFn]

/-! ### Integer partitions (`LambdaPartition`) -/

/-- A partition $\lambda = \{k_1, \ldots, k_q\}$ is a nonempty multiset of positive integers. -/
@[ext]
structure LambdaPartition where
  /-- Multiset of positive parts of the partition $\lambda$. -/
  parts : Multiset ℕ
  /-- A partition has at least one part ($q \ge 1$). -/
  parts_nonempty : parts ≠ 0
  /-- Every part of the partition is a positive integer ($k_i \ge 1$). -/
  parts_pos : ∀ k ∈ parts, 0 < k
  deriving DecidableEq

/-- Number of parts $q$ of a partition $\lambda = \{k_1, \ldots, k_q\}$. -/
def LambdaPartition.numParts (lam : LambdaPartition) : ℕ :=
  lam.parts.card

/-- Total size $|\lambda| = k_1 + \cdots + k_q$ of a partition $\lambda$. -/
def LambdaPartition.size (lam : LambdaPartition) : ℕ :=
  lam.parts.sum

theorem LambdaPartition.numParts_def (lam : LambdaPartition) :
    lam.numParts = lam.parts.card := by
  unfold LambdaPartition.numParts; rfl

theorem LambdaPartition.size_def (lam : LambdaPartition) :
    lam.size = lam.parts.sum := by
  unfold LambdaPartition.size; rfl

@[simp]
theorem LambdaPartition.numParts_pos (lam : LambdaPartition) : 0 < lam.numParts :=
  Multiset.card_pos.mpr lam.parts_nonempty

theorem LambdaPartition.one_le_numParts (lam : LambdaPartition) : 1 ≤ lam.numParts :=
  lam.numParts_pos

theorem LambdaPartition.numParts_le_size (lam : LambdaPartition) : lam.numParts ≤ lam.size := by
  rw [numParts_def, size_def]
  simpa using Multiset.card_nsmul_le_sum (s := lam.parts) (a := 1) fun x hx ↦ lam.parts_pos x hx

@[simp]
theorem LambdaPartition.size_pos (lam : LambdaPartition) : 0 < lam.size :=
  lt_of_lt_of_le lam.numParts_pos lam.numParts_le_size

theorem LambdaPartition.one_le_size (lam : LambdaPartition) : 1 ≤ lam.size :=
  lam.size_pos

/-- Construct a `LambdaPartition` from a nonempty tuple `k : Fin q → ℕ` of positive integers. -/
def LambdaPartition.ofTuple {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ) (hk : ∀ i, 1 ≤ k i) :
    LambdaPartition where
  parts := (List.ofFn k : Multiset ℕ)
  parts_nonempty := by
    intro h
    have hc := congr_arg Multiset.card h
    simp only [Multiset.coe_card, List.length_ofFn, Multiset.card_zero] at hc
    omega
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact hk i

@[simp]
theorem LambdaPartition.parts_ofTuple {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ) (hk : ∀ i, 1 ≤ k i) :
    (LambdaPartition.ofTuple hq k hk).parts = (List.ofFn k : Multiset ℕ) := by
  unfold LambdaPartition.ofTuple; rfl

@[simp]
theorem LambdaPartition.numParts_ofTuple {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ)
    (hk : ∀ i, 1 ≤ k i) : (LambdaPartition.ofTuple hq k hk).numParts = q := by
  simp [numParts, ofTuple]

@[simp]
theorem LambdaPartition.size_ofTuple {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ) (hk : ∀ i, 1 ≤ k i) :
    (LambdaPartition.ofTuple hq k hk).size = ∑ i, k i := by
  simp [size, ofTuple, Fin.sum_ofFn]

/-- Every `LambdaPartition` can be represented by an ordered tuple `k : Fin lam.numParts → ℕ` of
positive integers whose multiset of entries equals `lam.parts` and whose sum equals `lam.size`. -/
theorem LambdaPartition.exists_tuple (lam : LambdaPartition) :
    ∃ k : Fin lam.numParts → ℕ,
      (∀ i, 1 ≤ k i) ∧ (List.ofFn k : Multiset ℕ) = lam.parts ∧ (∑ i, k i) = lam.size := by
  let l := lam.parts.toList
  have hl : l.length = lam.numParts := Multiset.length_toList lam.parts
  let k : Fin lam.numParts → ℕ := fun i ↦ l.get (i.cast hl.symm)
  have hofFn : List.ofFn k = l := by
    simpa [k] using (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  have hparts : (List.ofFn k : Multiset ℕ) = lam.parts := by
    rw [hofFn, Multiset.coe_toList]
  refine ⟨k, fun i ↦ ?_, hparts, ?_⟩
  · apply lam.parts_pos
    rw [← hparts, Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · rw [← Fin.sum_ofFn, ← Multiset.sum_coe, hparts, size_def]

/-- Single-part partition $\{k\}$ with a single positive part $k \ge 1$. -/
def singlePart (k : ℕ) (hk : 1 ≤ k) : LambdaPartition where
  parts := {k}
  parts_nonempty := by exact Multiset.singleton_ne_zero k
  parts_pos := by
    intro x hx
    rw [Multiset.mem_singleton] at hx
    omega

@[simp]
theorem parts_singlePart (k : ℕ) (hk : 1 ≤ k) : (singlePart k hk).parts = {k} := by
  unfold singlePart; rfl

@[simp]
theorem numParts_singlePart (k : ℕ) (hk : 1 ≤ k) : (singlePart k hk).numParts = 1 := by
  unfold LambdaPartition.numParts singlePart; rfl

@[simp]
theorem size_singlePart (k : ℕ) (hk : 1 ≤ k) : (singlePart k hk).size = k := by
  simp [LambdaPartition.size]

/-- Equal-part partition $\{k \star q\}$ consisting of $q \ge 1$ parts all equal to $k \ge 1$. -/
def equalParts (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) : LambdaPartition where
  parts := Multiset.replicate q k
  parts_nonempty := by
    intro h
    have hc := congr_arg Multiset.card h
    simp only [Multiset.card_replicate, Multiset.card_zero] at hc
    omega
  parts_pos := by
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    exact hk

@[simp]
theorem parts_equalParts (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (equalParts k q hk hq).parts = Multiset.replicate q k := by
  unfold equalParts; rfl

@[simp]
theorem numParts_equalParts (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (equalParts k q hk hq).numParts = q := by
  simp [LambdaPartition.numParts]

@[simp]
theorem size_equalParts (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (equalParts k q hk hq).size = q * k := by
  simp [LambdaPartition.size]

@[simp]
theorem equalParts_one_right (k : ℕ) (hk : 1 ≤ k) :
    equalParts k 1 hk le_rfl = singlePart k hk := by
  ext
  simp

/-- Convert a `LambdaPartition` $\lambda$ to a `Nat.Partition` of `lam.size`. -/
def LambdaPartition.toNatPartition (lam : LambdaPartition) : lam.size.Partition where
  parts := lam.parts
  parts_pos := by intro _ hi; exact lam.parts_pos _ hi
  parts_sum := by rfl

/-- Convert a `Nat.Partition` of a positive integer $n \ge 1$ to a `LambdaPartition`. -/
def LambdaPartition.ofNatPartition {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : LambdaPartition where
  parts := p.parts
  parts_nonempty := by
    intro h
    have hs := p.parts_sum
    rw [h, Multiset.sum_zero] at hs
    omega
  parts_pos := by intro _ hx; exact p.parts_pos hx

@[simp]
theorem LambdaPartition.parts_toNatPartition (lam : LambdaPartition) :
    lam.toNatPartition.parts = lam.parts := by
  unfold LambdaPartition.toNatPartition; rfl

@[simp]
theorem LambdaPartition.parts_ofNatPartition {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    (LambdaPartition.ofNatPartition hn p).parts = p.parts := by
  unfold LambdaPartition.ofNatPartition; rfl

@[simp]
theorem LambdaPartition.size_ofNatPartition {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    (LambdaPartition.ofNatPartition hn p).size = n :=
  p.parts_sum

@[simp]
theorem LambdaPartition.ofNatPartition_toNatPartition (lam : LambdaPartition) :
    LambdaPartition.ofNatPartition lam.one_le_size lam.toNatPartition = lam := by
  cases lam
  unfold LambdaPartition.ofNatPartition LambdaPartition.toNatPartition
  rfl

@[simp]
theorem LambdaPartition.toNatPartition_ofNatPartition {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    cast (congr_arg Nat.Partition (LambdaPartition.size_ofNatPartition hn p))
      (LambdaPartition.ofNatPartition hn p).toNatPartition = p := by
  rcases p with ⟨parts, parts_pos, rfl⟩
  unfold LambdaPartition.ofNatPartition LambdaPartition.toNatPartition
  rfl

/-! ### Bridges to canonical list colorings and $k$-choosability -/

/-- For `ℕ`-valued lists, `SimpleGraph.HasListColoring` agrees with
`SimpleGraph.IsListColorable`. -/
theorem hasListColoring_iff_isListColorable {V : Type*} {G : SimpleGraph V} {L : V → Finset ℕ} :
    G.HasListColoring L ↔ G.IsListColorable L := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, fun _ _ hadj h ↦ c.valid hadj h⟩
  · rintro ⟨c, hmem, hadj⟩
    exact ⟨SimpleGraph.Coloring.mk c fun h ↦ hadj h, hmem⟩

/-- Mapping a list assignment along an injective function on colors preserves `HasListColoring`. -/
private theorem hasListColoring_map_iff {V α β : Type*} {G : SimpleGraph V} {L : V → Finset α}
    (e : α ↪ β) : G.HasListColoring (fun v ↦ (L v).map e) ↔ G.HasListColoring L := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc, _⟩ :=
      SimpleGraph.Coloring.RespectsList.exists_eq_recolorOfEmbedding e
        (SimpleGraph.Coloring.respectsList_iff.mpr hd)
    exact ⟨c, SimpleGraph.Coloring.respectsList_iff.mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.recolorOfEmbedding e c, SimpleGraph.Coloring.respectsList_iff.mp
      ((SimpleGraph.Coloring.respectsList_iff.mpr hc).map_emb e)⟩

/-- On any graph, `G.IsChoosable k` (requiring `k ≤ (L v).card`) is equivalent to
`SimpleGraph.HasListColoring` for every `ℕ`-valued list assignment of exact size `k`. -/
theorem isChoosable_iff_forall_card_eq {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.IsChoosable k ↔ ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → G.HasListColoring L := by
  constructor
  · intro hG L hL
    exact hasListColoring_iff_isListColorable.mpr (hG L fun v ↦ (hL v).ge)
  · intro hG L hL
    have hex : ∀ v : V, ∃ S ⊆ L v, S.card = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
    obtain ⟨c, hc⟩ := hG (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
    exact hasListColoring_iff_isListColorable.mp ⟨c, fun v ↦ (hex v).choose_spec.1 (hc v)⟩

/-- On a finite graph, `G.IsChoosable k` is equivalent to `SimpleGraph.HasListColoring` for every
list assignment of size `k` over an arbitrary color type `α : Type w`. -/
theorem isChoosable_iff_forall_type {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.IsChoosable k ↔
      ∀ (α : Type w) (L : V → Finset α), (∀ v, (L v).card = k) → G.HasListColoring L := by
  rw [isChoosable_iff_forall_card_eq]
  constructor
  · intro hG α L hL
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let U : Finset α := Finset.univ.biUnion L
    let eU := U.equivFin
    let f : α → ℕ := fun a ↦ if ha : a ∈ U then (eU ⟨a, ha⟩).val else 0
    have hf_inj : Set.InjOn f (U : Set α) := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [f, ha, hb, ↓reduceDIte, Fin.val_inj] at hab
      exact Subtype.ext_iff.mp (eU.injective hab)
    let L' : V → Finset ℕ := fun v ↦ (L v).image f
    have hsub : ∀ v, (L v : Set α) ⊆ (U : Set α) := by
      intro v a ha
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_coe.mp ha⟩)
    have hcard : ∀ v, (L' v).card = k := by
      intro v
      rw [Finset.card_image_of_injOn (hf_inj.mono (hsub v)), hL v]
    obtain ⟨C', hC'⟩ := hG L' hcard
    have hex : ∀ v, ∃ a ∈ L v, f a = C' v := by
      intro v
      simpa [L'] using hC' v
    choose g hg_mem hg_eq using hex
    refine ⟨SimpleGraph.Coloring.mk g ?_, hg_mem⟩
    intro u v hadj hguv
    apply C'.valid hadj
    rw [← hg_eq u, ← hg_eq v, hguv]
  · intro h L hL
    let e : ℕ ↪ ULift.{w} ℕ := ⟨ULift.up, ULift.up_injective⟩
    rw [← hasListColoring_map_iff e]
    apply h (ULift.{w} ℕ) (fun v ↦ (L v).map e)
    intro v
    rw [Finset.card_map, hL v]


/-- A list assignment `L : V → Finset α` is a $\lambda$-assignment if every list has size
$|\lambda|$ and the color set $\bigcup_{v \in V} L(v)$ can be partitioned into $q$ pairwise
disjoint sets $X_1, \ldots, X_q$ whose intersection sizes with each $L(v)$ match the parts of
$\lambda$. -/
def IsLambdaAssignment {V α : Type*} (L : V → Finset α) (lam : LambdaPartition) : Prop :=
  (∀ v, (L v).card = lam.size) ∧
    ∃ (k : Fin lam.numParts → ℕ) (X : Fin lam.numParts → Set α),
      (List.ofFn k : Multiset ℕ) = lam.parts ∧
      Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
      (⋃ i, X i) = (⋃ v, (L v : Set α)) ∧
      ∀ v i, ((L v : Set α) ∩ X i).ncard = k i

theorem isLambdaAssignment_def {V α : Type*} (L : V → Finset α) (lam : LambdaPartition) :
    IsLambdaAssignment L lam =
      ((∀ v, (L v).card = lam.size) ∧
        ∃ (k : Fin lam.numParts → ℕ) (X : Fin lam.numParts → Set α),
          (List.ofFn k : Multiset ℕ) = lam.parts ∧
          Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
          (⋃ i, X i) = (⋃ v, (L v : Set α)) ∧
          ∀ v i, ((L v : Set α) ∩ X i).ncard = k i) := by
  unfold IsLambdaAssignment; rfl

/-- Construct `IsLambdaAssignment L lam` from ambient pairwise disjoint color pools
`X : Fin q → Set α` containing all vertex lists `L v`, without requiring `⋃ i, X i` to equal
`⋃ v, L v` exactly (unused colors in `X i` are discarded by intersecting with `⋃ v, L v`). -/
theorem IsLambdaAssignment.of_disjoint_pools {V α : Type*} {L : V → Finset α}
    {lam : LambdaPartition} {q : ℕ} {k : Fin q → ℕ} {X : Fin q → Set α}
    (hk : (List.ofFn k : Multiset ℕ) = lam.parts)
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j)))
    (hsub : ∀ v, (L v : Set α) ⊆ ⋃ i, X i)
    (hinter : ∀ v i, ((L v : Set α) ∩ X i).ncard = k i) :
    IsLambdaAssignment L lam := by
  classical
  have hq : q = lam.numParts := by
    have hc := congr_arg Multiset.card hk
    simpa [LambdaPartition.numParts] using hc
  subst hq
  let U : Set α := ⋃ v, (L v : Set α)
  let X' : Fin lam.numParts → Set α := fun i ↦ X i ∩ U
  have hcard : ∀ v, (L v).card = lam.size := by
    intro v
    let P : Fin lam.numParts → Finset α := fun i ↦ (L v).filter (fun a ↦ a ∈ X i)
    have hP_disj :
        (↑(Finset.univ : Finset (Fin lam.numParts)) : Set _).PairwiseDisjoint P := by
      intro i _ j _ hij
      change Disjoint (P i) (P j)
      rw [Finset.disjoint_left]
      intro a hai haj
      simp only [P, Finset.mem_filter] at hai haj
      exact Set.disjoint_left.mp (hdisj hij) hai.2 haj.2
    have hP_union : Finset.univ.biUnion P = L v := by
      ext a
      simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub v ha)
      exact ⟨i, ha, hi⟩
    have hP_card : ∀ i, (P i).card = k i := by
      intro i
      have hset : (P i : Set α) = (L v : Set α) ∩ X i := by
        ext a
        simp [P]
      rw [← Set.ncard_coe_finset, hset, hinter v i]
    rw [← hP_union, Finset.card_biUnion hP_disj]
    simp only [hP_card, ← Fin.sum_ofFn, ← Multiset.sum_coe, hk, LambdaPartition.size_def]
  refine ⟨hcard, k, X', hk, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  · ext a
    simp only [X', U, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨fun ⟨_, _, v, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub v hv)
    exact ⟨i, hi, v, hv⟩
  · intro v i
    have heq : (L v : Set α) ∩ X' i = (L v : Set α) ∩ X i := by
      ext a
      simp only [X', U, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨fun ⟨ha, hX, _⟩ ↦ ⟨ha, hX⟩, fun ⟨ha, hX⟩ ↦ ⟨ha, hX, v, ha⟩⟩
    rw [heq, hinter v i]

/-- Variant of `IsLambdaAssignment.of_disjoint_pools` deducing `L v ⊆ ⋃ i, X i` from the list size
hypothesis `(L v).card = ∑ i, k i` (or `lam.size`). -/
theorem IsLambdaAssignment.of_disjoint_pools_card {V α : Type*} {L : V → Finset α}
    {lam : LambdaPartition} {q : ℕ} {k : Fin q → ℕ} {X : Fin q → Set α}
    (hk : (List.ofFn k : Multiset ℕ) = lam.parts)
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j)))
    (hcard : ∀ v, (L v).card = ∑ i, k i)
    (hinter : ∀ v i, ((L v : Set α) ∩ X i).ncard = k i) :
    IsLambdaAssignment L lam := by
  classical
  refine IsLambdaAssignment.of_disjoint_pools hk hdisj (fun v ↦ ?_) hinter
  let P : Fin q → Finset α := fun i ↦ (L v).filter (fun a ↦ a ∈ X i)
  have hP_disj : (↑(Finset.univ : Finset (Fin q)) : Set _).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro a hai haj
    simp only [P, Finset.mem_filter] at hai haj
    exact Set.disjoint_left.mp (hdisj hij) hai.2 haj.2
  have hP_sub : Finset.univ.biUnion P ⊆ L v := by
    intro a ha
    obtain ⟨i, -, hai⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hai).1
  have hP_card : ∀ i, (P i).card = k i := by
    intro i
    have hset : (P i : Set α) = (L v : Set α) ∩ X i := by
      ext a
      simp [P]
    rw [← Set.ncard_coe_finset, hset, hinter v i]
  have heq : Finset.univ.biUnion P = L v := by
    apply Finset.eq_of_subset_of_card_le hP_sub
    rw [Finset.card_biUnion hP_disj, hcard v]
    simp [hP_card]
  intro a ha
  have ha' : a ∈ Finset.univ.biUnion P := heq ▸ Finset.mem_coe.mp ha
  obtain ⟨i, -, hai⟩ := Finset.mem_biUnion.mp ha'
  exact Set.mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp hai).2⟩

/-- Construct `IsLambdaAssignment L lam` from pairwise disjoint finite color pools
`X : Fin q → Finset α` and per-pool list components `L_part : V → Fin q → Finset α` with
`L_part v i ⊆ X i` and `(L_part v i).card = k i`. -/
theorem IsLambdaAssignment.of_disjoint_finset_pools {V α : Type*} [DecidableEq α]
    {L : V → Finset α} {lam : LambdaPartition} {q : ℕ} {k : Fin q → ℕ}
    {X : Fin q → Finset α} {L_part : V → Fin q → Finset α}
    (hk : (List.ofFn k : Multiset ℕ) = lam.parts)
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j)))
    (hsub : ∀ v i, L_part v i ⊆ X i)
    (hcard : ∀ v i, (L_part v i).card = k i)
    (hL : ∀ v, L v = Finset.univ.biUnion (L_part v)) :
    IsLambdaAssignment L lam := by
  refine IsLambdaAssignment.of_disjoint_pools (X := fun i ↦ (X i : Set α)) hk ?_ ?_ ?_
  · intro i j hij
    exact Finset.disjoint_coe.mpr (hdisj hij)
  · intro v a ha
    rw [hL v, Finset.mem_coe, Finset.mem_biUnion] at ha
    rcases ha with ⟨i, -, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hsub v i hi⟩
  · intro v i
    have hinter_eq : (L v : Set α) ∩ (X i : Set α) = (L_part v i : Set α) := by
      ext a
      simp only [hL v, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨?_, fun ha ↦ ⟨⟨i, ha⟩, hsub v i ha⟩⟩
      rintro ⟨⟨j, hj⟩, hXi⟩
      obtain rfl | hij := eq_or_ne j i
      · exact hj
      · exact False.elim (Finset.disjoint_left.mp (hdisj hij) (hsub v j hj) hXi)
    rw [hinter_eq, Set.ncard_coe_finset, hcard v i]

/-- On a finite vertex set `V`, any $\lambda$-assignment `L : V → Finset α` and any ordered tuple
representation `k : Fin lam.numParts → ℕ` of `lam.parts` admit pairwise disjoint finite color pools
`X : Fin lam.numParts → Finset α` whose union equals `Finset.univ.biUnion L` and whose intersection
with each `L v` has cardinality `k i`. -/
theorem IsLambdaAssignment.exists_finset_pools {V α : Type*} [Fintype V] [DecidableEq α]
    {L : V → Finset α} {lam : LambdaPartition} (hL : IsLambdaAssignment L lam)
    {k : Fin lam.numParts → ℕ} (hk : (List.ofFn k : Multiset ℕ) = lam.parts) :
    ∃ X : Fin lam.numParts → Finset α,
      Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
      Finset.univ.biUnion X = Finset.univ.biUnion L ∧
      ∀ v i, (L v ∩ X i).card = k i := by
  rcases hL with ⟨_, k₀, X₀, hk₀, hdisj₀, hunion₀, hinter₀⟩
  obtain ⟨σ, rfl⟩ := coe_ofFn_eq_coe_ofFn_iff.mp (hk₀.trans hk.symm)
  let U : Finset α := Finset.univ.biUnion L
  have hU_coe : (U : Set α) = ⋃ v, (L v : Set α) := by
    ext a
    simp [U]
  have hX₀_sub : ∀ i, X₀ i ⊆ (U : Set α) := by
    intro i a ha
    rw [hU_coe, ← hunion₀]
    exact Set.mem_iUnion.mpr ⟨i, ha⟩
  have hX₀_fin : ∀ i, (X₀ i).Finite := fun i ↦ U.finite_toSet.subset (hX₀_sub i)
  let X : Fin lam.numParts → Finset α := fun i ↦ (hX₀_fin (σ i)).toFinset
  have hX_coe : ∀ i, (X i : Set α) = X₀ (σ i) := fun i ↦ Set.Finite.coe_toFinset _
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i j hij
    rw [← Finset.disjoint_coe, hX_coe, hX_coe]
    exact hdisj₀ (σ.injective.ne hij)
  · rw [← Finset.coe_inj, Finset.coe_biUnion, hU_coe, ← hunion₀]
    ext a
    simp only [Finset.mem_coe, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, hX_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  · intro v i
    have hcoe : ((L v ∩ X i : Finset α) : Set α) = (L v : Set α) ∩ X₀ (σ i) := by
      rw [Finset.coe_inter, hX_coe]
    rw [← Set.ncard_coe_finset, hcoe, hinter₀ v (σ i), Function.comp_apply]

/-- Mapping a $\lambda$-assignment along an injective function on colors yields a
$\lambda$-assignment, and vice versa. -/
private theorem isLambdaAssignment_map_iff {V α β : Type*} {L : V → Finset α}
    {lam : LambdaPartition} (e : α ↪ β) :
    IsLambdaAssignment (fun v ↦ (L v).map e) lam ↔ IsLambdaAssignment L lam := by
  constructor
  · rintro ⟨_, k, X, hk, hdisj, hunion, hinter⟩
    let X' : Fin lam.numParts → Set α := fun i ↦ e ⁻¹' X i
    refine IsLambdaAssignment.of_disjoint_pools (X := X') hk ?_ ?_ ?_
    · intro i j hij
      exact (hdisj hij).preimage e
    · intro v a ha
      have hea : e a ∈ ⋃ w, (((L w).map e : Finset β) : Set β) :=
        Set.mem_iUnion.mpr ⟨v, Finset.mem_map_of_mem e ha⟩
      rw [← hunion] at hea
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hea
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro v i
      have himg : (e '' ((L v : Set α) ∩ X' i)) = (((L v).map e : Finset β) : Set β) ∩ X i := by
        ext b
        simp only [X', Set.mem_image, Set.mem_inter_iff, Finset.coe_map, Set.mem_preimage]
        constructor
        · rintro ⟨a, ⟨ha, hX⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, hX⟩
        · rintro ⟨⟨a, ha, rfl⟩, hX⟩
          exact ⟨a, ⟨ha, hX⟩, rfl⟩
      rw [← Set.ncard_image_of_injective _ e.injective, himg, hinter v i]
  · rintro ⟨hcard, k, X, hk, hdisj, hunion, hinter⟩
    refine ⟨fun v ↦ by simp [hcard v], k, fun i ↦ e '' X i, hk, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.image_inter e.injective,
        (hdisj hij).inter_eq, Set.image_empty]
    · simp_rw [← Set.image_iUnion, hunion, Set.image_iUnion, Finset.coe_map]
    · intro v i
      have himg : (((L v).map e : Finset β) : Set β) ∩ (e '' X i) =
          e '' ((L v : Set α) ∩ X i) := by
        rw [Finset.coe_map, Set.image_inter e.injective]
      rw [himg, Set.ncard_image_of_injective _ e.injective, hinter v i]

/-- A simple graph `G` is $\lambda$-choosable if it admits a list coloring for every
$\lambda$-assignment `L : V → Finset ℕ`. -/
def IsLambdaChoosable {V : Type*} (G : SimpleGraph V) (lam : LambdaPartition) : Prop :=
  ∀ L : V → Finset ℕ, IsLambdaAssignment L lam → G.HasListColoring L

theorem isLambdaChoosable_def {V : Type*} (G : SimpleGraph V) (lam : LambdaPartition) :
    IsLambdaChoosable G lam =
      ∀ L : V → Finset ℕ, IsLambdaAssignment L lam → G.HasListColoring L := by
  unfold IsLambdaChoosable; rfl

/-- On a finite graph, $\lambda$-choosability over `ℕ` matches `SimpleGraph.HasListColoring`
for every $\lambda$-assignment over an arbitrary color type `α : Type w`. -/
theorem isLambdaChoosable_iff_forall_type {V : Type*} [Finite V] {G : SimpleGraph V}
    {lam : LambdaPartition} :
    IsLambdaChoosable G lam ↔
      ∀ (α : Type w) (L : V → Finset α), IsLambdaAssignment L lam → G.HasListColoring L := by
  constructor
  · intro hG α L hL
    classical
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨k, _, hk, _⟩ := lam.exists_tuple
    obtain ⟨X, hdisj, hunion, hinter⟩ := hL.exists_finset_pools hk
    let U : Finset α := Finset.univ.biUnion L
    let eU := U.equivFin
    let f : α → ℕ := fun a ↦ if ha : a ∈ U then (eU ⟨a, ha⟩).val else 0
    have hf_inj : Set.InjOn f (U : Set α) := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [f, ha, hb, ↓reduceDIte, Fin.val_inj] at hab
      exact Subtype.ext_iff.mp (eU.injective hab)
    have hL_sub : ∀ v, (L v : Set α) ⊆ (U : Set α) := by
      intro v a ha
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_coe.mp ha⟩)
    have hX_sub : ∀ i, (X i : Set α) ⊆ (U : Set α) := by
      intro i a ha
      have : a ∈ Finset.univ.biUnion X :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp ha⟩
      rwa [hunion, ← Finset.mem_coe] at this
    let L' : V → Finset ℕ := fun v ↦ (L v).image f
    let X' : Fin lam.numParts → Finset ℕ := fun i ↦ (X i).image f
    let L_part' : V → Fin lam.numParts → Finset ℕ := fun v i ↦ (L v ∩ X i).image f
    have hL' : IsLambdaAssignment L' lam := by
      refine IsLambdaAssignment.of_disjoint_finset_pools
        (X := X') (L_part := L_part') hk ?_ ?_ ?_ ?_
      · intro i j hij
        rw [Finset.disjoint_left]
        intro c hci hcj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hci
        obtain ⟨b, hb, hfab⟩ := Finset.mem_image.mp hcj
        have hab : a = b := hf_inj (hX_sub i ha) (hX_sub j hb) hfab.symm
        subst hab
        exact Finset.disjoint_left.mp (hdisj hij) ha hb
      · intro v i
        exact Finset.image_subset_image Finset.inter_subset_right
      · intro v i
        have hsub_vi : ((L v ∩ X i : Finset α) : Set α) ⊆ (U : Set α) := by
          rw [Finset.coe_inter]
          exact Set.inter_subset_left.trans (hL_sub v)
        rw [Finset.card_image_of_injOn (hf_inj.mono hsub_vi), hinter v i]
      · intro v
        have hv_eq : Finset.univ.biUnion (fun i ↦ L v ∩ X i) = L v := by
          rw [← Finset.inter_biUnion, hunion, Finset.inter_eq_left]
          intro a ha
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩
        ext c
        simp only [L', L_part', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [← hv_eq, Finset.mem_biUnion] at ha
          rcases ha with ⟨i, -, hai⟩
          exact ⟨i, a, hai, rfl⟩
        · rintro ⟨i, a, hai, rfl⟩
          exact ⟨a, Finset.mem_of_mem_inter_left hai, rfl⟩
    obtain ⟨C', hC'⟩ := hG L' hL'
    have hex : ∀ v, ∃ a ∈ L v, f a = C' v := by
      intro v
      simpa [L'] using hC' v
    choose g hg_mem hg_eq using hex
    refine ⟨SimpleGraph.Coloring.mk g ?_, hg_mem⟩
    intro u v hadj hguv
    apply C'.valid hadj
    rw [← hg_eq u, ← hg_eq v, hguv]
  · intro h L hL
    let e : ℕ ↪ ULift.{w} ℕ := ⟨ULift.up, ULift.up_injective⟩
    rw [← hasListColoring_map_iff e]
    exact h (ULift.{w} ℕ) (fun v ↦ (L v).map e) ((isLambdaAssignment_map_iff e).mpr hL)

/-- Graph isomorphism transfers $\lambda$-choosability. -/
theorem IsLambdaChoosable.of_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {lam : LambdaPartition} (e : G ≃g G') (hG : IsLambdaChoosable G lam) :
    IsLambdaChoosable G' lam := by
  intro L' hL'
  rcases hL' with ⟨hcard', k, X, hk, hdisj, hunion, hinter⟩
  let L : V → Finset ℕ := fun v ↦ L' (e v)
  have hL : IsLambdaAssignment L lam := by
    refine ⟨fun v ↦ hcard' (e v), k, X, hk, hdisj, ?_, fun v i ↦ hinter (e v) i⟩
    rw [hunion]
    ext a
    simp only [L, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨fun ⟨v', hv'⟩ ↦ ⟨e.symm v', by simpa using hv'⟩, fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩⟩
  obtain ⟨C, hC⟩ := hG L hL
  refine ⟨C.comp e.symm.toHom, fun v' ↦ ?_⟩
  simpa [L] using hC (e.symm v')

/-- Isomorphic simple graphs are $\lambda$-choosable for the exact same partitions $\lambda$. -/
theorem isLambdaChoosable_congr {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {lam : LambdaPartition} (e : G ≃g G') :
    IsLambdaChoosable G lam ↔ IsLambdaChoosable G' lam :=
  ⟨IsLambdaChoosable.of_iso e, IsLambdaChoosable.of_iso e.symm⟩

/-- Subgraph monotonicity of $\lambda$-choosability: if $G \le G'$ and $G'$ is $\lambda$-choosable,
then $G$ is $\lambda$-choosable. -/
theorem IsLambdaChoosable.mono {V : Type*} {G G' : SimpleGraph V} {lam : LambdaPartition}
    (hle : G ≤ G') (hG' : IsLambdaChoosable G' lam) : IsLambdaChoosable G lam := by
  intro L hL
  obtain ⟨C', hC'⟩ := hG' L hL
  exact ⟨SimpleGraph.Coloring.mk C' fun hadj ↦ C'.valid (hle hadj), hC'⟩

/-- Single-part $\lambda$-choosability $\{k\}$ matches canonical `SimpleGraph.IsChoosable`. -/
theorem isLambdaChoosable_singlePart_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsLambdaChoosable G (singlePart k hk) ↔ G.IsChoosable k := by
  rw [isChoosable_iff_forall_card_eq]
  constructor
  · intro hG L hL
    apply hG L
    refine IsLambdaAssignment.of_disjoint_pools
      (k := fun _ : Fin 1 ↦ k) (X := fun _ : Fin 1 ↦ Set.univ) ?_ ?_ ?_ ?_
    · simp
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
    · intro v a _
      exact Set.mem_iUnion.mpr ⟨0, trivial⟩
    · intro v _
      rw [Set.inter_univ, Set.ncard_coe_finset, hL v]
  · intro hG L hL
    apply hG L
    intro v
    simpa using hL.1 v

/-- Every $q$-colorable graph is $\lambda$-choosable for every partition $\lambda$ with
$q = \text{numParts}(\lambda)$ parts. -/
theorem isLambdaChoosable_of_colorable {V : Type*} {G : SimpleGraph V} {lam : LambdaPartition}
    (hcol : G.Colorable lam.numParts) : IsLambdaChoosable G lam := by
  obtain ⟨C₀⟩ := hcol
  intro L hL
  rcases hL with ⟨_, k, X, hk, hdisj, _, hinter⟩
  have hk_pos : ∀ i, 0 < k i := by
    intro i
    apply lam.parts_pos
    rw [← hk, Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hex : ∀ v, ∃ c ∈ L v, c ∈ X (C₀ v) := by
    intro v
    have hnc : 0 < ((L v : Set ℕ) ∩ X (C₀ v)).ncard := by
      rw [hinter v (C₀ v)]
      exact hk_pos (C₀ v)
    obtain ⟨c, hcL, hcX⟩ := Set.nonempty_of_ncard_ne_zero hnc.ne'
    exact ⟨c, Finset.mem_coe.mp hcL, hcX⟩
  choose f hf_mem hf_pool using hex
  refine ⟨SimpleGraph.Coloring.mk f ?_, hf_mem⟩
  intro u v hadj hfuv
  have hne : C₀ u ≠ C₀ v := C₀.valid hadj
  have hXuv := Set.disjoint_left.mp (hdisj hne) (hf_pool u)
  rw [hfuv] at hXuv
  exact hXuv (hf_pool v)

/-- For a finite graph $G$ and $q \ge 1$, $\{1 \star q\}$-choosability is equivalent to ordinary
$q$-colorability. -/
theorem isLambdaChoosable_equalParts_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (hq : 1 ≤ q) : IsLambdaChoosable G (equalParts 1 q le_rfl hq) ↔ G.Colorable q := by
  constructor
  · intro hG
    rw [isLambdaChoosable_iff_forall_type] at hG
    let L : V → Finset (Fin q) := fun _ ↦ Finset.univ
    have hL : IsLambdaAssignment L (equalParts 1 q le_rfl hq) := by
      refine IsLambdaAssignment.of_disjoint_finset_pools
        (k := fun _ : Fin q ↦ 1) (X := fun i : Fin q ↦ {i}) (L_part := fun _ i ↦ {i}) ?_ ?_ ?_ ?_ ?_
      · simp [List.ofFn_const, Multiset.coe_replicate]
      · intro i j hij
        simp [hij]
      · intro _ _
        exact Finset.Subset.refl _
      · intro _ _
        simp
      · intro _
        ext i
        simp [L]
    obtain ⟨C, _⟩ := hG (Fin q) L hL
    exact ⟨C⟩
  · intro hcol
    apply isLambdaChoosable_of_colorable
    simpa using hcol

/-- The complete graph $K_q$ on `Fin lam.numParts` is $\lambda$-choosable for every partition
$\lambda$ with $q$ parts. -/
theorem isLambdaChoosable_completeGraph_self (lam : LambdaPartition) :
    IsLambdaChoosable (⊤ : SimpleGraph (Fin lam.numParts)) lam := by
  apply isLambdaChoosable_of_colorable
  exact ⟨SimpleGraph.Coloring.mk id fun hadj ↦ hadj⟩

/-- The complete equipartite graph $T_q(n)$ (`completeEquipartiteGraph lam.numParts n`) is
$\lambda$-choosable for every partition $\lambda$ with $q$ parts and every $n$. -/
theorem isLambdaChoosable_completeEquipartiteGraph_self (lam : LambdaPartition) (n : ℕ) :
    IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph lam.numParts n) lam :=
  isLambdaChoosable_of_colorable SimpleGraph.completeEquipartiteGraph_colorable

/-- Monotonicity of equal-part choosability in the part size: if $k \le \ell$ and a finite graph
$G$ is $\{k \star q\}$-choosable, then $G$ is $\{\ell \star q\}$-choosable. -/
theorem isLambdaChoosable_equalParts_mono {V : Type*} [Finite V] {G : SimpleGraph V}
    {k ℓ q : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q) (hkℓ : k ≤ ℓ)
    (hG : IsLambdaChoosable G (equalParts k q hk hq)) :
    IsLambdaChoosable G (equalParts ℓ q hℓ hq) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro L hL
  let k_ℓ : Fin (equalParts ℓ q hℓ hq).numParts → ℕ := fun _ ↦ ℓ
  have hrep_ℓ : (List.ofFn k_ℓ : Multiset ℕ) = (equalParts ℓ q hℓ hq).parts := by
    simp [k_ℓ, List.ofFn_const, Multiset.coe_replicate]
  obtain ⟨X, hdisj, _, hinter⟩ := hL.exists_finset_pools hrep_ℓ
  have hex_sub : ∀ v i, ∃ S : Finset ℕ, S ⊆ L v ∩ X i ∧ S.card = k := by
    intro v i
    apply Finset.exists_subset_card_eq
    rw [hinter v i]
    exact hkℓ
  choose L_part hL_part_sub hL_part_card using hex_sub
  let L' : V → Finset ℕ := fun v ↦ Finset.univ.biUnion (L_part v)
  have hL'_sub : ∀ v, L' v ⊆ L v := by
    intro v c hc
    obtain ⟨i, -, hci⟩ := Finset.mem_biUnion.mp hc
    exact (hL_part_sub v i hci |> Finset.mem_inter.mp).1
  have hL' : IsLambdaAssignment L' (equalParts k q hk hq) := by
    refine IsLambdaAssignment.of_disjoint_finset_pools
      (k := fun _ : Fin (equalParts ℓ q hℓ hq).numParts ↦ k)
      (X := X) (L_part := L_part) ?_ hdisj ?_ hL_part_card (fun _ ↦ rfl)
    · simp [List.ofFn_const, Multiset.coe_replicate]
    · intro v i
      exact (hL_part_sub v i).trans Finset.inter_subset_right
  obtain ⟨C, hC⟩ := hG L' hL'
  exact ⟨C, fun v ↦ hL'_sub v (hC v)⟩

/-! ### Greedy choosability bound and $q$-partition choice number -/

/-- Every finite graph `G` with `Fintype.card V ≤ lam.size` is $\lambda$-choosable, by canonical
`SimpleGraph.isChoosable_nat_card`. -/
theorem isLambdaChoosable_of_card_le_size {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : LambdaPartition} (h : Fintype.card V ≤ lam.size) : IsLambdaChoosable G lam := by
  intro L hL
  refine hasListColoring_iff_isListColorable.mpr (G.isChoosable_nat_card L fun v ↦ ?_)
  rw [Nat.card_eq_fintype_card, hL.1 v]
  exact h

/-- Every finite graph `G` is `{(max (Fintype.card V) 1) ⋆ q}`-choosable for every `q ≥ 1`. -/
theorem isLambdaChoosable_equalParts_max_card_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) :
    IsLambdaChoosable G (equalParts (max (Fintype.card V) 1) q (le_max_right _ _) hq) := by
  apply isLambdaChoosable_of_card_le_size
  rw [size_equalParts]
  calc
    Fintype.card V ≤ 1 * max (Fintype.card V) 1 := by simp
    _ ≤ q * max (Fintype.card V) 1 := Nat.mul_le_mul_right _ hq

/-- A nonempty graph cannot be `0`-choosable. -/
theorem not_isChoosable_zero_of_nonempty {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ G.IsChoosable 0 := by
  intro h0
  obtain ⟨c, hc, -⟩ := h0 (fun _ ↦ ∅) fun _ ↦ le_rfl
  exact Finset.notMem_empty _ (hc (Classical.arbitrary V))

/-- Every nonempty finite simple graph satisfies `1 ≤ G.listChromaticNumber`. -/
theorem one_le_listChromaticNumber_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.listChromaticNumber := by
  by_contra! h0
  have hzero : G.listChromaticNumber = 0 := Nat.lt_one_iff.mp h0
  have hc0 := G.isChoosable_listChromaticNumber
  rw [hzero] at hc0
  exact not_isChoosable_zero_of_nonempty G hc0

/-- The $q$-partition choice number $\mathrm{ch}^{(q)}(G)$ of a finite simple graph `G`: for
$q \ge 1$, the least positive integer $k \ge 1$ such that `G` is $\{k \star q\}$-choosable
(and `0` if $q = 0$). -/
noncomputable def partitionChoiceNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) : ℕ :=
  if hq : 1 ≤ q then
    sInf {k : ℕ | ∃ hk : 1 ≤ k, k ≤ max (Fintype.card V) 1 ∧
      IsLambdaChoosable G (equalParts k q hk hq)}
  else 0

theorem partitionChoiceNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    partitionChoiceNumber G q =
      if hq : 1 ≤ q then
        sInf {k : ℕ | ∃ hk : 1 ≤ k, IsLambdaChoosable G (equalParts k q hk hq)}
      else 0 := by
  unfold partitionChoiceNumber
  split_ifs with hq
  · let S₁ : Set ℕ := {k : ℕ | ∃ hk : 1 ≤ k, k ≤ max (Fintype.card V) 1 ∧
        IsLambdaChoosable G (equalParts k q hk hq)}
    let S₂ : Set ℕ := {k : ℕ | ∃ hk : 1 ≤ k, IsLambdaChoosable G (equalParts k q hk hq)}
    have hM : ∃ hm : 1 ≤ max (Fintype.card V) 1,
        IsLambdaChoosable G (equalParts (max (Fintype.card V) 1) q hm hq) :=
      ⟨le_max_right _ _, isLambdaChoosable_equalParts_max_card_one G hq⟩
    change sInf S₁ = sInf S₂
    apply le_antisymm
    · exact le_csInf ⟨_, hM⟩ fun k ⟨hk, hG⟩ ↦ by
        rcases le_total k (max (Fintype.card V) 1) with hle | hge
        · exact csInf_le (s := S₁) ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨hk, hle, hG⟩
        · obtain ⟨hm, hmG⟩ := hM
          exact (csInf_le (s := S₁) ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨hm, le_rfl, hmG⟩).trans hge
    · obtain ⟨hm, hmG⟩ := hM
      exact le_csInf ⟨_, hm, le_rfl, hmG⟩ fun k ⟨hk, _, hG⟩ ↦
        csInf_le (s := S₂) ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨hk, hG⟩
  · rfl

private theorem partitionChoiceNumber_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ hk : 1 ≤ partitionChoiceNumber G q,
      IsLambdaChoosable G (equalParts (partitionChoiceNumber G q) q hk hq) := by
  rw [partitionChoiceNumber_def]
  split_ifs
  exact Nat.sInf_mem (s := {k : ℕ | ∃ hk : 1 ≤ k, IsLambdaChoosable G (equalParts k q hk hq)})
    ⟨max (Fintype.card V) 1, le_max_right _ _, isLambdaChoosable_equalParts_max_card_one G hq⟩

theorem one_le_partitionChoiceNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) : 1 ≤ partitionChoiceNumber G q :=
  (partitionChoiceNumber_mem G hq).1

theorem isLambdaChoosable_partitionChoiceNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) :
    IsLambdaChoosable G
      (equalParts (partitionChoiceNumber G q) q (one_le_partitionChoiceNumber G hq) hq) :=
  (partitionChoiceNumber_mem G hq).2

theorem partitionChoiceNumber_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    partitionChoiceNumber G q ≤ k ↔ IsLambdaChoosable G (equalParts k q hk hq) := by
  constructor
  · intro hle
    exact isLambdaChoosable_equalParts_mono (one_le_partitionChoiceNumber G hq) hk hq hle
      (isLambdaChoosable_partitionChoiceNumber G hq)
  · intro hG
    rw [partitionChoiceNumber_def]
    split_ifs
    exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨hk, hG⟩

theorem lt_partitionChoiceNumber_iff_not_isLambdaChoosable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    k < partitionChoiceNumber G q ↔ ¬ IsLambdaChoosable G (equalParts k q hk hq) := by
  rw [← not_le, partitionChoiceNumber_le_iff hk hq]

theorem partitionChoiceNumber_congr {V V' : Type*} [Fintype V] [Fintype V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (q : ℕ) :
    partitionChoiceNumber G q = partitionChoiceNumber G' q := by
  simp only [partitionChoiceNumber_def]
  split_ifs with hq
  · congr 1
    ext k
    exact exists_congr fun _ ↦ isLambdaChoosable_congr e
  · rfl

/-- On every nonempty finite simple graph `G`, `partitionChoiceNumber G 1` equals canonical
`G.listChromaticNumber`. -/
@[simp]
theorem partitionChoiceNumber_one_eq_listChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : partitionChoiceNumber G 1 = G.listChromaticNumber := by
  apply le_antisymm
  · rw [partitionChoiceNumber_le_iff (one_le_listChromaticNumber_of_nonempty G) le_rfl,
      equalParts_one_right, isLambdaChoosable_singlePart_iff]
    exact G.isChoosable_listChromaticNumber
  · rw [G.listChromaticNumber_le_iff]
    rw [← isLambdaChoosable_singlePart_iff (one_le_partitionChoiceNumber G le_rfl),
      ← equalParts_one_right]
    exact isLambdaChoosable_partitionChoiceNumber G le_rfl

theorem partitionChoiceNumber_eq_one_iff_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (hq : 1 ≤ q) :
    partitionChoiceNumber G q = 1 ↔ G.Colorable q := by
  have hge : 1 ≤ partitionChoiceNumber G q := one_le_partitionChoiceNumber G hq
  rw [← isLambdaChoosable_equalParts_one_iff hq, ← partitionChoiceNumber_le_iff le_rfl hq]
  omega

/-! ### Minimum $t$-codegree $\delta_t(G)$ and codegree threshold $f(\lambda)$ -/

/-- The cardinality of `G.commonNeighborsFinset S` equals `(G.commonNeighborsOf (S : Set V)).ncard`
for any `DecidableRel G.Adj` instance. -/
theorem card_commonNeighborsFinset_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (G.commonNeighborsFinset S).card = (G.commonNeighborsOf (S : Set V)).ncard := by
  rw [← Set.ncard_coe_finset, G.coe_commonNeighborsFinset]

/-- No vertex of `S` belongs to `G.commonNeighborsOf S` (since `G` is loopless). -/
theorem notMem_commonNeighborsOf_of_mem {V : Type*} {G : SimpleGraph V}
    {S : Set V} {v : V} (hv : v ∈ S) : v ∉ G.commonNeighborsOf S := by
  rw [SimpleGraph.mem_commonNeighborsOf]
  intro hall
  exact G.ne_of_adj (hall v hv) rfl

/-- The minimum $t$-codegree $\delta_t(G) = \min \{ |N_G(S)| : S \subseteq V,\ |S| = t \}$ of a
finite simple graph `G` (taking value `0` via `sInf ∅ = 0` when $t > |V|$), built over canonical
`SimpleGraph.commonNeighborsFinset`. -/
noncomputable def minCodegree {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℕ := by
  classical
  exact sInf ((fun S : Finset V ↦ (G.commonNeighborsFinset S).card) ''
    {S : Finset V | S.card = t})

theorem minCodegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    minCodegree G t =
      sInf ((fun S : Finset V ↦ (G.commonNeighborsOf (S : Set V)).ncard) ''
        {S : Finset V | S.card = t}) := by
  classical
  unfold minCodegree
  simp_rw [← card_commonNeighborsFinset_eq_ncard]

theorem minCodegree_le_ncard_commonNeighborsOf {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {t : ℕ} (hS : S.card = t) :
    minCodegree G t ≤ (G.commonNeighborsOf (S : Set V)).ncard := by
  rw [minCodegree_def]
  exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨S, hS, rfl⟩

theorem minCodegree_le_card_commonNeighborsFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {t : ℕ} (hS : S.card = t) :
    minCodegree G t ≤ (G.commonNeighborsFinset S).card := by
  rw [card_commonNeighborsFinset_eq_ncard]
  exact minCodegree_le_ncard_commonNeighborsOf hS

theorem exists_card_eq_and_ncard_commonNeighborsOf_eq_minCodegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (ht : t ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = t ∧ (G.commonNeighborsOf (S : Set V)).ncard = minCodegree G t := by
  have hsub : ∃ S ⊆ (Finset.univ : Finset V), S.card = t :=
    Finset.exists_subset_card_eq (by simpa using ht)
  obtain ⟨S₀, -, hS₀⟩ := hsub
  have hne :
      ((fun S : Finset V ↦ (G.commonNeighborsOf (S : Set V)).ncard) ''
        {S : Finset V | S.card = t}).Nonempty :=
    ⟨(G.commonNeighborsOf (S₀ : Set V)).ncard, S₀, hS₀, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, by rw [minCodegree_def]; exact hcard⟩

theorem le_minCodegree_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t d : ℕ} (ht : t ≤ Fintype.card V) :
    d ≤ minCodegree G t ↔ ∀ S : Finset V, S.card = t → d ≤ (G.commonNeighborsFinset S).card := by
  constructor
  · intro hd S hS
    exact hd.trans (minCodegree_le_card_commonNeighborsFinset hS)
  · intro hall
    obtain ⟨S, hS, hcard⟩ := exists_card_eq_and_ncard_commonNeighborsOf_eq_minCodegree G ht
    rw [← hcard, ← card_commonNeighborsFinset_eq_ncard]
    exact hall S hS

theorem minCodegree_eq_zero_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (ht : Fintype.card V < t) : minCodegree G t = 0 := by
  have hemp : {S : Finset V | S.card = t} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hS
    have hle : S.card ≤ Fintype.card V := S.card_le_univ
    omega
  simp [minCodegree_def, hemp]

theorem minCodegree_self_card_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (ht : Fintype.card V = t) : minCodegree G t = 0 := by
  have huniv : (Finset.univ : Finset V).card = t := by simpa using ht
  have hle := minCodegree_le_ncard_commonNeighborsOf (G := G) huniv
  have hemp : G.commonNeighborsOf ((Finset.univ : Finset V) : Set V) = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    exact notMem_commonNeighborsOf_of_mem (Finset.mem_univ u)
  rw [hemp, Set.ncard_empty] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem lt_card_of_one_le_minCodegree {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (hd : 1 ≤ minCodegree G t) : t < Fintype.card V := by
  by_contra! hle
  rcases hle.eq_or_lt with h_eq | h_lt
  · have hz := minCodegree_self_card_eq_zero G h_eq
    omega
  · have hz := minCodegree_eq_zero_of_card_lt G h_lt
    omega

theorem minCodegree_le_card_commonNeighborsFinset_of_card_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {t : ℕ}
    (ht : t ≤ Fintype.card V) (hS : S.card ≤ t) :
    minCodegree G t ≤ (G.commonNeighborsFinset S).card := by
  obtain ⟨T, hST, -, hT⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using ht)
  rw [card_commonNeighborsFinset_eq_ncard]
  exact (minCodegree_le_ncard_commonNeighborsOf hT).trans
    (Set.ncard_le_ncard (SimpleGraph.commonNeighborsOf_anti (Finset.coe_subset.mpr hST)))

theorem minCodegree_one_eq_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minCodegree G 1 = G.minDegree := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsng : ∀ v : V, G.commonNeighborsFinset {v} = G.neighborFinset v := fun v ↦ by
    ext u; simp
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, ← SimpleGraph.card_neighborFinset_eq_degree, ← hsng]
    exact minCodegree_le_card_commonNeighborsFinset (Finset.card_singleton v)
  · rw [le_minCodegree_iff h1]
    intro S hS
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
    rw [hsng, SimpleGraph.card_neighborFinset_eq_degree]
    exact G.minDegree_le_degree v

theorem minCodegree_congr {V V' : Type*} [Fintype V] [Fintype V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (t : ℕ) :
    minCodegree G t = minCodegree G' t := by
  let f : V ≃ V' := e.toEquiv
  have hcomm : ∀ S : Finset V,
      (G'.commonNeighborsOf ((S.map f.toEmbedding : Finset V') : Set V')).ncard =
        (G.commonNeighborsOf (S : Set V)).ncard := fun S ↦ by
    rw [Finset.coe_map, Equiv.coe_toEmbedding,
      show (f '' (S : Set V)) = (e '' (S : Set V)) from rfl,
      PaperLib.SimpleGraph.Iso.commonNeighborsOf_image e (S : Set V),
      Set.ncard_image_of_injective _ e.injective]
  rw [minCodegree_def, minCodegree_def]
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map f.toEmbedding, by simp [hS], hcomm S⟩
  · rintro ⟨S', hS', rfl⟩
    let S : Finset V := S'.map f.symm.toEmbedding
    have hmap : S.map f.toEmbedding = S' := by
      ext v'
      simp [S]
    refine ⟨S, by simp [S, hS'], ?_⟩
    rw [← hcomm S, hmap]

@[simp]
theorem minCodegree_completeGraph_self (q : ℕ) :
    minCodegree (⊤ : SimpleGraph (Fin q)) q = 0 :=
  minCodegree_self_card_eq_zero _ (Fintype.card_fin q)

theorem minCodegree_completeEquipartiteGraph {r n p : ℕ} (hpr : p ≤ r) (hn : 1 ≤ n) :
    minCodegree (SimpleGraph.completeEquipartiteGraph r n) p = (r - p) * n := by
  classical
  have hp_card : p ≤ Fintype.card (Fin r × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ r * n := Nat.mul_le_mul hpr hn
  have hcommon_eq : ∀ S : Finset (Fin r × Fin n),
      (SimpleGraph.completeEquipartiteGraph r n).commonNeighborsFinset S =
        (S.image Prod.fst)ᶜ ×ˢ Finset.univ := by
    intro S
    ext ⟨i, j⟩
    simp only [SimpleGraph.mem_commonNeighborsFinset, SimpleGraph.completeEquipartiteGraph_adj,
      Finset.mem_product, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, and_true,
      not_exists, not_and]
  apply le_antisymm
  · let emb : Fin r ↪ Fin r × Fin n :=
      ⟨fun i ↦ (i, ⟨0, hn⟩), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let S₀ : Finset (Fin r × Fin n) :=
      (Finset.univ.filter (fun i : Fin r ↦ i.val < p)).map emb
    have hfilter_card : (Finset.univ.filter (fun i : Fin r ↦ i.val < p)).card = p := by
      rw [Fin.card_filter_val_lt, min_eq_right hpr]
    have hS₀_card : S₀.card = p := by
      rw [Finset.card_map, hfilter_card]
    have hS₀_fst : S₀.image Prod.fst = Finset.univ.filter (fun i : Fin r ↦ i.val < p) := by
      ext i
      simp only [S₀, emb, Finset.mem_image, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ha
      · intro hi
        exact ⟨(i, ⟨0, hn⟩), ⟨i, hi, rfl⟩, rfl⟩
    calc
      minCodegree (SimpleGraph.completeEquipartiteGraph r n) p
        ≤ ((SimpleGraph.completeEquipartiteGraph r n).commonNeighborsFinset S₀).card :=
          minCodegree_le_card_commonNeighborsFinset hS₀_card
      _ = ((S₀.image Prod.fst)ᶜ ×ˢ (Finset.univ : Finset (Fin n))).card := by
          rw [hcommon_eq]
      _ = (r - p) * n := by
          rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, Finset.card_fin,
            hS₀_fst, hfilter_card]
  · rw [le_minCodegree_iff hp_card]
    intro S hS
    rw [hcommon_eq, Finset.card_product, Finset.card_compl, Fintype.card_fin, Finset.card_fin]
    have himg : (S.image Prod.fst).card ≤ p := hS ▸ Finset.card_image_le
    exact Nat.mul_le_mul_right n (Nat.sub_le_sub_left himg r)

/-- The codegree threshold $f(\lambda) \in \mathbb{N}_\infty$: the least $d \in \mathbb{N}$ such
that every finite simple graph $G$ on at least $q = \mathrm{numParts}(\lambda)$ vertices with
$\delta_q(G) \ge d$ is not $\lambda$-choosable, or $\top$ if no such $d$ exists. -/
noncomputable def codegreeThreshold (lam : LambdaPartition) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ d : ℕ, x = d ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      lam.numParts ≤ Fintype.card V → d ≤ minCodegree G lam.numParts → ¬ IsLambdaChoosable G lam}

theorem codegreeThreshold_def (lam : LambdaPartition) :
    codegreeThreshold lam =
      sInf {x : ℕ∞ | ∃ d : ℕ, x = d ∧
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          lam.numParts ≤ Fintype.card V → d ≤ minCodegree G lam.numParts →
            ¬ IsLambdaChoosable G lam} := by
  unfold codegreeThreshold; rfl

/-- Universe-polymorphic characterization of `codegreeThreshold lam ≤ (d : ℕ∞)`: every finite
simple graph `G : SimpleGraph V` (in any universe `u`) with `lam.numParts ≤ Fintype.card V` and
`d ≤ minCodegree G lam.numParts` fails to be $\lambda$-choosable. -/
theorem codegreeThreshold_le_coe_iff {lam : LambdaPartition} {d : ℕ} :
    codegreeThreshold lam ≤ (d : ℕ∞) ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        lam.numParts ≤ Fintype.card V → d ≤ minCodegree G lam.numParts →
          ¬ IsLambdaChoosable G lam := by
  constructor
  · intro hle V _ G hcard hd
    let P : ℕ → Prop := fun d' ↦
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
        lam.numParts ≤ Fintype.card W → d' ≤ minCodegree H lam.numParts →
          ¬ IsLambdaChoosable H lam
    have hset : {x : ℕ∞ | ∃ d' : ℕ, x = d' ∧ P d'} = (Nat.cast : ℕ → ℕ∞) '' {d' : ℕ | P d'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨d', hx, hd'⟩ ↦ ⟨d', hd', hx.symm⟩, fun ⟨d', hd', hx⟩ ↦ ⟨d', hx.symm, hd'⟩⟩
    have hnot_top : sInf ((Nat.cast : ℕ → ℕ∞) '' {d' : ℕ | P d'}) ≠ ⊤ := by
      rw [← hset, ← codegreeThreshold_def]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle
    have hne : {d' : ℕ | P d'}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.image_empty, sInf_empty] at hnot_top
      exact hnot_top rfl
    let d₀ : ℕ := sInf {d' : ℕ | P d'}
    have hd₀_prop : P d₀ := Nat.sInf_mem hne
    have hd₀_le_thr : (d₀ : ℕ∞) ≤ codegreeThreshold lam := by
      rw [codegreeThreshold_def, hset]
      refine le_sInf ?_
      rintro _ ⟨d', hd', rfl⟩
      exact Nat.cast_le.mpr (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hd')
    have hd₀_le : d₀ ≤ d := Nat.cast_le.mp (hd₀_le_thr.trans hle)
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G ≃g G₀ :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
          simp }
    have hnot₀ : ¬ IsLambdaChoosable G₀ lam := by
      apply hd₀_prop (Fin (Fintype.card V)) G₀
      · simpa using hcard
      · rw [← minCodegree_congr iso]
        exact hd₀_le.trans hd
    exact fun hG ↦ hnot₀ ((isLambdaChoosable_congr iso).mp hG)
  · intro hall
    rw [codegreeThreshold_def]
    apply sInf_le
    refine ⟨d, rfl, fun W _ H hcard hd ↦ ?_⟩
    let e : W ≃ ULift.{u} W := Equiv.ulift.symm
    let H' : SimpleGraph (ULift.{u} W) := H.comap ULift.down
    let iso : H ≃g H' :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hnot' : ¬ IsLambdaChoosable H' lam := by
      apply hall H'
      · simpa using hcard
      · rw [← minCodegree_congr iso]
        exact hd
    exact fun hH ↦ hnot' ((isLambdaChoosable_congr iso).mp hH)

theorem not_isLambdaChoosable_of_codegreeThreshold_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {lam : LambdaPartition} {d : ℕ}
    (hthr : codegreeThreshold lam ≤ (d : ℕ∞))
    (hcard : lam.numParts ≤ Fintype.card V)
    (hd : d ≤ minCodegree G lam.numParts) :
    ¬ IsLambdaChoosable G lam :=
  (codegreeThreshold_le_coe_iff.mp hthr) G hcard hd

/-- Lower-bound transfer: if there exists a finite $\lambda$-choosable graph $G$ on at least
$q = \mathrm{numParts}(\lambda)$ vertices with $\delta_q(G) \ge d$, then
$d + 1 \le f(\lambda)$. -/
theorem coe_add_one_le_codegreeThreshold_of_isLambdaChoosable {V : Type u} [Fintype V]
    {G : SimpleGraph V} {lam : LambdaPartition} {d : ℕ}
    (hcard : lam.numParts ≤ Fintype.card V)
    (hd : d ≤ minCodegree G lam.numParts)
    (hchoos : IsLambdaChoosable G lam) :
    ((d + 1 : ℕ) : ℕ∞) ≤ codegreeThreshold lam := by
  by_contra! hlt
  have hle : codegreeThreshold lam ≤ (d : ℕ∞) := Order.le_of_lt_add_one (by simpa using hlt)
  exact not_isLambdaChoosable_of_codegreeThreshold_le hle hcard hd hchoos

/-- Every partition $\lambda$ satisfies $1 \le f(\lambda)$, witnessed by the complete graph $K_q$
on `Fin lam.numParts`, which is $\lambda$-choosable and has $\delta_q(K_q) = 0$. -/
theorem one_le_codegreeThreshold (lam : LambdaPartition) :
    (1 : ℕ∞) ≤ codegreeThreshold lam := by
  simpa using coe_add_one_le_codegreeThreshold_of_isLambdaChoosable
    (G := (⊤ : SimpleGraph (Fin lam.numParts))) (lam := lam) (d := 0)
    (by simp) (Nat.zero_le _) (isLambdaChoosable_completeGraph_self lam)

end Papers.arxiv_2608_16740
