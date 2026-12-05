module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499, https://arxiv.org/abs/2606.01499. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.InductiveDimension.Classes
public import Papers.arxiv_2606_01499.Recurrence

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Stretched Suspension Construction: Base Definitions and Homeomorphism

This module defines the discrete $N$-fold suspension, clopen partitions at non-isolated points
of zero-dimensional compact metrizable spaces, the stretched suspension space
$sX \subseteq X \times \mathbb{Z}^*$, the reflection $T(x, i) = (x, -i)$, and the stretched
suspension homeomorphism $sf : sX \simeqₜ sX$ from Section 3 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499`).

## Main declarations

- `discreteSuspensionHomeo`: discrete $N$-fold suspension homeomorphism $f_N$ on
  $X \times \{1, \dots, N\}$ for $N \ge 1$.
- `ClopenPartition`, `ClopenPartition.restrict`, `exists_clopenPartition`,
  `exists_clopenPartition_of_countable`: clopen partitions $\{D_k\}$ of $X \setminus \{e\}$ with
  $\limsup_k D_k = \{e\}$, restriction to subsets, and existence.
- `stretchedSet`, `isClosed_stretchedSet`, `StretchedSpace`, `stretchedBase`, `stretchedProj`,
  `zStarNeg`, `stretchedFlip`, `stretchedFlipOn`: stretched suspension space $sX$, projection
  $\pi : sX \to X$, and reflection $T : sX \simeqₜ sX$.
- `stretchedHomeo`: stretched suspension homeomorphism $sf : sX \simeqₜ sX$ and its single-step
  evaluation lemmas.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026_rev.tex`:

- `eq2.01`: `discreteSuspensionHomeo`.
- Clopen partition construction: `ClopenPartition`, `exists_clopenPartition`,
  `exists_clopenPartition_of_countable`.
- `eq2.02`–`eq2.04`: `stretchedSet`, `isClosed_stretchedSet`, `StretchedSpace`, `stretchedBase`,
  `stretchedProj`, `stretchedFlip`, `stretchedFlipOn`, `stretchedHomeo`.

## Formalization notes

None in this base construction; see `Papers/arxiv-2606.01499/StretchedSuspension.lean` and
`README.md#formalization-notes` for `eq2.05`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Function
open scoped Topology OnePoint Uniformity

section DiscreteSuspension

private lemma continuous_prod_of_discrete_snd {X ι Y : Type*} [TopologicalSpace X]
    [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace Y] {g : X × ι → Y}
    (hg : ∀ i : ι, Continuous (fun x ↦ g (x, i))) : Continuous g := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, i⟩
  simp only [ContinuousAt, nhds_prod_eq, nhds_discrete]
  rw [Filter.prod_pure]
  exact (hg i).continuousAt

/-- Discrete $N$-fold suspension homeomorphism $f_N$ on $X \times \{1, \dots, N\}$ for
$1 \le N$, defined by $f_N(x, i) = (x, i + 1)$ for $i < N$ and $f_N(x, N) = (f(x), 1)$. -/
def discreteSuspensionHomeo {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) : (X × {i : ℕ // 1 ≤ i ∧ i ≤ N}) ≃ₜ (X × {i : ℕ // 1 ≤ i ∧ i ≤ N}) where
  toFun p :=
    if h : p.2.1 < N then (p.1, ⟨p.2.1 + 1, by omega, h⟩) else (f p.1, ⟨1, le_rfl, hN⟩)
  invFun p :=
    if h : 1 < p.2.1 then (p.1, ⟨p.2.1 - 1, by omega, by have := p.2.2.2; omega⟩)
    else (f.symm p.1, ⟨N, hN, le_rfl⟩)
  left_inv p := by
    rcases p with ⟨x, ⟨i, hi1, hiN⟩⟩
    dsimp only
    by_cases h : i < N
    · rw [dite_eq_left h]
      dsimp only
      have hgt : 1 < i + 1 := by omega
      rw [dite_eq_left hgt]
      ext <;> simp
    · rw [dite_eq_right h]
      dsimp only
      have hngt : ¬ (1 < 1) := by omega
      rw [dite_eq_right hngt]
      have hiN_eq : i = N := by omega
      subst hiN_eq
      ext <;> simp
  right_inv p := by
    rcases p with ⟨x, ⟨i, hi1, hiN⟩⟩
    dsimp only
    by_cases h : 1 < i
    · rw [dite_eq_left h]
      dsimp only
      have hlt : i - 1 < N := by omega
      rw [dite_eq_left hlt]
      ext
      · rfl
      · dsimp; omega
    · rw [dite_eq_right h]
      dsimp only
      have hnlt : ¬ (N < N) := by omega
      rw [dite_eq_right hnlt]
      have hi1_eq : i = 1 := by omega
      subst hi1_eq
      ext <;> simp
  continuous_toFun := by
    refine continuous_prod_of_discrete_snd fun ⟨i, hi1, hiN⟩ ↦ ?_
    dsimp only
    by_cases h : i < N
    · simp only [dite_eq_left h]
      fun_prop
    · simp only [dite_eq_right h]
      fun_prop
  continuous_invFun := by
    refine continuous_prod_of_discrete_snd fun ⟨i, hi1, hiN⟩ ↦ ?_
    dsimp only
    by_cases h : 1 < i
    · simp only [dite_eq_left h]
      fun_prop
    · simp only [dite_eq_right h]
      fun_prop

/-- Definitional unfolding of `discreteSuspensionHomeo`. -/
lemma discreteSuspensionHomeo_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) (p : X × {i : ℕ // 1 ≤ i ∧ i ≤ N}) :
    discreteSuspensionHomeo f hN p =
      if h : p.2.1 < N then (p.1, ⟨p.2.1 + 1, by omega, h⟩) else (f p.1, ⟨1, le_rfl, hN⟩) :=
  rfl

/-- Evaluation of `discreteSuspensionHomeo` when $i < N$. -/
@[simp]
lemma discreteSuspensionHomeo_apply_lt {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) (x : X) (i : {i : ℕ // 1 ≤ i ∧ i ≤ N}) (h : i.1 < N) :
    discreteSuspensionHomeo f hN (x, i) = (x, ⟨i.1 + 1, by omega, h⟩) :=
  dite_eq_left h

/-- Evaluation of `discreteSuspensionHomeo` at $i = N$. -/
@[simp]
lemma discreteSuspensionHomeo_apply_eq {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) (x : X) (i : {i : ℕ // 1 ≤ i ∧ i ≤ N}) (h : i.1 = N) :
    discreteSuspensionHomeo f hN (x, i) = (f x, ⟨1, le_rfl, hN⟩) := by
  dsimp only [discreteSuspensionHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  exact dite_eq_right (by omega)

/-- Evaluation of `(discreteSuspensionHomeo f hN).symm` when $1 < i$. -/
@[simp]
lemma discreteSuspensionHomeo_symm_apply_gt {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) (x : X) (i : {i : ℕ // 1 ≤ i ∧ i ≤ N}) (h : 1 < i.1) :
    (discreteSuspensionHomeo f hN).symm (x, i) =
      (x, ⟨i.1 - 1, by have := i.2.1; omega, by have := i.2.2; omega⟩) := by
  have hlt : 1 < (x, i).2.1 := h
  exact dite_eq_left hlt

/-- Evaluation of `(discreteSuspensionHomeo f hN).symm` at $i = 1$. -/
@[simp]
lemma discreteSuspensionHomeo_symm_apply_one {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {N : ℕ}
    (hN : 1 ≤ N) (x : X) (i : {i : ℕ // 1 ≤ i ∧ i ≤ N}) (h : i.1 = 1) :
    (discreteSuspensionHomeo f hN).symm (x, i) = (f.symm x, ⟨N, hN, le_rfl⟩) := by
  have hnlt : ¬ (1 < (x, i).2.1) := by dsimp; omega
  exact dite_eq_right hnlt

end DiscreteSuspension

section ClopenPartitionSection

/-- A countable clopen partition $(D_k)_{k \in \mathbb{N}}$ of $X \setminus \{e\}$ whose
topological $\limsup$ equals $\{e\}$. -/
@[ext]
structure ClopenPartition {X : Type*} [TopologicalSpace X] (e : X) where
  /-- The $k$-th clopen piece of $X \setminus \{e\}$. -/
  piece : ℕ → Set X
  /-- Each piece is clopen in $X$. -/
  isClopen_piece : ∀ k, IsClopen (piece k)
  /-- Distinct pieces are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on piece)
  /-- The pieces cover $X \setminus \{e\}$. -/
  iUnion_eq : (⋃ k, piece k) = {e}ᶜ
  /-- The topological $\limsup$ of the pieces equals $\{e\}$. -/
  limsup_eq : (⋂ N : ℕ, closure (⋃ k ≥ N, piece k)) = {e}

namespace ClopenPartition

variable {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)

/-- The basepoint $e$ does not belong to any piece of `P`. -/
lemma notMem_piece (k : ℕ) : e ∉ P.piece k := by
  intro he
  have hmem : e ∈ ⋃ m, P.piece m := mem_iUnion.mpr ⟨k, he⟩
  rw [P.iUnion_eq, mem_compl_iff, mem_singleton_iff] at hmem
  exact hmem rfl

/-- Any element of `P.piece k` is distinct from the basepoint $e$. -/
lemma ne_of_mem_piece {k : ℕ} {x : X} (hx : x ∈ P.piece k) : x ≠ e := by
  rintro rfl
  exact P.notMem_piece k hx

/-- Membership in `P.piece k` uniquely determines the index $k$. -/
lemma eq_of_mem_piece {j k : ℕ} {x : X} (hj : x ∈ P.piece j) (hk : x ∈ P.piece k) : j = k := by
  by_contra hne
  exact (P.pairwise_disjoint hne).notMem_of_mem_left hj hk

/-- Every point $x \neq e$ belongs to some piece `P.piece k`. -/
lemma exists_piece_of_ne {x : X} (hx : x ≠ e) : ∃ k : ℕ, x ∈ P.piece k := by
  have hmem : x ∈ ⋃ k, P.piece k := P.iUnion_eq.symm ▸ hx
  exact mem_iUnion.mp hmem

/-- The $N$-th tail neighborhood $\{e\} \cup \bigcup_{k \ge N} D_k$, defined as the complement
of the first $N$ pieces. -/
def tail (N : ℕ) : Set X :=
  (⋃ k ∈ Finset.range N, P.piece k)ᶜ

/-- Definitional unfolding of `ClopenPartition.tail`. -/
lemma tail_def (N : ℕ) : P.tail N = (⋃ k ∈ Finset.range N, P.piece k)ᶜ :=
  rfl

/-- Explicit union formula `P.tail N = {e} ∪ ⋃ k ≥ N, P.piece k`. -/
theorem tail_eq (N : ℕ) : P.tail N = {e} ∪ ⋃ k ≥ N, P.piece k := by
  ext x
  simp only [tail_def, mem_compl_iff, mem_iUnion, Finset.mem_range, exists_prop, not_exists,
    not_and, mem_union, mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxe : x = e
    · exact Or.inl hxe
    · rcases P.exists_piece_of_ne hxe with ⟨k, hxk⟩
      refine Or.inr ⟨k, ?_, hxk⟩
      by_contra hlt
      exact hx k (Nat.lt_of_not_le hlt) hxk
  · rintro (rfl | ⟨k, hkN, hxk⟩) j hj hxj
    · exact P.notMem_piece j hxj
    · have hjk : j = k := P.eq_of_mem_piece hxj hxk
      omega

/-- Each tail set `P.tail N` is clopen in $X$. -/
theorem isClopen_tail (N : ℕ) : IsClopen (P.tail N) :=
  (Finset.finite_toSet (Finset.range N)).isClopen_biUnion (fun k _ ↦ P.isClopen_piece k) |>.compl

/-- The basepoint $e$ belongs to every tail set `P.tail N`. -/
lemma mem_tail_self (N : ℕ) : e ∈ P.tail N := by
  rw [P.tail_eq]
  exact Or.inl rfl

/-- If $x \in \mathrm{tail}(N)$ and $x \in D_k$, then $N \le k$. -/
lemma ge_of_mem_tail_of_mem_piece {N k : ℕ} {x : X} (ht : x ∈ P.tail N)
    (hx : x ∈ P.piece k) : N ≤ k := by
  by_contra hlt
  have hmem : x ∈ ⋃ j ∈ Finset.range N, P.piece j :=
    mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_le hlt), hx⟩
  exact ht hmem

/-- The sequence `P.tail` is antitone. -/
lemma tail_antitone : Antitone P.tail := by
  intro m n hmn x hx hmem
  rcases mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
  exact hx (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), hxk⟩)

/-- The existence of a `ClopenPartition e` implies that $e$ is not isolated in $X$. -/
theorem not_isOpen_singleton (P : ClopenPartition e) : ¬ IsOpen ({e} : Set X) := by
  intro he_open
  have he_lim : e ∈ ⋂ N : ℕ, closure (⋃ k ≥ N, P.piece k) := P.limsup_eq ▸ mem_singleton e
  have he_cl : e ∈ closure (⋃ k ≥ 0, P.piece k) := mem_iInter.mp he_lim 0
  rcases mem_closure_iff.mp he_cl {e} he_open rfl with ⟨x, hxe, hx_u⟩
  rw [mem_singleton_iff] at hxe
  subst hxe
  rcases mem_iUnion₂.mp hx_u with ⟨k, _, hek⟩
  exact P.notMem_piece k hek

/-- Infinitely many pieces of `P` are nonempty. -/
theorem frequently_nonempty (P : ClopenPartition e) (N : ℕ) :
    ∃ k ≥ N, (P.piece k).Nonempty := by
  have he_cl : e ∈ closure (⋃ k ≥ N, P.piece k) :=
    mem_iInter.mp (P.limsup_eq ▸ mem_singleton e) N
  rcases mem_closure_iff.mp he_cl (P.tail N) (P.isClopen_tail N).isOpen (P.mem_tail_self N) with
    ⟨x, _, hx_u⟩
  rcases mem_iUnion₂.mp hx_u with ⟨k, hkN, hxk⟩
  exact ⟨k, hkN, x, hxk⟩

end ClopenPartition

/-- Characterization of the $\limsup$ condition for pairwise disjoint clopen pieces covering
$X \setminus \{e\}$ via non-isolation of $e$. -/
theorem limsup_eq_singleton_of_not_isOpen {X : Type*} [TopologicalSpace X] {e : X}
    (piece : ℕ → Set X) (hcl : ∀ k, IsClopen (piece k)) (hdisj : Pairwise (Disjoint on piece))
    (huniv : (⋃ k, piece k) = {e}ᶜ) (he : ¬ IsOpen ({e} : Set X)) :
    (⋂ N : ℕ, closure (⋃ k ≥ N, piece k)) = {e} := by
  ext y
  rw [mem_iInter, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    have hy_u : y ∈ ⋃ k, piece k := huniv.symm ▸ hne
    rcases mem_iUnion.mp hy_u with ⟨k₀, hyk₀⟩
    have hdisj_tail : Disjoint (piece k₀) (⋃ k ≥ k₀ + 1, piece k) := by
      rw [disjoint_iUnion₂_right]
      intro k hk
      exact hdisj (by omega)
    have hnot : y ∉ closure (⋃ k ≥ k₀ + 1, piece k) := by
      intro hcl_y
      rcases mem_closure_iff.mp hcl_y (piece k₀) (hcl k₀).isOpen hyk₀ with ⟨z, hzk₀, hztail⟩
      exact hdisj_tail.notMem_of_mem_left hzk₀ hztail
    exact hnot (hy (k₀ + 1))
  · intro hy N
    subst hy
    rw [mem_closure_iff]
    intro U hUo heU
    let V : Set X := U ∩ (⋃ k ∈ Finset.range N, piece k)ᶜ
    have hVo : IsOpen V :=
      hUo.inter ((Finset.finite_toSet (Finset.range N)).isClopen_biUnion
        fun k _ ↦ hcl k).isClosed.isOpen_compl
    have heV : y ∈ V := by
      refine ⟨heU, fun hmem ↦ ?_⟩
      rcases mem_iUnion₂.mp hmem with ⟨k, _, hek⟩
      have hmem' : y ∈ ⋃ m, piece m := mem_iUnion.mpr ⟨k, hek⟩
      rw [huniv, mem_compl_iff, mem_singleton_iff] at hmem'
      exact hmem' rfl
    have hne_single : V ≠ {y} := fun hVeq ↦ he (hVeq ▸ hVo)
    have hsub_ne : (V \ {y}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hne_single (Subset.antisymm hempty (singleton_subset_iff.mpr heV))
    rcases hsub_ne with ⟨z, hzV, hzne⟩
    have hz_u : z ∈ ⋃ k, piece k := huniv.symm ▸ hzne
    rcases mem_iUnion.mp hz_u with ⟨k, hzk⟩
    have hkN : N ≤ k := by
      by_contra hlt
      exact hzV.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_le hlt), hzk⟩)
    exact ⟨z, hzV.1, mem_iUnion₂.mpr ⟨k, hkN, hzk⟩⟩

/-- Restriction of a `ClopenPartition e` to a subset $A \subseteq X$ containing $e$ in which $e$
is not isolated. -/
def ClopenPartition.restrict {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)
    {A : Set X} (heA : e ∈ A) (hnot : ¬ IsOpen ({(⟨e, heA⟩ : A)} : Set A)) :
    ClopenPartition (⟨e, heA⟩ : A) where
  piece k := (Subtype.val : A → X) ⁻¹' P.piece k
  isClopen_piece k := (P.isClopen_piece k).preimage continuous_subtype_val
  pairwise_disjoint _ _ hjk := (P.pairwise_disjoint hjk).preimage Subtype.val
  iUnion_eq := by
    rw [← preimage_iUnion, P.iUnion_eq]
    ext ⟨x, hxA⟩
    simp [Subtype.ext_iff]
  limsup_eq :=
    limsup_eq_singleton_of_not_isOpen
      (fun k ↦ (Subtype.val : A → X) ⁻¹' P.piece k)
      (fun k ↦ (P.isClopen_piece k).preimage continuous_subtype_val)
      (fun _ _ hjk ↦ (P.pairwise_disjoint hjk).preimage Subtype.val)
      (by
        rw [← preimage_iUnion, P.iUnion_eq]
        ext ⟨x, hxA⟩
        simp [Subtype.ext_iff])
      hnot

/-- Product of two zero-dimensional spaces is zero-dimensional. -/
lemma zeroDimensionalSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] : ZeroDimensionalSpace (X × Y) := by
  refine ZeroDimensionalSpace.of_hasBasis fun ⟨x, y⟩ ↦ ?_
  refine ⟨Set X × Set Y, fun p ↦ (IsClopen p.1 ∧ x ∈ p.1) ∧ (IsClopen p.2 ∧ y ∈ p.2),
    fun p ↦ p.1 ×ˢ p.2, fun p hp ↦ hp.1.1.prod hp.2.1, ?_⟩
  rw [nhds_prod_eq]
  exact (nhds_basis_isClopen x).prod (nhds_basis_isClopen y)

/-- Every countable compact Hausdorff space is zero-dimensional. -/
theorem zeroDimensionalSpace_of_countable_compact_t2 {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Countable X] : ZeroDimensionalSpace X :=
  inferInstance

/-- Existence of a clopen partition of $X \setminus \{e\}$ into nonempty clopen pieces with
$\limsup_k D_k = \{e\}$ for any metrizable zero-dimensional space at a non-isolated point $e$. -/
theorem exists_clopenPartition {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] (e : X) (he : ¬ IsOpen ({e} : Set X)) :
    ∃ P : ClopenPartition e, ∀ k, (P.piece k).Nonempty := by
  classical
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hcl_ball : ∀ n : ℕ, ∃ U : Set X,
      IsClopen U ∧ e ∈ U ∧ U ⊆ Metric.ball e (1 / ((n : ℝ) + 1)) := by
    intro n
    exact exists_isClopen_mem_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  choose U hUcl heU hUball using hcl_ball
  let V : ℕ → Set X := Nat.rec Set.univ (fun n Vn ↦ Vn ∩ U n)
  have hVcl : ∀ n, IsClopen (V n) := by
    intro n
    induction n with
    | zero => exact isClopen_univ
    | succ n ih => exact ih.inter (hUcl n)
  have heV : ∀ n, e ∈ V n := by
    intro n
    induction n with
    | zero => exact mem_univ e
    | succ n ih => exact ⟨ih, heU n⟩
  have hVanti : Antitone V := antitone_nat_of_succ_le fun n ↦ inter_subset_left
  have hV_iInter : (⋂ n, V n) = {e} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      have hdist : ∀ n : ℕ, dist x e < 1 / ((n : ℝ) + 1) := fun n ↦
        hUball n (hx (n + 1)).2
      have hle : dist x e ≤ 0 := by
        by_contra hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.mp hgt)
        have hlt := hdist n
        have hlt' : (1 : ℝ) / ((n : ℝ) + 1) < dist x e := by simpa using hn
        linarith
      exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    · intro hx n
      subst hx
      exact heV n
  let E : ℕ → Set X := fun k ↦ V k \ V (k + 1)
  have hEcl : ∀ k, IsClopen (E k) := fun k ↦ (hVcl k).diff (hVcl (k + 1))
  have hEdisj : Pairwise (Disjoint on E) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this (Ne.symm hjk) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjk))).symm
    refine disjoint_left.mpr fun x hxj hxk ↦ ?_
    exact hxj.2 (hVanti (Nat.succ_le_of_lt hlt) hxk.1)
  have hEiUnion : (⋃ k, E k) = {e}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨k, hxk⟩ rfl
      exact hxk.2 (heV (k + 1))
    · intro hne
      have hex : ∃ n : ℕ, x ∉ V n := by
        by_contra hall
        push Not at hall
        apply hne
        rw [← mem_singleton_iff, ← hV_iInter, mem_iInter]
        exact hall
      let m := @Nat.find (fun n ↦ x ∉ V n) (Classical.decPred _) hex
      have hm_not : x ∉ V m := @Nat.find_spec (fun n ↦ x ∉ V n) (Classical.decPred _) hex
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq] at hm_not
        exact hm_not (mem_univ x)
      have hm1 : x ∈ V (m - 1) := by
        by_contra hnot
        exact @Nat.find_min (fun n ↦ x ∉ V n) (Classical.decPred _) hex (m - 1) (by omega) hnot
      refine ⟨m - 1, hm1, ?_⟩
      rwa [Nat.sub_add_cancel hm_pos]
  let S : Set ℕ := {k : ℕ | (E k).Nonempty}
  have hSinf : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hVne : V (N + 1) ≠ {e} := fun heq ↦ he (heq ▸ (hVcl (N + 1)).isOpen)
    have hdiff : (V (N + 1) \ {e}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hVne (Subset.antisymm hempty (singleton_subset_iff.mpr (heV (N + 1))))
    rcases hdiff with ⟨x, hxV, hxne⟩
    have hx_u : x ∈ ⋃ k, E k := hEiUnion.symm ▸ hxne
    rcases mem_iUnion.mp hx_u with ⟨k, hxk⟩
    have hk_gt : N < k := by
      by_contra hle
      exact hxk.2 (hVanti (by omega : k + 1 ≤ N + 1) hxV)
    exact ⟨k, ⟨x, hxk⟩, hk_gt⟩
  let σ : ℕ → ℕ := Nat.nth (fun k ↦ k ∈ S)
  have hσ_inj : Function.Injective σ := (Nat.nth_strictMono hSinf).injective
  have hσ_mem : ∀ m, (E (σ m)).Nonempty := Nat.nth_mem_of_infinite hSinf
  have hσ_range : Set.range σ = S := Nat.range_nth_of_infinite hSinf
  let piece : ℕ → Set X := fun m ↦ E (σ m)
  have hcl_piece : ∀ m, IsClopen (piece m) := fun m ↦ hEcl (σ m)
  have hdisj_piece : Pairwise (Disjoint on piece) := fun i j hij ↦ hEdisj (hσ_inj.ne hij)
  have hiUnion_piece : (⋃ m, piece m) = {e}ᶜ := by
    rw [← hEiUnion]
    ext x
    simp only [mem_iUnion, piece]
    constructor
    · rintro ⟨m, hxm⟩; exact ⟨σ m, hxm⟩
    · rintro ⟨k, hxk⟩
      have hkS : k ∈ S := ⟨x, hxk⟩
      rw [← hσ_range, mem_range] at hkS
      rcases hkS with ⟨m, rfl⟩
      exact ⟨m, hxk⟩
  refine ⟨⟨piece, hcl_piece, hdisj_piece, hiUnion_piece, ?_⟩, hσ_mem⟩
  exact limsup_eq_singleton_of_not_isOpen piece hcl_piece hdisj_piece hiUnion_piece he

/-- Countable compact/metrizable specialization of `exists_clopenPartition`. -/
theorem exists_clopenPartition_of_countable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [Countable X] (e : X) (he : ¬ IsOpen ({e} : Set X)) :
    ∃ P : ClopenPartition e, ∀ k, (P.piece k).Nonempty :=
  exists_clopenPartition e he

end ClopenPartitionSection

section StretchedSuspensionConstruction

/-- Subset $sX \subseteq X \times \mathbb{Z}^*$ defining the stretched suspension of a
`ClopenPartition e`:
$sX = \bigl(\bigcup_k D_k \times [-(k+1), k+1]\bigr) \cup (\{e\} \times \mathbb{Z}^*)$. -/
def stretchedSet {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    Set (X × OnePoint ℤ) :=
  (⋃ k : ℕ, P.piece k ×ˢ (((↑) : ℤ → OnePoint ℤ) '' Set.Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1))) ∪
    ({e} ×ˢ Set.univ)

/-- Definitional unfolding of `stretchedSet`. -/
lemma stretchedSet_def {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    stretchedSet P =
      (⋃ k : ℕ, P.piece k ×ˢ
          (((↑) : ℤ → OnePoint ℤ) '' Set.Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1))) ∪
        ({e} ×ˢ Set.univ) :=
  rfl

/-- Membership characterization for `stretchedSet`. -/
theorem mem_stretchedSet_iff {X : Type*} [TopologicalSpace X] {e : X} {P : ClopenPartition e}
    {x : X} {a : OnePoint ℤ} :
    (x, a) ∈ stretchedSet P ↔
      x = e ∨
        ∃ k : ℕ, ∃ i : ℤ,
          x ∈ P.piece k ∧ -((k : ℤ) + 1) ≤ i ∧ i ≤ (k : ℤ) + 1 ∧ a = (i : OnePoint ℤ) := by
  simp only [stretchedSet_def, mem_union, mem_iUnion, mem_prod, mem_image, mem_Icc,
    mem_singleton_iff, mem_univ, and_true]
  constructor
  · rintro (⟨k, hxk, i, hi, rfl⟩ | rfl)
    · exact Or.inr ⟨k, i, hxk, hi.1, hi.2, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨k, i, hxk, hi1, hi2, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨k, hxk, i, ⟨hi1, hi2⟩, rfl⟩

/-- Any point with first coordinate $e$ belongs to `stretchedSet P`. -/
lemma mem_stretchedSet_of_eq_fst {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)
    (x : X) (a : OnePoint ℤ) (hx : x = e) : (x, a) ∈ stretchedSet P :=
  mem_stretchedSet_iff.mpr (Or.inl hx)

/-- Membership criterion for `(x, (i : OnePoint ℤ)) ∈ stretchedSet P` when $x \in D_k$. -/
lemma mem_stretchedSet_of_mem_piece {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1) :
    (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
  mem_stretchedSet_iff.mpr (Or.inr ⟨k, i, hx, hi1, hi2, rfl⟩)

/-- Exact characterization of `(x, (i : OnePoint ℤ)) ∈ stretchedSet P` when $x \in D_k$. -/
lemma mem_stretchedSet_coe_iff_of_mem_piece {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) (i : ℤ) :
    (x, (i : OnePoint ℤ)) ∈ stretchedSet P ↔ -((k : ℤ) + 1) ≤ i ∧ i ≤ (k : ℤ) + 1 := by
  rw [mem_stretchedSet_iff]
  constructor
  · rintro (rfl | ⟨k', j, hxk', hj1, hj2, hcoe⟩)
    · exact False.elim (P.notMem_piece k hx)
    · have hk' : k' = k := P.eq_of_mem_piece hxk' hx
      subst hk'
      rw [OnePoint.coe_eq_coe] at hcoe
      subst hcoe
      exact ⟨hj1, hj2⟩
  · rintro ⟨hi1, hi2⟩
    exact Or.inr ⟨k, i, hx, hi1, hi2, rfl⟩

/-- A point of `stretchedSet P` whose second coordinate is $\infty$ must have first coordinate $e$.
-/
lemma eq_of_mem_stretchedSet_infty {X : Type*} [TopologicalSpace X] {e : X}
    {P : ClopenPartition e} {x : X} (hx : (x, ∞) ∈ stretchedSet P) : x = e := by
  rcases mem_stretchedSet_iff.mp hx with rfl | ⟨_, _, _, _, _, hcoe⟩
  · rfl
  · exact False.elim (OnePoint.infty_ne_coe _ hcoe)

/-- The stretched suspension subset `stretchedSet P` is closed in $X \times \mathbb{Z}^*$. -/
theorem isClosed_stretchedSet {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    IsClosed (stretchedSet P) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, a⟩ hnot
  have hne : x ≠ e := fun hxe ↦ hnot (mem_stretchedSet_of_eq_fst P x a hxe)
  rcases P.exists_piece_of_ne hne with ⟨k, hxk⟩
  let S : Set (OnePoint ℤ) :=
    ((↑) : ℤ → OnePoint ℤ) '' Set.Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1)
  have hSfin : S.Finite := ((Set.finite_Icc (-((k : ℤ) + 1)) ((k : ℤ) + 1)).image _)
  have hSo : IsOpen Sᶜ := hSfin.isClosed.isOpen_compl
  have haS : a ∈ Sᶜ := fun haS ↦ by
    rcases haS with ⟨i, hi, rfl⟩
    exact hnot (mem_stretchedSet_of_mem_piece P hxk hi.1 hi.2)
  refine ⟨P.piece k ×ˢ Sᶜ, ?_, (P.isClopen_piece k).isOpen.prod hSo, hxk, haS⟩
  rintro ⟨y, b⟩ ⟨hyk, hbS⟩ hymem
  rcases mem_stretchedSet_iff.mp hymem with rfl | ⟨k', i, hyk', hi1, hi2, rfl⟩
  · exact P.notMem_piece k hyk
  · have hkk' : k' = k := P.eq_of_mem_piece hyk' hyk
    subst hkk'
    exact hbS ⟨i, ⟨hi1, hi2⟩, rfl⟩

/-- Type of the stretched suspension space $sX$, realized as the closed subtype
`stretchedSet P` of $X \times \mathbb{Z}^*$. -/
abbrev StretchedSpace {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :=
  stretchedSet P

/-- Compactness of `StretchedSpace P` when $X$ is compact. -/
instance instCompactSpaceStretchedSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {e : X} (P : ClopenPartition e) : CompactSpace (StretchedSpace P) :=
  isCompact_iff_compactSpace.mp (isClosed_stretchedSet P).isCompact

/-- Canonical basepoint $(e, *)$ of `StretchedSpace P`. -/
def stretchedBase {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    StretchedSpace P :=
  ⟨(e, ∞), mem_stretchedSet_of_eq_fst P e ∞ rfl⟩

/-- Definitional unfolding of `stretchedBase`. -/
@[simp]
lemma stretchedBase_val {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    (stretchedBase P).1 = (e, ∞) :=
  rfl

/-- `StretchedSpace P` is always nonempty via `stretchedBase P`. -/
instance instNonemptyStretchedSpace {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) : Nonempty (StretchedSpace P) :=
  ⟨stretchedBase P⟩

/-- First-coordinate projection $\pi : sX \to X$. -/
def stretchedProj {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    StretchedSpace P → X :=
  fun p ↦ p.1.1

/-- Definitional unfolding of `stretchedProj`. -/
lemma stretchedProj_def {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e)
    (p : StretchedSpace P) : stretchedProj P p = p.1.1 :=
  rfl

/-- Continuity of the projection $\pi : sX \to X$. -/
theorem continuous_stretchedProj {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) : Continuous (stretchedProj P) :=
  continuous_fst.comp continuous_subtype_val

/-- Surjectivity of the projection $\pi : sX \to X$. -/
theorem stretchedProj_surjective {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) : Function.Surjective (stretchedProj P) := by
  intro x
  by_cases hx : x = e
  · subst hx
    exact ⟨stretchedBase P, rfl⟩
  · rcases P.exists_piece_of_ne hx with ⟨k, hxk⟩
    have h0 : (x, ((0 : ℤ) : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hxk (by omega) (by omega)
    exact ⟨⟨(x, ((0 : ℤ) : OnePoint ℤ)), h0⟩, rfl⟩

/-- Sign-negation homeomorphism $i \mapsto -i$ (with $-* = *$) on $\mathbb{Z}^*$. -/
def zStarNeg : OnePoint ℤ ≃ₜ OnePoint ℤ :=
  Homeomorph.onePointCongr
    { toFun := fun i : ℤ ↦ -i
      invFun := fun i : ℤ ↦ -i
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Value of `zStarNeg` on an integer $i \in \mathbb{Z}$. -/
@[simp, grind =]
lemma zStarNeg_coe (i : ℤ) : zStarNeg (i : OnePoint ℤ) = ((-i : ℤ) : OnePoint ℤ) :=
  rfl

/-- `zStarNeg` fixes $\infty$. -/
@[simp, grind =]
lemma zStarNeg_infty : zStarNeg ∞ = ∞ :=
  rfl

/-- `zStarNeg` is its own inverse. -/
@[simp]
lemma zStarNeg_symm : zStarNeg.symm = zStarNeg :=
  rfl

/-- `zStarNeg` is an involution. -/
@[simp]
lemma zStarNeg_zStarNeg (a : OnePoint ℤ) : zStarNeg (zStarNeg a) = a := by
  induction a using OnePoint.rec with
  | infty => rfl
  | coe i => simp

/-- Reflection homeomorphism $T(x, i) = (x, -i)$ on $X \times \mathbb{Z}^*$. -/
def stretchedFlip {X : Type*} [TopologicalSpace X] : (X × OnePoint ℤ) ≃ₜ (X × OnePoint ℤ) :=
  Homeomorph.prodCongr (Homeomorph.refl X) zStarNeg

/-- Evaluation formula for `stretchedFlip`. -/
@[simp]
lemma stretchedFlip_apply {X : Type*} [TopologicalSpace X] (p : X × OnePoint ℤ) :
    stretchedFlip p = (p.1, zStarNeg p.2) :=
  rfl

/-- `stretchedFlip` is its own inverse. -/
@[simp]
lemma stretchedFlip_symm {X : Type*} [TopologicalSpace X] :
    (stretchedFlip : (X × OnePoint ℤ) ≃ₜ (X × OnePoint ℤ)).symm = stretchedFlip :=
  rfl

/-- `stretchedFlip` preserves `stretchedSet P`. -/
lemma stretchedFlip_mem_stretchedSet {X : Type*} [TopologicalSpace X] {e : X}
    {P : ClopenPartition e} {p : X × OnePoint ℤ} (hp : p ∈ stretchedSet P) :
    stretchedFlip p ∈ stretchedSet P := by
  rcases p with ⟨x, a⟩
  rcases mem_stretchedSet_iff.mp hp with rfl | ⟨k, i, hxk, hi1, hi2, rfl⟩
  · exact mem_stretchedSet_of_eq_fst P x (zStarNeg a) rfl
  · rw [stretchedFlip_apply, zStarNeg_coe]
    exact mem_stretchedSet_of_mem_piece P hxk (by omega) (by omega)

/-- Restriction of the reflection $T(x, i) = (x, -i)$ to `StretchedSpace P`. -/
def stretchedFlipOn {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    StretchedSpace P ≃ₜ StretchedSpace P where
  toFun p := ⟨stretchedFlip p.1, stretchedFlip_mem_stretchedSet p.2⟩
  invFun p := ⟨stretchedFlip p.1, stretchedFlip_mem_stretchedSet p.2⟩
  left_inv p := Subtype.ext (stretchedFlip.left_inv p.1)
  right_inv p := Subtype.ext (stretchedFlip.right_inv p.1)
  continuous_toFun :=
    (stretchedFlip.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (stretchedFlip.continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying coordinate action of `stretchedFlipOn`. -/
@[simp]
lemma stretchedFlipOn_apply_val {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) (p : StretchedSpace P) :
    (stretchedFlipOn P p).1 = stretchedFlip p.1 :=
  rfl

/-- `stretchedFlipOn` is its own inverse. -/
@[simp]
lemma stretchedFlipOn_symm {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    (stretchedFlipOn P).symm = stretchedFlipOn P :=
  rfl

/-- `stretchedFlipOn` fixes `stretchedBase P`. -/
@[simp]
lemma stretchedFlipOn_base {X : Type*} [TopologicalSpace X] {e : X} (P : ClopenPartition e) :
    stretchedFlipOn P (stretchedBase P) = stretchedBase P := by
  ext <;> simp

end StretchedSuspensionConstruction

section StretchedHomeoSection

private noncomputable def sfVal {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) (x : X) (a : OnePoint ℤ) : X × OnePoint ℤ := by
  classical
  exact if hx : x = e then (e, zStarShift a)
  else
    a.elim (e, ∞) fun i ↦
      let k := Classical.choose (P.exists_piece_of_ne hx)
      if i < (k : ℤ) + 1 then (x, ((i + 1 : ℤ) : OnePoint ℤ))
      else
        let hfx : f x ≠ e := fun hfe ↦ hx (f.injective (hfe.trans he.symm))
        let ℓ := Classical.choose (P.exists_piece_of_ne hfx)
        (f x, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ))

private lemma sfVal_eq_fst {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) (a : OnePoint ℤ) :
    sfVal f he P e a = (e, zStarShift a) := by
  rw [sfVal]
  dsimp only
  split_ifs with hxe
  · rfl
  · exact False.elim (hxe rfl)

private lemma sfVal_mem_piece_lt {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi : i < (k : ℤ) + 1) :
    sfVal f he P x (i : OnePoint ℤ) = (x, ((i + 1 : ℤ) : OnePoint ℤ)) := by
  have hne : x ≠ e := P.ne_of_mem_piece hx
  rw [sfVal]
  dsimp only
  split_ifs with hxe
  · exact False.elim (hne hxe)
  · change (if i < ((Classical.choose (P.exists_piece_of_ne hxe) : ℕ) : ℤ) + 1 then _ else _) = _
    have hk : Classical.choose (P.exists_piece_of_ne hxe) = k :=
      P.eq_of_mem_piece (Classical.choose_spec (P.exists_piece_of_ne hxe)) hx
    split_ifs with hlt
    · rfl
    · rw [hk] at hlt
      exact False.elim (hlt hi)

private lemma sfVal_mem_piece_ge {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) {k ℓ : ℕ} {x : X} (hx : x ∈ P.piece k)
    (hfx : f x ∈ P.piece ℓ) {i : ℤ} (hi : (k : ℤ) + 1 ≤ i) :
    sfVal f he P x (i : OnePoint ℤ) = (f x, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) := by
  have hne : x ≠ e := P.ne_of_mem_piece hx
  rw [sfVal]
  dsimp only
  split_ifs with hxe
  · exact False.elim (hne hxe)
  · change (if i < ((Classical.choose (P.exists_piece_of_ne hxe) : ℕ) : ℤ) + 1 then _ else _) = _
    have hk : Classical.choose (P.exists_piece_of_ne hxe) = k :=
      P.eq_of_mem_piece (Classical.choose_spec (P.exists_piece_of_ne hxe)) hx
    split_ifs with hlt
    · rw [hk] at hlt
      omega
    · have hfx_ne : f x ≠ e := fun hfe ↦ hne (f.injective (hfe.trans he.symm))
      have hℓ : Classical.choose (P.exists_piece_of_ne hfx_ne) = ℓ :=
        P.eq_of_mem_piece (Classical.choose_spec (P.exists_piece_of_ne hfx_ne)) hfx
      rw [hℓ]

private lemma sfVal_mem_stretchedSet {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) {p : X × OnePoint ℤ} (hp : p ∈ stretchedSet P) :
    sfVal f he P p.1 p.2 ∈ stretchedSet P := by
  rcases p with ⟨x, a⟩
  rcases mem_stretchedSet_iff.mp hp with rfl | ⟨k, i, hxk, hi1, hi2, rfl⟩
  · rw [sfVal_eq_fst]
    exact mem_stretchedSet_of_eq_fst P x (zStarShift a) rfl
  · by_cases hi : i < (k : ℤ) + 1
    · rw [sfVal_mem_piece_lt f he P hxk hi]
      exact mem_stretchedSet_of_mem_piece P hxk (by omega) (by omega)
    · have hfx_ne : f x ≠ e := fun hfe ↦ P.ne_of_mem_piece hxk (f.injective (hfe.trans he.symm))
      rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
      rw [sfVal_mem_piece_ge f he P hxk hfℓ (not_lt.mp hi)]
      exact mem_stretchedSet_of_mem_piece P hfℓ (le_refl _) (by omega)

private noncomputable def sfMap {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) (p : StretchedSpace P) : StretchedSpace P :=
  ⟨sfVal f he P p.1.1 p.1.2, sfVal_mem_stretchedSet f he P p.2⟩

private lemma continuous_sfMap {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) : Continuous (sfMap f he P) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨⟨x, a⟩, hp⟩
  rcases mem_stretchedSet_iff.mp hp with rfl | ⟨k, i, hxk, hi1, hi2, rfl⟩
  · induction a using OnePoint.rec with
    | infty =>
      rw [ContinuousAt]
      refine tendsto_subtype_rng.mpr ?_
      change Tendsto (fun q : StretchedSpace P ↦ sfVal f he P q.1.1 q.1.2)
        (𝓝 ⟨(x, ∞), hp⟩) (𝓝 (sfVal f he P x ∞))
      rw [sfVal_eq_fst, zStarShift_infty, Filter.tendsto_iff_eventually]
      intro S hS
      rcases mem_nhds_prod_iff.mp hS with ⟨WX, hWX, WZ, hWZ, hsub⟩
      rcases mem_nhds_iff.mp hWX with ⟨UX, hUX_sub, hUXo, hxUX⟩
      rcases mem_nhds_iff.mp hWZ with ⟨UZ, hUZ_sub, hUZo, haUZ⟩
      have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' UZ)ᶜ.Finite :=
        isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' haUZ).mp hUZo).1
      let M : ℕ := hfin.toFinset.sup Int.natAbs + 1
      have hM_mem : ∀ n : ℤ, M ≤ n.natAbs → (n : OnePoint ℤ) ∈ UZ := by
        intro n hn
        by_contra hnot
        have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
        omega
      let U₁ : Set X := UX ∩ f ⁻¹' (UX ∩ P.tail M)
      have hU₁o : IsOpen U₁ :=
        hUXo.inter ((hUXo.inter (P.isClopen_tail M).isOpen).preimage f.continuous)
      have hxU₁ : x ∈ U₁ := ⟨hxUX, he.symm ▸ hxUX, he.symm ▸ P.mem_tail_self M⟩
      let U₂ : Set (OnePoint ℤ) := UZ ∩ zStarShift ⁻¹' UZ
      have hU₂o : IsOpen U₂ := hUZo.inter (hUZo.preimage zStarShift.continuous)
      have haU₂ : (∞ : OnePoint ℤ) ∈ U₂ := ⟨haUZ, by simpa using haUZ⟩
      let W : Set (StretchedSpace P) := Subtype.val ⁻¹' (U₁ ×ˢ U₂)
      have hWo : IsOpen W := (hU₁o.prod hU₂o).preimage continuous_subtype_val
      have hpW : (⟨(x, ∞), hp⟩ : StretchedSpace P) ∈ W := ⟨hxU₁, haU₂⟩
      refine Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hqW ↦ hsub ?_
      rcases hqW with ⟨hq1, hq2⟩
      rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, _, _, hqi⟩
      · have hqval : q.1.1 = x := hqe
        change sfVal f he P q.1.1 q.1.2 ∈ WX ×ˢ WZ
        rw [hqval, sfVal_eq_fst]
        exact ⟨hUX_sub hxUX, hUZ_sub hq2.2⟩
      · rw [hqi]
        by_cases hilt : i < (k : ℤ) + 1
        · rw [sfVal_mem_piece_lt f he P hqk hilt]
          have hq2' : zStarShift (i : OnePoint ℤ) ∈ UZ := hqi ▸ hq2.2
          rw [zStarShift_coe] at hq2'
          exact ⟨hUX_sub hq1.1, hUZ_sub hq2'⟩
        · have hfx_ne : f q.1.1 ≠ x := fun hfe ↦
            P.ne_of_mem_piece hqk (f.injective (hfe.trans he.symm))
          rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
          rw [sfVal_mem_piece_ge f he P hqk hfℓ (not_lt.mp hilt)]
          refine ⟨hUX_sub hq1.2.1, hUZ_sub (hM_mem _ ?_)⟩
          have hℓM : M ≤ ℓ := P.ge_of_mem_tail_of_mem_piece hq1.2.2 hfℓ
          have hnat : (-((ℓ : ℤ) + 1)).natAbs = ℓ + 1 := by omega
          omega
    | coe i =>
      rw [ContinuousAt]
      refine tendsto_subtype_rng.mpr ?_
      change Tendsto (fun q : StretchedSpace P ↦ sfVal f he P q.1.1 q.1.2)
        (𝓝 ⟨(x, (i : OnePoint ℤ)), hp⟩) (𝓝 (sfVal f he P x (i : OnePoint ℤ)))
      rw [sfVal_eq_fst, zStarShift_coe, Filter.tendsto_iff_eventually]
      intro S hS
      rcases mem_nhds_prod_iff.mp hS with ⟨WX, hWX, WZ, hWZ, hsub⟩
      rcases mem_nhds_iff.mp hWX with ⟨UX, hUX_sub, hUXo, hxUX⟩
      have hZo : IsOpen ({((i : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
        rw [← image_singleton, OnePoint.isOpen_image_coe]
        exact isOpen_discrete _
      let U₁ : Set X := UX ∩ P.tail i.natAbs
      have hU₁o : IsOpen U₁ := hUXo.inter (P.isClopen_tail i.natAbs).isOpen
      let W : Set (StretchedSpace P) :=
        Subtype.val ⁻¹' (U₁ ×ˢ {((i : ℤ) : OnePoint ℤ)})
      have hWo : IsOpen W := (hU₁o.prod hZo).preimage continuous_subtype_val
      have hpW : (⟨(x, (i : OnePoint ℤ)), hp⟩ : StretchedSpace P) ∈ W :=
        ⟨⟨hxUX, P.mem_tail_self i.natAbs⟩, rfl⟩
      refine Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hqW ↦ hsub ?_
      rcases hqW with ⟨hq1, hq2⟩
      rw [mem_singleton_iff] at hq2
      rw [hq2]
      by_cases hqe : q.1.1 = x
      · rw [hqe, sfVal_eq_fst, zStarShift_coe]
        exact ⟨hUX_sub hxUX, mem_of_mem_nhds hWZ⟩
      · rcases P.exists_piece_of_ne hqe with ⟨k, hqk⟩
        have hki : i.natAbs ≤ k := P.ge_of_mem_tail_of_mem_piece hq1.2 hqk
        have hilt : i < (k : ℤ) + 1 := by omega
        rw [sfVal_mem_piece_lt f he P hqk hilt]
        exact ⟨hUX_sub hq1.1, mem_of_mem_nhds hWZ⟩
  · have hfx_ne : f x ≠ e := fun hfe ↦ P.ne_of_mem_piece hxk (f.injective (hfe.trans he.symm))
    rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
    let U₁ : Set X := P.piece k ∩ f ⁻¹' P.piece ℓ
    have hU₁o : IsOpen U₁ :=
      (P.isClopen_piece k).isOpen.inter ((P.isClopen_piece ℓ).isOpen.preimage f.continuous)
    have hZo : IsOpen ({((i : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    let W : Set (StretchedSpace P) :=
      Subtype.val ⁻¹' (U₁ ×ˢ {((i : ℤ) : OnePoint ℤ)})
    have hWo : IsOpen W := (hU₁o.prod hZo).preimage continuous_subtype_val
    have hpW : (⟨(x, (i : OnePoint ℤ)), hp⟩ : StretchedSpace P) ∈ W := ⟨⟨hxk, hfℓ⟩, rfl⟩
    rw [ContinuousAt]
    refine tendsto_subtype_rng.mpr ?_
    change Tendsto (fun q : StretchedSpace P ↦ (sfMap f he P q).1)
      (𝓝 ⟨(x, (i : OnePoint ℤ)), hp⟩) (𝓝 (sfVal f he P x (i : OnePoint ℤ)))
    by_cases hilt : i < (k : ℤ) + 1
    · have heq : ∀ᶠ q in 𝓝 (⟨(x, (i : OnePoint ℤ)), hp⟩ : StretchedSpace P),
          (sfMap f he P q).1 = (q.1.1, ((i + 1 : ℤ) : OnePoint ℤ)) := by
        refine Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hqW ↦ ?_
        rcases hqW with ⟨hq1, hq2⟩
        rw [mem_singleton_iff] at hq2
        change sfVal f he P q.1.1 q.1.2 = _
        rw [hq2, sfVal_mem_piece_lt f he P hq1.1 hilt]
      rw [sfVal_mem_piece_lt f he P hxk hilt]
      refine Filter.Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hcont0 : Continuous (fun q : StretchedSpace P ↦
          (q.1.1, ((i + 1 : ℤ) : OnePoint ℤ))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
      exact hcont0.continuousAt
    · have hge : (k : ℤ) + 1 ≤ i := not_lt.mp hilt
      have heq : ∀ᶠ q in 𝓝 (⟨(x, (i : OnePoint ℤ)), hp⟩ : StretchedSpace P),
          (sfMap f he P q).1 = (f q.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) := by
        refine Filter.mem_of_superset (hWo.mem_nhds hpW) fun q hqW ↦ ?_
        rcases hqW with ⟨hq1, hq2⟩
        rw [mem_singleton_iff] at hq2
        change sfVal f he P q.1.1 q.1.2 = _
        rw [hq2, sfVal_mem_piece_ge f he P hq1.1 hq1.2 hge]
      rw [sfVal_mem_piece_ge f he P hxk hfℓ hge]
      refine Filter.Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hcont0 : Continuous (fun q : StretchedSpace P ↦
          (f q.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ))) :=
        (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const
      exact hcont0.continuousAt

private lemma sfMap_inv_cancel {X : Type*} [TopologicalSpace X] {e : X} (f : X ≃ₜ X)
    (he : f e = e) (P : ClopenPartition e) (p : StretchedSpace P) :
    stretchedFlipOn P (sfMap f.symm (f.symm_apply_eq.mpr he.symm) P
      (stretchedFlipOn P (sfMap f he P p))) = p := by
  have he_symm : f.symm e = e := f.symm_apply_eq.mpr he.symm
  apply Subtype.ext
  rcases p with ⟨⟨x, a⟩, hp⟩
  rcases mem_stretchedSet_iff.mp hp with rfl | ⟨k, i, hxk, hi1, hi2, rfl⟩
  · simp only [stretchedFlipOn_apply_val, sfMap, sfVal_eq_fst, stretchedFlip_apply]
    induction a using OnePoint.rec with
    | infty => simp
    | coe i =>
      simp only [zStarShift_coe, zStarNeg_coe, Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
      omega
  · by_cases hilt : i < (k : ℤ) + 1
    · simp only [stretchedFlipOn_apply_val, sfMap]
      rw [sfVal_mem_piece_lt f he P hxk hilt]
      simp only [stretchedFlip_apply, zStarNeg_coe]
      have hilt' : -(i + 1) < (k : ℤ) + 1 := by omega
      rw [sfVal_mem_piece_lt f.symm he_symm P hxk hilt']
      simp only [zStarNeg_coe, Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
      omega
    · have hi_eq : i = (k : ℤ) + 1 := by omega
      subst hi_eq
      have hfx_ne : f x ≠ e := fun hfe ↦ P.ne_of_mem_piece hxk (f.injective (hfe.trans he.symm))
      rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
      simp only [stretchedFlipOn_apply_val, sfMap]
      rw [sfVal_mem_piece_ge f he P hxk hfℓ (le_refl _)]
      simp only [stretchedFlip_apply, zStarNeg_coe]
      rw [show (-(-((ℓ : ℤ) + 1) : ℤ) : ℤ) = (ℓ : ℤ) + 1 by omega]
      have hf_back : f.symm (f x) ∈ P.piece k := by simpa only [f.symm_apply_apply] using hxk
      rw [sfVal_mem_piece_ge f.symm he_symm P hfℓ hf_back (le_refl _), f.symm_apply_apply]
      simp only [zStarNeg_coe, Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
      omega

end StretchedHomeoSection

section StretchedSuspensionHomeo

/-- The stretched suspension homeomorphism $sf : sX \simeqₜ sX$, defined by
$sf(x, i) = (x, i + 1)$ for $i < k + 1$, $sf(x, k + 1) = (f(x), -(\ell + 1))$ when $x \in D_k$
and $f(x) \in D_\ell$, and $sf(e, i) = (e, i + 1)$ on $\{e\} \times \mathbb{Z}^*$. -/
@[no_expose]
noncomputable def stretchedHomeo {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) : StretchedSpace P ≃ₜ StretchedSpace P where
  toFun := sfMap f he P
  invFun :=
    stretchedFlipOn P ∘ sfMap f.symm (f.symm_apply_eq.mpr he.symm) P ∘ stretchedFlipOn P
  left_inv := sfMap_inv_cancel f he P
  right_inv p := by
    have he_symm : f.symm e = e := f.symm_apply_eq.mpr he.symm
    have h := sfMap_inv_cancel f.symm he_symm P (stretchedFlipOn P p)
    have hT := congrArg (stretchedFlipOn P) h
    simpa [Function.comp_def, stretchedFlipOn] using hT
  continuous_toFun := continuous_sfMap f he P
  continuous_invFun :=
    (stretchedFlipOn P).continuous.comp
      ((continuous_sfMap f.symm (f.symm_apply_eq.mpr he.symm) P).comp
        (stretchedFlipOn P).continuous)

/-- Action of `stretchedHomeo` on the base fiber $\{e\} \times \mathbb{Z}^*$. -/
@[simp]
lemma stretchedHomeo_apply_eq_fst {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) (a : OnePoint ℤ)
    (ha : (e, a) ∈ stretchedSet P := mem_stretchedSet_of_eq_fst P e a rfl) :
    (stretchedHomeo f he P ⟨(e, a), ha⟩).1 = (e, zStarShift a) :=
  sfVal_eq_fst f he P a

/-- `stretchedHomeo` fixes `stretchedBase P`. -/
@[simp]
lemma stretchedHomeo_base {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) :
    stretchedHomeo f he P (stretchedBase P) = stretchedBase P :=
  Subtype.ext (by simp [stretchedBase])

/-- Action of `stretchedHomeo` on $(x, i)$ when $x \in D_k$ and $i < k + 1$. -/
lemma stretchedHomeo_apply_lt {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i < (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2.le) :
    (stretchedHomeo f he P ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 = (x, ((i + 1 : ℤ) : OnePoint ℤ)) :=
  sfVal_mem_piece_lt f he P hx hi2

/-- Action of `stretchedHomeo` on $(x, k + 1)$ when $x \in D_k$ and $f(x) \in D_\ell$. -/
lemma stretchedHomeo_apply_top {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k ℓ : ℕ} {x : X} (hx : x ∈ P.piece k)
    (hfx : f x ∈ P.piece ℓ)
    (hmem : (x, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx (by omega) le_rfl) :
    (stretchedHomeo f he P ⟨(x, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)), hmem⟩).1 =
      (f x, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
  sfVal_mem_piece_ge f he P hx hfx le_rfl

/-- Action of `(stretchedHomeo f he P).symm` on the base fiber $\{e\} \times \mathbb{Z}^*$. -/
@[simp]
lemma stretchedHomeo_symm_apply_eq_fst {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) (a : OnePoint ℤ)
    (ha : (e, a) ∈ stretchedSet P := mem_stretchedSet_of_eq_fst P e a rfl) :
    ((stretchedHomeo f he P).symm ⟨(e, a), ha⟩).1 = (e, zStarShift.symm a) := by
  change stretchedFlip (sfVal f.symm (f.symm_apply_eq.mpr he.symm) P e (zStarNeg a)) = _
  rw [sfVal_eq_fst, stretchedFlip_apply]
  induction a using OnePoint.rec with
  | infty => simp
  | coe i =>
    simp only [zStarNeg_coe, zStarShift_coe, zStarShift_symm_coe, Prod.mk.injEq,
      OnePoint.coe_eq_coe, true_and]
    omega

/-- Action of `(stretchedHomeo f he P).symm` on $(x, i)$ when $x \in D_k$ and $-(k + 1) < i$. -/
lemma stretchedHomeo_symm_apply_gt {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) < i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1.le hi2) :
    ((stretchedHomeo f he P).symm ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 =
      (x, ((i - 1 : ℤ) : OnePoint ℤ)) := by
  change stretchedFlip (sfVal f.symm (f.symm_apply_eq.mpr he.symm) P x ((-i : ℤ) : OnePoint ℤ)) = _
  rw [sfVal_mem_piece_lt f.symm (f.symm_apply_eq.mpr he.symm) P hx (by omega),
    stretchedFlip_apply, zStarNeg_coe]
  simp only [Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
  omega

/-- Action of `(stretchedHomeo f he P).symm` on $(x, -(k + 1))$ when $x \in D_k$ and
$f^{-1}(x) \in D_{\ell'}$. -/
lemma stretchedHomeo_symm_apply_bot {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k ℓ' : ℕ} {x : X} (hx : x ∈ P.piece k)
    (hfx : f.symm x ∈ P.piece ℓ')
    (hmem : (x, ((-((k : ℤ) + 1) : ℤ) : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx le_rfl (by omega)) :
    ((stretchedHomeo f he P).symm ⟨(x, ((-((k : ℤ) + 1) : ℤ) : OnePoint ℤ)), hmem⟩).1 =
      (f.symm x, (((ℓ' : ℤ) + 1 : ℤ) : OnePoint ℤ)) := by
  change stretchedFlip
    (sfVal f.symm (f.symm_apply_eq.mpr he.symm) P x ((-(-((k : ℤ) + 1)) : ℤ) : OnePoint ℤ)) = _
  rw [show (-(-((k : ℤ) + 1) : ℤ) : ℤ) = (k : ℤ) + 1 by omega,
    sfVal_mem_piece_ge f.symm (f.symm_apply_eq.mpr he.symm) P hx hfx le_rfl,
    stretchedFlip_apply, zStarNeg_coe]
  simp only [Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
  omega

/-- Pointwise conjugacy identity $T((sf)^{-1}(p)) = s(f^{-1})(T(p))$ rearranged for `T`. -/
lemma stretchedFlipOn_stretchedHomeo_symm {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) (p : StretchedSpace P) :
    stretchedFlipOn P ((stretchedHomeo f he P).symm p) =
      stretchedHomeo f.symm (f.symm_apply_eq.mpr he.symm) P (stretchedFlipOn P p) :=
  (stretchedFlipOn P).left_inv _

/-- Pointwise conjugacy identity $s(f^{-1})(T(p)) = T((sf)^{-1}(p))$ on `StretchedSpace P`. -/
lemma stretchedHomeo_symm_stretchedFlipOn {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) (p : StretchedSpace P) :
    stretchedHomeo f.symm (f.symm_apply_eq.mpr he.symm) P (stretchedFlipOn P p) =
      stretchedFlipOn P ((stretchedHomeo f he P).symm p) :=
  (stretchedFlipOn_stretchedHomeo_symm f he P p).symm

/-- Conjugacy identity $s(f^{-1}) \circ T = T \circ (sf)^{-1}$ on `StretchedSpace P`. -/
theorem stretchedHomeo_symm_comp_stretchedFlipOn {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) :
    stretchedHomeo f.symm (f.symm_apply_eq.mpr he.symm) P ∘ stretchedFlipOn P =
      stretchedFlipOn P ∘ (stretchedHomeo f he P).symm :=
  funext (stretchedHomeo_symm_stretchedFlipOn f he P)

end StretchedSuspensionHomeo

end Papers.arxiv_2606_01499
