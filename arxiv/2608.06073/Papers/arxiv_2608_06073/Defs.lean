module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Copy
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Core Partition and Claw Definitions (`arXiv:2608.06073`)

Foundational partition invariants, canonical two/three and hook-two partition families, and
directed claw digraph constructions (`clawOfList`, `clawDigraph`) with branch-copy constructors
and extraction lemmas, formalized from Jiangdong Ai and Yongxin Lan, *Improved Bounds for
Unavoidable Claws in Tournaments* (`final3__2_.tex`,
`arXiv:2608.06073`).

## Main declarations

- **Partition excess and canonical families**:
  - `Papers.arxiv_2608_06073.partitionExcess`: excess $\mathrm{exc}(\mu) = \sum_i (\mu_i - 2)^+$
    measuring how much the branches of $C(\mu)$ exceed length $2$, with `partitionExcess_def`,
    `partitionExcess_eq_sum_sort`, and `@[simp]` evaluation lemmas.
  - `Papers.arxiv_2608_06073.twoThreePartition`: the partition $(3^r, 2^s)$ of $3r + 2s$.
  - `Papers.arxiv_2608_06073.hookTwoPartition`: the partition $(R + 2, 2^{k - 1})$ of
    $R + 2k$ for $1 \le k$.
- **Claw digraphs and branch copy helpers**:
  - `Papers.arxiv_2608_06073.ClawVertex`, `Papers.arxiv_2608_06073.card_clawVertex`,
    `Papers.arxiv_2608_06073.clawOfList`, `Papers.arxiv_2608_06073.isOriented_clawOfList`,
    `Papers.arxiv_2608_06073.isAcyclic_clawOfList`,
    `Papers.arxiv_2608_06073.isoClawOfListOfPerm`,
    `Papers.arxiv_2608_06073.containsCopy_clawOfList_iff_of_perm`.
  - `Papers.arxiv_2608_06073.clawDigraph`,
    `Papers.arxiv_2608_06073.card_clawVertex_partition`,
    `Papers.arxiv_2608_06073.isOriented_clawDigraph`,
    `Papers.arxiv_2608_06073.isAcyclic_clawDigraph`.
  - `Papers.arxiv_2608_06073.clawOfListCopyOfBranches`,
    `Papers.arxiv_2608_06073.clawDigraphCopyOfPerm`,
    `Papers.arxiv_2608_06073.clawOfList_copy_adj_root`,
    `Papers.arxiv_2608_06073.clawOfList_copy_adj_step`,
    `Papers.arxiv_2608_06073.clawOfList_copy_root_ne_some`,
    `Papers.arxiv_2608_06073.clawOfList_copy_root_notMem_range`.

## Source correspondence

- `final3__2_.tex`:
  - Section 1: claw $C(\lambda)$, $C(3^r, 2^s)$, and excess
    $\mathrm{exc}(\lambda)$.
  - Section 5: hook-and-two partition
    $(R + 2, 2^{k - 1})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

open Function

/-! ### 1. Partition Excess and Canonical Partition Families -/

/-- The excess of a partition `μ`, defined as `∑ᵢ (μᵢ - 2)^+` in natural-number subtraction,
measuring by how much the branches of the associated claw exceed length `2`. -/
def partitionExcess {m : ℕ} (μ : Nat.Partition m) : ℕ :=
  (μ.parts.map (· - 2)).sum

/-- Definitional unfolding of `partitionExcess`. -/
lemma partitionExcess_def {m : ℕ} (μ : Nat.Partition m) :
    partitionExcess μ = (μ.parts.map (· - 2)).sum :=
  rfl

/-- Excess computed along the decreasingly sorted list of parts of `μ`. -/
theorem partitionExcess_eq_sum_sort {m : ℕ} (μ : Nat.Partition m) :
    partitionExcess μ = ((μ.parts.sort (· ≥ ·)).map (· - 2)).sum := by
  rw [partitionExcess_def, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-- Excess of a partition constructed from a multiset of nonnegative summands via `ofSums`. -/
@[simp]
theorem partitionExcess_ofSums (m : ℕ) (l : Multiset ℕ) (hl : l.sum = m) :
    partitionExcess (Nat.Partition.ofSums m l hl) = (l.map (· - 2)).sum := by
  rw [partitionExcess_def, Nat.Partition.ofSums_parts]
  have hsplit := congrArg (fun s : Multiset ℕ ↦ (s.map (· - 2)).sum)
    (Multiset.filter_add_not (· ≠ 0) l)
  have hz : ((l.filter fun x ↦ ¬ x ≠ 0).map (· - 2)).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    have hx0 : x = 0 := by simpa using (Multiset.mem_filter.mp hx).2
    subst hx0
    rfl
  rw [Multiset.map_add, Multiset.sum_add, hz, add_zero] at hsplit
  exact hsplit

/-- Excess of a partition constructed directly from a multiset via `ofMultiset`. -/
@[simp]
theorem partitionExcess_ofMultiset (l : Multiset ℕ) :
    partitionExcess (Nat.Partition.ofMultiset l) = (l.map (· - 2)).sum := by
  simp [Nat.Partition.ofMultiset]

/-- Excess of a partition constructed directly via `Nat.Partition.mk`. -/
@[simp]
theorem partitionExcess_mk {m : ℕ} (parts : Multiset ℕ) (hpos : ∀ {i}, i ∈ parts → 0 < i)
    (hsum : parts.sum = m) :
    partitionExcess (⟨parts, hpos, hsum⟩ : Nat.Partition m) = (parts.map (· - 2)).sum :=
  rfl

/-- Excess of the coarsest partition `Nat.Partition.indiscrete m` is `m - 2`. -/
@[simp]
theorem partitionExcess_indiscrete (m : ℕ) :
    partitionExcess (Nat.Partition.indiscrete m) = m - 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [partitionExcess_def]
  · simp [partitionExcess_def, Nat.Partition.indiscrete_parts hm.ne']

/-- Excess of the all-ones partition `TauCeti.Nat.Partition.ones m` is `0`. -/
@[simp]
theorem partitionExcess_ones (m : ℕ) :
    partitionExcess (TauCeti.Nat.Partition.ones m) = 0 := by
  simp [partitionExcess_def, TauCeti.Nat.Partition.ones_parts]

/-- Excess of a partition whose parts are all at most `2` is `0`. -/
theorem partitionExcess_eq_zero_of_forall_le_two {m : ℕ} {μ : Nat.Partition m}
    (h : ∀ i ∈ μ.parts, i ≤ 2) : partitionExcess μ = 0 := by
  rw [partitionExcess_def, Multiset.sum_eq_zero_iff]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
  exact Nat.sub_eq_zero_of_le (h i hi)

/-- A partition has excess `0` if and only if every part is at most `2`. -/
theorem partitionExcess_eq_zero_iff {m : ℕ} {μ : Nat.Partition m} :
    partitionExcess μ = 0 ↔ ∀ i ∈ μ.parts, i ≤ 2 := by
  refine ⟨fun h i hi ↦ ?_, partitionExcess_eq_zero_of_forall_le_two⟩
  rw [partitionExcess_def, Multiset.sum_eq_zero_iff] at h
  have := h (i - 2) (Multiset.mem_map.mpr ⟨i, hi, rfl⟩)
  omega

/-- The partition `(3^r, 2^s)` of `3 * r + 2 * s`, with `r` parts equal to `3` and `s` parts
equal to `2`. -/
def twoThreePartition (r s : ℕ) : Nat.Partition (3 * r + 2 * s) :=
  Nat.Partition.ofSums (3 * r + 2 * s) (Multiset.replicate r 3 + Multiset.replicate s 2) (by
    simp [smul_eq_mul, mul_comm])

/-- Definitional unfolding of `twoThreePartition`. -/
lemma twoThreePartition_def (r s : ℕ) :
    twoThreePartition r s =
      Nat.Partition.ofSums (3 * r + 2 * s)
        (Multiset.replicate r 3 + Multiset.replicate s 2) (by simp [smul_eq_mul, mul_comm]) :=
  rfl

/-- The multiset of parts of `twoThreePartition r s` is `r` copies of `3` plus `s` copies of `2`.
-/
@[simp]
theorem twoThreePartition_parts (r s : ℕ) :
    (twoThreePartition r s).parts = Multiset.replicate r 3 + Multiset.replicate s 2 := by
  rw [twoThreePartition_def, Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
  intro a ha
  rcases Multiset.mem_add.mp ha with h | h
  · rw [(Multiset.mem_replicate.mp h).2]; decide
  · rw [(Multiset.mem_replicate.mp h).2]; decide

-- Not `@[simp]`: `twoThreePartition_parts` already reduces `(twoThreePartition r s).parts.card`
-- in `simp`.
/-- `twoThreePartition r s` has `r + s` parts. -/
theorem card_parts_twoThreePartition (r s : ℕ) :
    (twoThreePartition r s).parts.card = r + s := by
  simp

/-- The excess of `twoThreePartition r s` equals `r`. -/
@[simp]
theorem partitionExcess_twoThreePartition (r s : ℕ) :
    partitionExcess (twoThreePartition r s) = r := by
  simp [twoThreePartition_def, smul_eq_mul]

/-- The partition `(R + 2, 2^(k - 1))` of `R + 2 * k` for `1 ≤ k`, used in the general
blow-up ratio bound. -/
def hookTwoPartition (R k : ℕ) (hk : 1 ≤ k) : Nat.Partition (R + 2 * k) :=
  Nat.Partition.ofSums (R + 2 * k) ((R + 2) ::ₘ Multiset.replicate (k - 1) 2) (by
    simp [smul_eq_mul]; omega)

/-- Definitional unfolding of `hookTwoPartition`. -/
lemma hookTwoPartition_def (R k : ℕ) (hk : 1 ≤ k) :
    hookTwoPartition R k hk =
      Nat.Partition.ofSums (R + 2 * k) ((R + 2) ::ₘ Multiset.replicate (k - 1) 2) (by
        simp [smul_eq_mul]; omega) :=
  rfl

/-- The multiset of parts of `hookTwoPartition R k hk`. -/
theorem hookTwoPartition_parts (R k : ℕ) (hk : 1 ≤ k) :
    (hookTwoPartition R k hk).parts = (R + 2) ::ₘ Multiset.replicate (k - 1) 2 := by
  rw [hookTwoPartition_def, Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr]
  intro a ha
  rcases Multiset.mem_cons.mp ha with rfl | h
  · omega
  · rw [(Multiset.mem_replicate.mp h).2]; decide

/-- `hookTwoPartition R k hk` has `k` parts. -/
@[simp]
theorem card_parts_hookTwoPartition (R k : ℕ) (hk : 1 ≤ k) :
    (hookTwoPartition R k hk).parts.card = k := by
  rw [hookTwoPartition_parts, Multiset.card_cons, Multiset.card_replicate]
  omega

/-- The excess of `hookTwoPartition R k hk` equals `R`. -/
@[simp]
theorem partitionExcess_hookTwoPartition (R k : ℕ) (hk : 1 ≤ k) :
    partitionExcess (hookTwoPartition R k hk) = R := by
  simp [hookTwoPartition_def]

/-! ### 2. Claw Digraphs, Isomorphisms, and Branch Helpers -/

/-- The vertex type of a claw digraph with branch lengths given by `L : List ℕ`: `none` is the
root, and `some ⟨i, j⟩` is the `(j + 1)`-st vertex on branch `i`. -/
abbrev ClawVertex (L : List ℕ) : Type :=
  Option (Σ i : Fin L.length, Fin (L[i]))

/-- A claw on branch-length list `L` has `L.sum + 1` vertices. -/
theorem card_clawVertex (L : List ℕ) : Fintype.card (ClawVertex L) = L.sum + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp [Fin.sum_univ_getElem]

/-- The directed claw `clawOfList L` on `ClawVertex L`, obtained by identifying the roots of
directed paths of lengths `L[0], L[1], ...`: `none` beats `(i, 0)` and `(i, j)` beats
`(i, j + 1)`. -/
def clawOfList (L : List ℕ) : Digraph (ClawVertex L) where
  Adj u v := match u, v with
    | none, some ⟨_, j⟩ => j.1 = 0
    | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ => i₁ = i₂ ∧ j₁.1 + 1 = j₂.1
    | _, _ => False

/-- Definitional unfolding of `clawOfList`. -/
lemma clawOfList_def (L : List ℕ) :
    clawOfList L = ⟨fun u v ↦ match u, v with
      | none, some ⟨_, j⟩ => j.1 = 0
      | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ => i₁ = i₂ ∧ j₁.1 + 1 = j₂.1
      | _, _ => False⟩ :=
  rfl

/-- Adjacency from the root `none` to a branch vertex `some p` in `clawOfList L`. -/
@[simp, grind =]
theorem clawOfList_adj_none_some (L : List ℕ) (p : Σ i : Fin L.length, Fin (L[i])) :
    (clawOfList L).Adj none (some p) ↔ p.2.1 = 0 := by
  cases p
  rfl

/-- Adjacency between two branch vertices `some p` and `some q` in `clawOfList L`. -/
@[simp, grind =]
theorem clawOfList_adj_some_some (L : List ℕ) (p q : Σ i : Fin L.length, Fin (L[i])) :
    (clawOfList L).Adj (some p) (some q) ↔ p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 := by
  cases p; cases q
  rfl

/-- No arc of `clawOfList L` enters the root `none`. -/
@[simp]
theorem clawOfList_adj_none_right (L : List ℕ) (u : ClawVertex L) :
    ¬ (clawOfList L).Adj u none := by
  cases u with
  | none => exact id
  | some p => cases p; exact id

/-- Every claw digraph `clawOfList L` is oriented (asymmetric). -/
theorem isOriented_clawOfList (L : List ℕ) : (clawOfList L).IsOriented := by
  intro u v huv hvu
  cases u with
  | none => exact clawOfList_adj_none_right L v hvu
  | some p =>
    cases v with
    | none => exact clawOfList_adj_none_right L (some p) huv
    | some q =>
      rw [clawOfList_adj_some_some] at huv hvu
      omega

/-- Every claw digraph `clawOfList L` is acyclic. -/
theorem isAcyclic_clawOfList (L : List ℕ) : (clawOfList L).IsAcyclic := by
  let rank : ClawVertex L → ℕ
    | none => 0
    | some p => p.2.1 + 1
  have hlt : ∀ {u v : ClawVertex L}, (clawOfList L).Adj u v → rank u < rank v := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (clawOfList_adj_none_right L none huv).elim
      | some p => dsimp [rank]; omega
    | some p =>
      cases v with
      | none => exact (clawOfList_adj_none_right L (some p) huv).elim
      | some q =>
        rw [clawOfList_adj_some_some] at huv
        dsimp [rank]
        omega
  have htr : ∀ {u v : ClawVertex L}, Relation.TransGen (clawOfList L).Adj u v →
      rank u < rank v := by
    intro u v huv
    induction huv with
    | single hstep => exact hlt hstep
    | tail _ hstep ih => exact ih.trans (hlt hstep)
  intro v hv
  exact lt_irrefl (rank v) (htr hv)

/-- A permutation `L₁.Perm L₂` induces a digraph isomorphism `(clawOfList L₁).Iso (clawOfList L₂)`
preserving the root `none`. -/
noncomputable def isoClawOfListOfPerm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    (clawOfList L₁).Iso (clawOfList L₂) :=
  have hex : ∀ {A B : List ℕ}, A.Perm B →
      ∃ e : Fin A.length ≃ Fin B.length, ∀ i : Fin A.length, A[i] = B[e i] := by
    intro A B hAB
    induction hAB with
    | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
    | @cons x l₁ l₂ _ ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨
        { toFun := Fin.cases 0 fun i ↦ (e i).succ
          invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
          left_inv := Fin.cases rfl fun i ↦ by simp
          right_inv := Fin.cases rfl fun j ↦ by simp }, ?_⟩
      exact Fin.cases rfl fun i ↦ by simpa using he i
    | @swap x y l =>
      refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i ↦ ?_⟩
      rcases i with ⟨_ | _ | k, hk⟩
      · simp
      · simp
      · have hk0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
        have hk1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
        have hsw : Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ :=
          Equiv.swap_apply_of_ne_of_ne hk0 hk1
        exact (congrArg (fun idx : Fin (y :: x :: l).length ↦
          (y :: x :: l)[idx]) hsw).symm ▸ rfl
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁, he₁⟩ := ih₁
      obtain ⟨e₂, he₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩
  let e : Fin L₁.length ≃ Fin L₂.length := Classical.choose (hex h)
  let he : ∀ i : Fin L₁.length, L₁[i] = L₂[e i] := Classical.choose_spec (hex h)
  let he_symm : ∀ j : Fin L₂.length, L₂[j] = L₁[e.symm j] := fun j ↦ by
    simpa using (he (e.symm j)).symm
  { toFun := Option.map fun p ↦ ⟨e p.1, Fin.cast (he p.1) p.2⟩
    invFun := Option.map fun q ↦ ⟨e.symm q.1, Fin.cast (he_symm q.1) q.2⟩
    left_inv := fun x ↦ by
      cases x with
      | none => rfl
      | some p =>
        apply congrArg some
        exact Sigma.ext (e.symm_apply_apply p.1) ((Fin.heq_ext_iff (by simp)).mpr rfl)
    right_inv := fun y ↦ by
      cases y with
      | none => rfl
      | some q =>
        apply congrArg some
        exact Sigma.ext (e.apply_symm_apply q.1) ((Fin.heq_ext_iff (by simp)).mpr rfl)
    map_rel_iff' := fun {a b} ↦ by
      cases a with
      | none =>
        cases b with
        | none => simp
        | some p => simp
      | some p =>
        cases b with
        | none => simp
        | some q => simp [e.injective.eq_iff] }

/-- `isoClawOfListOfPerm` sends the root `none` to `none`. -/
@[simp]
theorem isoClawOfListOfPerm_none {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    isoClawOfListOfPerm h none = none := by
  rfl

/-- `(isoClawOfListOfPerm h).symm` sends the root `none` to `none`. -/
@[simp]
theorem isoClawOfListOfPerm_symm_none {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    (isoClawOfListOfPerm h).symm none = none := by
  rfl

/-- A permutation `L₁.Perm L₂` induces a digraph isomorphism between `clawOfList L₁` and
`clawOfList L₂`. -/
theorem iso_clawOfList_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    Nonempty ((clawOfList L₁).Iso (clawOfList L₂)) :=
  ⟨isoClawOfListOfPerm h⟩

/-- Permuting the branch-length list does not change whether a host digraph `T` contains a copy of
`clawOfList L`. -/
theorem containsCopy_clawOfList_iff_of_perm {V : Type*} {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    {T : Digraph V} : (clawOfList L₁).ContainsCopy T ↔ (clawOfList L₂).ContainsCopy T :=
  (isoClawOfListOfPerm h).containsCopy_iff_left

/-- The canonical claw digraph `C(μ)` associated to a partition `μ : Nat.Partition m`, formed
using its decreasingly sorted list of parts `μ.parts.sort (· ≥ ·)`. -/
def clawDigraph {m : ℕ} (μ : Nat.Partition m) :
    Digraph (ClawVertex (μ.parts.sort (· ≥ ·))) :=
  clawOfList (μ.parts.sort (· ≥ ·))

/-- Definitional unfolding of `clawDigraph`. -/
lemma clawDigraph_def {m : ℕ} (μ : Nat.Partition m) :
    clawDigraph μ = clawOfList (μ.parts.sort (· ≥ ·)) :=
  rfl

/-- The claw digraph `clawDigraph μ` of a partition `μ` of `m` has `m + 1` vertices. -/
theorem card_clawVertex_partition {m : ℕ} (μ : Nat.Partition m) :
    Fintype.card (ClawVertex (μ.parts.sort (· ≥ ·))) = m + 1 := by
  rw [card_clawVertex, Nat.Partition.sum_sort_parts]

/-- Every partition claw digraph `clawDigraph μ` is oriented (asymmetric). -/
theorem isOriented_clawDigraph {m : ℕ} (μ : Nat.Partition m) :
    (clawDigraph μ).IsOriented :=
  isOriented_clawOfList (μ.parts.sort (· ≥ ·))

/-- Every partition claw digraph `clawDigraph μ` is acyclic. -/
theorem isAcyclic_clawDigraph {m : ℕ} (μ : Nat.Partition m) :
    (clawDigraph μ).IsAcyclic :=
  isAcyclic_clawOfList (μ.parts.sort (· ≥ ·))

/-- Construct a digraph copy `(clawOfList L).Copy T` from a root `r` and an injective family of
branch vertices `(i, j) ↦ branch i j` avoiding `r` and satisfying all root-to-start and
consecutive-branch-step arcs. -/
def clawOfListCopyOfBranches {V : Type*} {L : List ℕ} {T : Digraph V}
    (r : V) (branch : (i : Fin L.length) → Fin L[i] → V)
    (hr : ∀ i j, branch i j ≠ r)
    (hinj : Injective fun p : Σ i : Fin L.length, Fin L[i] ↦ branch p.1 p.2)
    (hroot : ∀ (i : Fin L.length) (h0 : 0 < L[i]), T.Adj r (branch i ⟨0, h0⟩))
    (hstep : ∀ (i : Fin L.length) (j : ℕ) (hj1 : j + 1 < L[i]),
      T.Adj (branch i ⟨j, Nat.lt_of_succ_lt hj1⟩) (branch i ⟨j + 1, hj1⟩)) :
    (clawOfList L).Copy T where
  toHom :=
    { toFun := Option.elim' r fun p ↦ branch p.1 p.2
      map_rel' := by
        intro u v huv
        cases u with
        | none =>
          cases v with
          | none => exact (clawOfList_adj_none_right L none huv).elim
          | some p =>
            rcases p with ⟨i, j⟩
            rw [clawOfList_adj_none_some] at huv
            have hj0 : j = ⟨0, huv ▸ j.isLt⟩ := Fin.ext huv
            simpa [hj0] using hroot i (huv ▸ j.isLt)
        | some p =>
          cases v with
          | none => exact (clawOfList_adj_none_right L (some p) huv).elim
          | some q =>
            rcases p with ⟨i₁, j₁⟩
            rcases q with ⟨i₂, j₂⟩
            rw [clawOfList_adj_some_some] at huv
            obtain ⟨rfl, hj⟩ := huv
            have hj1 : j₁.1 + 1 < L[i₁] := hj.symm ▸ j₂.isLt
            have hq : j₂ = ⟨j₁.1 + 1, hj1⟩ := Fin.ext hj.symm
            simpa [hq] using hstep i₁ j₁.1 hj1 }
  injective' := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some p => exact (hr p.1 p.2 huv.symm).elim
    | some p =>
      cases v with
      | none => exact (hr p.1 p.2 huv).elim
      | some q => exact congrArg some (hinj huv)

/-- Evaluation of `clawOfListCopyOfBranches` at the root `none`. -/
@[simp]
theorem clawOfListCopyOfBranches_none {V : Type*} {L : List ℕ} {T : Digraph V}
    (r : V) (branch : (i : Fin L.length) → Fin L[i] → V)
    (hr : ∀ i j, branch i j ≠ r)
    (hinj : Injective fun p : Σ i : Fin L.length, Fin L[i] ↦ branch p.1 p.2)
    (hroot : ∀ (i : Fin L.length) (h0 : 0 < L[i]), T.Adj r (branch i ⟨0, h0⟩))
    (hstep : ∀ (i : Fin L.length) (j : ℕ) (hj1 : j + 1 < L[i]),
      T.Adj (branch i ⟨j, Nat.lt_of_succ_lt hj1⟩) (branch i ⟨j + 1, hj1⟩)) :
    clawOfListCopyOfBranches r branch hr hinj hroot hstep none = r :=
  rfl

/-- Evaluation of `clawOfListCopyOfBranches` at a branch vertex `some p`. -/
@[simp]
theorem clawOfListCopyOfBranches_some {V : Type*} {L : List ℕ} {T : Digraph V}
    (r : V) (branch : (i : Fin L.length) → Fin L[i] → V)
    (hr : ∀ i j, branch i j ≠ r)
    (hinj : Injective fun p : Σ i : Fin L.length, Fin L[i] ↦ branch p.1 p.2)
    (hroot : ∀ (i : Fin L.length) (h0 : 0 < L[i]), T.Adj r (branch i ⟨0, h0⟩))
    (hstep : ∀ (i : Fin L.length) (j : ℕ) (hj1 : j + 1 < L[i]),
      T.Adj (branch i ⟨j, Nat.lt_of_succ_lt hj1⟩) (branch i ⟨j + 1, hj1⟩))
    (p : Σ i : Fin L.length, Fin L[i]) :
    clawOfListCopyOfBranches r branch hr hinj hroot hstep (some p) = branch p.1 p.2 :=
  rfl

/-- Convert a copy `(clawOfList L).Copy T` into a copy `(clawDigraph μ).Copy T` when `L` is a
list realization of `μ.parts` (`μ.parts = ↑L`), preserving the image of the root `none`. -/
noncomputable def clawDigraphCopyOfPerm {m : ℕ} {μ : Nat.Partition m} {L : List ℕ}
    {V : Type*} {T : Digraph V} (hparts : μ.parts = (L : Multiset ℕ))
    (f : (clawOfList L).Copy T) : (clawDigraph μ).Copy T :=
  f.comp (Digraph.Copy.ofIso (isoClawOfListOfPerm (Multiset.coe_eq_coe.mp (by
    rw [← hparts, Multiset.sort_eq]))))

/-- `clawDigraphCopyOfPerm` preserves the image of the root `none`. -/
@[simp]
theorem clawDigraphCopyOfPerm_none {m : ℕ} {μ : Nat.Partition m} {L : List ℕ}
    {V : Type*} {T : Digraph V} (hparts : μ.parts = (L : Multiset ℕ))
    (f : (clawOfList L).Copy T) :
    clawDigraphCopyOfPerm hparts f none = f none :=
  rfl

/-- Extract the root-to-branch-start arc `T.Adj (f none) (f (some ⟨i, ⟨0, h0⟩⟩))` from a copy
`f : (clawOfList L).Copy T`. -/
theorem clawOfList_copy_adj_root {V : Type*} {L : List ℕ} {T : Digraph V}
    (f : (clawOfList L).Copy T) (i : Fin L.length) (h0 : 0 < L[i]) :
    T.Adj (f none) (f (some ⟨i, ⟨0, h0⟩⟩)) :=
  f.map_adj ((clawOfList_adj_none_some L ⟨i, ⟨0, h0⟩⟩).mpr rfl)

/-- Extract a consecutive branch arc from a copy `f : (clawOfList L).Copy T`. -/
theorem clawOfList_copy_adj_step {V : Type*} {L : List ℕ} {T : Digraph V}
    (f : (clawOfList L).Copy T) (i : Fin L.length) (j : ℕ) (hj1 : j + 1 < L[i]) :
    T.Adj (f (some ⟨i, ⟨j, Nat.lt_of_succ_lt hj1⟩⟩)) (f (some ⟨i, ⟨j + 1, hj1⟩⟩)) :=
  f.map_adj ((clawOfList_adj_some_some L _ _).mpr ⟨rfl, rfl⟩)

/-- The root image `f none` of a copy `f : (clawOfList L).Copy T` differs from every branch
vertex image `f (some p)`. -/
theorem clawOfList_copy_root_ne_some {V : Type*} {L : List ℕ} {T : Digraph V}
    (f : (clawOfList L).Copy T) (p : Σ i : Fin L.length, Fin L[i]) :
    f none ≠ f (some p) :=
  fun h ↦ by cases f.injective h

/-- The root image `f none` of a copy `f : (clawOfList L).Copy T` does not belong to the range
of the branch-vertex restriction `p ↦ f (some p)`. -/
theorem clawOfList_copy_root_notMem_range {V : Type*} {L : List ℕ} {T : Digraph V}
    (f : (clawOfList L).Copy T) :
    f none ∉ Set.range (fun p : Σ i : Fin L.length, Fin L[i] ↦ f (some p)) := by
  rintro ⟨p, hp⟩
  exact clawOfList_copy_root_ne_some f p hp.symm

end Papers.arxiv_2608_06073
