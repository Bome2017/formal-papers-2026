module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuemeng Xu, Zongxi Liu, Junyu Long, Yiming
   Huang, Jiarui Guo, Yangyujia Wang, Jiachen Xu, Dongyuan Yu, Zongwei Lv, Tong Yang,
   "InSituANN: Revisiting IVF for PCIe-Efficient Billion-Scale Vector Search", arXiv:2608.08751,
   https://arxiv.org/abs/2608.08751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08751.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverted File (IVF) Search, Cluster-Major Layout, and Batched L2 Routing

This module formalizes the mathematical properties of IVF search, cluster-major contiguous
memory layout, and batched GPU L2 distance computation in InSituANN (`arXiv:2608.08751`):

- Exact equivalence between sum-minimizing top-`K` selection (Equations (1)-(2),
  `main.tex:339-358`) and threshold-dominance top-`K` (`isMinSumTopK_iff_isTopK`), together
  with finite existence (`exists_isTopK`, `exists_isMinSumTopK`).
- IVF disjoint partitioning, cluster-major contiguous offset layout (`exists_listMajorEquiv`,
  `main.tex:467-473`, `584-590`), exact recovery under full or covering probes
  (`IVFIndex.isFineResult_exact_of_full_probe`, `IVFIndex.isFineResult_exact_of_subset`),
  probe-set monotonicity (`IVFIndex.isFineResult_sum_mono`), and cluster-radius pruning
  bounds (`IVFIndex.dist_lower_bound_of_mem_list`).
- Equation (6) Euclidean squared-distance expansion (`sq_dist_eq_norm_sq_add_sub_two_inner`)
  and batched GEMM form `‖Q_b - C_i‖₂² = ‖Q_b‖₂² + ‖C_i‖₂² - 2 (Q Cᵀ)_{b,i}`
  (`batchSqDistMatrix_eq_norm_sq_sub_two_mul_transpose`, `main.tex:544-554`), plus exact order
  equivalence between Euclidean distance, squared L2 distance, and shifted inner-product scores.
-/

namespace Papers.arxiv_2608_08751

public section

/-! ### Equivalence and Existence of Top-K Selection (Equations (1)-(2)) -/

/-- Sum-minimizing top-`K` selection (Equations (1)-(2), `main.tex:339-358`) is equivalent to
threshold-dominance top-`K`: a size-`K` subset `S ⊆ U` minimizes `∑ x ∈ S, f x` if and only if
every element in `S` has score at most every element in `U \ S`. -/
theorem isMinSumTopK_iff_isTopK {α : Type*} {U : Finset α} {f : α → ℝ} {K : ℕ} {S : Finset α} :
    IsMinSumTopK U f K S ↔ IsTopK U f K S := by
  classical
  constructor
  · intro h
    refine isTopK_iff.mpr ⟨h.subset, h.card_eq, ?_⟩
    intro x hx y hyU hyS
    let T : Finset α := insert y (S.erase x)
    have hTsub : T ⊆ U := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hyU
      · exact h.subset (Finset.mem_of_mem_erase hz')
    have hy_not_erase : y ∉ S.erase x := fun hy' ↦ hyS (Finset.mem_of_mem_erase hy')
    have hTcard : T.card = K := by
      have hpos : 0 < K := by
        rw [← h.card_eq]
        exact Finset.card_pos.mpr ⟨x, hx⟩
      rw [Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hx, h.card_eq]
      exact Nat.sub_add_cancel hpos
    have hsum : ∑ z ∈ S, f z ≤ ∑ z ∈ T, f z := h.sum_le hTsub hTcard
    have hS_split : ∑ z ∈ S, f z = f x + ∑ z ∈ S.erase x, f z :=
      (Finset.add_sum_erase S f hx).symm
    have hT_split : ∑ z ∈ T, f z = f y + ∑ z ∈ S.erase x, f z :=
      Finset.sum_insert hy_not_erase
    linarith
  · intro h
    refine isMinSumTopK_iff.mpr ⟨h.subset, h.card_eq, ?_⟩
    intro T hTU hTK
    have hS_union : (S ∩ T) ∪ (S \ T) = S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hT_union : (S ∩ T) ∪ (T \ S) = T := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hS_disj : Disjoint (S ∩ T) (S \ T) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hT_disj : Disjoint (S ∩ T) (T \ S) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hS_sum : ∑ z ∈ S, f z = ∑ z ∈ S ∩ T, f z + ∑ z ∈ S \ T, f z := by
      calc
        ∑ z ∈ S, f z = ∑ z ∈ (S ∩ T) ∪ (S \ T), f z := by rw [hS_union]
        _ = ∑ z ∈ S ∩ T, f z + ∑ z ∈ S \ T, f z := Finset.sum_union hS_disj
    have hT_sum : ∑ z ∈ T, f z = ∑ z ∈ S ∩ T, f z + ∑ z ∈ T \ S, f z := by
      calc
        ∑ z ∈ T, f z = ∑ z ∈ (S ∩ T) ∪ (T \ S), f z := by rw [hT_union]
        _ = ∑ z ∈ S ∩ T, f z + ∑ z ∈ T \ S, f z := Finset.sum_union hT_disj
    have hcard_eq : (S \ T).card = (T \ S).card := by
      have h1 : (S ∩ T).card + (S \ T).card = K := by
        rw [← Finset.card_union_of_disjoint hS_disj, hS_union, h.card_eq]
      have h2 : (S ∩ T).card + (T \ S).card = K := by
        rw [← Finset.card_union_of_disjoint hT_disj, hT_union, hTK]
      omega
    rw [hS_sum, hT_sum]
    refine add_le_add le_rfl ?_
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (S \ T) f hne
      have haS : a ∈ S := (Finset.mem_sdiff.mp ha_mem).1
      have hle_left : ∑ z ∈ S \ T, f z ≤ ((S \ T).card : ℝ) * f a := by
        calc
          ∑ z ∈ S \ T, f z ≤ ∑ _z ∈ S \ T, f a :=
            Finset.sum_le_sum fun z hz ↦ ha_max z hz
          _ = ((S \ T).card : ℝ) * f a := by simp
      have hle_right : ((T \ S).card : ℝ) * f a ≤ ∑ z ∈ T \ S, f z := by
        calc
          ((T \ S).card : ℝ) * f a = ∑ _z ∈ T \ S, f a := by simp
          _ ≤ ∑ z ∈ T \ S, f z := Finset.sum_le_sum fun z hz ↦ by
            have hzT : z ∈ T := (Finset.mem_sdiff.mp hz).1
            have hzS : z ∉ S := (Finset.mem_sdiff.mp hz).2
            exact h.le_of_notMem haS (hTU hzT) hzS
      rw [hcard_eq] at hle_left
      exact le_trans hle_left hle_right
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hne' : T \ S = ∅ := by
        rw [← Finset.card_eq_zero, ← hcard_eq, hne, Finset.card_empty]
      simp [hne, hne']

/-- Every finite candidate pool `U` with `K ≤ U.card` admits a threshold-dominance top-`K`
subset. -/
theorem exists_isTopK {α : Type*} (U : Finset α) (f : α → ℝ) {K : ℕ} (hK : K ≤ U.card) :
    ∃ S : Finset α, IsTopK U f K S := by
  classical
  induction K with
  | zero =>
    exact ⟨∅, isTopK_iff.mpr ⟨Finset.empty_subset U, Finset.card_empty, by simp⟩⟩
  | succ k ih =>
    obtain ⟨S, hS⟩ := ih (Nat.le_of_succ_le hK)
    have hdiff_card : 0 < (U \ S).card := by
      rw [Finset.card_sdiff_of_subset hS.subset, hS.card_eq]
      omega
    obtain ⟨y, hy_diff, hy_min⟩ :=
      Finset.exists_min_image (U \ S) f (Finset.card_pos.mp hdiff_card)
    have hyU : y ∈ U := (Finset.mem_sdiff.mp hy_diff).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy_diff).2
    refine ⟨insert y S, isTopK_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.insert_subset_iff.mpr ⟨hyU, hS.subset⟩
    · rw [Finset.card_insert_of_notMem hyS, hS.card_eq]
    · intro x hx z hzU hz_not
      have hzS : z ∉ S := fun hz' ↦ hz_not (Finset.mem_insert_of_mem hz')
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hy_min z (Finset.mem_sdiff.mpr ⟨hzU, hzS⟩)
      · exact hS.le_of_notMem hxS hzU hzS

/-- Every finite candidate pool `U` with `K ≤ U.card` admits a sum-minimizing top-`K` subset
(Equations (1)-(2)). -/
theorem exists_isMinSumTopK {α : Type*} (U : Finset α) (f : α → ℝ) {K : ℕ} (hK : K ≤ U.card) :
    ∃ S : Finset α, IsMinSumTopK U f K S := by
  obtain ⟨S, hS⟩ := exists_isTopK U f hK
  exact ⟨S, isMinSumTopK_iff_isTopK.mpr hS⟩

/-! ### IVF Partitioning and Cluster-Major Contiguous Layout (§2.1, §3.1, §4.2) -/

namespace IVFIndex

variable {X : Type*} [PseudoMetricSpace X] {n m : ℕ}

/-- Distinct inverted lists of an IVF index are pairwise disjoint (`main.tex:328-334`). -/
theorem pairwiseDisjoint_lists (idx : IVFIndex X n m) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) idx.list := by
  intro i _ j _ hij
  change Disjoint (idx.list i) (idx.list j)
  rw [Finset.disjoint_left]
  intro k hki hkj
  rw [mem_list_iff] at hki hkj
  exact hij (hki.symm.trans hkj)

/-- Probing all `m` centroids recovers the entire database `Fin n`. -/
@[simp]
theorem probedPool_univ (idx : IVFIndex X n m) :
    idx.probedPool Finset.univ = Finset.univ := by
  ext k
  simp

/-- The cardinality of a probed candidate pool equals the sum of its selected list lengths. -/
theorem card_probedPool_eq_sum (idx : IVFIndex X n m) (probed : Finset (Fin m)) :
    (idx.probedPool probed).card = ∑ i ∈ probed, (idx.list i).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑probed) idx.list :=
    idx.pairwiseDisjoint_lists.subset (by intro _ _; simp)
  rw [probedPool_eq_biUnion]
  exact Finset.card_biUnion hdisj

/-- Inverted list lengths sum to the total database size `n`. -/
theorem sum_card_lists_eq (idx : IVFIndex X n m) :
    ∑ i : Fin m, (idx.list i).card = n := by
  have h := idx.card_probedPool_eq_sum Finset.univ
  rw [probedPool_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- For `i < j`, cluster `i`'s contiguous slice ends at or before cluster `j`'s offset. -/
theorem listOffset_add_card_le_listOffset_of_lt (idx : IVFIndex X n m) {i j : Fin m}
    (hij : i < j) : idx.listOffset i + (idx.list i).card ≤ idx.listOffset j := by
  rw [listOffset_eq_sum, listOffset_eq_sum]
  have hsub :
      insert i (Finset.univ.filter fun k : Fin m ↦ k < i) ⊆
        Finset.univ.filter fun k : Fin m ↦ k < j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk').2 hij⟩
  have hi_not : i ∉ Finset.univ.filter (fun k : Fin m ↦ k < i) := by simp
  calc
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < i), (idx.list k).card) + (idx.list i).card
        = ∑ k ∈ insert i (Finset.univ.filter fun k : Fin m ↦ k < i), (idx.list k).card := by
          rw [Finset.sum_insert hi_not, add_comm]
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), (idx.list k).card :=
          Finset.sum_le_sum_of_subset hsub

/-- Every cluster's contiguous range `[listOffset i, listOffset i + (list i).card)` fits inside
`Fin n`. -/
theorem listOffset_add_card_le (idx : IVFIndex X n m) (i : Fin m) :
    idx.listOffset i + (idx.list i).card ≤ n := by
  rw [listOffset_eq_sum]
  have hi_not : i ∉ Finset.univ.filter (fun k : Fin m ↦ k < i) := by simp
  calc
    (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < i), (idx.list k).card) + (idx.list i).card
        = ∑ k ∈ insert i (Finset.univ.filter fun k : Fin m ↦ k < i), (idx.list k).card := by
          rw [Finset.sum_insert hi_not, add_comm]
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)), (idx.list k).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n := idx.sum_card_lists_eq

/-- Contiguous host-memory slot range assigned to cluster `i` in cluster-major order
(`main.tex:469-473`, `584-590`). -/
def listRange (idx : IVFIndex X n m) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦
    idx.listOffset i ≤ p.val ∧ p.val < idx.listOffset i + (idx.list i).card

/-- Membership characterization for `listRange`. -/
theorem mem_listRange_iff (idx : IVFIndex X n m) (i : Fin m) (p : Fin n) :
    p ∈ idx.listRange i ↔
      idx.listOffset i ≤ p.val ∧ p.val < idx.listOffset i + (idx.list i).card := by
  simp [listRange]

/-- Cluster `i`'s contiguous range has cardinality equal to `(idx.list i).card`. -/
theorem card_listRange_eq_card_list (idx : IVFIndex X n m) (i : Fin m) :
    (idx.listRange i).card = (idx.list i).card := by
  have hbound : idx.listOffset i + (idx.list i).card ≤ n := idx.listOffset_add_card_le i
  let f : Fin (idx.list i).card → Fin n :=
    fun t ↦ ⟨idx.listOffset i + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) hbound⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    ext
    have hval : idx.listOffset i + a.val = idx.listOffset i + b.val := congrArg Fin.val hab
    omega
  have himg : Finset.univ.image f = idx.listRange i := by
    ext p
    rw [Finset.mem_image, mem_listRange_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt _⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨p.val - idx.listOffset i, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [f]
      omega
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Contiguous cluster ranges for distinct centroids are pairwise disjoint. -/
theorem pairwiseDisjoint_listRange (idx : IVFIndex X n m) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) idx.listRange := by
  intro i _ j _ hij
  change Disjoint (idx.listRange i) (idx.listRange j)
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rw [mem_listRange_iff] at hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := idx.listOffset_add_card_le_listOffset_of_lt hlt
    omega
  · have h := idx.listOffset_add_card_le_listOffset_of_lt hgt
    omega

/-- Cluster-major storage equivalence (`main.tex:469-473`, `584-590`): there exists a permutation
`e : Fin n ≃ Fin n` reordering the database into cluster-major layout so that every inverted
list `L_i` occupies the exact contiguous host-memory range
`[listOffset i, listOffset i + |L_i|)`. -/
theorem exists_listMajorEquiv (idx : IVFIndex X n m) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin m, ∀ k : Fin n,
      k ∈ idx.list i ↔
        idx.listOffset i ≤ (e k).val ∧ (e k).val < idx.listOffset i + (idx.list i).card := by
  classical
  have hlocal : ∀ i : Fin m, Nonempty (↥(idx.list i) ≃ ↥(idx.listRange i)) := by
    intro i
    have hcard : Fintype.card ↥(idx.list i) = Fintype.card ↥(idx.listRange i) := by
      rw [Fintype.card_coe, Fintype.card_coe, idx.card_listRange_eq_card_list i]
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let eLocal : ∀ i : Fin m, ↥(idx.list i) ≃ ↥(idx.listRange i) :=
    fun i ↦ Classical.choice (hlocal i)
  let f : Fin n → Fin n := fun k ↦
    (eLocal (idx.assign k) ⟨k, (idx.mem_list_iff _ _).mpr rfl⟩).val
  have hf_mem : ∀ k : Fin n, f k ∈ idx.listRange (idx.assign k) := fun k ↦
    (eLocal (idx.assign k) ⟨k, (idx.mem_list_iff _ _).mpr rfl⟩).property
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfk
    have hassign : idx.assign k₁ = idx.assign k₂ := by
      by_contra hne
      have hdisj := idx.pairwiseDisjoint_listRange (Finset.mem_univ (idx.assign k₁))
        (Finset.mem_univ (idx.assign k₂)) hne
      have h1 := hf_mem k₁
      have h2 := hf_mem k₂
      rw [hfk] at h1
      exact Finset.disjoint_left.mp hdisj h1 h2
    have hfk2 :
        (eLocal (idx.assign k₂) ⟨k₂, (idx.mem_list_iff _ _).mpr rfl⟩).val =
          (eLocal (idx.assign k₁) ⟨k₂, (idx.mem_list_iff _ _).mpr hassign.symm⟩).val := by
      have hgen : ∀ (j : Fin m) (hj : idx.assign k₂ = j),
          (eLocal (idx.assign k₂) ⟨k₂, (idx.mem_list_iff _ _).mpr rfl⟩).val =
            (eLocal j ⟨k₂, (idx.mem_list_iff _ _).mpr hj⟩).val := by
        intro j hj
        cases hj
        rfl
      exact hgen (idx.assign k₁) hassign.symm
    have hsub : (⟨k₁,
        (idx.mem_list_iff (idx.assign k₁) k₁).mpr rfl⟩ : ↥(idx.list (idx.assign k₁))) =
        ⟨k₂, (idx.mem_list_iff (idx.assign k₁) k₂).mpr hassign.symm⟩ :=
      (eLocal (idx.assign k₁)).injective (Subtype.ext (hfk.trans hfk2))
    exact congrArg Subtype.val hsub
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
  intro i k
  rw [← idx.mem_listRange_iff i (Equiv.ofBijective f hf_bij k)]
  change k ∈ idx.list i ↔ f k ∈ idx.listRange i
  constructor
  · intro hk
    have hassign : idx.assign k = i := (idx.mem_list_iff i k).mp hk
    simpa [hassign] using hf_mem k
  · intro hfk
    by_contra hk
    have hne : idx.assign k ≠ i := fun h ↦ hk ((idx.mem_list_iff i k).mpr h)
    have hdisj := idx.pairwiseDisjoint_listRange (Finset.mem_univ (idx.assign k))
      (Finset.mem_univ i) hne
    exact Finset.disjoint_left.mp hdisj (hf_mem k) hfk

/-! ### IVF Coarse/Fine Search Guarantees and Voronoi Lower Bounds -/

/-- Whenever `P ≤ m`, an exact coarse probe set of size `P` exists (Equation (1)). -/
theorem exists_isCoarseProbe (idx : IVFIndex X n m) (q : X) {P : ℕ} (hP : P ≤ m) :
    ∃ probed : Finset (Fin m), idx.IsCoarseProbe q P probed := by
  have hcard : P ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hP
  obtain ⟨probed, hprobed⟩ :=
    exists_isMinSumTopK Finset.univ (fun i ↦ dist q (idx.centroids i)) hcard
  exact ⟨probed, (idx.isCoarseProbe_iff q P probed).mpr hprobed⟩

/-- Whenever `K ≤ |⋃_{i ∈ probed} L_i|`, an exact fine-search top-`K` result exists
(Equation (2)). -/
theorem exists_isFineResult (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m)) {K : ℕ}
    (hK : K ≤ (idx.probedPool probed).card) :
    ∃ res : Finset (Fin n), idx.IsFineResult q probed K res := by
  obtain ⟨res, hres⟩ := exists_isMinSumTopK (idx.probedPool probed) (fun k ↦ dist q (idx.db k)) hK
  exact ⟨res, (idx.isFineResult_iff q probed K res).mpr hres⟩

/-- Fine search over all `m` clusters coincides identically with exact `K`-NN search. -/
theorem isFineResult_univ_iff_isExactKNN (idx : IVFIndex X n m) (q : X) (K : ℕ)
    (res : Finset (Fin n)) :
    idx.IsFineResult q Finset.univ K res ↔ idx.IsExactKNN q K res := by
  rw [isFineResult_iff, isExactKNN_iff, probedPool_univ]

/-- Probing all `m = N_list` centroids guarantees exact `K`-NN recovery. -/
theorem isFineResult_exact_of_full_probe (idx : IVFIndex X n m) (q : X)
    {probed : Finset (Fin m)} {K : ℕ} {res : Finset (Fin n)}
    (hP : idx.IsCoarseProbe q m probed) (hres : idx.IsFineResult q probed K res) :
    idx.IsExactKNN q K res := by
  have hP' := (idx.isCoarseProbe_iff q m probed).mp hP
  have huniv : probed = Finset.univ :=
    Finset.eq_univ_of_card probed (by simpa using hP'.card_eq)
  rw [huniv] at hres
  exact (idx.isFineResult_univ_iff_isExactKNN q K res).mp hres

/-- If an exact `K`-NN result `exactRes` is contained in the probed lists, then every IVF fine
search result achieves the exact optimal `K`-NN distance sum and is itself an exact `K`-NN
solution. -/
theorem isFineResult_exact_of_subset (idx : IVFIndex X n m) (q : X) {probed : Finset (Fin m)}
    {K : ℕ} {exactRes fineRes : Finset (Fin n)}
    (hExact : idx.IsExactKNN q K exactRes) (hSub : exactRes ⊆ idx.probedPool probed)
    (hFine : idx.IsFineResult q probed K fineRes) :
    idx.IsExactKNN q K fineRes ∧
      ∑ k ∈ fineRes, dist q (idx.db k) = ∑ k ∈ exactRes, dist q (idx.db k) := by
  have hExact' := (idx.isExactKNN_iff q K exactRes).mp hExact
  have hFine' := (idx.isFineResult_iff q probed K fineRes).mp hFine
  have hle1 : ∑ k ∈ fineRes, dist q (idx.db k) ≤ ∑ k ∈ exactRes, dist q (idx.db k) :=
    hFine'.sum_le hSub hExact'.card_eq
  have hle2 : ∑ k ∈ exactRes, dist q (idx.db k) ≤ ∑ k ∈ fineRes, dist q (idx.db k) :=
    hExact'.sum_le (Finset.subset_univ _) hFine'.card_eq
  have heq : ∑ k ∈ fineRes, dist q (idx.db k) = ∑ k ∈ exactRes, dist q (idx.db k) :=
    le_antisymm hle1 hle2
  refine ⟨(idx.isExactKNN_iff q K fineRes).mpr (isMinSumTopK_iff.mpr
    ⟨Finset.subset_univ _, hFine'.card_eq, ?_⟩), heq⟩
  intro T hTU hTK
  rw [heq]
  exact hExact'.sum_le hTU hTK

/-- Expanding the probed cluster set monotonically improves or preserves the optimal fine-search
distance sum. -/
theorem isFineResult_sum_mono (idx : IVFIndex X n m) (q : X) {I₁ I₂ : Finset (Fin m)}
    {K : ℕ} {res₁ res₂ : Finset (Fin n)} (hI : I₁ ⊆ I₂)
    (h₁ : idx.IsFineResult q I₁ K res₁) (h₂ : idx.IsFineResult q I₂ K res₂) :
    ∑ k ∈ res₂, dist q (idx.db k) ≤ ∑ k ∈ res₁, dist q (idx.db k) := by
  have h₁' := (idx.isFineResult_iff q I₁ K res₁).mp h₁
  have h₂' := (idx.isFineResult_iff q I₂ K res₂).mp h₂
  exact h₂'.sum_le (h₁'.subset.trans (idx.probedPool_mono hI)) h₁'.card_eq

/-- Cluster-radius pruning lower bound: if every vector in inverted list `L_i` lies within radius
`R` of centroid `c_i`, then every `k ∈ L_i` satisfies `dist q c_i - R ≤ dist q (db k)`. -/
theorem dist_lower_bound_of_mem_list (idx : IVFIndex X n m) (q : X) {i : Fin m} {k : Fin n}
    {R : ℝ} (hR : ∀ j ∈ idx.list i, dist (idx.db j) (idx.centroids i) ≤ R)
    (hk : k ∈ idx.list i) :
    dist q (idx.centroids i) - R ≤ dist q (idx.db k) := by
  have htri : dist q (idx.centroids i) ≤ dist q (idx.db k) + dist (idx.db k) (idx.centroids i) :=
    dist_triangle q (idx.db k) (idx.centroids i)
  have hrad := hR k hk
  linarith

/-- Nearest-centroid optimality ensures a vector `k ∈ L_i` has residual distance at most its
distance to any other centroid `j`. -/
theorem residual_dist_le_of_mem_list (idx : IVFIndex X n m) {i : Fin m} {k : Fin n}
    (hk : k ∈ idx.list i) (j : Fin m) :
    dist (idx.db k) (idx.centroids i) ≤ dist (idx.db k) (idx.centroids j) := by
  rw [mem_list_iff] at hk
  rw [← hk]
  exact idx.assign_optimal k j

end IVFIndex

/-! ### Dense GPU L2 Distance Expansion and Batched GEMM Form (Equation (6), §4.1) -/

/-- Equation (6) (`main.tex:548-550`): squared L2 distance expansion
`‖q - c‖₂² = ‖q‖₂² + ‖c‖₂² - 2 ⟨q, c⟩` in any real inner product space. -/
theorem sq_dist_eq_norm_sq_add_sub_two_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q c : E) :
    ‖q - c‖ ^ 2 = ‖q‖ ^ 2 + ‖c‖ ^ 2 - 2 * inner ℝ q c := by
  rw [norm_sub_sq_real]
  ring

/-- Batched GEMM identity for GPU coarse search (§4.1, `main.tex:545-553`):
`(D_{Q,C})_{b,i} = ‖Q_b - C_i‖₂² = ‖Q_b‖₂² + ‖C_i‖₂² - 2 (Q Cᵀ)_{b,i}`. -/
theorem batchSqDistMatrix_eq_norm_sq_sub_two_mul_transpose {B m d : ℕ}
    (queries : Fin B → EuclideanSpace ℝ (Fin d)) (centroids : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin B) (i : Fin m) :
    batchSqDistMatrix queries centroids b i =
      ‖queries b‖ ^ 2 + ‖centroids i‖ ^ 2 -
        2 * (rowMatrix queries * (rowMatrix centroids).transpose) b i := by
  rw [batchSqDistMatrix_apply, sq_dist_eq_norm_sq_add_sub_two_inner]
  have hinner :
      inner ℝ (queries b) (centroids i) =
        (rowMatrix queries * (rowMatrix centroids).transpose) b i := by
    rw [PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [rowMatrix_apply, Matrix.transpose_apply, mul_comm]
  rw [hinner]

/-- Squared Euclidean distance preserves distance ordering identically. -/
theorem sq_dist_le_iff_dist_le {E : Type*} [NormedAddCommGroup E] (q x y : E) :
    ‖q - x‖ ^ 2 ≤ ‖q - y‖ ^ 2 ↔ dist q x ≤ dist q y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Top-`K` selection under squared L2 distance coincides identically with top-`K` selection under
Euclidean distance. -/
theorem isTopK_sq_dist_iff_dist {E : Type*} [NormedAddCommGroup E] {α : Type*} {U : Finset α}
    {v : α → E} {q : E} {K : ℕ} {S : Finset α} :
    IsTopK U (fun a ↦ ‖q - v a‖ ^ 2) K S ↔ IsTopK U (fun a ↦ dist q (v a)) K S := by
  constructor
  · intro h
    refine isTopK_iff.mpr ⟨h.subset, h.card_eq, fun x hx y hyU hyS ↦ ?_⟩
    exact (sq_dist_le_iff_dist_le q (v x) (v y)).mp (h.le_of_notMem hx hyU hyS)
  · intro h
    refine isTopK_iff.mpr ⟨h.subset, h.card_eq, fun x hx y hyU hyS ↦ ?_⟩
    exact (sq_dist_le_iff_dist_le q (v x) (v y)).mpr (h.le_of_notMem hx hyU hyS)

/-- For fixed query `q`, omitting the query-constant term `‖q‖₂²` from Equation (6) leaves
coarse-search top-`K` selection unchanged. -/
theorem isTopK_sq_dist_iff_reduced_score {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : Type*} {U : Finset α} {v : α → E} {q : E} {K : ℕ}
    {S : Finset α} :
    IsTopK U (fun a ↦ ‖q - v a‖ ^ 2) K S ↔
      IsTopK U (fun a ↦ ‖v a‖ ^ 2 - 2 * inner ℝ q (v a)) K S := by
  have hscore : ∀ a : α, ‖q - v a‖ ^ 2 = ‖q‖ ^ 2 + (‖v a‖ ^ 2 - 2 * inner ℝ q (v a)) := by
    intro a
    rw [sq_dist_eq_norm_sq_add_sub_two_inner]
    ring
  constructor
  · intro h
    refine isTopK_iff.mpr ⟨h.subset, h.card_eq, fun x hx y hyU hyS ↦ ?_⟩
    have hxy := h.le_of_notMem hx hyU hyS
    rw [hscore x, hscore y] at hxy
    linarith
  · intro h
    refine isTopK_iff.mpr ⟨h.subset, h.card_eq, fun x hx y hyU hyS ↦ ?_⟩
    have hxy := h.le_of_notMem hx hyU hyS
    rw [hscore x, hscore y]
    linarith

end

end Papers.arxiv_2608_08751
