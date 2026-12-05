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

public import Papers.arxiv_2608_08751.IVF
public import Papers.arxiv_2608_08751.ProductQuantization

import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Top-K Merging, PQ Pruning Guarantees, Pipeline Bounds, and Witnesses

This module formalizes the cross-stage algorithmic guarantees of InSituANN (`arXiv:2608.08751`):

- Exact global top-`K` optimality of partitioned/covered local top-`K` merging
  (`hierarchical_topK_merge_exact`, covering CPU worker merges `main.tex:510-512`, `597-599`,
  GPU tiled coarse top-`P` selection `main.tex:567-569`, and chunked GPU PQ scanning
  `main.tex:673-683`).
- Two-level chunk-to-group-to-query hierarchical merging and equivalence with fused-first
  candidate generation (`twoLevel_chunkGroup_merge_exact`,
  `fusedFirst_eq_twoLevel_optimal_sum`, `main.tex:685-705`).
- InSituANN-PQ ranking semantics, full-budget equivalence with InSituANN-Flat, and margin-based
  exact recall preservation under bounded Residual-PQ distortion
  (`IVFIndex.isPQRerankResult_eq_flat_of_budget_ge`,
  `IVFIndex.isPQRerankResult_exact_of_margin`, `main.tex:404-407`, `528-535`, `641-643`).
- Exact PCIe handoff cardinality bounds (`coarse_handoff_total_eq`,
  `coarse_handoff_lt_full_matrix`, `pq_handoff_total_le`, `main.tex:562-566`, `692-695`,
  `724-732`).
- One-batch-deep producer-consumer GPU/CPU pipeline makespan bounds, steady-state closed form,
  speedup ceiling `≤ 2`, and asymptotic speedup limit `(g + c) / max g c`
  (`pipelineMakespan_le_serialMakespan`, `pipelineMakespan_ge_max_sum`,
  `pipelineMakespan_const`, `pipeline_speedup_le_two`, `pipeline_asymptotic_speedup`,
  `main.tex:706-722`).
- Snapshot-delta update overlay exactness (`snapshotDelta_topK_exact`, Appendix A
  `main.tex:1093-1119`) and unconditional non-degenerate intended-domain witnesses.
-/

namespace Papers.arxiv_2608_08751

public section

/-! ### Exact Hierarchical Top-K Merging and Fused-First Equivalence (§3.2, §4.1, §4.4) -/

/-- Exactness of partitioned or covered local top-`K` merging (`main.tex:510-512`, `567-569`,
`597-599`, `673-690`): if `U = ⋃_{r ∈ I} chunks r`, each `localTop r` is a local
top-`min K (chunks r).card` subset of `chunks r`, and `S` is a top-`min K M.card` subset of
`M = ⋃_{r ∈ I} localTop r`, then `S` is an exact global top-`min K U.card` (and sum-minimizing)
subset of `U`. -/
theorem hierarchical_topK_merge_exact {α ι : Type*} [DecidableEq α] (I : Finset ι)
    (chunks localTop : ι → Finset α) (f : α → ℝ) (K : ℕ) (S : Finset α)
    (hlocal : ∀ r ∈ I, IsTopK (chunks r) f (min K (chunks r).card) (localTop r))
    (hS : IsTopK (I.biUnion localTop) f (min K (I.biUnion localTop).card) S) :
    IsTopK (I.biUnion chunks) f (min K (I.biUnion chunks).card) S ∧
      IsMinSumTopK (I.biUnion chunks) f (min K (I.biUnion chunks).card) S := by
  set U : Finset α := I.biUnion chunks
  set M : Finset α := I.biUnion localTop
  have hMU : M ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hrI, hxr⟩
    exact Finset.mem_biUnion.mpr ⟨r, hrI, (hlocal r hrI).subset hxr⟩
  have hmin_eq : min K M.card = min K U.card := by
    by_cases hbig : ∃ r ∈ I, K ≤ (chunks r).card
    · rcases hbig with ⟨r, hrI, hrK⟩
      have hcard_r : (localTop r).card = K := by
        rw [(hlocal r hrI).card_eq, Nat.min_eq_left hrK]
      have hsub_r : localTop r ⊆ M := Finset.subset_biUnion_of_mem localTop hrI
      have hKM : K ≤ M.card := by
        rw [← hcard_r]
        exact Finset.card_le_card hsub_r
      have hKU : K ≤ U.card := le_trans hKM (Finset.card_le_card hMU)
      rw [Nat.min_eq_left hKM, Nat.min_eq_left hKU]
    · push Not at hbig
      have hMeqU : M = U := by
        refine Finset.biUnion_congr rfl fun r hrI ↦ ?_
        have hlt : (chunks r).card < K := hbig r hrI
        have hcard_r : (localTop r).card = (chunks r).card := by
          rw [(hlocal r hrI).card_eq, Nat.min_eq_right (Nat.le_of_lt hlt)]
        exact Finset.eq_of_subset_of_card_le (hlocal r hrI).subset (le_of_eq hcard_r.symm)
      rw [hMeqU]
  have hTop : IsTopK U f (min K U.card) S := by
    refine isTopK_iff.mpr ⟨hS.subset.trans hMU, hS.card_eq.trans hmin_eq, ?_⟩
    intro x hxS y hyU hyS
    by_cases hyM : y ∈ M
    · exact hS.le_of_notMem hxS hyM hyS
    · rcases Finset.mem_biUnion.mp hyU with ⟨r, hrI, hyr⟩
      have hsub_r : localTop r ⊆ M := Finset.subset_biUnion_of_mem localTop hrI
      have hy_not_r : y ∉ localTop r := fun hmem ↦ hyM (hsub_r hmem)
      have hrK : K ≤ (chunks r).card := by
        by_contra hlt
        push Not at hlt
        have hcard_r : (localTop r).card = (chunks r).card := by
          rw [(hlocal r hrI).card_eq, Nat.min_eq_right (Nat.le_of_lt hlt)]
        have heq_r : localTop r = chunks r :=
          Finset.eq_of_subset_of_card_le (hlocal r hrI).subset (le_of_eq hcard_r.symm)
        exact hy_not_r (heq_r ▸ hyr)
      have hcard_r : (localTop r).card = K := by
        rw [(hlocal r hrI).card_eq, Nat.min_eq_left hrK]
      have hKM : K ≤ M.card := by
        rw [← hcard_r]
        exact Finset.card_le_card hsub_r
      have hScard : S.card = K := by
        rw [hS.card_eq, Nat.min_eq_left hKM]
      by_cases hxr : x ∈ localTop r
      · exact (hlocal r hrI).le_of_notMem hxr hyr hy_not_r
      · have hnot_sub : ¬(localTop r ⊆ S) := by
          intro hsub_S
          have heq_S : localTop r = S :=
            Finset.eq_of_subset_of_card_le hsub_S (by rw [hcard_r, hScard])
          exact hxr (heq_S ▸ hxS)
        rw [Finset.not_subset] at hnot_sub
        rcases hnot_sub with ⟨z, hzr, hzS⟩
        have hxz : f x ≤ f z := hS.le_of_notMem hxS (hsub_r hzr) hzS
        have hzy : f z ≤ f y := (hlocal r hrI).le_of_notMem hzr hyr hy_not_r
        exact le_trans hxz hzy
  exact ⟨hTop, isMinSumTopK_iff_isTopK.mpr hTop⟩

/-- Two-level chunk-group-query hierarchical candidate merging (`main.tex:685-691`): merging
chunk-local top-`K` sets into group-level top-`K` sets and then into a final per-query top-`K`
set yields an exact global top-`min K |U|` result over all probed chunks. -/
theorem twoLevel_chunkGroup_merge_exact {α γ ι : Type*} [DecidableEq α] (G : Finset γ)
    (chunksOf : γ → Finset ι) (chunk localTop : ι → Finset α) (groupTop : γ → Finset α)
    (f : α → ℝ) (K : ℕ) (S : Finset α)
    (hChunk : ∀ g ∈ G, ∀ c ∈ chunksOf g,
      IsTopK (chunk c) f (min K (chunk c).card) (localTop c))
    (hGroup : ∀ g ∈ G,
      IsTopK ((chunksOf g).biUnion localTop) f
        (min K ((chunksOf g).biUnion localTop).card) (groupTop g))
    (hFinal : IsTopK (G.biUnion groupTop) f (min K (G.biUnion groupTop).card) S) :
    IsTopK (G.biUnion fun g ↦ (chunksOf g).biUnion chunk) f
        (min K (G.biUnion fun g ↦ (chunksOf g).biUnion chunk).card) S ∧
      IsMinSumTopK (G.biUnion fun g ↦ (chunksOf g).biUnion chunk) f
        (min K (G.biUnion fun g ↦ (chunksOf g).biUnion chunk).card) S := by
  have hGroupExact : ∀ g ∈ G,
      IsTopK ((chunksOf g).biUnion chunk) f
        (min K ((chunksOf g).biUnion chunk).card) (groupTop g) := fun g hg ↦
    (hierarchical_topK_merge_exact (chunksOf g) chunk localTop f K (groupTop g)
      (hChunk g hg) (hGroup g hg)).1
  exact hierarchical_topK_merge_exact G (fun g ↦ (chunksOf g).biUnion chunk) groupTop f K S
    hGroupExact hFinal

/-- Fused-first equivalence (`main.tex:697-705`): fusing chunk scanning directly into group-level
top-`K` emission produces the exact same optimal objective sum as two-level chunk-then-group
hierarchical merging. -/
theorem fusedFirst_eq_twoLevel_optimal_sum {α γ ι : Type*} [DecidableEq α] (G : Finset γ)
    (chunksOf : γ → Finset ι) (chunk localTop : ι → Finset α)
    (groupTopTwoLevel groupTopFused : γ → Finset α) (f : α → ℝ) (K : ℕ)
    (S_twoLevel S_fused : Finset α)
    (hChunk : ∀ g ∈ G, ∀ c ∈ chunksOf g,
      IsTopK (chunk c) f (min K (chunk c).card) (localTop c))
    (hGroupTwo : ∀ g ∈ G,
      IsTopK ((chunksOf g).biUnion localTop) f
        (min K ((chunksOf g).biUnion localTop).card) (groupTopTwoLevel g))
    (hFinalTwo :
      IsTopK (G.biUnion groupTopTwoLevel) f (min K (G.biUnion groupTopTwoLevel).card) S_twoLevel)
    (hGroupFused : ∀ g ∈ G,
      IsTopK ((chunksOf g).biUnion chunk) f
        (min K ((chunksOf g).biUnion chunk).card) (groupTopFused g))
    (hFinalFused :
      IsTopK (G.biUnion groupTopFused) f (min K (G.biUnion groupTopFused).card) S_fused) :
    ∑ x ∈ S_fused, f x = ∑ x ∈ S_twoLevel, f x := by
  have hTwo := (twoLevel_chunkGroup_merge_exact G chunksOf chunk localTop groupTopTwoLevel f K
    S_twoLevel hChunk hGroupTwo hFinalTwo).2
  have hFused := (hierarchical_topK_merge_exact G (fun g ↦ (chunksOf g).biUnion chunk)
    groupTopFused f K S_fused hGroupFused hFinalFused).2
  exact hFused.sum_eq hTwo

/-! ### InSituANN-PQ Candidate Pruning Semantics and Recall Preservation (§2.2, §4.3, §4.4) -/

namespace IVFIndex

/-- When the GPU PQ candidate budget `nRerank` is at least the probed pool size, selecting a
top-`min nRerank |probedPool|` candidate set retains all probed vectors, so InSituANN-PQ
reduces identically to InSituANN-Flat (`main.tex:404-407`, `528-533`). -/
theorem isPQRerankResult_eq_flat_of_budget_ge {X : Type*} [PseudoMetricSpace X] {n m : ℕ}
    (idx : IVFIndex X n m) (q : X) (probed : Finset (Fin m)) (nRerank K : ℕ)
    (score : Fin n → ℝ) (rerank res : Finset (Fin n))
    (hBudget : (idx.probedPool probed).card ≤ nRerank)
    (hRerankTop : IsTopK (idx.probedPool probed) score
      (min nRerank (idx.probedPool probed).card) rerank)
    (hPQ : idx.IsPQRerankResult q probed nRerank K rerank res) :
    idx.IsFineResult q probed K res := by
  have hcard : rerank.card = (idx.probedPool probed).card := by
    rw [hRerankTop.card_eq, Nat.min_eq_right hBudget]
  have heq : rerank = idx.probedPool probed :=
    Finset.eq_of_subset_of_card_le hRerankTop.subset (le_of_eq hcard.symm)
  have hPQ' := (idx.isPQRerankResult_iff q probed nRerank K rerank res).mp hPQ
  rw [heq] at hPQ'
  exact (idx.isFineResult_iff q probed K res).mpr hPQ'.2.2

/-- Exact recall preservation of InSituANN-PQ under bounded Residual-PQ distortion
(`main.tex:616-644`, `692-695`): if every probed vector has residual quantization error at most
`ε`, GPU pruning selects a top-`nRerank` set under `residualADCDist`, and for every true
InSituANN-Flat top-`K` vector `k` at most `nRerank` probed vectors lie within `2ε` of its
distance to `q`, then all true Flat top-`K` vectors survive GPU pruning and CPU exact
re-ranking achieves the exact optimal InSituANN-Flat solution. -/
theorem isPQRerankResult_exact_of_margin {M s Kcb n m : ℕ}
    (idx : IVFIndex (EuclideanSpace ℝ (Fin (M * s))) n m)
    (cb : PQCodebook M s Kcb) (code : Fin n → Fin M → Fin Kcb)
    (q : EuclideanSpace ℝ (Fin (M * s))) (probed : Finset (Fin m)) (nRerank K : ℕ)
    (rerank flatRes pqRes : Finset (Fin n)) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hErr : ∀ k ∈ idx.probedPool probed,
      dist (idx.db k - idx.centroids (idx.assign k)) (cb.decode (code k)) ≤ ε)
    (hFlat : idx.IsFineResult q probed K flatRes)
    (hRerank : IsTopK (idx.probedPool probed)
      (fun k ↦ cb.residualADCDist q (idx.centroids (idx.assign k)) (code k)) nRerank rerank)
    (hMargin : ∀ k ∈ flatRes,
      ((idx.probedPool probed).filter
        fun j ↦ dist q (idx.db j) ≤ dist q (idx.db k) + 2 * ε).card ≤ nRerank)
    (hPQ : idx.IsPQRerankResult q probed nRerank K rerank pqRes) :
    flatRes ⊆ rerank ∧ idx.IsFineResult q probed K pqRes ∧
      ∑ k ∈ pqRes, dist q (idx.db k) = ∑ k ∈ flatRes, dist q (idx.db k) := by
  have hFlat' := (idx.isFineResult_iff q probed K flatRes).mp hFlat
  have hPQ' := (idx.isPQRerankResult_iff q probed nRerank K rerank pqRes).mp hPQ
  have hSurvive : flatRes ⊆ rerank := by
    intro k hkFlat
    by_contra hkNot
    have hkPool : k ∈ idx.probedPool probed := hFlat'.subset hkFlat
    let ball : Finset (Fin n) := (idx.probedPool probed).filter
      fun j ↦ dist q (idx.db j) ≤ dist q (idx.db k) + 2 * ε
    have hInsertSub : insert k rerank ⊆ ball := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjR
      · exact Finset.mem_filter.mpr ⟨hkPool, by linarith⟩
      · have hjPool : j ∈ idx.probedPool probed := hRerank.subset hjR
        have hApproxLe :
            cb.residualADCDist q (idx.centroids (idx.assign j)) (code j) ≤
              cb.residualADCDist q (idx.centroids (idx.assign k)) (code k) :=
          hRerank.le_of_notMem hjR hkPool hkNot
        have hSqrtLe :
            Real.sqrt (cb.residualADCDist q (idx.centroids (idx.assign j)) (code j)) ≤
              Real.sqrt (cb.residualADCDist q (idx.centroids (idx.assign k)) (code k)) :=
          Real.sqrt_le_sqrt hApproxLe
        have hErrJ := cb.residualPQ_dist_error_le q (idx.db j) (idx.centroids (idx.assign j))
          (code j)
        have hErrK := cb.residualPQ_dist_error_le q (idx.db k) (idx.centroids (idx.assign k))
          (code k)
        have hJle : dist q (idx.db j) -
            Real.sqrt (cb.residualADCDist q (idx.centroids (idx.assign j)) (code j)) ≤ ε :=
          le_trans (le_abs_self _) (le_trans hErrJ (hErr j hjPool))
        have hKle : Real.sqrt (cb.residualADCDist q (idx.centroids (idx.assign k)) (code k)) -
            dist q (idx.db k) ≤ ε := by
          have hneg := neg_le_abs
            (dist q (idx.db k) -
              Real.sqrt (cb.residualADCDist q (idx.centroids (idx.assign k)) (code k)))
          linarith [hErrK, hErr k hkPool]
        exact Finset.mem_filter.mpr ⟨hjPool, by linarith⟩
    have hCardGt : nRerank + 1 ≤ ball.card := by
      have h1 : (insert k rerank).card = nRerank + 1 := by
        rw [Finset.card_insert_of_notMem hkNot, hRerank.card_eq]
      rw [← h1]
      exact Finset.card_le_card hInsertSub
    have hCardLe : ball.card ≤ nRerank := hMargin k hkFlat
    omega
  have hle1 : ∑ k ∈ pqRes, dist q (idx.db k) ≤ ∑ k ∈ flatRes, dist q (idx.db k) :=
    hPQ'.2.2.sum_le hSurvive hFlat'.card_eq
  have hle2 : ∑ k ∈ flatRes, dist q (idx.db k) ≤ ∑ k ∈ pqRes, dist q (idx.db k) :=
    hFlat'.sum_le (hPQ'.2.2.subset.trans hPQ'.1) hPQ'.2.2.card_eq
  have heq : ∑ k ∈ pqRes, dist q (idx.db k) = ∑ k ∈ flatRes, dist q (idx.db k) :=
    le_antisymm hle1 hle2
  refine ⟨hSurvive, ?_, heq⟩
  refine (idx.isFineResult_iff q probed K pqRes).mpr (isMinSumTopK_iff.mpr
    ⟨hPQ'.2.2.subset.trans hPQ'.1, hPQ'.2.2.card_eq, ?_⟩)
  intro T hTU hTK
  rw [heq]
  exact hFlat'.sum_le hTU hTK

end IVFIndex

/-! ### PCIe Handoff Communication Volume Bounds (§4.1, §4.4, §4.5) -/

/-- Coarse routing handoff volume (`main.tex:562-566`, `724-726`): for a batch of `B` queries each
selecting `P` probed list identifiers, total transferred list identifiers equal `B * P`. -/
theorem coarse_handoff_total_eq {B m P : ℕ} (probed : Fin B → Finset (Fin m))
    (hcard : ∀ b : Fin B, (probed b).card = P) :
    ∑ b : Fin B, (probed b).card = B * P := by
  simp [hcard]

/-- On-device top-`P` list selection strictly reduces device-to-host transfer size relative to
returning the full `B × N_list` distance matrix whenever `0 < B` and `P < N_list`
(`main.tex:562-566`). -/
theorem coarse_handoff_lt_full_matrix {B P nList : ℕ} (hB : 0 < B) (hP : P < nList) :
    B * P < B * nList :=
  Nat.mul_lt_mul_of_pos_left hP hB

/-- InSituANN-PQ device-to-host handoff bound (`main.tex:692-695`, `727-732`): for a batch of `B`
queries with per-query rerank budget `nRerank`, total transferred candidate identifiers are at
most `B * nRerank`, independent of probed list lengths. -/
theorem pq_handoff_total_le {B n nRerank : ℕ} (rerank : Fin B → Finset (Fin n))
    (hcard : ∀ b : Fin B, (rerank b).card ≤ nRerank) :
    ∑ b : Fin B, (rerank b).card ≤ B * nRerank := by
  calc
    ∑ b : Fin B, (rerank b).card ≤ ∑ _b : Fin B, nRerank :=
      Finset.sum_le_sum fun b _ ↦ hcard b
    _ = B * nRerank := by simp

/-! ### One-Batch-Deep Producer-Consumer Pipeline Makespan and Speedup (§4.5) -/

private theorem pipeFinish_le_serial_aux (g c : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, 0 ≤ c i) :
    ∀ k : ℕ,
      pipeFinishGPU g c k ≤ (∑ i ∈ Finset.range (k + 1), g i) + ∑ i ∈ Finset.range k, c i ∧
      pipeFinishCPU g c k ≤ serialMakespan g c (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp [serialMakespan_eq_sum]
  | succ k ih =>
    rcases ih with ⟨hGk, hCk⟩
    have hGsucc :
        pipeFinishGPU g c (k + 1) ≤
          (∑ i ∈ Finset.range (k + 2), g i) + ∑ i ∈ Finset.range (k + 1), c i := by
      cases k with
      | zero =>
        simp only [pipeFinishGPU_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        linarith [hc 0]
      | succ j =>
        rw [pipeFinishGPU_add_two]
        have hCk_expand :
            pipeFinishCPU g c j ≤
              (∑ i ∈ Finset.range (j + 2), g i) + ∑ i ∈ Finset.range (j + 2), c i := by
          have hle_j : pipeFinishCPU g c j ≤ pipeFinishCPU g c (j + 1) := by
            rw [pipeFinishCPU_succ]
            linarith [le_max_right (pipeFinishGPU g c (j + 1)) (pipeFinishCPU g c j), hc (j + 1)]
          have hCk_sum :
              serialMakespan g c (j + 2) =
                (∑ i ∈ Finset.range (j + 2), g i) + ∑ i ∈ Finset.range (j + 2), c i := by
            rw [serialMakespan_eq_sum, Finset.sum_add_distrib]
          linarith [hle_j, hCk, hCk_sum]
        have hGk_expand :
            pipeFinishGPU g c (j + 1) ≤
              (∑ i ∈ Finset.range (j + 2), g i) + ∑ i ∈ Finset.range (j + 2), c i := by
          rw [Finset.sum_range_succ c (j + 1)]
          linarith [hGk, hc (j + 1)]
        have hmax :
            max (pipeFinishGPU g c (j + 1)) (pipeFinishCPU g c j) ≤
              (∑ i ∈ Finset.range (j + 2), g i) + ∑ i ∈ Finset.range (j + 2), c i :=
          max_le hGk_expand hCk_expand
        rw [Finset.sum_range_succ g (j + 2)]
        linarith
    refine ⟨hGsucc, ?_⟩
    rw [pipeFinishCPU_succ, serialMakespan_succ]
    have hCk_serial :
        pipeFinishCPU g c k ≤
          (∑ i ∈ Finset.range (k + 2), g i) + ∑ i ∈ Finset.range (k + 1), c i := by
      rw [Finset.sum_range_succ g (k + 1)]
      have hser : serialMakespan g c (k + 1) =
          (∑ i ∈ Finset.range (k + 1), g i) + ∑ i ∈ Finset.range (k + 1), c i := by
        rw [serialMakespan_eq_sum, Finset.sum_add_distrib]
      linarith [hCk, hser, hg (k + 1)]
    have hmax :
        max (pipeFinishGPU g c (k + 1)) (pipeFinishCPU g c k) ≤
          (∑ i ∈ Finset.range (k + 2), g i) + ∑ i ∈ Finset.range (k + 1), c i :=
      max_le hGsucc hCk_serial
    have hser_eq :
        serialMakespan g c (k + 1) + (g (k + 1) + c (k + 1)) =
          ((∑ i ∈ Finset.range (k + 2), g i) + ∑ i ∈ Finset.range (k + 1), c i) + c (k + 1) := by
      rw [serialMakespan_eq_sum, Finset.sum_add_distrib, Finset.sum_range_succ g (k + 1)]
      ring
    linarith

/-- One-batch-deep pipelining never increases makespan relative to serial execution
(`main.tex:709-721`). -/
theorem pipelineMakespan_le_serialMakespan (g c : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, 0 ≤ c i)
    (n : ℕ) : pipelineMakespan g c n ≤ serialMakespan g c n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pipelineMakespan_succ]
    exact (pipeFinish_le_serial_aux g c hg hc k).2

private theorem pipeFinishGPU_ge_sum (g c : ℕ → ℝ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), g i ≤ pipeFinishGPU g c k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ j =>
      rw [pipeFinishGPU_add_two, Finset.sum_range_succ]
      linarith [ih, le_max_left (pipeFinishGPU g c (j + 1)) (pipeFinishCPU g c j)]

private theorem pipeFinishCPU_ge_sum_cpu (g c : ℕ → ℝ) (hg0 : 0 ≤ g 0) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), c i ≤ pipeFinishCPU g c k := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pipeFinishCPU_zero]
    linarith
  | succ k ih =>
    rw [pipeFinishCPU_succ, Finset.sum_range_succ]
    linarith [ih, le_max_right (pipeFinishGPU g c (k + 1)) (pipeFinishCPU g c k)]

/-- Bottleneck lower bound for pipelined makespan: total pipelined time is at least the total
work on the GPU stage and at least the total work on the CPU stage. -/
theorem pipelineMakespan_ge_max_sum (g c : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, 0 ≤ c i)
    (n : ℕ) :
    max (∑ i ∈ Finset.range n, g i) (∑ i ∈ Finset.range n, c i) ≤ pipelineMakespan g c n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pipelineMakespan_succ]
    refine max_le ?_ (pipeFinishCPU_ge_sum_cpu g c (hg 0) k)
    have hgpu := pipeFinishGPU_ge_sum g c k
    have hcpu_ge_gpu : pipeFinishGPU g c k ≤ pipeFinishCPU g c k := by
      cases k with
      | zero =>
        simp only [pipeFinishGPU_zero, pipeFinishCPU_zero]
        linarith [hc 0]
      | succ j =>
        rw [pipeFinishCPU_succ]
        linarith [le_max_left (pipeFinishGPU g c (j + 1)) (pipeFinishCPU g c j), hc (j + 1)]
    exact le_trans hgpu hcpu_ge_gpu

private theorem pipeFinish_const_aux (g c : ℝ) :
    ∀ k : ℕ,
      pipeFinishGPU (fun _ ↦ g) (fun _ ↦ c) (k + 1) = 2 * g + (k : ℝ) * max g c ∧
      pipeFinishCPU (fun _ ↦ g) (fun _ ↦ c) k = g + c + (k : ℝ) * max g c := by
  intro k
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    rcases ih with ⟨hG, hC⟩
    have hmax :
        max (pipeFinishGPU (fun _ ↦ g) (fun _ ↦ c) (k + 1))
          (pipeFinishCPU (fun _ ↦ g) (fun _ ↦ c) k) =
          g + (k : ℝ) * max g c + max g c := by
      rw [hG, hC]
      have h1 : 2 * g + (k : ℝ) * max g c = g + (k : ℝ) * max g c + g := by ring
      have h2 : g + c + (k : ℝ) * max g c = g + (k : ℝ) * max g c + c := by ring
      rw [h1, h2, max_add_add_left]
    constructor
    · rw [pipeFinishGPU_add_two, hmax]
      push_cast
      ring
    · rw [pipeFinishCPU_succ, hmax]
      push_cast
      ring

/-- Exact closed-form makespan for steady-state batches with constant GPU time `g` and CPU time
`c` (`main.tex:716-721`): `T_pipe(n) = g + c + (n - 1) * max(g, c)` for `n ≥ 1`. -/
theorem pipelineMakespan_const (g c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pipelineMakespan (fun _ ↦ g) (fun _ ↦ c) n = g + c + ((n - 1 : ℕ) : ℝ) * max g c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pipelineMakespan_succ]
  simpa using (pipeFinish_const_aux g c k).2

/-- Two-stage pipelining speedup ceiling: overlapping GPU and CPU work yields at most a `2×`
makespan reduction over serial execution. -/
theorem pipeline_speedup_le_two {g c : ℝ} (hpos : 0 < g + c) {n : ℕ} (hn : 1 ≤ n) :
    serialMakespan (fun _ ↦ g) (fun _ ↦ c) n / pipelineMakespan (fun _ ↦ g) (fun _ ↦ c) n ≤ 2 := by
  rw [pipelineMakespan_const g c hn]
  have hser : serialMakespan (fun _ ↦ g) (fun _ ↦ c) n = (n : ℝ) * (g + c) := by
    rw [serialMakespan_eq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hser]
  have hsum_le : g + c ≤ 2 * max g c := by
    linarith [le_max_left g c, le_max_right g c]
  have hmax_pos : 0 < max g c := by linarith
  have hden_pos : 0 < g + c + ((n - 1 : ℕ) : ℝ) * max g c := by positivity
  rw [div_le_iff₀ hden_pos]
  have hn_cast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    exact_mod_cast this
  rw [hn_cast]
  have hmul : ((n - 1 : ℕ) : ℝ) * (g + c) ≤ ((n - 1 : ℕ) : ℝ) * (2 * max g c) :=
    mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
  linarith

/-- Asymptotic steady-state speedup of InSituANN's one-batch-deep producer-consumer pipeline
(`main.tex:716-721`): as batch count `n → ∞`, `T_serial(n) / T_pipe(n)` converges to
`(g + c) / max(g, c)`. -/
theorem pipeline_asymptotic_speedup {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (hmax : 0 < max g c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        serialMakespan (fun _ ↦ g) (fun _ ↦ c) n / pipelineMakespan (fun _ ↦ g) (fun _ ↦ c) n)
      Filter.atTop (nhds ((g + c) / max g c)) := by
  have hmax_ne : max g c ≠ 0 := ne_of_gt hmax
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (g + c - max g c) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (g + c - max g c)
  have hden : Filter.Tendsto (fun n : ℕ ↦ max g c + (g + c - max g c) / (n : ℝ))
      Filter.atTop (nhds (max g c)) := by
    simpa using tendsto_const_nhds.add hzero
  have hquot :
      Filter.Tendsto (fun n : ℕ ↦ (g + c) / (max g c + (g + c - max g c) / (n : ℝ)))
        Filter.atTop (nhds ((g + c) / max g c)) :=
    tendsto_const_nhds.div hden hmax_ne
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
    linarith
  have hser : serialMakespan (fun _ ↦ g) (fun _ ↦ c) n = (n : ℝ) * (g + c) := by
    rw [serialMakespan_eq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hser, pipelineMakespan_const g c hn, hn_sub]
  have hden_pos : 0 < g + c + ((n : ℝ) - 1) * max g c := by
    have h1 : 0 ≤ ((n : ℝ) - 1) * max g c := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by linarith) (le_of_lt hmax)
    have h2 : 0 < g + c := by
      rcases le_total g c with hgc | hcg
      · rw [max_eq_right hgc] at hmax
        linarith
      · rw [max_eq_left hcg] at hmax
        linarith
    linarith
  have hden_ne : g + c + ((n : ℝ) - 1) * max g c ≠ 0 := ne_of_gt hden_pos
  have hden2_ne : max g c + (g + c - max g c) / (n : ℝ) ≠ 0 := by
    have heq : max g c + (g + c - max g c) / (n : ℝ) =
        (g + c + ((n : ℝ) - 1) * max g c) / (n : ℝ) := by
      field_simp [hn_ne]
      ring
    rw [heq]
    exact div_ne_zero hden_ne hn_ne
  field_simp [hn_ne, hden_ne, hden2_ne]
  ring

/-! ### Snapshot-Delta Update Overlay Exactness (Appendix A, `main.tex:1093-1119`) -/

/-- Exactness of snapshot-delta search (Appendix A, `main.tex:1093-1119`): searching the live
main snapshot `mainSet \ deleted` and the published delta `delta` independently for local
top-`K` results and merging yields an exact top-`min K |active|` result over the full active
dataset `(mainSet \ deleted) ∪ delta`. -/
theorem snapshotDelta_topK_exact {α : Type*} [DecidableEq α]
    (mainSet deleted delta Tmain Tdelta S : Finset α) (f : α → ℝ) (K : ℕ)
    (hMain : IsTopK (mainSet \ deleted) f (min K (mainSet \ deleted).card) Tmain)
    (hDelta : IsTopK delta f (min K delta.card) Tdelta)
    (hMerge : IsTopK (Tmain ∪ Tdelta) f (min K (Tmain ∪ Tdelta).card) S) :
    IsTopK ((mainSet \ deleted) ∪ delta) f (min K ((mainSet \ deleted) ∪ delta).card) S ∧
      IsMinSumTopK ((mainSet \ deleted) ∪ delta) f
        (min K ((mainSet \ deleted) ∪ delta).card) S := by
  let chunks : Bool → Finset α := fun b ↦ if b then mainSet \ deleted else delta
  let localTop : Bool → Finset α := fun b ↦ if b then Tmain else Tdelta
  have hU : (Finset.univ : Finset Bool).biUnion chunks = (mainSet \ deleted) ∪ delta := by
    ext x
    simp [chunks]
  have hM : (Finset.univ : Finset Bool).biUnion localTop = Tmain ∪ Tdelta := by
    ext x
    simp [localTop]
  have hlocal : ∀ b ∈ (Finset.univ : Finset Bool),
      IsTopK (chunks b) f (min K (chunks b).card) (localTop b) := by
    intro b _
    cases b
    · simpa [chunks, localTop] using hDelta
    · simpa [chunks, localTop] using hMain
  have hS' : IsTopK ((Finset.univ : Finset Bool).biUnion localTop) f
      (min K ((Finset.univ : Finset Bool).biUnion localTop).card) S := by
    rw [hM]
    exact hMerge
  have hres := hierarchical_topK_merge_exact Finset.univ chunks localTop f K S hlocal hS'
  rwa [hU] at hres

/-! ### Unconditional Non-Degenerate Intended-Domain Witness -/

/-- Unconditional non-degenerate intended-domain witness inhabiting `IVFIndex`, `PQCodebook`,
coarse/fine IVF search, residual-PQ exact matching, and pipelined execution simultaneously on
four distinct vectors in `ℝ⁴` (`M = 2`, `s = 2`, `m = 2` clusters, `P = 1`, `K = 2`,
`nRerank = 2`, `g = 3`, `c = 2`, `n = 5` batches). -/
theorem insituANN_nonvacuity_witness :
    ∃ (idx : IVFIndex (EuclideanSpace ℝ (Fin (2 * 2))) 4 2)
      (cb : PQCodebook 2 2 2)
      (code : Fin 4 → Fin 2 → Fin 2)
      (q : EuclideanSpace ℝ (Fin (2 * 2)))
      (probed : Finset (Fin 2))
      (res : Finset (Fin 4)),
      idx.db 0 ≠ idx.db 1 ∧
      idx.centroids 0 ≠ idx.centroids 1 ∧
      idx.IsCoarseProbe q 1 probed ∧
      idx.IsFineResult q probed 2 res ∧
      idx.IsPQRerankResult q probed 2 2 (idx.probedPool probed) res ∧
      (∀ k : Fin 4, cb.IsPQCode (idx.db k - idx.centroids (idx.assign k)) (code k)) ∧
      pipelineMakespan (fun _ ↦ (3 : ℝ)) (fun _ ↦ (2 : ℝ)) 5 <
        serialMakespan (fun _ ↦ (3 : ℝ)) (fun _ ↦ (2 : ℝ)) 5 := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin (2 * 2)) := fun k ↦
    match k with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![10, 0, 0, 0]
    | ⟨3, _⟩ => WithLp.toLp 2 ![11, 0, 0, 0]
  let c : Fin 2 → EuclideanSpace ℝ (Fin (2 * 2)) := fun i ↦
    match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![10, 0, 0, 0]
  let a : Fin 4 → Fin 2 := fun k ↦ if k.val < 2 then 0 else 1
  have hopt : ∀ k : Fin 4, ∀ j : Fin 2, dist (v k) (c (a k)) ≤ dist (v k) (c j) := by
    intro k j
    rw [← sq_dist_le_iff_dist_le]
    fin_cases k <;> fin_cases j <;>
      simp [v, c, a, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] <;> norm_num
  let idx : IVFIndex (EuclideanSpace ℝ (Fin (2 * 2))) 4 2 :=
    { db := v, centroids := c, assign := a, assign_optimal := hopt }
  let cb : PQCodebook 2 2 2 :=
    { codeword := fun _ j ↦ if j.val = 0 then WithLp.toLp 2 ![0, 0] else WithLp.toLp 2 ![1, 0] }
  let q : EuclideanSpace ℝ (Fin (2 * 2)) := WithLp.toLp 2 ![0, 0, 0, 0]
  obtain ⟨probed, hprobed⟩ := idx.exists_isCoarseProbe q (P := 1) (by omega)
  have hprobed_eq : probed = {0} := by
    have htop := isMinSumTopK_iff_isTopK.mp ((idx.isCoarseProbe_iff q 1 probed).mp hprobed)
    have h0_mem : (0 : Fin 2) ∈ probed := by
      by_contra h0
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [htop.card_eq]; omega)
      have hle := htop.le_of_notMem hi (Finset.mem_univ (0 : Fin 2)) h0
      have hi1 : i = 1 := by
        fin_cases i
        · exact absurd hi h0
        · rfl
      rw [hi1] at hle
      have hsq := (sq_dist_le_iff_dist_le q (idx.centroids 1) (idx.centroids 0)).mpr hle
      simp [idx, q, c, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
    exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0_mem, fun i hi ↦ by
      have hcard1 : probed.card = 1 := htop.card_eq
      rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
      rw [hx] at hi h0_mem
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp h0_mem]⟩)
  have hpool_card : (idx.probedPool probed).card = 2 := by
    rw [hprobed_eq, idx.card_probedPool_eq_sum, Finset.sum_singleton]
    have hlist0 : idx.list 0 = {0, 1} := by
      ext k
      rw [idx.mem_list_iff]
      fin_cases k <;> simp [idx, a]
    rw [hlist0]
    decide
  obtain ⟨res, hres⟩ := idx.exists_isFineResult q probed (K := 2) (by omega)
  have hcode_ex : ∀ k : Fin 4, ∃ f : Fin 2 → Fin 2,
      cb.IsPQCode (idx.db k - idx.centroids (idx.assign k)) f :=
    fun k ↦ cb.exists_isPQCode (by omega) (idx.db k - idx.centroids (idx.assign k))
  choose code hcode using hcode_ex
  refine ⟨idx, cb, code, q, probed, res, ?_, ?_, hprobed, hres, ?_, hcode, ?_⟩
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * 2)) ↦ x 0) heq
    simp [idx, v] at h0
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * 2)) ↦ x 0) heq
    simp [idx, c] at h0
  · refine (idx.isPQRerankResult_iff q probed 2 2 (idx.probedPool probed) res).mpr
      ⟨Finset.Subset.refl _, by omega, (idx.isFineResult_iff q probed 2 res).mp hres⟩
  · rw [pipelineMakespan_const (3 : ℝ) (2 : ℝ) (by omega)]
    simp [serialMakespan_eq_sum]
    norm_num

end

end Papers.arxiv_2608_08751
