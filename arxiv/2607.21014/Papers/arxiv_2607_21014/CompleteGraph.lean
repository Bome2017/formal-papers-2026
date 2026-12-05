module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2607_21014.Rate
public import Papers.arxiv_2607_21014.MIMonotonicity
public import Papers.arxiv_2607_21014.MaxLeakage

/-!
# Leakage-Rate Tradeoff and Boundary Analysis for Complete Graphs

This module formalizes Section V-A (`subsec:complete_graphs`) of `arXiv:2607.21014v1`,
specializing the general G-WPIR scheme to the complete graph $K_N = (\mathcal{V}, \mathcal{E})$
with $K = N(N - 1)/2$ files and independence number $\alpha(K_N) = 1$, proving Theorem 3
(`thm:kn_tradeoff`) and Remarks 4 and 5 (`rem:complete_boundary`, `rem:boundarycompletegraphs`).
All results in this module rely solely on standard Lean axioms.

## Main declarations

* Graph & partition structure: `card_edgeFinset_completeGraph`,
  `edgeFinset_nonempty_completeGraph`, `indepNum_completeGraph`, and `SeqIndepPartition`
  specializations (`card_parts_completeGraph`, `numParts_completeGraph`,
  `isLargest_completeGraph`, `completePartEquiv`, `partIdx_completePartEquiv`,
  `upstreamDeg_completePartEquiv`, `downstreamDeg_completePartEquiv`,
  `upstreamDeg_lt_card_edgeFinset_completeGraph`).
* Theorem 3(i) MI leakage: `miLeakage_completeGraph`,
  `queryUpEntropyBits_completeGraph_eq_sum_choose`, `miLeakage_completeGraph_zero`,
  `miLeakage_completeGraph_half`, `monotoneOn_miLeakage_completeGraph`.
* Theorem 3(ii) maximal leakage: `maxLeakage_completeGraph_zero`,
  `maxLeakage_completeGraph_eq_closed`, `maxLeakage_completeGraph_eq_polySum`,
  `strictMono_maxLeakage_completeGraph`, `maxLeakage_completeGraph_le_last`,
  `maxLeakage_completeGraph_card_two`, `maxLeakage_completeGraph_card_two_lt_closed`.
* Theorem 3(iii) & Remarks 4–5 rate and boundaries: `completeDownloadFormula`,
  `expectedDownload_completeGraph`, `rate_completeGraph`, `expectedDownload_completeGraph_half`,
  `rate_completeGraph_half`, `expectedDownload_completeGraph_one`, `rate_completeGraph_one`,
  `strictAntiOn_expectedDownload_completeGraph`, `strictMonoOn_rate_completeGraph`,
  `expectedDownload_completeGraph_card_two`, `rate_completeGraph_card_two`.

## Source correspondence

* Section V-A (`subsec:complete_graphs`), Theorem 3 (`thm:kn_tradeoff`, equations
  `eq:mi_complete`, `eq:max_complete`, `eq:download_complete`), Remark 4
  (`rem:complete_boundary`), and Remark 5 (`rem:boundarycompletegraphs`) of
  `main.tex`.

## Formalization Notes

* In Theorem 3(ii) (`eq:max_complete`, `main.tex:747–755`), when $N = 2$ (where $K = 1$), the
  second server $v_2$ satisfies $U_{v_2} = 1 = K$, so `maxLeakage` equals $0$ rather than
  $\log_2(2p)$ for $p \in (1/2, 1)$ (`maxLeakage_completeGraph_card_two` and
  `maxLeakage_completeGraph_card_two_lt_closed`); additionally the quotient expression has a
  removable singularity at $p = 1$, where `maxLeakagePolySum 1 s.val` evaluates continuously to
  $U_{v_s} + 1 = s_{\mathrm{paper}}$.
* In Remarks 4 and 5 (`main.tex:793–800`), the claim that $R_{K_N}(p)$ is strictly increasing in
  $p \in [1/2, 1]$ holds for $N \ge 3$ (`strictMonoOn_rate_completeGraph`), whereas for $N = 2$
  both $\mathbb{E}[D_{K_2}(p)]$ and $R_{K_2}(p)$ are identically $1$ on $[1/2, 1]$
  (`rate_completeGraph_card_two`).
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators
open SimpleGraph

section CompleteGraphStructure

/-- On any nonempty finite vertex type, the complete graph has independence number `1`. -/
theorem indepNum_completeGraph {V : Type*} [Finite V] [Nonempty V] :
    (completeGraph V).indepNum = 1 := by
  obtain ⟨S, hS⟩ := (completeGraph V).exists_isNIndepSet_indepNum
  have hupper : (completeGraph V).indepNum ≤ 1 := by
    rw [← hS.card_eq]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hne
    exact hS.isIndepSet ha hb hne hne
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hind : (completeGraph V).IsIndepSet (({v₀} : Finset V) : Set V) := by
    intro a ha b hb hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hne
  exact le_antisymm hupper (by simpa using hind.card_le_indepNum)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbor finset of any vertex in `completeGraph V` consists of all other vertices. -/
theorem neighborFinset_completeGraph (v : V) :
    (completeGraph V).neighborFinset v = Finset.univ.erase v := by
  ext w; simp [ne_comm]

/-- Every vertex of `completeGraph V` has degree `Fintype.card V - 1`. -/
theorem degree_completeGraph (v : V) :
    (completeGraph V).degree v = Fintype.card V - 1 := by
  rw [SimpleGraph.degree, neighborFinset_completeGraph,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- The complete graph on `N = Fintype.card V` vertices has `N * (N - 1) / 2` edges. -/
theorem card_edgeFinset_completeGraph :
    (completeGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  let toPair : Sym2 V → Finset V := Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ Finset.pair_comm u v⟩
  have hbij : (completeGraph V).edgeFinset.card =
      (Finset.powersetCard 2 (Finset.univ : Finset V)).card := by
    refine Finset.card_bij (fun e _ ↦ toPair e) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun A hA ↦ ?_)
    · induction e using Sym2.ind with | _ u v =>
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair ((completeGraph V).mem_edgeFinset.mp he)⟩
    · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have hne₁ : u₁ ≠ v₁ := (completeGraph V).mem_edgeFinset.mp he₁
      have heq' : ({u₁, v₁} : Finset V) = {u₂, v₂} := heq
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := heq' ▸ Finset.mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
        heq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
        first | exact absurd rfl hne₁ | rfl | exact Sym2.eq_swap
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
      exact ⟨s(u, v), (completeGraph V).mem_edgeFinset.mpr huv, rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right]

/-- A complete graph on at least two vertices has a nonempty edge set. -/
theorem edgeFinset_nonempty_completeGraph (hN : 2 ≤ Fintype.card V) :
    (completeGraph V).edgeFinset.Nonempty := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  exact ⟨s(u, v), (completeGraph V).mem_edgeFinset.mpr huv⟩

namespace SeqIndepPartition

/-- Every part of any sequential independent-set partition of `completeGraph V` is a singleton. -/
theorem card_parts_completeGraph (P : SeqIndepPartition (completeGraph V))
    (s : Fin P.numParts) : (P.parts s).card = 1 := by
  have hge : 1 ≤ (P.parts s).card := Finset.card_pos.mpr (P.parts_nonempty s)
  have hle : (P.parts s).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra hne; exact P.isIndepSet_parts s hu hv hne hne
  omega

/-- Every sequential independent-set partition of `completeGraph V` has `Fintype.card V` parts. -/
theorem numParts_completeGraph (P : SeqIndepPartition (completeGraph V)) :
    P.numParts = Fintype.card V := by
  have hsum := P.sum_card_parts
  simpa [P.card_parts_completeGraph] using hsum

/-- Every sequential independent-set partition of `completeGraph V` satisfies `IsLargest`. -/
theorem isLargest_completeGraph (P : SeqIndepPartition (completeGraph V)) : P.IsLargest := by
  rw [SeqIndepPartition.isLargest_iff]
  intro s S hS _
  rw [P.card_parts_completeGraph s]
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  by_contra hne; exact hS hu hv hne hne

/-- Canonical bijection `Fin (Fintype.card V) ≃ V` sending each index `s` to the unique vertex in
part `s` of `P : SeqIndepPartition (completeGraph V)`. -/
noncomputable def completePartEquiv (P : SeqIndepPartition (completeGraph V)) :
    Fin (Fintype.card V) ≃ V where
  toFun s := (P.parts_nonempty (Fin.cast P.numParts_completeGraph.symm s)).choose
  invFun v := Fin.cast P.numParts_completeGraph (P.partIdx v)
  left_inv s := by
    dsimp only
    rw [P.partIdx_eq_of_mem (P.parts_nonempty _).choose_spec, Fin.cast_cast, Fin.cast_refl]; rfl
  right_inv v := by
    dsimp only; rw [Fin.cast_cast, Fin.cast_refl]
    exact Finset.card_le_one.mp (P.card_parts_completeGraph (P.partIdx v)).le _
      (P.parts_nonempty _).choose_spec _ (P.mem_parts_partIdx v)

theorem completePartEquiv_mem_parts (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.completePartEquiv s ∈
      P.parts ⟨s.val, by rw [P.numParts_completeGraph]; exact s.isLt⟩ :=
  (P.parts_nonempty _).choose_spec

theorem parts_eq_singleton_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.parts ⟨s.val, by rw [P.numParts_completeGraph]; exact s.isLt⟩ =
      {P.completePartEquiv s} := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
    (P.card_parts_completeGraph ⟨s.val, by rw [P.numParts_completeGraph]; exact s.isLt⟩)
  have hmem := P.completePartEquiv_mem_parts s
  rw [hw, Finset.mem_singleton] at hmem; rw [hw, hmem]

@[simp]
theorem partIdx_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    (P.partIdx (P.completePartEquiv s)).val = s.val :=
  congrArg Fin.val (P.partIdx_eq_of_mem (P.completePartEquiv_mem_parts s))

theorem completePartEquiv_mem_firstPart_iff (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.completePartEquiv s ∈ P.firstPart ↔ s.val = 0 := by
  rw [P.mem_firstPart_iff_partIdx_val_eq_zero, P.partIdx_completePartEquiv]

theorem completePartEquiv_mem_lastPart_iff (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.completePartEquiv s ∈ P.lastPart ↔ s.val = Fintype.card V - 1 := by
  rw [P.mem_lastPart_iff_partIdx_val_eq_pred, P.partIdx_completePartEquiv,
    P.numParts_completeGraph]

/-- At the `s`-th vertex in the sequential partition of `completeGraph V`, the upstream degree
equals `s.val`. -/
theorem upstreamDeg_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.upstreamDeg (P.completePartEquiv s) = s.val := by
  rw [P.upstreamDeg_def, ← Finset.card_range s.val]
  refine Finset.card_bij (fun m _ ↦ (P.completePartEquiv.symm m).val)
    (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ P.completePartEquiv.symm.injective (Fin.ext h))
    (fun k hk ↦ ?_)
  · have hval : (P.completePartEquiv.symm m).val = (P.partIdx m).val := rfl
    rw [Finset.mem_range, hval, ← P.partIdx_completePartEquiv s]
    exact (P.mem_upstreamNeighbors_iff.mp hm).2
  · have hk_lt : k < s.val := Finset.mem_range.mp hk
    let t : Fin (Fintype.card V) := ⟨k, hk_lt.trans s.isLt⟩
    have hlt : P.partIdx (P.completePartEquiv t) < P.partIdx (P.completePartEquiv s) := by
      change (P.partIdx (P.completePartEquiv t)).val < (P.partIdx (P.completePartEquiv s)).val
      rw [P.partIdx_completePartEquiv, P.partIdx_completePartEquiv]; exact hk_lt
    have hadj : (completeGraph V).Adj (P.completePartEquiv s) (P.completePartEquiv t) :=
      fun heq ↦ hlt.ne (congrArg P.partIdx heq.symm)
    exact ⟨P.completePartEquiv t, P.mem_upstreamNeighbors_iff.mpr ⟨hadj, hlt⟩,
      congrArg Fin.val (Equiv.symm_apply_apply _ _)⟩

/-- At the `s`-th vertex in the sequential partition of `completeGraph V`, the downstream degree
equals `Fintype.card V - 1 - s.val`. -/
theorem downstreamDeg_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (s : Fin (Fintype.card V)) :
    P.downstreamDeg (P.completePartEquiv s) = Fintype.card V - 1 - s.val := by
  have hsum := P.downstreamDeg_add_upstreamDeg_eq_degree (P.completePartEquiv s)
  rw [degree_completeGraph, P.upstreamDeg_completePartEquiv] at hsum; omega

/-- For `3 ≤ Fintype.card V`, every server in `completeGraph V` has upstream degree strictly
less than the total number of edges $K = N(N - 1)/2$. -/
theorem upstreamDeg_lt_card_edgeFinset_completeGraph (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (s : Fin (Fintype.card V)) :
    P.upstreamDeg (P.completePartEquiv s) < (completeGraph V).edgeFinset.card := by
  rw [P.upstreamDeg_completePartEquiv, card_edgeFinset_completeGraph]
  have h1 : s.val + 1 ≤ Fintype.card V := s.isLt
  have h2 : 2 ≤ Fintype.card V - 1 := by omega
  exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul h1 h2)

end SeqIndepPartition

end CompleteGraphStructure

section CompleteMILeakage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Theorem 3(i) (`thm:kn_tradeoff`, `eq:mi_complete`): per-server mutual information leakage on
$K_N$ at server $v_s$ equals $H(Q_{v_s}^\uparrow) - (s - 1) H_b(p)$. -/
theorem miLeakage_completeGraph (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (s : Fin (Fintype.card V)) :
    miLeakage P p (P.completePartEquiv s) =
      queryUpEntropyBits P p (P.completePartEquiv s) - (s.val : ℝ) * binEntropyBits p := by
  rw [miLeakage_eq_queryUpEntropyBits_sub P (edgeFinset_nonempty_completeGraph hN)
      ⟨by linarith [hp.1], hp.2⟩, P.upstreamDeg_completePartEquiv]

/-- Theorem 3(i) (`thm:kn_tradeoff`): explicit binomial-grouped entropy expression for
$H(Q_{v_s}^\uparrow)$ with $K = N(N - 1)/2$ and $U_{v_s} = s - 1$ (0-indexed `s.val`). -/
theorem queryUpEntropyBits_completeGraph_eq_sum_choose (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (s : Fin (Fintype.card V)) :
    queryUpEntropyBits P p (P.completePartEquiv s) =
      - ∑ w ∈ Finset.range (s.val + 1),
        (s.val.choose w : ℝ) *
          (upWeightProb (Fintype.card V * (Fintype.card V - 1) / 2) s.val p w *
            Real.logb 2 (upWeightProb (Fintype.card V * (Fintype.card V - 1) / 2) s.val p w)) := by
  rw [queryUpEntropyBits_eq_sum_choose P (edgeFinset_nonempty_completeGraph hN)
      ⟨by linarith [hp.1], hp.2⟩, card_edgeFinset_completeGraph, P.upstreamDeg_completePartEquiv]

/-- Theorem 3(i): MI leakage vanishes at the first server ($s = 1$, 0-indexed `0`). -/
theorem miLeakage_completeGraph_zero (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    miLeakage P p (P.completePartEquiv ⟨0, by omega⟩) = 0 :=
  miLeakage_eq_zero_of_mem_firstPart P (edgeFinset_nonempty_completeGraph hN)
    ⟨by linarith [hp.1], hp.2⟩ ((P.completePartEquiv_mem_firstPart_iff ⟨0, by omega⟩).mpr rfl)

/-- Theorem 3(i): MI leakage vanishes at every server when $p = 1 / 2$. -/
theorem miLeakage_completeGraph_half (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (s : Fin (Fintype.card V)) :
    miLeakage P (1 / 2) (P.completePartEquiv s) = 0 :=
  miLeakage_half P (edgeFinset_nonempty_completeGraph hN) (P.completePartEquiv s)

/-- Theorem 3(i): for each fixed server $v_s$ of $K_N$, per-server MI leakage is monotone
nondecreasing in $p \in [1 / 2, 1]$. -/
theorem monotoneOn_miLeakage_completeGraph (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (s : Fin (Fintype.card V)) :
    MonotoneOn (fun p ↦ miLeakage P p (P.completePartEquiv s)) (Set.Icc (1 / 2) 1) :=
  monotoneOn_miLeakage P (edgeFinset_nonempty_completeGraph hN) (P.completePartEquiv s)

end CompleteMILeakage

section CompleteMaxLeakage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Theorem 3(ii) (`thm:kn_tradeoff`, `eq:max_complete`): maximal leakage vanishes at the first
server ($s = 1$, 0-indexed `0`). -/
theorem maxLeakage_completeGraph_zero (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    maxLeakage P p (P.completePartEquiv ⟨0, by omega⟩) = 0 :=
  maxLeakage_eq_zero_of_mem_firstPart P (edgeFinset_nonempty_completeGraph hN)
    ⟨by linarith [hp.1], hp.2⟩ ((P.completePartEquiv_mem_firstPart_iff ⟨0, by omega⟩).mpr rfl)

/-- Theorem 3(ii) (`thm:kn_tradeoff`, `eq:max_complete`): closed-form maximal leakage on $K_N$
for $N \ge 3$, $p \in [1 / 2, 1)$, and non-first servers (`s.val ≥ 1`). -/
theorem maxLeakage_completeGraph_eq_closed (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ico (1 / 2 : ℝ) 1)
    {s : Fin (Fintype.card V)} (hs : 1 ≤ s.val) :
    maxLeakage P p (P.completePartEquiv s) =
      Real.logb 2 ((p + p ^ s.val * (1 - 2 * p)) / (1 - p)) := by
  have hnot : P.completePartEquiv s ∉ P.firstPart := by
    rw [P.completePartEquiv_mem_firstPart_iff]; omega
  rw [maxLeakage_eq_closed_of_upstreamDeg_lt P (edgeFinset_nonempty_completeGraph (by omega)) hp
      (P.upstreamDeg_lt_card_edgeFinset_completeGraph hN s),
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot, P.upstreamDeg_completePartEquiv]

/-- Singularity-free polynomial form of Theorem 3(ii) valid for all $s$ and all $p \in [1/2, 1]$
when $N \ge 3$. -/
theorem maxLeakage_completeGraph_eq_polySum (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (s : Fin (Fintype.card V)) :
    maxLeakage P p (P.completePartEquiv s) = Real.logb 2 (maxLeakagePolySum p s.val) := by
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P (edgeFinset_nonempty_completeGraph (by omega))
      hp (P.upstreamDeg_lt_card_edgeFinset_completeGraph hN s), P.upstreamDeg_completePartEquiv]

/-- Theorem 3(ii): for $N \ge 3$ and $p \in (1 / 2, 1]$, maximal leakage on $K_N$ is strictly
increasing in the server index `s`. -/
theorem strictMono_maxLeakage_completeGraph (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    StrictMono fun s : Fin (Fintype.card V) ↦ maxLeakage P p (P.completePartEquiv s) := by
  have hpIcc : p ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have hmono_poly : StrictMono (maxLeakagePolySum p) := strictMono_nat_of_lt_succ fun U ↦ by
    rw [maxLeakagePolySum_succ]
    exact lt_add_of_pos_right _ (mul_pos (pow_pos hp_pos U) (by linarith [hp.1]))
  intro s₁ s₂ hlt
  dsimp only
  rw [maxLeakage_completeGraph_eq_polySum hN P hpIcc s₁,
    maxLeakage_completeGraph_eq_polySum hN P hpIcc s₂]
  exact Real.logb_lt_logb (by norm_num) (maxLeakagePolySum_pos hp_pos _) (hmono_poly hlt)

/-- Theorem 3(ii): for $N \ge 3$ and $p \in [1 / 2, 1]$, maximal leakage on $K_N$ attains its
maximum at the last server (`s = N - 1`). -/
theorem maxLeakage_completeGraph_le_last (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (n : V) :
    maxLeakage P p n ≤ maxLeakage P p (P.completePartEquiv ⟨Fintype.card V - 1, by omega⟩) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_gt
  · have hE := edgeFinset_nonempty_completeGraph (by omega : 2 ≤ Fintype.card V)
    rw [maxLeakage_half P hE, maxLeakage_half P hE]
  · let s : Fin (Fintype.card V) := P.completePartEquiv.symm n
    rw [← P.completePartEquiv.apply_symm_apply n]
    exact (strictMono_maxLeakage_completeGraph hN P ⟨hp_gt, hp.2⟩).monotone
      (show s ≤ ⟨Fintype.card V - 1, by omega⟩ from Nat.le_pred_of_lt s.isLt)

/-- Boundary behavior for $K_2$ (`Fintype.card V = 2`): at the second server, $U_{v_2} = K = 1$,
so the true maximal leakage vanishes identically on $[1 / 2, 1]$. -/
theorem maxLeakage_completeGraph_card_two (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    maxLeakage P p (P.completePartEquiv ⟨1, by omega⟩) = 0 := by
  have h1 : P.upstreamDeg (P.completePartEquiv ⟨1, by omega⟩) = 1 :=
    P.upstreamDeg_completePartEquiv _
  have hK : (completeGraph V).edgeFinset.card = 1 := by rw [card_edgeFinset_completeGraph, hN]
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_eq P (edgeFinset_nonempty_completeGraph (by omega))
      hp (h1.trans hK.symm), h1, show (1 - 1 : ℕ) = 0 from rfl, maxLeakagePolySum_zero,
    Real.logb_one]

/-- Boundary gap for $K_2$ (`Fintype.card V = 2`): for $p \in (1 / 2, 1)$, the true maximal
leakage at the second server is strictly smaller than the formula `eq:max_complete`. -/
theorem maxLeakage_completeGraph_card_two_lt_closed (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    maxLeakage P p (P.completePartEquiv ⟨1, by omega⟩) <
      Real.logb 2 ((p + p ^ 1 * (1 - 2 * p)) / (1 - p)) := by
  have h1 : P.upstreamDeg (P.completePartEquiv ⟨1, by omega⟩) = 1 :=
    P.upstreamDeg_completePartEquiv _
  have hK : (completeGraph V).edgeFinset.card = 1 := by rw [card_edgeFinset_completeGraph, hN]
  have hlt :=
    maxLeakage_lt_closed_of_upstreamDeg_eq P (edgeFinset_nonempty_completeGraph (by omega))
      hp (h1.trans hK.symm)
  rwa [h1] at hlt

end CompleteMaxLeakage

section CompleteDownloadAndRate

/-- Paper formula `eq:download_complete` (`main.tex:761–769`) for the expected download on $K_N$
with $K = N(N - 1)/2$. -/
noncomputable def completeDownloadFormula (N : ℕ) (p : ℝ) : ℝ :=
  (1 - p) +
    (∑ s ∈ Finset.Icc 2 (N - 1),
      (1 - p ^ s / (N * (N - 1) / 2 : ℕ) *
        ((N * (N - 1) / 2 : ℕ) - ((s - 1 : ℕ) : ℝ) * (2 * p - 1) / p))) +
    (1 - p ^ (N - 1) / (N * (N - 1) / 2 : ℕ) *
      ((N * (N - 1) / 2 : ℕ) - ((N - 1 : ℕ) : ℝ) * (2 * p - 1) / p))

theorem completeDownloadFormula_def (N : ℕ) (p : ℝ) :
    completeDownloadFormula N p =
      (1 - p) +
        (∑ s ∈ Finset.Icc 2 (N - 1),
          (1 - p ^ s / (N * (N - 1) / 2 : ℕ) *
            ((N * (N - 1) / 2 : ℕ) - ((s - 1 : ℕ) : ℝ) * (2 * p - 1) / p))) +
        (1 - p ^ (N - 1) / (N * (N - 1) / 2 : ℕ) *
          ((N * (N - 1) / 2 : ℕ) - ((N - 1 : ℕ) : ℝ) * (2 * p - 1) / p)) := by
  rfl

private lemma sum_Icc_half_pow : ∀ N : ℕ, 2 ≤ N →
    (1 / 2 : ℝ) + (∑ s ∈ Finset.Icc 2 (N - 1), (1 / 2 : ℝ) ^ s) + (1 / 2 : ℝ) ^ (N - 1) = 1
  | 0, h | 1, h => by omega
  | 2, _ => by norm_num
  | n + 3, _ => by
    have ih := sum_Icc_half_pow (n + 2) (by omega)
    have hinsert : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show n + 3 - 1 = n + 2 from rfl, hinsert,
      Finset.sum_insert (by simp only [Finset.mem_Icc, not_and]; omega)]
    have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := by
      rw [pow_succ']; ring
    rw [show n + 2 - 1 = n + 1 from rfl] at ih
    linarith

private lemma card_edgeFinset_num_pos {N : ℕ} (hN : 2 ≤ N) : 0 < N * (N - 1) / 2 :=
  Nat.div_pos (Nat.mul_le_mul hN (by omega : 1 ≤ N - 1)) zero_lt_two

private lemma completeDownloadFormula_half {N : ℕ} (hN : 2 ≤ N) :
    completeDownloadFormula N (1 / 2) = (N : ℝ) - 1 := by
  let K : ℕ := N * (N - 1) / 2
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_edgeFinset_num_pos hN).ne'
  have hterm : ∀ s ∈ Finset.Icc 2 (N - 1),
      (1 - (1 / 2 : ℝ) ^ s / K * (K - ((s - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) - 1) / (1 / 2))) =
      1 - (1 / 2 : ℝ) ^ s := fun s _ ↦ by field_simp [hK0]; ring
  have hlast :
      (1 - (1 / 2 : ℝ) ^ (N - 1) / K *
        (K - ((N - 1 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) - 1) / (1 / 2))) =
      1 - (1 / 2 : ℝ) ^ (N - 1) := by field_simp [hK0]; ring
  rw [completeDownloadFormula_def, Finset.sum_congr rfl hterm, hlast, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((N - 1 + 1 - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [show N - 1 + 1 - 2 = N - 2 by omega, Nat.cast_sub hN, Nat.cast_ofNat]
  linarith [sum_Icc_half_pow N hN, hcard]

private lemma completeDownloadFormula_one {N : ℕ} (hN : 2 ≤ N) :
    completeDownloadFormula N 1 = 1 := by
  let K : ℕ := N * (N - 1) / 2
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_edgeFinset_num_pos hN).ne'
  have hterm : ∀ s ∈ Finset.Icc 2 (N - 1),
      (1 - (1 : ℝ) ^ s / K * (K - ((s - 1 : ℕ) : ℝ) * (2 * 1 - 1) / 1)) =
      ((s - 1 : ℕ) : ℝ) / K := fun s _ ↦ by simp only [one_pow]; field_simp [hK0]; ring
  have hlast :
      (1 - (1 : ℝ) ^ (N - 1) / K * (K - ((N - 1 : ℕ) : ℝ) * (2 * 1 - 1) / 1)) =
      ((N - 1 : ℕ) : ℝ) / K := by simp only [one_pow]; field_simp [hK0]; ring
  have hsum_nat : (∑ s ∈ Finset.Icc 2 (N - 1), (s - 1)) + (N - 1) = K := by
    have hshift : (∑ s ∈ Finset.Icc 2 (N - 1), (s - 1)) = ∑ j ∈ Finset.Icc 1 (N - 2), j :=
      Finset.sum_bij (fun s _ ↦ s - 1) (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    have hsplit : Finset.range N = insert (N - 1) (insert 0 (Finset.Icc 1 (N - 2))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hshift, show (∑ j ∈ Finset.Icc 1 (N - 2), j) + (N - 1) = ∑ j ∈ Finset.range N, j by
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), zero_add, add_comm],
      Finset.sum_range_id]
  rw [completeDownloadFormula_def]
  change (1 - (1 : ℝ)) + (∑ s ∈ Finset.Icc 2 (N - 1),
        (1 - (1 : ℝ) ^ s / K * (K - ((s - 1 : ℕ) : ℝ) * (2 * 1 - 1) / 1))) +
      (1 - (1 : ℝ) ^ (N - 1) / K * (K - ((N - 1 : ℕ) : ℝ) * (2 * 1 - 1) / 1)) = 1
  rw [Finset.sum_congr rfl hterm, hlast, sub_self, zero_add, ← Finset.sum_div, ← add_div,
    show (∑ s ∈ Finset.Icc 2 (N - 1), ((s - 1 : ℕ) : ℝ)) + ((N - 1 : ℕ) : ℝ) = (K : ℝ) by
      exact_mod_cast hsum_nat, div_self hK0]

private lemma completeDownloadFormula_poly_step {K u k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : p ≠ 0) (hK0 : (K : ℝ) ≠ 0) :
    1 - p ^ k / (K : ℝ) * ((K : ℝ) - (u : ℝ) * (2 * p - 1) / p) =
      1 - p ^ (k - 1) * (((K : ℝ) - 2 * (u : ℝ)) * p + (u : ℝ)) / (K : ℝ) := by
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hpow]; field_simp [hp0, hK0]; ring

private lemma completeDownload_term_le {K u k : ℕ} (hk : 1 ≤ k) (hK : 0 < K) (huK : 2 * u ≤ K)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hlt : p₁ ≤ p₂) :
    1 - p₂ ^ k / (K : ℝ) * ((K : ℝ) - (u : ℝ) * (2 * p₂ - 1) / p₂) ≤
      1 - p₁ ^ k / (K : ℝ) * ((K : ℝ) - (u : ℝ) * (2 * p₁ - 1) / p₁) := by
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hlt
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [completeDownloadFormula_poly_step hk hp₂.ne' hK0,
    completeDownloadFormula_poly_step hk hp₁.ne' hK0]
  have hcoeff : (0 : ℝ) ≤ (K : ℝ) - 2 * (u : ℝ) := by
    have hcast : ((2 * u : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr huK
    push_cast at hcast; linarith
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
  have hprod := mul_le_mul (pow_le_pow_left₀ hp₁.le hlt (k - 1))
    (show ((K : ℝ) - 2 * u) * p₁ + u ≤ ((K : ℝ) - 2 * u) * p₂ + u by nlinarith)
    (by nlinarith) (pow_nonneg hp₂.le _)
  linarith [div_le_div_of_nonneg_right hprod (Nat.cast_nonneg K)]

private lemma strictAntiOn_completeDownloadFormula_ge_four {N : ℕ} (hN : 4 ≤ N) :
    StrictAntiOn (completeDownloadFormula N) (Set.Icc (1 / 2) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  let K : ℕ := N * (N - 1) / 2
  have hK_pos : 0 < K := card_edgeFinset_num_pos (by omega)
  have hp₁_pos : 0 < p₁ := by linarith [hp₁.1]
  have hK_bound : 2 * (N - 1) ≤ K := (Nat.le_div_iff_mul_le zero_lt_two).mpr
    (by have := Nat.mul_le_mul_right (N - 1) hN; omega)
  have hsum_le :
      (∑ s ∈ Finset.Icc 2 (N - 1),
        (1 - p₂ ^ s / K * (K - ((s - 1 : ℕ) : ℝ) * (2 * p₂ - 1) / p₂))) ≤
      ∑ s ∈ Finset.Icc 2 (N - 1),
        (1 - p₁ ^ s / K * (K - ((s - 1 : ℕ) : ℝ) * (2 * p₁ - 1) / p₁)) :=
    Finset.sum_le_sum fun s hs ↦ completeDownload_term_le
      (by have := (Finset.mem_Icc.mp hs).1; omega) hK_pos
      (le_trans (by have := (Finset.mem_Icc.mp hs).2; omega) hK_bound) hp₁_pos hlt.le
  have hlast_le := completeDownload_term_le (by omega : 1 ≤ N - 1) hK_pos hK_bound
    hp₁_pos hlt.le
  rw [completeDownloadFormula_def, completeDownloadFormula_def]
  change (1 - p₂) + _ + _ < (1 - p₁) + _ + _; linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Theorem 3(iii) (`thm:kn_tradeoff`, `eq:download_complete`): expected download on
`completeGraph V` equals `completeDownloadFormula (Fintype.card V) p` for all $N \ge 2$ and
$p \in [1 / 2, 1]$. -/
theorem expectedDownload_completeGraph (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p = completeDownloadFormula (Fintype.card V) p := by
  have hdeg1 : ∀ n ∈ P.firstPart, 0 < (completeGraph V).degree n := fun n _ ↦ by
    rw [degree_completeGraph]; omega
  have hdegMid : ∀ n, n ∉ P.firstPart → n ∉ P.lastPart → 0 < P.downstreamDeg n := by
    intro n _ hnL
    let s : Fin (Fintype.card V) := P.completePartEquiv.symm n
    have hsn : P.completePartEquiv s = n := P.completePartEquiv.apply_symm_apply n
    have hne : s.val ≠ Fintype.card V - 1 := fun h ↦
      hnL (hsn ▸ (P.completePartEquiv_mem_lastPart_iff s).mpr h)
    rw [← hsn, P.downstreamDeg_completePartEquiv s]; have := s.isLt; omega
  rw [expectedDownload_eq_paperDownloadFormula P (edgeFinset_nonempty_completeGraph hN) hp hdeg1
      hdegMid, paperDownloadFormula_def, completeDownloadFormula_def]
  have hpos : 0 < P.numParts := by rw [P.numParts_completeGraph]; omega
  have hfirst : (P.firstPart.card : ℝ) * (1 - p) = 1 - p := by
    rw [P.firstPart_of_pos hpos, P.card_parts_completeGraph, Nat.cast_one, one_mul]
  let slast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hlast_eq : P.lastPart = {P.completePartEquiv slast} := by
    rw [P.lastPart_of_pos hpos,
      show (⟨P.numParts - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin P.numParts) =
        ⟨slast.val, by rw [P.numParts_completeGraph]; exact slast.isLt⟩ from
        Fin.ext (by simp [slast, P.numParts_completeGraph]),
      P.parts_eq_singleton_completePartEquiv slast]
  have hlast :
      (∑ n ∈ P.lastPart,
        (1 - p ^ P.upstreamDeg n / (completeGraph V).edgeFinset.card *
          ((completeGraph V).edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))) =
      1 - p ^ (Fintype.card V - 1) / (Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) *
        ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) -
          ((Fintype.card V - 1 : ℕ) : ℝ) * (2 * p - 1) / p) := by
    rw [hlast_eq, Finset.sum_singleton, P.upstreamDeg_completePartEquiv slast,
      card_edgeFinset_completeGraph]
  have hmid :
      (∑ s : Fin P.numParts,
        if 0 < s.val ∧ s.val + 1 < P.numParts then
          ∑ n ∈ P.parts s,
            (1 - p ^ (P.upstreamDeg n + 1) / (completeGraph V).edgeFinset.card *
              ((completeGraph V).edgeFinset.card - P.upstreamDeg n * (2 * p - 1) / p))
        else 0) =
      ∑ s ∈ Finset.Icc 2 (Fintype.card V - 1),
        (1 - p ^ s / (Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) *
          ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) -
            ((s - 1 : ℕ) : ℝ) * (2 * p - 1) / p)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (s : Fin P.numParts) _ ↦ s.val + 1)
      (fun s hs ↦ by rw [Finset.mem_filter] at hs; rw [Finset.mem_Icc]
                     have := P.numParts_completeGraph; omega)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨⟨k - 1, by rw [P.numParts_completeGraph]; omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [P.numParts_completeGraph]; omega⟩,
          by change k - 1 + 1 = k; omega⟩)
      (fun s _ ↦ by
        let t : Fin (Fintype.card V) := ⟨s.val, by rw [← P.numParts_completeGraph]; exact s.isLt⟩
        have hpart : P.parts s = {P.completePartEquiv t} := by
          conv_lhs => rw [show s = ⟨t.val, by rw [P.numParts_completeGraph]; exact t.isLt⟩ from rfl]
          exact P.parts_eq_singleton_completePartEquiv t
        rw [hpart, Finset.sum_singleton, P.upstreamDeg_completePartEquiv t,
          card_edgeFinset_completeGraph, show s.val + 1 - 1 = t.val from rfl])
  rw [hfirst, hmid, hlast]

/-- Theorem 3(iii) (`thm:kn_tradeoff`): achievable rate on `completeGraph V`. -/
theorem rate_completeGraph (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    rate P p = 1 / completeDownloadFormula (Fintype.card V) p := by
  rw [rate_def, expectedDownload_completeGraph hN P hp]

/-- Remark 4 (`rem:complete_boundary`): at $p = 1 / 2$, expected download equals $N - 1$. -/
theorem expectedDownload_completeGraph_half (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    expectedDownload P (1 / 2) = (Fintype.card V : ℝ) - 1 := by
  rw [expectedDownload_completeGraph hN P ⟨le_rfl, by norm_num⟩, completeDownloadFormula_half hN]

/-- Remark 4 (`rem:complete_boundary`): at $p = 1 / 2$, achievable rate equals $1 / (N - 1)$. -/
theorem rate_completeGraph_half (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    rate P (1 / 2) = 1 / ((Fintype.card V : ℝ) - 1) := by
  rw [rate_def, expectedDownload_completeGraph_half hN P]

/-- Remark 4 (`rem:complete_boundary`): at $p = 1$, the non-null query probability at server $v_s$
equals $(s - 1) / K$ (0-indexed `s.val / K`). -/
theorem prob_query_ne_zero_completeGraph_one (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (s : Fin (Fintype.card V)) :
    (protocolMeasure (completeGraph V) 1).real {ω | query P (P.completePartEquiv s) ω ≠ 0} =
      (s.val : ℝ) / (Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) := by
  have hE := edgeFinset_nonempty_completeGraph hN
  have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hK0 : ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_edgeFinset_num_pos hN).ne'
  rw [prob_query_ne_zero_eq_one_sub P hE hp]
  by_cases hs0 : s.val = 0
  · have hdeg : 0 < (completeGraph V).degree (P.completePartEquiv s) := by
      rw [degree_completeGraph]; omega
    rw [prob_query_eq_zero_of_mem_firstPart_of_degree_pos P hE hp
      ((P.completePartEquiv_mem_firstPart_iff s).mpr hs0) hdeg, hs0]; simp
  · have hnot1 : P.completePartEquiv s ∉ P.firstPart := by
      rw [P.completePartEquiv_mem_firstPart_iff]; exact hs0
    by_cases hsL : s.val = Fintype.card V - 1
    · rw [prob_query_eq_zero_of_mem_lastPart P hE hp one_ne_zero
          ((P.completePartEquiv_mem_lastPart_iff s).mpr hsL),
        P.upstreamDeg_completePartEquiv, card_edgeFinset_completeGraph]
      simp only [one_pow]; field_simp [hK0]; ring
    · have hd_pos : 0 < P.downstreamDeg (P.completePartEquiv s) := by
        rw [P.downstreamDeg_completePartEquiv]; have := s.isLt; omega
      rw [prob_query_eq_zero_of_not_mem_firstPart_of_downstreamDeg_pos_of_ne_zero
          P hE hp one_ne_zero hnot1 hd_pos,
        P.upstreamDeg_completePartEquiv, card_edgeFinset_completeGraph]
      simp only [one_pow]; field_simp [hK0]; ring

/-- Remark 4 (`rem:complete_boundary`): at $p = 1$, the expected download on $K_N$ equals $1$. -/
theorem expectedDownload_completeGraph_one (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    expectedDownload P 1 = 1 := by
  rw [expectedDownload_completeGraph hN P ⟨by norm_num, le_rfl⟩, completeDownloadFormula_one hN]

/-- Remark 4 (`rem:complete_boundary`): at $p = 1$, the achievable rate on $K_N$ equals $1$. -/
theorem rate_completeGraph_one (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    rate P 1 = 1 := by
  rw [rate_def, expectedDownload_completeGraph_one hN P, div_one]

/-- Exact affine formula $\mathbb{E}[D_{K_3}(p)] = 3 - 2p$ for the triangle $K_3$. -/
theorem expectedDownload_completeGraph_card_three (hN : Fintype.card V = 3)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p = 3 - 2 * p := by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  rw [expectedDownload_completeGraph (by omega) P hp, completeDownloadFormula_def, hN,
    show Finset.Icc 2 (3 - 1) = {2} by decide, Finset.sum_singleton]
  norm_num; field_simp [hp0]; ring

/-- Remarks 4 and 5: for $N \ge 3$, the expected download on $K_N$ is strictly decreasing on
$[1 / 2, 1]$. -/
theorem strictAntiOn_expectedDownload_completeGraph (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    StrictAntiOn (expectedDownload P) (Set.Icc (1 / 2) 1) := by
  rcases eq_or_lt_of_le hN with h3 | h4
  · intro p₁ hp₁ p₂ hp₂ hlt
    rw [expectedDownload_completeGraph_card_three h3.symm P hp₁,
      expectedDownload_completeGraph_card_three h3.symm P hp₂]; linarith
  · intro p₁ hp₁ p₂ hp₂ hlt
    rw [expectedDownload_completeGraph (by omega) P hp₁,
      expectedDownload_completeGraph (by omega) P hp₂]
    exact strictAntiOn_completeDownloadFormula_ge_four h4 hp₁ hp₂ hlt

/-- Remarks 4 and 5: for $N \ge 3$, the achievable rate on $K_N$ is strictly increasing on
$[1 / 2, 1]$, ranging from $1 / (N - 1)$ to $1$. -/
theorem strictMonoOn_rate_completeGraph (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) :
    StrictMonoOn (rate P) (Set.Icc (1 / 2) 1) := by
  have hE := edgeFinset_nonempty_completeGraph (by omega : 2 ≤ Fintype.card V)
  intro p₁ hp₁ p₂ hp₂ hlt
  rw [rate_def, rate_def]
  exact one_div_lt_one_div_of_lt (expectedDownload_pos P hE ⟨by linarith [hp₂.1], hp₂.2⟩)
    (strictAntiOn_expectedDownload_completeGraph hN P hp₁ hp₂ hlt)

/-- Boundary case $K_2$ (`Fintype.card V = 2`): expected download is identically $1$ on
$[1 / 2, 1]$. -/
theorem expectedDownload_completeGraph_card_two (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p = 1 := by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  rw [expectedDownload_completeGraph (by omega) P hp, completeDownloadFormula_def, hN,
    show Finset.Icc 2 (2 - 1) = ∅ by decide, Finset.sum_empty]
  norm_num; field_simp [hp0]; ring

/-- Boundary case $K_2$ (`Fintype.card V = 2`): achievable rate is identically $1$ on $[1 / 2, 1]$,
so strict monotonicity in $p$ requires $N \ge 3$. -/
theorem rate_completeGraph_card_two (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    rate P p = 1 := by
  rw [rate_def, expectedDownload_completeGraph_card_two hN P hp, div_one]

end CompleteDownloadAndRate

end Papers.arxiv_2607_21014
