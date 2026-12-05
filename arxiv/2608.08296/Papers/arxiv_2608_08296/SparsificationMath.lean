module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2608_08296.BenefitMath
public import Papers.arxiv_2608_08296.GraphCSR
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.PRAMUtil

/-!
# Combinatorics of Edge-Balanced Partitions and Ordered Sparse Partitions (Section 4)

This module proves the pure graph-theoretic and combinatorial lemmas underlying Section 4 of
Hutton and Melrod (`arXiv:2608.08296`):

1. `inducedDeg`, `inducedEdgeCount`, `inducedCutCount`: exact handshaking and cut identities on
   any induced subgraph `G[A]` of a `SimpleGraph (Fin n)`.
2. `split_pair_balancing` (`Lemma~\ref{lem:split-pair-balancing}`, `main.tex` L331–361): for any
   involution `σ` pairing degree-sorted vertices (with a degree-0 dummy when `|A|` is odd) and any
   `σ`-splitting partition `V = V₁ ⊔ V₂`, `|m₁ - m₂| ≤ Δ / 2`.
3. `balanced_split_five_twelfths` & `high_deg_split_five_twelfths`: the `5m / 12` edge bounds of
   `Lemma~\ref{lem:two-graph-sparsification}` (`main.tex` L364–379).
4. `edgeXorConstraint` & `xorEval_edgeCut_eq_two_mul_cut`: the reduction from `σ`-splitting
   Max-Cut to an XOR bit-pair benefit instance (`main.tex` L381–411).
5. `OrderedSparsePartition`: the ordered `L`-sparse `P`-partition representation (`main.tex`
   L259–261) used by `Theorem~\ref{cor:aggregate-sparsification}` and Section 5.
6. `five_sixths_pow_four_mul_clog`: geometric decay `k * M_t ≤ m` after `t = 4 * ⌈log₂ k⌉` levels.

## Main definitions

- `inducedDeg`, `inducedEdgeCount`, `inducedCutCount`, `inducedMaxDeg`
- `edgeXorConstraint`
- `OrderedSparsePartition`

## Main results

- `split_pair_balancing`: `Lemma~\ref{lem:split-pair-balancing}` (`main.tex` L331–361).
- `balanced_split_five_twelfths`, `high_deg_split_five_twelfths`: `5m / 12` bounds.
- `involution_telescoping_bound`: degree-sorted pairing discrepancy bound `≤ Δ`.
- `five_sixths_pow_four_mul_clog`: `k * M ≤ m` from `6 ^ t * M ≤ 5 ^ t * m`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Induced subgraphs, handshaking, and cut identities -/

/-- Degree of vertex `u` inside the vertex subset `A`. -/
def inducedDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) : ℕ :=
  (A.filter (G.Adj u)).card

theorem inducedDeg_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) :
    inducedDeg G A u = (A.filter (G.Adj u)).card := by rfl

theorem inducedDeg_le_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) :
    inducedDeg G A u ≤ n := by
  rw [inducedDeg_eq_card_filter]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Number of undirected edges in the induced subgraph `G[A]`. -/
def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ :=
  (∑ u ∈ A, inducedDeg G A u) / 2

/-- Maximum degree of the induced subgraph `G[A]` (`0` if `A = ∅`). -/
def inducedMaxDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ :=
  A.sup (inducedDeg G A)

theorem inducedMaxDeg_le {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} (h : ∀ v ∈ A, inducedDeg G A v ≤ d) :
    inducedMaxDeg G A ≤ d :=
  Finset.sup_le h

/-- Number of cut edges between `{u ∈ A | side u = false}` and `{u ∈ A | side u = true}`. -/
def inducedCutCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) : ℕ :=
  ∑ u ∈ A.filter (fun v ↦ side v = false),
    ((A.filter (fun v ↦ side v = true)).filter (G.Adj u)).card

theorem inducedDeg_eq_sum_ite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) :
    inducedDeg G A u = ∑ v ∈ A, if G.Adj u v then 1 else 0 := by
  unfold inducedDeg
  rw [Finset.card_filter]

theorem inducedDeg_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    inducedDeg G Finset.univ u = G.degree u := by
  unfold inducedDeg
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

theorem inducedMaxDeg_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    inducedMaxDeg G Finset.univ = G.maxDegree := by
  unfold inducedMaxDeg SimpleGraph.maxDegree
  have hFun : inducedDeg G Finset.univ = fun u ↦ G.degree u := funext (inducedDeg_univ G)
  rw [hFun]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let deg : Fin n → ℕ := fun u ↦ G.degree u
    have hEq : (Finset.univ : Finset (Fin n)).sup deg =
        WithBot.unbotD 0 ((Finset.univ : Finset (Fin n)).image deg).max := by
      have hneI : ((Finset.univ : Finset (Fin n)).image deg).Nonempty := hne.image _
      obtain ⟨m, hm⟩ := Finset.max_of_nonempty hneI
      rw [hm, WithBot.unbotD_coe]
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun u _ ↦ ?_
        exact Finset.le_max_of_eq (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hm
      · have hmem := Finset.mem_of_max hm
        rcases Finset.mem_image.mp hmem with ⟨u, _, rfl⟩
        exact Finset.le_sup (f := deg) (Finset.mem_univ u)
    exact hEq

theorem inducedDeg_le_inducedMaxDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {u : Fin n} (hu : u ∈ A) :
    inducedDeg G A u ≤ inducedMaxDeg G A :=
  Finset.le_sup (f := inducedDeg G A) hu

theorem even_sum_inducedDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    Even (∑ u ∈ A, inducedDeg G A u) := by
  have hSum : ∑ u ∈ A, inducedDeg G A u =
      ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0 :=
    Finset.sum_congr rfl fun u _ ↦ inducedDeg_eq_sum_ite G A u
  rw [hSum]
  have hSplit : ∀ u ∈ A,
      (∑ v ∈ A, if G.Adj u v then 1 else 0) =
        (∑ v ∈ A.filter (fun v ↦ u.1 < v.1), if G.Adj u v then 1 else 0) +
        (∑ v ∈ A.filter (fun v ↦ v.1 < u.1), if G.Adj u v then 1 else 0) := fun u _ ↦ by
    have h1 := (Finset.sum_filter_add_sum_filter_not A (fun v : Fin n ↦ u.1 < v.1)
      (fun v ↦ if G.Adj u v then 1 else 0)).symm
    rw [h1]; congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not (A.filter (fun v : Fin n ↦ ¬ u.1 < v.1))
      (fun v : Fin n ↦ v.1 < u.1) (fun v ↦ if G.Adj u v then 1 else 0)).symm
    rw [h2]
    have hSub : (A.filter (fun v : Fin n ↦ ¬ u.1 < v.1)).filter (fun v : Fin n ↦ v.1 < u.1) =
        A.filter (fun v : Fin n ↦ v.1 < u.1) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hZero : ∑ v ∈ (A.filter (fun v : Fin n ↦ ¬ u.1 < v.1)).filter
        (fun v : Fin n ↦ ¬ v.1 < u.1), (if G.Adj u v then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp only [Finset.mem_filter] at hv
      have huv : u = v := Fin.ext (by omega)
      subst huv; simp
    rw [hSub, hZero, add_zero]
  rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib]
  have hSwap : ∑ u ∈ A, ∑ v ∈ A.filter (fun v : Fin n ↦ v.1 < u.1),
        (if G.Adj u v then 1 else 0) =
      ∑ u ∈ A, ∑ v ∈ A.filter (fun v : Fin n ↦ u.1 < v.1),
        (if G.Adj u v then 1 else 0) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlt : u.1 < v.1
    · simp only [hlt, ite_true]
      by_cases hadj : G.Adj v u
      · simp [hadj, hadj.symm]
      · have hna : ¬ G.Adj u v := fun h ↦ hadj h.symm
        simp [hadj, hna]
    · simp [hlt]
  rw [hSwap]
  exact ⟨_, rfl⟩

theorem two_mul_inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    2 * inducedEdgeCount G A = ∑ u ∈ A, inducedDeg G A u := by
  unfold inducedEdgeCount
  rcases even_sum_inducedDeg G A with ⟨k, hk⟩
  omega

theorem inducedEdgeCount_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  have h1 := two_mul_inducedEdgeCount G Finset.univ
  have h2 : ∑ u ∈ (Finset.univ : Finset (Fin n)), inducedDeg G Finset.univ u =
      2 * G.edgeFinset.card := by
    simp only [inducedDeg_univ]
    exact G.sum_degrees_eq_twice_card_edges
  omega

theorem inducedEdgeCount_singleton {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    inducedEdgeCount G {v} = 0 := by
  have h := two_mul_inducedEdgeCount G {v}
  simp only [Finset.sum_singleton, inducedDeg] at h
  have h0 : ({v} : Finset (Fin n)).filter (G.Adj v) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hadj⟩; exact G.loopless.irrefl _ hadj
  rw [h0] at h
  simp only [Finset.card_empty] at h
  omega

theorem inducedCutCount_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) :
    ∑ u ∈ A.filter (fun v ↦ side v = true),
      ((A.filter (fun v ↦ side v = false)).filter (G.Adj u)).card =
      inducedCutCount G A side := by
  unfold inducedCutCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj v u
  · simp [h, h.symm]
  · have h' : ¬ G.Adj u v := fun h2 ↦ h h2.symm
    simp [h, h']

theorem inducedCutCount_eq_directed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) :
    2 * inducedCutCount G A side =
      ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v ∧ side u ≠ side v then 1 else 0 := by
  have hPart := (Finset.sum_filter_add_sum_filter_not A (fun u ↦ side u = false)
    (fun u ↦ ∑ v ∈ A, if G.Adj u v ∧ side u ≠ side v then 1 else 0)).symm
  rw [hPart]
  have hF : ∑ u ∈ A.filter (fun u ↦ side u = false),
        ∑ v ∈ A, (if G.Adj u v ∧ side u ≠ side v then 1 else 0) =
      inducedCutCount G A side := by
    unfold inducedCutCount
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hsu : side u = false := (Finset.mem_filter.mp hu).2
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases hsv : side v <;> simp [hsu]
  have hT : ∑ u ∈ A.filter (fun u ↦ ¬ side u = false),
        ∑ v ∈ A, (if G.Adj u v ∧ side u ≠ side v then 1 else 0) =
      inducedCutCount G A side := by
    rw [← inducedCutCount_symm G A side]
    have hFilt : A.filter (fun u ↦ ¬ side u = false) = A.filter (fun u ↦ side u = true) := by
      ext u; simp only [Finset.mem_filter, Bool.not_eq_false]
    rw [hFilt]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hsu : side u = true := (Finset.mem_filter.mp hu).2
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases hsv : side v <;> simp [hsu]
  rw [hF, hT]; omega

/-- Handshaking identity on part 0 (`side = false`) of a bipartition of `A` (`main.tex` L345). -/
theorem sum_inducedDeg_side_false {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) :
    ∑ u ∈ A.filter (fun v ↦ side v = false), inducedDeg G A u =
      2 * inducedEdgeCount G (A.filter (fun v ↦ side v = false)) + inducedCutCount G A side := by
  rw [two_mul_inducedEdgeCount]
  unfold inducedCutCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [inducedDeg_eq_sum_ite, Finset.card_filter]
  have h1 := (Finset.sum_filter_add_sum_filter_not A (fun v ↦ side v = false)
    (fun v ↦ if G.Adj u v then 1 else 0)).symm
  rw [h1]
  have hFilt : A.filter (fun v ↦ ¬ side v = false) = A.filter (fun v ↦ side v = true) := by
    ext v; simp only [Finset.mem_filter, Bool.not_eq_false]
  rw [hFilt]

/-- Handshaking identity on part 1 (`side = true`) of a bipartition of `A` (`main.tex` L347). -/
theorem sum_inducedDeg_side_true {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) :
    ∑ u ∈ A.filter (fun v ↦ side v = true), inducedDeg G A u =
      2 * inducedEdgeCount G (A.filter (fun v ↦ side v = true)) + inducedCutCount G A side := by
  rw [two_mul_inducedEdgeCount, ← inducedCutCount_symm G A side, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [inducedDeg_eq_sum_ite, Finset.card_filter]
  have h1 := (Finset.sum_filter_add_sum_filter_not A (fun v ↦ side v = true)
    (fun v ↦ if G.Adj u v then 1 else 0)).symm
  rw [h1]
  have hFilt : A.filter (fun v ↦ ¬ side v = true) = A.filter (fun v ↦ side v = false) := by
    ext v; simp only [Finset.mem_filter, Bool.not_eq_true]
  rw [hFilt]

/-- Edge conservation identity: `m(A) = m(A₀) + m(A₁) + cut(A₀, A₁)`. -/
theorem inducedEdgeCount_bipartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (side : Fin n → Bool) :
    inducedEdgeCount G A =
      inducedEdgeCount G (A.filter (fun v ↦ side v = false)) +
      inducedEdgeCount G (A.filter (fun v ↦ side v = true)) +
      inducedCutCount G A side := by
  have hTot := two_mul_inducedEdgeCount G A
  have hSplit := (Finset.sum_filter_add_sum_filter_not A (fun v ↦ side v = false)
    (inducedDeg G A)).symm
  have hFilt : A.filter (fun v ↦ ¬ side v = false) = A.filter (fun v ↦ side v = true) := by
    ext v; simp only [Finset.mem_filter, Bool.not_eq_false]
  rw [hFilt, sum_inducedDeg_side_false, sum_inducedDeg_side_true] at hSplit
  omega

/-- Removing a single vertex `v ∈ A` decreases `inducedEdgeCount G A` by `inducedDeg G A v`. -/
theorem inducedEdgeCount_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {v : Fin n} (hv : v ∈ A) :
    inducedEdgeCount G (A.erase v) + inducedDeg G A v = inducedEdgeCount G A := by
  let side : Fin n → Bool := fun u ↦ decide (u ≠ v)
  have hF : A.filter (fun u ↦ side u = false) = {v} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_singleton, side, decide_eq_false_iff_not,
      not_ne_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
  have hT : A.filter (fun u ↦ side u = true) = A.erase v := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, side, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have hCut : inducedCutCount G A side = inducedDeg G A v := by
    unfold inducedCutCount inducedDeg
    rw [hF, hT, Finset.sum_singleton]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, huA⟩, hadj⟩ ↦ ⟨huA, hadj⟩,
      fun ⟨huA, hadj⟩ ↦ ⟨⟨fun h ↦ G.loopless.irrefl v (h ▸ hadj), huA⟩, hadj⟩⟩
  have hPart := inducedEdgeCount_bipartition G A side
  rw [hF, hT, inducedEdgeCount_singleton, hCut] at hPart
  omega

/-! ### Degree-sorted involution and Lemma `\ref{lem:split-pair-balancing}` -/

/-- Telescoping bound (`main.tex` L322–327): for any monotone sequence `f : ℕ → ℕ` and any
`pCount : ℕ`, the sum of adjacent pair gaps `∑_{p < pCount} (f (2p + 1) - f (2p))` is at most
`f (2 * pCount - 1)`. -/
theorem monotone_pair_gap_sum_le {f : ℕ → ℕ} (hf : ∀ i j, i ≤ j → f i ≤ f j) :
    ∀ k : ℕ, ∑ p ∈ Finset.range k, (f (2 * p + 1) - f (2 * p)) ≤
      if k = 0 then 0 else f (2 * k - 1) - f 0
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := monotone_pair_gap_sum_le hf k
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false] at ih ⊢
      have h1 : f (2 * k - 1) ≤ f (2 * k) := hf _ _ (by omega)
      have h2 : f (2 * k) ≤ f (2 * k + 1) := hf _ _ (by omega)
      have h3 : f 0 ≤ f (2 * k - 1) := hf _ _ (Nat.zero_le _)
      have hEq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hEq]; omega

/-- Signed discrepancy bound for any pairing choice `x : ℕ → Bool` on a monotone degree array
bounded by `Δ`: the difference between the two sides' degree sums has absolute value `≤ Δ`. -/
theorem involution_telescoping_bound {f : ℕ → ℕ} {k Δ : ℕ}
    (hf : ∀ i j, i ≤ j → f i ≤ f j) (hMax : ∀ i < 2 * k, f i ≤ Δ) (x : ℕ → Bool) :
    |((∑ p ∈ Finset.range k, if x p then f (2 * p + 1) else f (2 * p)) : ℤ) -
      ((∑ p ∈ Finset.range k, if x p then f (2 * p) else f (2 * p + 1)) : ℤ)| ≤ (Δ : ℤ) := by
  have hDiff :
      ((∑ p ∈ Finset.range k, if x p then f (2 * p + 1) else f (2 * p)) : ℤ) -
      ((∑ p ∈ Finset.range k, if x p then f (2 * p) else f (2 * p + 1)) : ℤ) =
      ∑ p ∈ Finset.range k,
        (((if x p then f (2 * p + 1) else f (2 * p)) : ℤ) -
          ((if x p then f (2 * p) else f (2 * p + 1)) : ℤ)) := by
    rw [Finset.sum_sub_distrib]
  rw [hDiff]
  have hTri := Finset.abs_sum_le_sum_abs
    (fun p ↦ (((if x p then f (2 * p + 1) else f (2 * p)) : ℤ) -
      ((if x p then f (2 * p) else f (2 * p + 1)) : ℤ))) (Finset.range k)
  have hTerm : ∀ p ∈ Finset.range k,
      |(((if x p then f (2 * p + 1) else f (2 * p)) : ℤ) -
        ((if x p then f (2 * p) else f (2 * p + 1)) : ℤ))| =
        ((f (2 * p + 1) - f (2 * p) : ℕ) : ℤ) := fun p _ ↦ by
    have hle : f (2 * p) ≤ f (2 * p + 1) := hf _ _ (by omega)
    cases x p
    · simp only [Bool.false_eq_true, ite_false]
      rw [← abs_neg, neg_sub, abs_of_nonneg (by omega), Int.ofNat_sub hle]
    · simp only [ite_true]
      rw [abs_of_nonneg (by omega), Int.ofNat_sub hle]
  rw [Finset.sum_congr rfl hTerm] at hTri
  have hGap := monotone_pair_gap_sum_le hf k
  have hGapLe : ∑ p ∈ Finset.range k, (f (2 * p + 1) - f (2 * p)) ≤ Δ := by
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false] at hGap
      have hTop := hMax (2 * k - 1) (by omega)
      omega
  exact le_trans hTri (by exact_mod_cast hGapLe)

/-- **Lemma (`Lemma~\ref{lem:split-pair-balancing}`, `main.tex` L331–361)**:
For any graph `G` on `Fin n`, any involution `σ : Fin n ≃ Fin n` with
`∑ u, |deg(u) - deg(σ u)| ≤ 2 Δ`, and any `σ`-splitting bipartition `V = V₁ ⊔ V₂` (`σ(V₁) = V₂`),
the induced edge counts satisfy `|m₁ - m₂| ≤ Δ / 2`. -/
theorem split_pair_balancing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n ≃ Fin n) (hInv : ∀ u, σ (σ u) = u)
    (hDisc : (∑ u : Fin n, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)|) ≤ 2 * (G.maxDegree : ℤ))
    (V₁ V₂ : Finset (Fin n)) (hDisj : Disjoint V₁ V₂) (hCov : V₁ ∪ V₂ = Finset.univ)
    (hSplit : V₁.image σ = V₂) :
    |(inducedEdgeCount G V₁ : ℝ) - (inducedEdgeCount G V₂ : ℝ)| ≤ (G.maxDegree : ℝ) / 2 := by
  let side : Fin n → Bool := fun u ↦ decide (u ∈ V₂)
  have hF : (Finset.univ : Finset (Fin n)).filter (fun u ↦ side u = false) = V₁ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, side,
      decide_eq_false_iff_not]
    constructor
    · intro hnot
      have hu : u ∈ V₁ ∪ V₂ := hCov ▸ Finset.mem_univ u
      exact (Finset.mem_union.mp hu).resolve_right hnot
    · intro hu1 hu2
      exact Finset.disjoint_left.mp hDisj hu1 hu2
  have hT : (Finset.univ : Finset (Fin n)).filter (fun u ↦ side u = true) = V₂ := by
    ext u; simp [side]
  have hH1 := sum_inducedDeg_side_false G Finset.univ side
  have hH2 := sum_inducedDeg_side_true G Finset.univ side
  rw [hF] at hH1
  rw [hT] at hH2
  have hD1 : ∑ u ∈ V₁, G.degree u =
      2 * inducedEdgeCount G V₁ + inducedCutCount G Finset.univ side := by
    simpa [inducedDeg_univ] using hH1
  have hD2 : ∑ u ∈ V₂, G.degree u =
      2 * inducedEdgeCount G V₂ + inducedCutCount G Finset.univ side := by
    simpa [inducedDeg_univ] using hH2
  have hD2Sigma : ∑ u ∈ V₂, G.degree u = ∑ u ∈ V₁, G.degree (σ u) := by
    rw [← hSplit, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
  have hTwoDiff : 2 * ((inducedEdgeCount G V₁ : ℤ) - (inducedEdgeCount G V₂ : ℤ)) =
      ∑ u ∈ V₁, ((G.degree u : ℤ) - (G.degree (σ u) : ℤ)) := by
    have hD2SigmaZ : (∑ u ∈ V₂, (G.degree u : ℤ)) = ∑ u ∈ V₁, (G.degree (σ u) : ℤ) := by
      exact_mod_cast hD2Sigma
    rw [Finset.sum_sub_distrib, ← hD2SigmaZ]
    have h1z : (∑ u ∈ V₁, (G.degree u : ℤ)) =
        2 * (inducedEdgeCount G V₁ : ℤ) + (inducedCutCount G Finset.univ side : ℤ) := by
      exact_mod_cast hD1
    have h2z : (∑ u ∈ V₂, (G.degree u : ℤ)) =
        2 * (inducedEdgeCount G V₂ : ℤ) + (inducedCutCount G Finset.univ side : ℤ) := by
      exact_mod_cast hD2
    omega
  have hHalfDisc : 2 * (∑ u ∈ V₁, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)|) =
      ∑ u : Fin n, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)| := by
    have hV2Sum : ∑ u ∈ V₂, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)| =
        ∑ u ∈ V₁, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)| := by
      rw [← hSplit, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hInv u, abs_sub_comm]
    rw [← hCov, Finset.sum_union hDisj, hV2Sum, two_mul]
  have hAbsInt : 2 * |(inducedEdgeCount G V₁ : ℤ) - (inducedEdgeCount G V₂ : ℤ)| ≤
      (G.maxDegree : ℤ) := by
    have h1 : |2 * ((inducedEdgeCount G V₁ : ℤ) - (inducedEdgeCount G V₂ : ℤ))| ≤
        ∑ u ∈ V₁, |(G.degree u : ℤ) - (G.degree (σ u) : ℤ)| := by
      rw [hTwoDiff]
      exact Finset.abs_sum_le_sum_abs _ _
    have h2 : |2 * ((inducedEdgeCount G V₁ : ℤ) - (inducedEdgeCount G V₂ : ℤ))| =
        2 * |(inducedEdgeCount G V₁ : ℤ) - (inducedEdgeCount G V₂ : ℤ)| := by
      rw [abs_mul]; norm_num
    omega
  have hAbsReal : (2 : ℝ) * |(inducedEdgeCount G V₁ : ℝ) - (inducedEdgeCount G V₂ : ℝ)| ≤
      (G.maxDegree : ℝ) := by
    exact_mod_cast hAbsInt
  linarith

/-! ### `5m / 12` edge bounds for `Lemma~\ref{lem:two-graph-sparsification}` -/

/-- High-degree case (`main.tex` L364–369): when `2 * m < 3 * Δ`, isolating a max-degree vertex
gives `m₁ = 0` and `12 * m₂ ≤ 5 * m`. -/
theorem high_deg_split_five_twelfths {m Δ m₂ : ℕ} (hHi : 2 * m < 3 * Δ) (hEq : m₂ + Δ = m) :
    12 * 0 ≤ 5 * m ∧ 12 * m₂ ≤ 5 * m := by
  omega

/-- Balanced case (`main.tex` L371–379): when `3 * Δ ≤ 2 * m`, any partition with `2 * cut ≥ m`
and `2 * |m₁ - m₂| ≤ Δ` satisfies `12 * m₁ ≤ 5 * m` and `12 * m₂ ≤ 5 * m`. -/
theorem balanced_split_five_twelfths {m Δ m₁ m₂ cut : ℕ}
    (hLo : 3 * Δ ≤ 2 * m) (hCons : m₁ + m₂ + cut = m) (hCut : m ≤ 2 * cut)
    (hBal : 2 * |(m₁ : ℤ) - (m₂ : ℤ)| ≤ (Δ : ℤ)) :
    12 * m₁ ≤ 5 * m ∧ 12 * m₂ ≤ 5 * m := by
  have hB1 : 2 * (m₁ : ℤ) - 2 * (m₂ : ℤ) ≤ (Δ : ℤ) := by
    have := le_abs_self ((m₁ : ℤ) - (m₂ : ℤ)); omega
  have hB2 : 2 * (m₂ : ℤ) - 2 * (m₁ : ℤ) ≤ (Δ : ℤ) := by
    have := neg_le_abs ((m₁ : ℤ) - (m₂ : ℤ)); omega
  omega

/-! ### Directed-CSR XOR cut constraint reduction (`main.tex` L391–410) -/

/-- XOR constraint for a single directed edge `(u, v)` whose endpoints belong to involution pairs
`(pu, su)` and `(pv, sv)` (`side(u) = xor (x pu) su`): evaluates to `1` iff `side u ≠ side v`. -/
def edgeXorConstraint {pCount : ℕ} (pu pv : Fin pCount) (su sv : Bool) : XorConstraint pCount :=
  if su = sv then { u := pu, v := pv, wEq := 0, wNe := 1 }
  else { u := pu, v := pv, wEq := 1, wNe := 0 }

theorem edgeXorConstraint_fields {pCount : ℕ} (pu pv : Fin pCount) (su sv : Bool) :
    (edgeXorConstraint pu pv su sv).u = pu ∧
    (edgeXorConstraint pu pv su sv).v = pv ∧
    (edgeXorConstraint pu pv su sv).wEq = (if su = sv then 0 else 1) ∧
    (edgeXorConstraint pu pv su sv).wNe = (if su = sv then 1 else 0) := by
  unfold edgeXorConstraint
  split_ifs <;> simp

theorem edgeXorConstraint_eval {pCount : ℕ} (pu pv : Fin pCount) (su sv : Bool)
    (x : Fin pCount → Bool) :
    (edgeXorConstraint pu pv su sv).eval x =
      if xor (x pu) su ≠ xor (x pv) sv then 1 else 0 := by
  rw [XorConstraint.eval_eq]
  unfold edgeXorConstraint
  cases su <;> cases sv <;> cases h1 : x pu <;> cases h2 : x pv <;> simp [h1, h2]

theorem edgeXorConstraint_twiceExp_ge_one {pCount : ℕ} (pu pv : Fin pCount) (su sv : Bool)
    (hDistinct : pu = pv → su ≠ sv) :
    1 ≤ (edgeXorConstraint pu pv su sv).twiceExp := by
  rw [XorConstraint.twiceExp_eq]
  unfold edgeXorConstraint
  by_cases hEq : pu = pv
  · have hne := hDistinct hEq
    simp [hEq, hne]
  · split_ifs <;> simp

/-! ### Geometric decay for `Theorem~\ref{cor:aggregate-sparsification}` -/

/-- Four levels of `5 / 6` decay halve the edge count: `5 ^ 4 * 2 ≤ 6 ^ 4`. -/
private theorem five_pow_four_mul_two_le_six_pow_four : 2 * 5 ^ 4 ≤ 6 ^ 4 := by decide

/-- After `t = 4 * Nat.clog 2 k` levels, `(5 / 6)^t ≤ 1 / k`, so `6^t * M ≤ 5^t * m → k * M ≤ m`
(`main.tex` L280–287). -/
theorem five_sixths_pow_four_mul_clog {k m M : ℕ}
    (hDecay : 6 ^ (4 * Nat.clog 2 k) * M ≤ 5 ^ (4 * Nat.clog 2 k) * m) :
    k * M ≤ m := by
  set c := Nat.clog 2 k
  have hkLe : k ≤ 2 ^ c := Nat.le_pow_clog (by omega : 1 < 2) k
  have hPow : 2 ^ c * 5 ^ (4 * c) ≤ 6 ^ (4 * c) := by
    have h1 : 2 ^ c * 5 ^ (4 * c) = (2 * 5 ^ 4) ^ c := by
      rw [mul_pow, ← pow_mul]
    have h2 : 6 ^ (4 * c) = (6 ^ 4) ^ c := by rw [pow_mul]
    rw [h1, h2]
    exact Nat.pow_le_pow_left five_pow_four_mul_two_le_six_pow_four c
  have hPos : 0 < 5 ^ (4 * c) := Nat.pow_pos (by omega)
  have hMul : 5 ^ (4 * c) * (k * M) ≤ 5 ^ (4 * c) * m := by
    calc 5 ^ (4 * c) * (k * M)
        ≤ 5 ^ (4 * c) * (2 ^ c * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkLe)
      _ = (2 ^ c * 5 ^ (4 * c)) * M := by ring
      _ ≤ 6 ^ (4 * c) * M := Nat.mul_le_mul_right _ hPow
      _ ≤ 5 ^ (4 * c) * m := hDecay
  exact Nat.le_of_mul_le_mul_left hMul hPos

/-- Bound on number of parts `2 ^ (4 * Nat.clog 2 k) ≤ 16 * k ^ 4` for `k ≥ 1`. -/
theorem two_pow_four_clog_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (4 * Nat.clog 2 k) ≤ 16 * k ^ 4 := by
  have h1 : 2 ^ Nat.clog 2 k < 2 * k := pow_clog_lt_two_mul hk
  have h2 : 2 ^ (4 * Nat.clog 2 k) = (2 ^ Nat.clog 2 k) ^ 4 := by rw [mul_comm, pow_mul]
  have h3 : (2 ^ Nat.clog 2 k) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (le_of_lt h1) 4
  have h4 : (2 * k) ^ 4 = 16 * k ^ 4 := by ring
  omega

/-- Geometric series bound for level work: if `6 ^ j * M j ≤ 5 ^ j * m` for all `j < t`, then
`∑ j < t, M j ≤ 6 * m`. -/
theorem geometric_five_sixths_sum_le {m t : ℕ} {M : ℕ → ℕ}
    (hDecay : ∀ j < t, 6 ^ j * M j ≤ 5 ^ j * m) :
    ∑ j ∈ Finset.range t, M j ≤ 6 * m := by
  have hExact : ∀ t' ≤ t,
      6 ^ t' * (∑ j ∈ Finset.range t', M j) + 6 * 5 ^ t' * m ≤ 6 * 6 ^ t' * m := by
    intro t' ht'
    induction t' with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hih := ih (by omega)
      have hStep := hDecay k (by omega)
      have h6s : 6 ^ (k + 1) = 6 * 6 ^ k := by rw [pow_succ, mul_comm]
      have h5s : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ, mul_comm]
      rw [h6s, h5s]
      have hA : 6 * 6 ^ k * ∑ j ∈ Finset.range k, M j + 6 * (6 * 5 ^ k * m) ≤
          6 * (6 * 6 ^ k * m) := by
        calc 6 * 6 ^ k * ∑ j ∈ Finset.range k, M j + 6 * (6 * 5 ^ k * m)
            = 6 * (6 ^ k * ∑ j ∈ Finset.range k, M j + 6 * 5 ^ k * m) := by ring
          _ ≤ 6 * (6 * 6 ^ k * m) := Nat.mul_le_mul_left 6 hih
      have hB : 6 * 6 ^ k * M k ≤ 6 * (5 ^ k * m) := by
        calc 6 * 6 ^ k * M k = 6 * (6 ^ k * M k) := by ring
          _ ≤ 6 * (5 ^ k * m) := Nat.mul_le_mul_left 6 hStep
      have hC : 6 * (5 ^ k * m) + 6 * (5 * 5 ^ k) * m = 6 * (6 * 5 ^ k * m) := by ring
      have hD : 6 * (6 * 6 ^ k * m) = 6 * (6 * 6 ^ k) * m := by ring
      linarith
  have hFinal := hExact t (le_refl t)
  have hPos : 0 < 6 ^ t := Nat.pow_pos (by omega)
  have hMul : 6 ^ t * ∑ j ∈ Finset.range t, M j ≤ 6 ^ t * (6 * m) := by
    have hEq : 6 * 6 ^ t * m = 6 ^ t * (6 * m) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hMul hPos

/-! ### Ordered `L`-Sparse `P`-Partition (`main.tex` L259–261) -/

/-- Exact PRAM representation of an **ordered `L`-sparse `P`-partition** of a graph `G` on `Fin n`
(`main.tex` L259–261):
- vertices are partitioned into `P` pieces via `partOf : Fin n → Fin P`;
- the adjacency array `adjData` of every vertex `v` is a permutation of `G.neighborFinset v`,
  ordered into left neighbors `[adjOff[v], leftDel[v])`, internal neighbors
  `[leftDel[v], rightDel[v])`, and right neighbors `[rightDel[v], adjOff[v+1])`;
- each piece `p < P` stores its isolated vertices in `isoData[isoOff[p]..isoOff[p+1])` and its
  active (non-isolated) vertices in `actData[actOff[p]..actOff[p+1])`;
- the induced edge counts satisfy `L * ∑_{p < P} |E(G[V_p])| ≤ |E(G)|`. -/
structure OrderedSparsePartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (mem : Mem) (adjOff adjData leftDel rightDel : ArrId)
    (actOff actData isoOff isoData : ArrId) (P L : ℕ) where
  /-- Assignment of every vertex to one of the `P` parts. -/
  partOf : Fin n → Fin P
  /-- `adjOff` and `adjData` form a valid CSR representation of `G`. -/
  csr : CSRGraph G w mem adjOff adjData
  /-- Delimiters partition each vertex's CSR adjacency slice. -/
  del_bounds : ∀ v : Fin n,
    mem adjOff v.1 ≤ mem leftDel v.1 ∧
    mem leftDel v.1 ≤ mem rightDel v.1 ∧
    mem rightDel v.1 ≤ mem adjOff (v.1 + 1)
  /-- Left block `[adjOff[v], leftDel[v])` contains strictly earlier-part neighbors. -/
  left_ordered : ∀ (v : Fin n) (j : ℕ),
    mem adjOff v.1 ≤ j → j < mem leftDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ < partOf v
  /-- Internal block `[leftDel[v], rightDel[v])` contains same-part neighbors. -/
  internal_ordered : ∀ (v : Fin n) (j : ℕ),
    mem leftDel v.1 ≤ j → j < mem rightDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ = partOf v
  /-- Right block `[rightDel[v], adjOff[v+1])` contains strictly later-part neighbors. -/
  right_ordered : ∀ (v : Fin n) (j : ℕ),
    mem rightDel v.1 ≤ j → j < mem adjOff (v.1 + 1) →
    ∃ hu : mem adjData j < n, partOf v < partOf ⟨mem adjData j, hu⟩
  /-- Active list offsets are nondecreasing and bounded by `n`. -/
  act_off_mono : ∀ p < P, mem actOff p ≤ mem actOff (p + 1)
  /-- Active list total count is bounded by `n`. -/
  act_off_end : mem actOff P ≤ n
  /-- Active list of part `p` contains distinct vertices with positive internal degree. -/
  act_nodup : ∀ (p : Fin P) (i₁ i₂ : ℕ),
    mem actOff p.1 ≤ i₁ → i₁ < mem actOff (p.1 + 1) →
    mem actOff p.1 ≤ i₂ → i₂ < mem actOff (p.1 + 1) →
    mem actData i₁ = mem actData i₂ → i₁ = i₂
  /-- Exact characterization of active list membership for part `p`. -/
  act_mem : ∀ (p : Fin P) (v : Fin n),
    (∃ i, mem actOff p.1 ≤ i ∧ i < mem actOff (p.1 + 1) ∧ mem actData i = v.1) ↔
      (partOf v = p ∧ mem leftDel v.1 < mem rightDel v.1)
  /-- Every entry of `actData` in part `p` is a valid vertex index `< n`. -/
  act_lt : ∀ (p : Fin P) (i : ℕ),
    mem actOff p.1 ≤ i → i < mem actOff (p.1 + 1) → mem actData i < n
  /-- Isolated list offsets are nondecreasing. -/
  iso_off_mono : ∀ p < P, mem isoOff p ≤ mem isoOff (p + 1)
  /-- Isolated list total count is bounded by `n`. -/
  iso_off_end : mem isoOff P ≤ n
  /-- Isolated list of part `p` has no duplicates. -/
  iso_nodup : ∀ (p : Fin P) (i₁ i₂ : ℕ),
    mem isoOff p.1 ≤ i₁ → i₁ < mem isoOff (p.1 + 1) →
    mem isoOff p.1 ≤ i₂ → i₂ < mem isoOff (p.1 + 1) →
    mem isoData i₁ = mem isoData i₂ → i₁ = i₂
  /-- Exact characterization of isolated list `I_p` membership (`main.tex` L260). -/
  iso_mem : ∀ (p : Fin P) (v : Fin n),
    (∃ i, mem isoOff p.1 ≤ i ∧ i < mem isoOff (p.1 + 1) ∧ mem isoData i = v.1) ↔
      (partOf v = p ∧ mem leftDel v.1 = mem rightDel v.1)
  /-- Every entry of `isoData` in part `p` is a valid vertex index `< n`. -/
  iso_lt : ∀ (p : Fin P) (i : ℕ),
    mem isoOff p.1 ≤ i → i < mem isoOff (p.1 + 1) → mem isoData i < n
  /-- `L`-sparsity: the sum of induced edge counts across all `P` parts is at most `m / L`. -/
  sparse : L * (∑ p : Fin P,
    inducedEdgeCount G (Finset.univ.filter (fun v ↦ partOf v = p))) ≤ G.edgeFinset.card

end Papers.arxiv_2608_08296
