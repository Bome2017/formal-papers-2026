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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mathematical Analysis of Deterministic Pairwise-Independent MIS (Strict CREW)

This module proves the pure combinatorial and integer conditional-expectation analysis underlying
our strict-CREW deterministic MIS subroutine (used for Property (B) in
**Corollary~\ref{cor:mis-linear}**, `main.tex` L472–477).

Given a finite graph `H` on `n` vertices with `m ≥ 1` edges:
1. Orient every edge `{v, w}` from lower to higher `(deg_H, id)`: `misEdgeLt H v w`.
2. Bucket oriented edges `(v, w)` by `k = ⌊log₂(deg_H v)⌋` and `r = ⌊log₂(c_k(w))⌋` (`< K`),
   obtaining `(S, T)` with `K^2 * |E(S, T)| ≥ m`, `D ≤ deg_H(v) < 2*D` on `S`, and
   `R ≤ c_S(w) < 2*R` and `M := max D R ≤ deg_H(w)` on `T`.
3. Iteratively halve `U_0 = S → U_1 → ... → U_q` (`4*M ≤ 2^q < 8*M`) using bit-by-bit
   derandomization of `y_{a, b}(v) = (⟨a, v⟩ + b) mod 2` via the exact integer averaging identity
   `(x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2)`.
4. Taking the isolated vertices `I'` of `H[U_q]` yields an independent set removing at least
   `m / (64 * K^2)` edges, so `64 * K^2 * (2 * K + 1)` phases eliminate all edges.

## Main definitions

- `misEdgeLt`: degree-and-id edge orientation on `H`.
- `misBucketS`, `misBucketT`: 2D degree/in-degree buckets.
- `misA`, `misQ`, `misE`, `misPhi`, `misQsq`, `misEhat`: exact integer potential functions.

## Main results

- `mis_bucket_good`: 2D pigeonhole bucket existence and degree invariants.
- `misPhi_init_ge`: initial potential lower bound `4 * M * A_0 ≤ Φ(0, S)`.
- `misQsq_step_avg`, `misEhat_step_avg`: exact 1-bit conditional-expectation averaging identities.
- `misPhi_halving_step`: single halving step preserves `2 * max(Φ(U0), Φ(U1)) ≥ Φ(U)`.
- `mis_edges_removed_ge`: `64 * K^2 * (m - m') ≥ m` for `I' = isolated(H[U_q])`.
- `mis_phases_eliminate_edges`: `64 * K^2 * (2 * K + 1)` contracting phases reach `0` edges.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Degree-and-ID Edge Orientation and 2D Degree Bucketing -/

/-- Canonical orientation of edges of `H`: `v ≺ w` iff `H.Adj v w` and
`(deg_H v, v) < (deg_H w, w)` lexicographically. -/
@[expose] def misEdgeLt {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (v w : Fin n) : Prop :=
  H.Adj v w ∧ (H.degree v < H.degree w ∨ (H.degree v = H.degree w ∧ v.1 < w.1))

instance instDecidableMisEdgeLt {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    DecidableRel (misEdgeLt H) := fun v w ↦ by
  unfold misEdgeLt; infer_instance

/-- Oriented edges satisfy `deg_H v ≤ deg_H w`. -/
theorem misEdgeLt_deg_le {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {v w : Fin n} (h : misEdgeLt H v w) : H.degree v ≤ H.degree w := by
  rcases h.2 with hlt | ⟨heq, _⟩ <;> omega

/-- Oriented edges have positive tail degree `1 ≤ deg_H v`. -/
theorem misEdgeLt_deg_pos {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {v w : Fin n} (h : misEdgeLt H v w) : 1 ≤ H.degree v := by
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H v w).mpr h.1⟩

/-- Every adjacent pair `(v, w)` is oriented in exactly one direction. -/
theorem misEdgeLt_iff_not {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {v w : Fin n} (hadj : H.Adj v w) :
    misEdgeLt H v w ↔ ¬ misEdgeLt H w v := by
  have hne : v.1 ≠ w.1 := fun h ↦ H.ne_of_adj hadj (Fin.ext h)
  constructor
  · rintro ⟨_, h1⟩ ⟨_, h2⟩
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega
  · intro hnot
    refine ⟨hadj, ?_⟩
    by_cases hlt : H.degree v < H.degree w
    · exact Or.inl hlt
    · by_cases heq : H.degree v = H.degree w
      · right; refine ⟨heq, ?_⟩
        by_contra hge
        exact hnot ⟨hadj.symm, Or.inr ⟨heq.symm, by omega⟩⟩
      · exact False.elim (hnot ⟨hadj.symm, Or.inl (by omega)⟩)

/-- The number of oriented pairs `(v, w)` with `misEdgeLt H v w` equals `H.edgeFinset.card`. -/
theorem sum_card_misEdgeLt_eq_edges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card =
      H.edgeFinset.card := by
  have hTwo : 2 * ∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card =
      2 * H.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    have hSwap :
        ∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card =
        ∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H w v).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hSplit : ∀ w : Fin n,
        (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card +
        (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H w v).card = H.degree w := fun w ↦ by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h1 h2 ↦
        (misEdgeLt_iff_not h1.1).mp h1 h2), ← H.card_neighborFinset_eq_degree]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (h | h)
        · exact h.1.symm
        · exact h.1
      · intro hadj
        by_cases h : misEdgeLt H v w
        · exact Or.inl h
        · exact Or.inr ((misEdgeLt_iff_not hadj).mpr h)
    calc 2 * ∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card
        = (∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card) +
          (∑ w : Fin n, (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H w v).card) := by
          rw [two_mul, ← hSwap]
      _ = ∑ w : Fin n, ((Finset.univ.filter fun v : Fin n ↦ misEdgeLt H v w).card +
            (Finset.univ.filter fun v : Fin n ↦ misEdgeLt H w v).card) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ w : Fin n, H.degree w := Finset.sum_congr rfl fun w _ ↦ hSplit w
  omega

/-- Degree bucket `S_k = {v | 2^k ≤ deg_H(v) < 2^(k+1)}`. -/
@[expose] def misBucketS {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ 2 ^ k ≤ H.degree v ∧ H.degree v < 2 ^ (k + 1)

/-- Membership characterization of `misBucketS H k`. -/
theorem mem_misBucketS {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ)
    (v : Fin n) : v ∈ misBucketS H k ↔ 2 ^ k ≤ H.degree v ∧ H.degree v < 2 ^ (k + 1) := by
  simp only [misBucketS, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of oriented edges into `w` from subset `U`. -/
@[expose] def misInDeg {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) (w : Fin n) : ℕ :=
  (U.filter fun v : Fin n ↦ misEdgeLt H v w).card

/-- Card formula for `misInDeg`. -/
theorem misInDeg_eq_card {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) (w : Fin n) :
    misInDeg H U w = (U.filter fun v : Fin n ↦ misEdgeLt H v w).card := rfl

/-- Indicator-sum formula for `misInDeg`. -/
theorem misInDeg_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (U : Finset (Fin n)) (w : Fin n) :
    misInDeg H U w = ∑ v ∈ U, if misEdgeLt H v w then 1 else 0 := by
  simp only [misInDeg, Finset.card_filter]

/-- In-degree bucket `T_{k, r} = {w | 2^r ≤ c_{S_k}(w) < 2^(r+1)}`. -/
@[expose] def misBucketT {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k r : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun w : Fin n ↦
    2 ^ r ≤ misInDeg H (misBucketS H k) w ∧ misInDeg H (misBucketS H k) w < 2 ^ (r + 1)

/-- Membership characterization of `misBucketT H k r`. -/
theorem mem_misBucketT {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k r : ℕ)
    (w : Fin n) :
    w ∈ misBucketT H k r ↔
      2 ^ r ≤ misInDeg H (misBucketS H k) w ∧ misInDeg H (misBucketS H k) w < 2 ^ (r + 1) := by
  simp only [misBucketT, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of oriented edges from `S_k` across all vertices `w`. -/
@[expose] def misBucketSEdges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) : ℕ :=
  ∑ w : Fin n, misInDeg H (misBucketS H k) w

/-- Sum formula for `misBucketSEdges H k`. -/
theorem misBucketSEdges_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) :
    misBucketSEdges H k = ∑ w : Fin n, misInDeg H (misBucketS H k) w := rfl

/-- Number of oriented edges from `S_k` into `T_{k, r}`. -/
@[expose] def misBucketTEdges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k r : ℕ) :
    ℕ :=
  ∑ w ∈ misBucketT H k r, misInDeg H (misBucketS H k) w

/-- Indicator-sum formula for `misBucketTEdges H k r` over all vertices. -/
theorem misBucketTEdges_eq_sum_ite {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (k r : ℕ) :
    misBucketTEdges H k r =
      ∑ w : Fin n,
        if 2 ^ r ≤ misInDeg H (misBucketS H k) w ∧ misInDeg H (misBucketS H k) w < 2 ^ (r + 1)
        then misInDeg H (misBucketS H k) w else 0 := by
  rw [misBucketTEdges, misBucketT, Finset.sum_filter]

/-- Pigeonhole lemma: if `k* < K` maximizes `misBucketSEdges H k` and `r* < K` maximizes
`misBucketTEdges H k* r` where `K = Nat.clog 2 (n + 2)`, then
`K^2 * misBucketTEdges H k* r* ≥ H.edgeFinset.card`, and every `w ∈ T_{k*, r*}` has
`max (2^k*) (2^r*) ≤ H.degree w`. -/
theorem mis_bucket_good {n kStar rStar : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (_hkStar : kStar < Nat.clog 2 (n + 2)) (_hrStar : rStar < Nat.clog 2 (n + 2))
    (hkMax : ∀ k < Nat.clog 2 (n + 2), misBucketSEdges H k ≤ misBucketSEdges H kStar)
    (hrMax : ∀ r < Nat.clog 2 (n + 2), misBucketTEdges H kStar r ≤ misBucketTEdges H kStar rStar) :
    let K := Nat.clog 2 (n + 2)
    let S := misBucketS H kStar
    let T := misBucketT H kStar rStar
    let D := 2 ^ kStar
    let R := 2 ^ rStar
    let M := max D R
    H.edgeFinset.card ≤ K ^ 2 * misBucketTEdges H kStar rStar ∧
    1 ≤ D ∧ 1 ≤ R ∧ 1 ≤ M ∧
    (∀ v ∈ S, D ≤ H.degree v ∧ H.degree v < 2 * D) ∧
    (∀ w ∈ T, R ≤ misInDeg H S w ∧ misInDeg H S w < 2 * R ∧ M ≤ H.degree w) := by
  intro K S T D R M
  have hNLe2K : n < 2 ^ K := lt_of_lt_of_le (by omega : n < n + 2) (Nat.le_pow_clog (by omega) _)
  have hSumS : ∑ k ∈ Finset.range K, misBucketSEdges H k = H.edgeFinset.card := by
    rw [← sum_card_misEdgeLt_eq_edges H]
    simp only [misBucketSEdges]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [misInDeg, misBucketS, Finset.filter_filter, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hlt : misEdgeLt H v w
    · have hdp : 1 ≤ H.degree v := misEdgeLt_deg_pos hlt
      have hdlt : H.degree v < 2 ^ K :=
        lt_trans (by simpa using H.degree_lt_card_verts v) hNLe2K
      have hlogLt : Nat.log 2 (H.degree v) < K :=
        (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hdlt
      rw [Finset.sum_eq_single (Nat.log 2 (H.degree v))]
      · simp [hlt, Nat.pow_log_le_self 2 (by omega : H.degree v ≠ 0),
          Nat.lt_pow_succ_log_self (by omega : 1 < 2) (H.degree v)]
      · intro k _ hne
        have hNot : ¬ (2 ^ k ≤ H.degree v ∧ H.degree v < 2 ^ (k + 1)) := fun ⟨a, b⟩ ↦
          hne ((Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨a, b⟩).symm
        simp [hNot]
      · intro hNot; exact False.elim (hNot (Finset.mem_range.mpr hlogLt))
    · simp only [hlt, and_false, ↓reduceIte]; exact Finset.sum_const_zero
  have hSumT : ∑ r ∈ Finset.range K, misBucketTEdges H kStar r = misBucketSEdges H kStar := by
    simp only [misBucketTEdges, misBucketSEdges]
    calc ∑ r ∈ Finset.range K, ∑ w ∈ misBucketT H kStar r, misInDeg H (misBucketS H kStar) w
        = ∑ r ∈ Finset.range K, ∑ w : Fin n,
            if 2 ^ r ≤ misInDeg H S w ∧ misInDeg H S w < 2 ^ (r + 1) then misInDeg H S w else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [misBucketT, Finset.sum_filter]
      _ = ∑ w : Fin n, ∑ r ∈ Finset.range K,
            if 2 ^ r ≤ misInDeg H S w ∧ misInDeg H S w < 2 ^ (r + 1) then misInDeg H S w else 0 :=
          Finset.sum_comm
      _ = ∑ w : Fin n, misInDeg H S w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases h0 : misInDeg H S w = 0
          · rw [h0]
            exact Finset.sum_eq_zero fun r _ ↦ by
              have hP : 0 < 2 ^ r := Nat.two_pow_pos r
              simp only [show ¬ 2 ^ r ≤ 0 by omega, false_and, ↓reduceIte]
          · have hLt : misInDeg H S w < 2 ^ K := by
              have hLeN : misInDeg H S w ≤ H.degree w := by
                rw [misInDeg, ← H.card_neighborFinset_eq_degree]
                exact Finset.card_le_card fun v hv ↦
                  (SimpleGraph.mem_neighborFinset H w v).mpr (Finset.mem_filter.mp hv).2.1.symm
              exact lt_trans (lt_of_le_of_lt hLeN (by simpa using H.degree_lt_card_verts w)) hNLe2K
            have hlogLt : Nat.log 2 (misInDeg H S w) < K :=
              (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hLt
            rw [Finset.sum_eq_single (Nat.log 2 (misInDeg H S w))]
            · simp [Nat.pow_log_le_self 2 h0, Nat.lt_pow_succ_log_self (by omega : 1 < 2)]
            · intro r _ hne
              have hNot : ¬ (2 ^ r ≤ misInDeg H S w ∧ misInDeg H S w < 2 ^ (r + 1)) := fun ⟨a, b⟩ ↦
                hne ((Nat.log_eq_iff (Or.inr ⟨by omega, h0⟩)).mpr ⟨a, b⟩).symm
              simp [hNot]
            · intro hNot; exact False.elim (hNot (Finset.mem_range.mpr hlogLt))
  have hE1 : H.edgeFinset.card ≤ K * misBucketSEdges H kStar := by
    rw [← hSumS]
    calc ∑ k ∈ Finset.range K, misBucketSEdges H k
        ≤ ∑ _k ∈ Finset.range K, misBucketSEdges H kStar :=
          Finset.sum_le_sum fun k hk ↦ hkMax k (Finset.mem_range.mp hk)
      _ = K * misBucketSEdges H kStar := by simp
  have hE2 : misBucketSEdges H kStar ≤ K * misBucketTEdges H kStar rStar := by
    rw [← hSumT]
    calc ∑ r ∈ Finset.range K, misBucketTEdges H kStar r
        ≤ ∑ _r ∈ Finset.range K, misBucketTEdges H kStar rStar :=
          Finset.sum_le_sum fun r hr ↦ hrMax r (Finset.mem_range.mp hr)
      _ = K * misBucketTEdges H kStar rStar := by simp
  have hDpos : 1 ≤ D := Nat.one_le_pow kStar 2 (by omega)
  have hRpos : 1 ≤ R := Nat.one_le_pow rStar 2 (by omega)
  refine ⟨by calc H.edgeFinset.card ≤ K * misBucketSEdges H kStar := hE1
              _ ≤ K * (K * misBucketTEdges H kStar rStar) := Nat.mul_le_mul_left K hE2
              _ = K ^ 2 * misBucketTEdges H kStar rStar := by ring,
    hDpos, hRpos, le_trans hDpos (le_max_left D R),
    fun v hv ↦ by
      have h := (Finset.mem_filter.mp hv).2
      rw [pow_succ'] at h; exact h,
    fun w hw ↦ by
      have h := (Finset.mem_filter.mp hw).2
      rw [pow_succ'] at h
      have hInLeDeg : misInDeg H S w ≤ H.degree w := by
        rw [misInDeg, ← H.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun v hv ↦
          (SimpleGraph.mem_neighborFinset H w v).mpr (Finset.mem_filter.mp hv).2.1.symm
      have hRLeDeg : R ≤ H.degree w := le_trans h.1 hInLeDeg
      have hDLeDeg : D ≤ H.degree w := by
        have hPos : 0 < (S.filter fun v ↦ misEdgeLt H v w).card :=
          lt_of_lt_of_le Nat.zero_lt_one (le_trans hRpos h.1)
        rcases Finset.card_pos.mp hPos with ⟨v, hv⟩
        rcases Finset.mem_filter.mp hv with ⟨hvS, hlt⟩
        have hDv : D ≤ H.degree v := (Finset.mem_filter.mp hvS).2.1
        exact le_trans hDv (misEdgeLt_deg_le hlt)
      exact ⟨h.1, h.2, max_le hDLeDeg hRLeDeg⟩⟩

/-! ### Integer Halving Potential and 1-Bit Conditional Expectation -/

/-- `A(U) = ∑_{w ∈ T} |{v ∈ U | v ≺ w}|`. -/
@[expose] def misA {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) : ℕ :=
  ∑ w ∈ T, misInDeg H U w

/-- `Q(U) = ∑_{w ∈ T} c_U(w) * (c_U(w) - 1) / 2`. -/
@[expose] def misQ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) : ℕ :=
  ∑ w ∈ T, misInDeg H U w * (misInDeg H U w - 1) / 2

/-- Out-degree of `v` into `T` along oriented edges `v ≺ w`. -/
@[expose] def misOutDegT {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) (v : Fin n) : ℕ :=
  (T.filter fun w : Fin n ↦ misEdgeLt H v w).card

/-- Indicator-sum formula for `misOutDegT`. -/
theorem misOutDegT_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) (v : Fin n) :
    misOutDegT H T v = ∑ w ∈ T, if misEdgeLt H v w then 1 else 0 := by
  simp only [misOutDegT, Finset.card_filter]

/-- `E(U) = ∑_{v ∈ U} c_T(v) * |{u ∈ U | H.Adj v u}|`. -/
@[expose] def misE {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) : ℕ :=
  ∑ v ∈ U, misOutDegT H T v * (U.filter fun u : Fin n ↦ H.Adj v u).card

/-- Sum formula for `misE`. -/
theorem misE_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) :
    misE H T U = ∑ v ∈ U, misOutDegT H T v * (U.filter fun u : Fin n ↦ H.Adj v u).card := rfl

/-- Alternative double-sum form of `misE` grouped by `w ∈ T`. -/
theorem misE_eq_sum_T {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) :
    misE H T U =
      ∑ w ∈ T, ∑ v ∈ U.filter (fun v ↦ misEdgeLt H v w),
        (U.filter fun u : Fin n ↦ H.Adj v u).card := by
  simp only [misE, misOutDegT]
  calc ∑ v ∈ U, (T.filter fun w ↦ misEdgeLt H v w).card * (U.filter fun u ↦ H.Adj v u).card
      = ∑ v ∈ U, ∑ _w ∈ T.filter (fun w ↦ misEdgeLt H v w),
          (U.filter fun u ↦ H.Adj v u).card := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp
    _ = ∑ v ∈ U, ∑ w ∈ T,
          if misEdgeLt H v w then (U.filter fun u ↦ H.Adj v u).card else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_filter]
    _ = ∑ w ∈ T, ∑ v ∈ U,
          if misEdgeLt H v w then (U.filter fun u ↦ H.Adj v u).card else 0 := Finset.sum_comm
    _ = ∑ w ∈ T, ∑ v ∈ U.filter (fun v ↦ misEdgeLt H v w),
          (U.filter fun u ↦ H.Adj v u).card :=
        Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_filter]

/-- Exact integer halving potential at step `j`:
`Φ(j, U) = 16 * M * A(U) - 4 * 2^j * (Q(U) + E(U))`. -/
@[expose] def misPhi {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) (M j : ℕ) (U : Finset (Fin n)) : ℤ :=
  (16 * M : ℤ) * (misA H T U : ℤ) - (4 * 2 ^ j : ℤ) * ((misQ H T U : ℤ) + (misE H T U : ℤ))

/-- Explicit expansion of `misPhi`. -/
theorem misPhi_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) (M j : ℕ) (U : Finset (Fin n)) :
    misPhi H T M j U =
      (16 * M : ℤ) * (misA H T U : ℤ) -
        (4 * 2 ^ j : ℤ) * ((misQ H T U : ℤ) + (misE H T U : ℤ)) := rfl

/-- Initial potential bound: `4 * M * A(S) ≤ Φ(0, S)`. -/
theorem misPhi_init_ge {n D R : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {S T : Finset (Fin n)}
    (hS : ∀ v ∈ S, D ≤ H.degree v ∧ H.degree v < 2 * D)
    (hT : ∀ w ∈ T, R ≤ misInDeg H S w ∧ misInDeg H S w < 2 * R) :
    let M := max D R
    (4 * M : ℤ) * (misA H T S : ℤ) ≤ misPhi H T M 0 S := by
  intro M
  have hDLeM : D ≤ M := le_max_left D R
  have hRLeM : R ≤ M := le_max_right D R
  have hQLe : misQ H T S ≤ M * misA H T S := by
    simp only [misQ, misA, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hLt : misInDeg H S w < 2 * R := (hT w hw).2
    have hSub : (misInDeg H S w - 1) ≤ 2 * M := by omega
    have hMul : misInDeg H S w * (misInDeg H S w - 1) ≤ 2 * (M * misInDeg H S w) := by
      calc misInDeg H S w * (misInDeg H S w - 1)
          ≤ misInDeg H S w * (2 * M) := Nat.mul_le_mul_left _ hSub
        _ = 2 * (M * misInDeg H S w) := by ring
    omega
  have hELe : misE H T S ≤ 2 * M * misA H T S := by
    rw [misE_eq_sum_T]
    simp only [misA, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    calc ∑ v ∈ S.filter (fun v ↦ misEdgeLt H v w), (S.filter fun u ↦ H.Adj v u).card
        ≤ ∑ _v ∈ S.filter (fun v ↦ misEdgeLt H v w), (2 * M) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have hLeDeg : (S.filter fun u ↦ H.Adj v u).card ≤ H.degree v := by
            rw [← H.card_neighborFinset_eq_degree]
            exact Finset.card_le_card fun u hu ↦
              (SimpleGraph.mem_neighborFinset H v u).mpr (Finset.mem_filter.mp hu).2
          have hDegLt : H.degree v < 2 * D := (hS v hvS).2
          omega
      _ = 2 * M * misInDeg H S w := by simp [misInDeg, mul_comm]
  simp only [misPhi, pow_zero, mul_one]
  have hQ' : (misQ H T S : ℤ) ≤ (M : ℤ) * (misA H T S : ℤ) := by exact_mod_cast hQLe
  have hE' : (misE H T S : ℤ) ≤ 2 * (M : ℤ) * (misA H T S : ℤ) := by exact_mod_cast hELe
  linarith

/-- Discrepancy sum `Q_sq(r, p) = ∑_{w ∈ T} ∑_{blk < n} (c0(w, blk) - c1(w, blk))^2 ∈ ℕ`,
where `c0/c1` count `v ∈ U` with `v ≺ w`, `v / 2^r = blk`, and `p(v) = 0 / 1`. -/
@[expose] def misQsq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (r : ℕ) (p : Fin n → ℕ) : ℕ :=
  ∑ w ∈ T, ∑ blk ∈ Finset.range (n + 1),
    let c0 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 0).card
    let c1 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 1).card
    ((c0 : ℤ) - (c1 : ℤ)).natAbs ^ 2

/-- Pairwise internal edge weight sum at bit level `r` and partial parity `p`. -/
@[expose] def misEhat {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (r : ℕ) (p : Fin n → ℕ) : ℕ :=
  ∑ v ∈ U, ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
    misOutDegT H T v *
      (if v.1 / 2 ^ r ≠ u.1 / 2 ^ r then 1 else if p v = p u then 2 else 0)

/-- Updating `p` with bit `a_r ∈ {0, 1}` at position `r`. -/
@[expose] def misUpdateParity {n : ℕ} (p : Fin n → ℕ) (r aBit : ℕ) (v : Fin n) : ℕ :=
  (p v + aBit * ((v.1 / 2 ^ r) % 2)) % 2

/-- Updating with `aBit = 0` leaves a `{0, 1}`-valued parity unchanged. -/
theorem misUpdateParity_zero {n : ℕ} {p : Fin n → ℕ} (r : ℕ) {v : Fin n} (hp : p v ≤ 1) :
    misUpdateParity p r 0 v = p v := by
  simp only [misUpdateParity, zero_mul, add_zero]; omega

/-- Updating with `aBit = 1` XORs bit `r` of `v` into `p v`. -/
theorem misUpdateParity_one {n : ℕ} (p : Fin n → ℕ) (r : ℕ) (v : Fin n) :
    misUpdateParity p r 1 v = (p v + (v.1 / 2 ^ r) % 2) % 2 := by
  simp only [misUpdateParity, one_mul]

/-- `misUpdateParity` stays in `{0, 1}`. -/
theorem misUpdateParity_le_one {n : ℕ} (p : Fin n → ℕ) (r aBit : ℕ) (v : Fin n) :
    misUpdateParity p r aBit v ≤ 1 := by
  unfold misUpdateParity; omega

/-- Helper: `((a : ℤ) - b).natAbs ^ 2 = ((a : ℤ) - b) ^ 2` cast to `ℤ`. -/
private theorem natAbs_sq_coe (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  rw [Nat.cast_pow]; exact Int.natAbs_sq z

/-- Exact 1-bit averaging identity for `misQsq`:
`Q_sq(r + 1, a_r = 0) + Q_sq(r + 1, a_r = 1) = 2 * Q_sq(r)`. -/
theorem misQsq_step_avg {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (r : ℕ) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ 1) :
    misQsq H T U (r + 1) (misUpdateParity p r 0) +
    misQsq H T U (r + 1) (misUpdateParity p r 1) =
    2 * misQsq H T U r p := by
  have hP0 : ∀ v, misUpdateParity p r 0 v = p v := fun v ↦ by
    have := hp v; simp [misUpdateParity]; omega
  have hP1 : ∀ v, misUpdateParity p r 1 v =
      if (v.1 / 2 ^ r) % 2 = 0 then p v else 1 - p v := fun v ↦ by
    have := hp v; simp only [misUpdateParity, one_mul]
    split_ifs with h <;> omega
  -- Cast to `ℤ` so `(x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2)` is `ring`!
  zify
  simp only [misQsq, Nat.cast_sum, natAbs_sq_coe, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- Group pairs `(2 * b, 2 * b + 1)` on the RHS using `blk / 2`
  have hPair : ∀ b ∈ Finset.range (n + 1),
      let a0 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 0).card
      let a1 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 1).card
      let b0 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 0).card
      let b1 := (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 1).card
      (((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
          misUpdateParity p r 0 v = 0).card : ℤ) -
        ((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
          misUpdateParity p r 0 v = 1).card : ℤ)) ^ 2 +
      (((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
          misUpdateParity p r 1 v = 0).card : ℤ) -
        ((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
          misUpdateParity p r 1 v = 1).card : ℤ)) ^ 2 =
      2 * (((a0 : ℤ) - (a1 : ℤ)) ^ 2 + ((b0 : ℤ) - (b1 : ℤ)) ^ 2) := fun b _ ↦ by
    have hDiv : ∀ x : ℕ, x / 2 ^ (r + 1) = b ↔ x / 2 ^ r = 2 * b ∨ x / 2 ^ r = 2 * b + 1 :=
      fun x ↦ by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hSplitCard : ∀ (P : Fin n → Prop) [DecidablePred P],
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧ P v).card =
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ P v).card +
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ P v).card := by
      intro P _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega)]
      congr 1; ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hv, h1, h2, h3⟩
        rcases (hDiv v.1).mp h2 with h2a | h2b
        · exact Or.inl ⟨hv, h1, h2a, h3⟩
        · exact Or.inr ⟨hv, h1, h2b, h3⟩
      · rintro (⟨hv, h1, h2, h3⟩ | ⟨hv, h1, h2, h3⟩)
        · exact ⟨hv, h1, (hDiv v.1).mpr (Or.inl h2), h3⟩
        · exact ⟨hv, h1, (hDiv v.1).mpr (Or.inr h2), h3⟩
    have hc00 : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
        misUpdateParity p r 0 v = 0).card =
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 0).card +
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 0).card := by
      rw [hSplitCard]; congr 1 <;> (congr 1; ext v; simp [hP0 v])
    have hc01 : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
        misUpdateParity p r 0 v = 1).card =
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 1).card +
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 1).card := by
      rw [hSplitCard]; congr 1 <;> (congr 1; ext v; simp [hP0 v])
    have hc10 : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
        misUpdateParity p r 1 v = 0).card =
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 0).card +
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 1).card := by
      rw [hSplitCard]
      congr 1
      · congr 1; ext v; simp only [Finset.mem_filter, hP1 v]
        constructor <;> rintro ⟨hv, h1, h2, h3⟩ <;> refine ⟨hv, h1, h2, ?_⟩
        · rw [h2, Nat.mul_mod_right] at h3; simpa using h3
        · rw [h2, Nat.mul_mod_right]; simpa using h3
      · congr 1; ext v; simp only [Finset.mem_filter, hP1 v]
        have hvp := hp v
        constructor <;> rintro ⟨hv, h1, h2, h3⟩ <;> refine ⟨hv, h1, h2, ?_⟩
        · rw [h2, show (2 * b + 1) % 2 = 1 by omega] at h3; simp at h3; omega
        · rw [h2, show (2 * b + 1) % 2 = 1 by omega]; simp; omega
    have hc11 : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ (r + 1) = b ∧
        misUpdateParity p r 1 v = 1).card =
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b ∧ p v = 1).card +
        (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = 2 * b + 1 ∧ p v = 0).card := by
      rw [hSplitCard]
      congr 1
      · congr 1; ext v; simp only [Finset.mem_filter, hP1 v]
        constructor <;> rintro ⟨hv, h1, h2, h3⟩ <;> refine ⟨hv, h1, h2, ?_⟩
        · rw [h2, Nat.mul_mod_right] at h3; simpa using h3
        · rw [h2, Nat.mul_mod_right]; simpa using h3
      · congr 1; ext v; simp only [Finset.mem_filter, hP1 v]
        have hvp := hp v
        constructor <;> rintro ⟨hv, h1, h2, h3⟩ <;> refine ⟨hv, h1, h2, ?_⟩
        · rw [h2, show (2 * b + 1) % 2 = 1 by omega] at h3; simp at h3; omega
        · rw [h2, show (2 * b + 1) % 2 = 1 by omega]; simp; omega
    rw [hc00, hc01, hc10, hc11]
    push_cast; ring
  rw [Finset.sum_congr rfl hPair, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  -- Show `∑ b ∈ range (n + 1), (f (2*b) + f (2*b+1)) = ∑ blk ∈ range (n + 1), f blk`
  -- since `f blk = 0` for all `blk ≥ n + 1` (as `v.1 / 2^r ≤ v.1 < n < n + 1`)!
  let f : ℕ → ℤ := fun blk ↦
    (((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 0).card : ℤ) -
     ((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 1).card : ℤ)) ^ 2
  have hfZero : ∀ blk, n + 1 ≤ blk → f blk = 0 := fun blk hge ↦ by
    have hE0 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 0) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hEq _; have := Nat.div_le_self v.1 (2 ^ r); have := v.isLt; omega
    have hE1 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ r = blk ∧ p v = 1) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hEq _; have := Nat.div_le_self v.1 (2 ^ r); have := v.isLt; omega
    simp [f, hE0, hE1]
  have hDouble : ∑ b ∈ Finset.range (n + 1), (f (2 * b) + f (2 * b + 1)) =
      ∑ blk ∈ Finset.range (2 * (n + 1)), f blk := by
    induction (n + 1) with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  have hTrunc : ∑ blk ∈ Finset.range (2 * (n + 1)), f blk =
      ∑ blk ∈ Finset.range (n + 1), f blk := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun blk h1 h2 ↦ ?_
    rw [Finset.mem_range] at h2
    exact hfZero blk (by omega)
  simpa only [f] using hDouble.trans hTrunc

/-- Exact 1-bit averaging identity for `misEhat`:
`E_hat(r + 1, a_r = 0) + E_hat(r + 1, a_r = 1) = 2 * E_hat(r)`. -/
theorem misEhat_step_avg {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (r : ℕ) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ 1) :
    misEhat H T U (r + 1) (misUpdateParity p r 0) +
    misEhat H T U (r + 1) (misUpdateParity p r 1) =
    2 * misEhat H T U r p := by
  have hP0 : ∀ v, misUpdateParity p r 0 v = p v := fun v ↦ by
    have := hp v; simp [misUpdateParity]; omega
  have hP1 : ∀ v, misUpdateParity p r 1 v =
      if (v.1 / 2 ^ r) % 2 = 0 then p v else 1 - p v := fun v ↦ by
    have := hp v; simp only [misUpdateParity, one_mul]
    split_ifs with h <;> omega
  simp only [misEhat, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add, ← mul_assoc, mul_comm 2, mul_assoc]
  congr 1
  have hDivV : v.1 / 2 ^ (r + 1) = (v.1 / 2 ^ r) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hDivU : u.1 / 2 ^ (r + 1) = (u.1 / 2 ^ r) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hpv := hp v; have hpu := hp u
  rw [hDivV, hDivU, hP0 v, hP0 u, hP1 v, hP1 u]
  by_cases hHi : (v.1 / 2 ^ r) / 2 ≠ (u.1 / 2 ^ r) / 2
  · have hNe : v.1 / 2 ^ r ≠ u.1 / 2 ^ r := fun h ↦ hHi (congrArg (· / 2) h)
    simp [hHi, hNe]
  · simp only [hHi, ↓reduceIte]
    by_cases hEq : v.1 / 2 ^ r = u.1 / 2 ^ r
    · simp only [hEq, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hb : (u.1 / 2 ^ r) % 2 = 0 <;> by_cases hpp : p v = p u
      · simp [hb, hpp]
      · simp [hb, hpp]
      · simp [hb, hpp]
      · simp only [hb, hpp, ↓reduceIte, mul_zero]; split_ifs <;> omega
    · simp only [hEq, ne_eq, not_false_eq_true, ↓reduceIte]
      have hBitNe : (v.1 / 2 ^ r) % 2 ≠ (u.1 / 2 ^ r) % 2 := by omega
      by_cases hbv : (v.1 / 2 ^ r) % 2 = 0
      · have hbu : (u.1 / 2 ^ r) % 2 ≠ 0 := by omega
        by_cases hpp : p v = p u <;> simp [hbv, hbu, hpp] <;> omega
      · have hbu : (u.1 / 2 ^ r) % 2 = 0 := by omega
        by_cases hpp : p v = p u <;> simp [hbv, hbu, hpp] <;> omega

/-- Boundary at `r = 0`: `misQsq H T U 0 (fun _ ↦ 0) = misA H T U`. -/
theorem misQsq_zero {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) :
    misQsq H T U 0 (fun _ ↦ 0) = misA H T U := by
  simp only [misQsq, misA, pow_zero, Nat.div_one]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hSing : ∀ blk ∈ Finset.range (n + 1),
      ((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ True).card -
       ((U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ (0 : ℕ) = 1).card : ℤ)).natAbs ^ 2 =
      if h : blk < n then (if ⟨blk, h⟩ ∈ U ∧ misEdgeLt H ⟨blk, h⟩ w then 1 else 0) else 0 := by
    intro blk _
    have hE1 : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ (0 : ℕ) = 1) = ∅ := by
      ext v; simp
    rw [hE1, Finset.card_empty]
    by_cases hlt : blk < n
    · simp only [hlt, ↓reduceDIte]
      by_cases hMem : (⟨blk, hlt⟩ : Fin n) ∈ U ∧ misEdgeLt H ⟨blk, hlt⟩ w
      · have hEq : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ True) =
            {⟨blk, hlt⟩} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨_, _, h2, _⟩; exact h2
          · intro h
            have hvEq : v = ⟨blk, hlt⟩ := Fin.ext h
            subst hvEq; exact ⟨hMem.1, hMem.2, rfl, trivial⟩
        rw [hEq, Finset.card_singleton]; simp [hMem]
      · have hEq : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ True) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hv h1 h2 _; apply hMem
          have hvEq : v = ⟨blk, hlt⟩ := Fin.ext h2
          subst hvEq; exact ⟨hv, h1⟩
        rw [hEq, Finset.card_empty]; simp [hMem]
    · simp only [hlt, ↓reduceDIte]
      have hEq : (U.filter fun v ↦ misEdgeLt H v w ∧ v.1 = blk ∧ True) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h2 _; have := v.isLt; omega
      rw [hEq, Finset.card_empty]; simp
  rw [Finset.sum_congr rfl hSing, Finset.sum_range_succ]
  simp only [lt_irrefl, ↓reduceDIte, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, misInDeg, Finset.card_filter]
  calc ∑ x : Fin n, (if x ∈ U ∧ misEdgeLt H x w then 1 else 0)
      = ∑ x : Fin n, (if x ∈ U then (if misEdgeLt H x w then 1 else 0) else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ U <;> simp [hx]
    _ = ∑ x ∈ Finset.univ.filter (fun v : Fin n ↦ v ∈ U), if misEdgeLt H x w then 1 else 0 :=
        (Finset.sum_filter _ _).symm
    _ = ∑ v ∈ U, if misEdgeLt H v w then 1 else 0 := by
        congr 1; ext v; simp

/-- Boundary at `r = 0`: `misEhat H T U 0 (fun _ ↦ 0) = misE H T U`. -/
theorem misEhat_zero {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) :
    misEhat H T U 0 (fun _ ↦ 0) = misE H T U := by
  simp only [misEhat, misE, pow_zero, Nat.div_one]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  calc ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
          misOutDegT H T v * (if v.1 ≠ u.1 then 1 else if (0 : ℕ) = 0 then 2 else 0)
      = ∑ _u ∈ U.filter (fun u ↦ H.Adj v u), misOutDegT H T v := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : v.1 ≠ u.1 := fun h ↦ H.ne_of_adj (Finset.mem_filter.mp hu).2 (Fin.ext h)
        simp [hne]
    _ = misOutDegT H T v * (U.filter fun u ↦ H.Adj v u).card := by simp [mul_comm]

/-- Boundary at `r = B` (`n ≤ 2^B`): `Q_sq(B, p)` evaluates `4 * (Q(U0) + Q(U1))`. -/
theorem misQsq_final {n B : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ 1) (hB : n ≤ 2 ^ B) :
    let U0 := U.filter fun v ↦ p v = 0
    let U1 := U.filter fun v ↦ p v = 1
    2 * (misQ H T U : ℤ) - (misA H T U : ℤ) + (misQsq H T U B p : ℤ) =
      4 * ((misQ H T U0 : ℤ) + (misQ H T U1 : ℤ)) := by
  intro U0 U1
  have hDiv0 : ∀ v : Fin n, v.1 / 2 ^ B = 0 := fun v ↦ Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt hB)
  have h2Choose : ∀ a : ℕ, 2 * (a * (a - 1) / 2) = a * (a - 1) := fun a ↦ by
    have hEv : Even (a * (a - 1)) := Nat.even_mul_pred_self a
    rcases hEv with ⟨t, ht⟩; omega
  have hQsq0 : misQsq H T U B p = ∑ w ∈ T,
      ((misInDeg H U0 w : ℤ) - (misInDeg H U1 w : ℤ)).natAbs ^ 2 := by
    simp only [misQsq]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · have hE0 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ B = 0 ∧ p v = 0) =
          U0.filter (fun v ↦ misEdgeLt H v w) := by
        ext v; simp [U0, lt_of_lt_of_le v.isLt hB]; tauto
      have hE1 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ B = 0 ∧ p v = 1) =
          U1.filter (fun v ↦ misEdgeLt H v w) := by
        ext v; simp [U1, lt_of_lt_of_le v.isLt hB]; tauto
      rw [hE0, hE1]; rfl
    · intro blk _ hne
      have hE0 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ B = blk ∧ p v = 0) = ∅ := by
        ext v; simp [hDiv0 v, Ne.symm hne]
      have hE1 : U.filter (fun v ↦ misEdgeLt H v w ∧ v.1 / 2 ^ B = blk ∧ p v = 1) = ∅ := by
        ext v; simp [hDiv0 v, Ne.symm hne]
      simp [hE0, hE1]
    · intro hNot; exact False.elim (hNot (Finset.mem_range.mpr (Nat.succ_pos n)))
  rw [hQsq0]
  simp only [misQ, misA, Nat.cast_sum, natAbs_sq_coe, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hSumC : misInDeg H U w = misInDeg H U0 w + misInDeg H U1 w := by
    simp only [misInDeg, U0, U1, Finset.filter_filter]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega)]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
    have hvp := hp v
    constructor
    · rintro ⟨hv, hlt⟩; by_cases h0 : p v = 0
      · exact Or.inl ⟨hv, h0, hlt⟩
      · exact Or.inr ⟨hv, by omega, hlt⟩
    · rintro (⟨hv, _, hlt⟩ | ⟨hv, _, hlt⟩) <;> exact ⟨hv, hlt⟩
  set c0 := misInDeg H U0 w
  set c1 := misInDeg H U1 w
  have hcU := h2Choose (c0 + c1)
  have hc0 := h2Choose c0
  have hc1 := h2Choose c1
  rw [hSumC]
  have hMulZ : ∀ a : ℕ, ((a * (a - 1) : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := fun a ↦ by
    cases a with
    | zero => simp
    | succ k => push_cast; ring
  have h1 : (2 : ℤ) * (((c0 + c1) * (c0 + c1 - 1) / 2 : ℕ) : ℤ) =
      ((c0 : ℤ) + (c1 : ℤ)) * (((c0 : ℤ) + (c1 : ℤ)) - 1) := by
    rw [← Nat.cast_add, ← hMulZ (c0 + c1)]; exact_mod_cast hcU
  have h2 : (2 : ℤ) * ((c0 * (c0 - 1) / 2 : ℕ) : ℤ) = (c0 : ℤ) * ((c0 : ℤ) - 1) := by
    rw [← hMulZ c0]; exact_mod_cast hc0
  have h3 : (2 : ℤ) * ((c1 * (c1 - 1) / 2 : ℕ) : ℤ) = (c1 : ℤ) * ((c1 : ℤ) - 1) := by
    rw [← hMulZ c1]; exact_mod_cast hc1
  rw [Nat.cast_add]
  linarith [show ((c0 : ℤ) + (c1 : ℤ)) * ((c0 : ℤ) + (c1 : ℤ) - 1) - ((c0 : ℤ) + (c1 : ℤ)) +
      ((c0 : ℤ) - (c1 : ℤ)) ^ 2 =
      2 * ((c0 : ℤ) * ((c0 : ℤ) - 1)) + 2 * ((c1 : ℤ) * ((c1 : ℤ) - 1)) by ring]

/-- Boundary at `r = B` (`n ≤ 2^B`): `2 * E_hat(B, p) = 4 * (E(U0) + E(U1))`. -/
theorem misEhat_final {n B : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ 1) (hB : n ≤ 2 ^ B) :
    let U0 := U.filter fun v ↦ p v = 0
    let U1 := U.filter fun v ↦ p v = 1
    2 * misEhat H T U B p = 4 * (misE H T U0 + misE H T U1) := by
  intro U0 U1
  have hDiv0 : ∀ v : Fin n, v.1 / 2 ^ B = 0 := fun v ↦ Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt hB)
  have hDisj : Disjoint U0 U1 := Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by omega
  have hUnion : U0 ∪ U1 = U := by
    ext v; simp only [Finset.mem_union, U0, U1, Finset.mem_filter]
    have hvp := hp v
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h0 : p v = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, by omega⟩
  have hEh : misEhat H T U B p = 2 * (misE H T U0 + misE H T U1) := by
    simp only [misEhat, misE]
    rw [← hUnion, Finset.sum_union hDisj, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hpv : p v = 0 := (Finset.mem_filter.mp hv).2
      rw [hUnion]
      calc ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
              misOutDegT H T v *
                (if v.1 / 2 ^ B ≠ u.1 / 2 ^ B then 1 else if p v = p u then 2 else 0)
          = ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
              if p u = 0 then 2 * misOutDegT H T v else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ by
              rw [hDiv0 v, hDiv0 u, hpv]; by_cases hpu : p u = 0 <;> simp [hpu, eq_comm, mul_comm]
        _ = ∑ _u ∈ U0.filter (fun u ↦ H.Adj v u), (2 * misOutDegT H T v) := by
            rw [← Finset.sum_filter]; congr 1; ext u; simp [U0]; tauto
        _ = 2 * (misOutDegT H T v * (U0.filter fun u ↦ H.Adj v u).card) := by
            simp; ring
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hpv : p v = 1 := (Finset.mem_filter.mp hv).2
      rw [hUnion]
      calc ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
              misOutDegT H T v *
                (if v.1 / 2 ^ B ≠ u.1 / 2 ^ B then 1 else if p v = p u then 2 else 0)
          = ∑ u ∈ U.filter (fun u ↦ H.Adj v u),
              if p u = 1 then 2 * misOutDegT H T v else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ by
              rw [hDiv0 v, hDiv0 u, hpv]; by_cases hpu : p u = 1 <;> simp [hpu, eq_comm, mul_comm]
        _ = ∑ _u ∈ U1.filter (fun u ↦ H.Adj v u), (2 * misOutDegT H T v) := by
            rw [← Finset.sum_filter]; congr 1; ext u; simp [U1]; tauto
        _ = 2 * (misOutDegT H T v * (U1.filter fun u ↦ H.Adj v u).card) := by
            simp; ring
  omega

/-- Single halving step: if `p` satisfies `Q_sq(B, p) + 2 * E_hat(B, p) ≤ A(U) + 2 * E(U)`,
then `Φ(j + 1, U0) + Φ(j + 1, U1) ≥ Φ(j, U)`, so the larger half satisfies `2 * Φ_{j+1} ≥ Φ_j`. -/
theorem misPhi_halving_step {n B M j : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T U : Finset (Fin n)) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ 1) (hB : n ≤ 2 ^ B)
    (hScore : misQsq H T U B p + 2 * misEhat H T U B p ≤ misA H T U + 2 * misE H T U) :
    let U0 := U.filter fun v ↦ p v = 0
    let U1 := U.filter fun v ↦ p v = 1
    misPhi H T M j U ≤ misPhi H T M (j + 1) U0 + misPhi H T M (j + 1) U1 := by
  intro U0 U1
  have hQ := misQsq_final H T U p hp hB
  have hE := misEhat_final H T U p hp hB
  have hA : misA H T U0 + misA H T U1 = misA H T U := by
    simp only [misA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [misInDeg, U0, U1, Finset.filter_filter]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by omega)]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
    have hvp := hp v
    constructor
    · rintro (⟨hv, _, hlt⟩ | ⟨hv, _, hlt⟩) <;> exact ⟨hv, hlt⟩
    · rintro ⟨hv, hlt⟩
      by_cases h0 : p v = 0
      · exact Or.inl ⟨hv, h0, hlt⟩
      · exact Or.inr ⟨hv, by omega, hlt⟩
  have hQE : 2 * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ) + ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ))) ≤
      (misQ H T U : ℤ) + (misE H T U : ℤ) := by
    have hSc : (misQsq H T U B p : ℤ) + 2 * (misEhat H T U B p : ℤ) ≤
        (misA H T U : ℤ) + 2 * (misE H T U : ℤ) := by exact_mod_cast hScore
    have hE' : 2 * (misEhat H T U B p : ℤ) = 4 * ((misE H T U0 : ℤ) + (misE H T U1 : ℤ)) := by
      exact_mod_cast hE
    linarith
  have hA' : (misA H T U0 : ℤ) + (misA H T U1 : ℤ) = (misA H T U : ℤ) := by exact_mod_cast hA
  have hPowPos : (0 : ℤ) ≤ 4 * (2 : ℤ) ^ j := by positivity
  have hMul := mul_le_mul_of_nonneg_left hQE hPowPos
  simp only [misPhi, pow_succ]
  have hAlg1 : 16 * (M : ℤ) * (misA H T U0 : ℤ) + 16 * (M : ℤ) * (misA H T U1 : ℤ) =
      16 * (M : ℤ) * ((misA H T U0 : ℤ) + (misA H T U1 : ℤ)) := by ring
  have hAlg2 : 4 * (2 ^ j * 2 : ℤ) * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ)) +
      4 * (2 ^ j * 2 : ℤ) * ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ)) =
      4 * (2 : ℤ) ^ j * (2 * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ) +
        ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ)))) := by ring
  rw [hA'] at hAlg1
  linarith

/-! ### Edge Elimination Guarantee and Phase Count Bound -/

/-- Pointwise lower bound: for `I' = isolated(H[U])`, every `w ∈ T` satisfies
`1_{w ∈ N_H(I')} ≥ c_U(w) - choose2(c_U(w)) - e_U(w)`, yielding
`64 * K^2 * (m - m') ≥ m` when `2^q * Φ(q, U) ≥ 4 * M * A_0`. -/
theorem mis_edges_removed_ge {n D R q K : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {S T U : Finset (Fin n)}
    (hTdeg : ∀ w ∈ T, max D R ≤ H.degree w)
    (hBucket : H.edgeFinset.card ≤ K ^ 2 * misA H T S)
    (hq1 : 4 * max D R ≤ 2 ^ q) (hq2 : 2 ^ q < 8 * max D R)
    (hPhi : (4 * max D R : ℤ) * (misA H T S : ℤ) ≤ (2 ^ q : ℤ) * misPhi H T (max D R) q U) :
    let I' := U.filter fun v ↦ ∀ u ∈ U, ¬ H.Adj v u
    let Elim := Finset.univ.filter fun w : Fin n ↦ w ∈ I' ∨ ∃ v ∈ I', H.Adj w v
    H.IsIndepSet (I' : Set (Fin n)) ∧
    H.edgeFinset.card ≤ 64 * K ^ 2 *
      (H.edgeFinset.card -
        (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card) := by
  intro I' Elim
  set M := max D R
  have hMpos : 1 ≤ M := by omega
  have hInd : H.IsIndepSet (I' : Set (Fin n)) := fun v hv u hu _ hadj ↦
    (Finset.mem_filter.mp hv).2 u (Finset.mem_filter.mp hu).1 hadj
  -- Step 1: Pointwise bound for each `w ∈ T`
  let Tcov := T.filter fun w ↦ ∃ v ∈ I', H.Adj w v
  have hPt : ∀ w ∈ T,
      (misInDeg H U w : ℤ) - (misInDeg H U w * (misInDeg H U w - 1) / 2 : ℕ) -
        ((∑ v ∈ U.filter (fun v ↦ misEdgeLt H v w), (U.filter fun u ↦ H.Adj v u).card : ℕ) : ℤ) ≤
      if ∃ v ∈ I', H.Adj w v then (1 : ℤ) else 0 := fun w _ ↦ by
    set a := misInDeg H U w
    set e := ∑ v ∈ U.filter (fun v ↦ misEdgeLt H v w), (U.filter fun u ↦ H.Adj v u).card
    have haq : (a : ℤ) - (a * (a - 1) / 2 : ℕ) ≤ 1 := by
      have h1 : a ≤ a * (a - 1) / 2 + 1 := by
        cases a with
        | zero => omega
        | succ k =>
          have h2 : 2 * k ≤ (k + 1) * k := by
            cases k with
            | zero => simp
            | succ m => nlinarith
          have h3 : (k + 1) * k = 2 * ((k + 1) * k / 2) := by
            have := Nat.even_mul_pred_self (k + 1)
            rcases this with ⟨t, ht⟩; simp only [Nat.add_sub_cancel] at ht; omega
          simp only [Nat.add_sub_cancel]; omega
      omega
    by_cases hCov : ∃ v ∈ I', H.Adj w v
    · simp only [hCov, ↓reduceIte]; omega
    · simp only [hCov, ↓reduceIte]
      have haLeE : a ≤ e := by
        change (U.filter fun v ↦ misEdgeLt H v w).card ≤ _
        calc (U.filter fun v ↦ misEdgeLt H v w).card
            = ∑ _v ∈ U.filter (fun v ↦ misEdgeLt H v w), 1 := by simp
          _ ≤ ∑ v ∈ U.filter (fun v ↦ misEdgeLt H v w), (U.filter fun u ↦ H.Adj v u).card := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              rcases Finset.mem_filter.mp hv with ⟨hvU, hlt⟩
              have hvNotI : v ∉ I' := fun hvI ↦ hCov ⟨v, hvI, hlt.1.symm⟩
              have hEx : ∃ u ∈ U, H.Adj v u := by
                by_contra hNo; push Not at hNo
                exact hvNotI (Finset.mem_filter.mpr ⟨hvU, hNo⟩)
              rcases hEx with ⟨u, huU, hadj⟩
              exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hadj⟩⟩
      omega
  have hTcovGe : (misA H T U : ℤ) - (misQ H T U : ℤ) - (misE H T U : ℤ) ≤ (Tcov.card : ℤ) := by
    rw [misE_eq_sum_T]
    have hSum := Finset.sum_le_sum hPt
    simp only [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_boole] at hSum
    simpa only [misA, misQ, Tcov, Nat.cast_sum] using hSum
  have hPhiLe : misPhi H T M q U ≤ (16 * M : ℤ) * (Tcov.card : ℤ) := by
    have h16 : (16 * M : ℤ) ≤ (4 * 2 ^ q : ℤ) := by
      have : 16 * M ≤ 4 * 2 ^ q := by omega
      exact_mod_cast this
    have h1 : (16 * M : ℤ) * ((misQ H T U : ℤ) + (misE H T U : ℤ)) ≤
        (4 * 2 ^ q : ℤ) * ((misQ H T U : ℤ) + (misE H T U : ℤ)) :=
      mul_le_mul_of_nonneg_right h16 (by positivity)
    have h2 : (16 * M : ℤ) * ((misA H T U : ℤ) - (misQ H T U : ℤ) - (misE H T U : ℤ)) ≤
        (16 * M : ℤ) * (Tcov.card : ℤ) :=
      mul_le_mul_of_nonneg_left hTcovGe (by positivity)
    simp only [misPhi] at *
    linarith
  have h32 : misA H T S ≤ 32 * M * Tcov.card := by
    have h1 : (4 * M : ℤ) * (misA H T S : ℤ) ≤ (2 ^ q : ℤ) * ((16 * M : ℤ) * (Tcov.card : ℤ)) :=
      le_trans hPhi (mul_le_mul_of_nonneg_left hPhiLe (by positivity))
    have h2 : (2 ^ q : ℤ) * ((16 * M : ℤ) * (Tcov.card : ℤ)) ≤
        (8 * M : ℤ) * ((16 * M : ℤ) * (Tcov.card : ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hq2) (by positivity)
    have h3 : (4 * M : ℤ) * (misA H T S : ℤ) ≤ (4 * M : ℤ) * (32 * M * (Tcov.card : ℤ)) := by
      linarith [show (8 * M : ℤ) * ((16 * M : ℤ) * (Tcov.card : ℤ)) =
        (4 * M : ℤ) * (32 * M * (Tcov.card : ℤ)) by ring]
    have h4 : (misA H T S : ℤ) ≤ 32 * M * (Tcov.card : ℤ) :=
      le_of_mul_le_mul_left h3 (by positivity)
    exact_mod_cast h4
  -- Step 2: Every `w ∈ Tcov` is in `Elim` and has `deg_H(w) ≥ M`, removing `≥ (∑ deg)/2` edges
  have hSumDegLe : ∑ w ∈ Tcov, H.degree w ≤
      2 * (H.edgeFinset.card - (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card) := by
    set Erem := H.edgeFinset.filter fun e ↦ ∃ x ∈ e, x ∈ Elim
    have hCardRem : Erem.card =
        H.edgeFinset.card - (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card := by
      have hAdd : Erem.card + (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card =
          H.edgeFinset.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun e _ ⟨x, hx, hE⟩ hAll ↦
          hAll x hx hE)]
        congr 1; ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hEx : ∃ x ∈ e, x ∈ Elim
          · exact Or.inl ⟨h, hEx⟩
          · push Not at hEx; exact Or.inr ⟨h, hEx⟩
      omega
    rw [← hCardRem]
    -- Count incidences `(w, e)` with `w ∈ Tcov` and `w ∈ e ∈ Erem`
    have hSub : ∀ w ∈ Tcov, ∀ u ∈ H.neighborFinset w, s(w, u) ∈ Erem := fun w hw u hu ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, w, Sym2.mem_mk_left w u, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hw).2⟩
    have hInc1 : ∑ w ∈ Tcov, H.degree w ≤
        ∑ w ∈ Tcov, (Erem.filter fun e ↦ w ∈ e).card := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun u ↦ s(w, u))
        (fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨hSub w hw u (Finset.mem_coe.mp hu), Sym2.mem_mk_left w u⟩))
        (fun u₁ _ u₂ _ hEq ↦ by
          have h := (Sym2.eq_iff.mp hEq)
          rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1)
    have hInc2 : ∑ w ∈ Tcov, (Erem.filter fun e ↦ w ∈ e).card ≤ 2 * Erem.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ e ∈ Erem, ∑ w ∈ Tcov, (if w ∈ e then 1 else 0)
          ≤ ∑ _e ∈ Erem, 2 := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            induction e using Sym2.ind with
            | _ a b =>
              calc ∑ w ∈ Tcov, (if w ∈ s(a, b) then 1 else 0)
                  = (Tcov.filter fun w ↦ w ∈ s(a, b)).card := (Finset.card_filter _ _).symm
                _ ≤ ({a, b} : Finset (Fin n)).card := Finset.card_le_card fun w hw ↦ by
                    have h := (Finset.mem_filter.mp hw).2
                    rw [Sym2.mem_iff] at h
                    simp [h]
                _ ≤ 2 := Finset.card_le_two
        _ = 2 * Erem.card := by simp [mul_comm]
    exact le_trans hInc1 hInc2
  have hMTcovLe : M * Tcov.card ≤ ∑ w ∈ Tcov, H.degree w := by
    calc M * Tcov.card = ∑ _w ∈ Tcov, M := by simp [mul_comm]
      _ ≤ ∑ w ∈ Tcov, H.degree w :=
          Finset.sum_le_sum fun w hw ↦ hTdeg w (Finset.mem_filter.mp hw).1
  refine ⟨hInd, ?_⟩
  calc H.edgeFinset.card ≤ K ^ 2 * misA H T S := hBucket
    _ ≤ K ^ 2 * (32 * M * Tcov.card) := Nat.mul_le_mul_left _ h32
    _ = 32 * K ^ 2 * (M * Tcov.card) := by ring
    _ ≤ 32 * K ^ 2 * (2 * (H.edgeFinset.card -
          (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card)) :=
        Nat.mul_le_mul_left _ (le_trans hMTcovLe hSumDegLe)
    _ = 64 * K ^ 2 * (H.edgeFinset.card -
          (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card) := by ring

/-- Elementary exponential decay: `2 * (a - 1) ^ a ≤ a ^ a` for all `a ≥ 2`. -/
theorem two_mul_pred_pow_le {a : ℕ} (ha : 2 ≤ a) : 2 * (a - 1) ^ a ≤ a ^ a := by
  have hBin : ∀ k : ℕ, (a - 1) ^ k + k * (a - 1) ^ (k - 1) ≤ a ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have haEq : a = (a - 1) + 1 := by omega
      cases m with
      | zero => simp; omega
      | succ t =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have h1 : a ^ (t + 2) = (a - 1) * a ^ (t + 1) + a ^ (t + 1) := by
          calc a ^ (t + 2) = a * a ^ (t + 1) := pow_succ' a (t + 1)
            _ = ((a - 1) + 1) * a ^ (t + 1) := by rw [← haEq]
            _ = (a - 1) * a ^ (t + 1) + a ^ (t + 1) := by ring
        have h2 : (a - 1) * ((a - 1) ^ (t + 1) + (t + 1) * (a - 1) ^ t) ≤ (a - 1) * a ^ (t + 1) :=
          Nat.mul_le_mul_left (a - 1) ih
        have h3 : (a - 1) ^ (t + 1) ≤ a ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
        have h4 : (a - 1) * ((a - 1) ^ (t + 1) + (t + 1) * (a - 1) ^ t) + (a - 1) ^ (t + 1) =
            (a - 1) ^ (t + 2) + (t + 2) * (a - 1) ^ (t + 1) := by ring
        rw [show t + 1 + 1 = t + 2 by omega]
        omega
  have h := hBin a
  have hEq : a * (a - 1) ^ (a - 1) ≥ (a - 1) ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Contracting sequence bound: if `a ≥ 2` and `a * (m r - m (r + 1)) ≥ m r`
(with `m (r + 1) ≤ m r`) for all `r`, then after `a * t` steps `2 ^ t * m (a * t) ≤ m 0`. -/
theorem mis_contract_halving {a : ℕ} (ha : 2 ≤ a) (m : ℕ → ℕ)
    (hDec : ∀ r, m (r + 1) ≤ m r ∧ m r ≤ a * (m r - m (r + 1))) :
    ∀ t : ℕ, 2 ^ t * m (a * t) ≤ m 0 := by
  have hStep : ∀ r, a * m (r + 1) ≤ (a - 1) * m r := fun r ↦ by
    have ⟨h1, h2⟩ := hDec r
    have hEq : a * m r = (a - 1) * m r + m r := by
      cases a with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have h3 : a * m (r + 1) + a * (m r - m (r + 1)) = a * m r := by
      rw [← mul_add, Nat.add_sub_of_le h1]
    omega
  have hIter : ∀ r k, a ^ k * m (r + k) ≤ (a - 1) ^ k * m r := fun r k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * m (r + (k + 1))
          = a ^ k * (a * m (r + k + 1)) := by rw [Nat.add_assoc, pow_succ, mul_assoc]
        _ ≤ a ^ k * ((a - 1) * m (r + k)) := Nat.mul_le_mul_left _ (hStep (r + k))
        _ = (a - 1) * (a ^ k * m (r + k)) := by ring
        _ ≤ (a - 1) * ((a - 1) ^ k * m r) := Nat.mul_le_mul_left _ ih
        _ = (a - 1) ^ (k + 1) * m r := by rw [pow_succ', mul_assoc]
  have hHalf : ∀ r, 2 * m (r + a) ≤ m r := fun r ↦ by
    have h1 := hIter r a
    have h2 : a ^ a * (2 * m (r + a)) ≤ a ^ a * m r := by
      calc a ^ a * (2 * m (r + a)) = 2 * (a ^ a * m (r + a)) := by ring
        _ ≤ 2 * ((a - 1) ^ a * m r) := Nat.mul_le_mul_left 2 h1
        _ = (2 * (a - 1) ^ a) * m r := by ring
        _ ≤ a ^ a * m r := Nat.mul_le_mul_right (m r) (two_mul_pred_pow_le ha)
    exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by omega))
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc 2 ^ (t + 1) * m (a * (t + 1))
        = 2 ^ t * (2 * m (a * t + a)) := by rw [mul_add, mul_one, pow_succ, mul_assoc]
      _ ≤ 2 ^ t * m (a * t) := Nat.mul_le_mul_left _ (hHalf (a * t))
      _ ≤ m 0 := ih

/-- After `64 * K^2 * (2 * K + 1)` contracting phases from `m 0 ≤ n^2` (`K = Nat.clog 2 (n + 2)`),
all edges are eliminated (`m (64 * K^2 * (2 * K + 1)) = 0`). -/
theorem mis_phases_eliminate_edges {n : ℕ} (m : ℕ → ℕ) (hm0 : m 0 ≤ n * n)
    (hDec : ∀ r, m (r + 1) ≤ m r ∧ m r ≤ 64 * (Nat.clog 2 (n + 2)) ^ 2 * (m r - m (r + 1))) :
    m (64 * (Nat.clog 2 (n + 2)) ^ 2 * (2 * Nat.clog 2 (n + 2) + 1)) = 0 := by
  set K := Nat.clog 2 (n + 2)
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have ha : 2 ≤ 64 * K ^ 2 := by nlinarith
  have hHalf := mis_contract_halving ha m hDec (2 * K + 1)
  have hNLe : n < 2 ^ K := lt_of_lt_of_le (by omega : n < n + 2) (Nat.le_pow_clog (by omega) _)
  have hM0Lt : m 0 < 2 ^ (2 * K + 1) := by
    calc m 0 ≤ n * n := hm0
      _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hNLe hNLe
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
      _ < 2 ^ (2 * K + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  by_contra hne
  have hPos : 1 ≤ m (64 * K ^ 2 * (2 * K + 1)) := Nat.pos_of_ne_zero hne
  have hGe : 2 ^ (2 * K + 1) ≤ 2 ^ (2 * K + 1) * m (64 * K ^ 2 * (2 * K + 1)) :=
    Nat.le_mul_of_pos_right _ hPos
  omega

end Papers.arxiv_2608_08296
