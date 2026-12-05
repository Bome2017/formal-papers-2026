module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.HammingSubgraph

/-!
# General Arc-Count Bridge and Hamming Edge Counts (Lemma 3.1)

This module formalizes the general arc-count bridge `weightSubgraph_arcCount_eq_card_filter` and
Lemma 3.1 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4).

## Main results

- `weightSubgraph_arcCount_eq_card_filter`: arcs of $W_k^{r,s}(n-1)$ equal filtered $n$-tuples.
- `card_hammingWeight_eq`, `card_hammingWeight_between`, `lemma_H_numbers` (Lemma 3.1).
- `witness_hammingCounts`: concrete non-vacuity witness for $H_3^{1,2}(2)$ ($18$ arcs).

## Source correspondence

Corresponds to Lemma 3.1 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function

section GeneralArcCount

private def equivSnoc (k n : ℕ) : KTuple k (n + 1) ≃ KTuple k n × ZMod k where
  toFun a := (tupleOfFn fun i : Fin n ↦ coord a i.castSucc, coord a (Fin.last n))
  invFun p := tupleOfFn (Fin.snoc (coord p.1) p.2)
  left_inv a := by
    ext i
    simp only [coord_tupleOfFn]
    refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by
    rcases p with ⟨a, x⟩
    ext i <;> simp

private lemma card_ktuple (k n : ℕ) [NeZero k] : Fintype.card (KTuple k n) = k ^ n := by
  rw [Fintype.card_congr (DeBruijnVertex.equivTuple (ZMod k) n)]
  simp [ZMod.card]

private lemma card_filter_ktuple_succ {k n : ℕ} [NeZero k] (P : KTuple k (n + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : KTuple k n × ZMod k ↦ P ((equivSnoc k n).symm p)).card :=
  Finset.card_bij (fun a _ ↦ equivSnoc k n a)
    (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ (equivSnoc k n).injective h)
    (fun p hp ↦ ⟨(equivSnoc k n).symm p, by simpa using hp, Equiv.apply_symm_apply _ _⟩)

private lemma hammingWeight_equivSnoc_symm {k n : ℕ} (p : KTuple k n × ZMod k) :
    hammingWeight ((equivSnoc k n).symm p) = hammingWeight p.1 + if p.2 ≠ 0 then 1 else 0 := by
  classical
  rcases p with ⟨a, x⟩
  simp only [hammingWeight_def, Finset.card_filter, Fin.sum_univ_castSucc, equivSnoc,
    Equiv.coe_fn_symm_mk, coord_tupleOfFn, Fin.snoc_castSucc, Fin.snoc_last]

/-- The number of directed arcs in a weight-restricted de Bruijn subdigraph equals the number of
$k$-ary $n$-tuples whose weight lies in `[r, s]`. -/
theorem weightSubgraph_arcCount_eq_card_filter {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (w : KTuple k n → ℚ) (r s : ℚ) :
    (weightSubgraph (k := k) hn w r s).coe.arcCount =
      (Finset.univ.filter fun a : KTuple k n ↦ r ≤ w a ∧ w a ≤ s).card := by
  classical
  let H := weightSubgraph (k := k) hn w r s
  change H.coe.arcCount = _
  rw [Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun (p : H.verts × H.verts) _ ↦ edgeTuple hn p.1.1 p.2.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hp ⊢
    exact (weightSubgraph_adj hn w r s p.1.1 p.2.1 |>.mp hp).2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hp₁ hp₂
    have hdb₁ := (weightSubgraph_adj hn w r s p₁.1.1 p₁.2.1 |>.mp hp₁).1
    have hdb₂ := (weightSubgraph_adj hn w r s p₂.1.1 p₂.2.1 |>.mp hp₂).1
    have hsrc : p₁.1.1 = p₂.1.1 := by
      simpa [tupleSrc_edgeTuple] using congrArg (tupleSrc hn) heq
    have hdst : p₁.2.1 = p₂.2.1 := by
      simpa [tupleDst_edgeTuple hn hdb₁,
        tupleDst_edgeTuple hn hdb₂] using congrArg (tupleDst hn) heq
    exact Prod.ext (Subtype.ext hsrc) (Subtype.ext hdst)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hadj : H.Adj (tupleSrc hn a) (tupleDst hn a) :=
      (weightSubgraph_adj_tupleSrc_tupleDst_iff hn w r s a).mpr ha
    refine ⟨(⟨tupleSrc hn a, H.head_vert hadj⟩, ⟨tupleDst hn a, H.tail_vert hadj⟩), ?_,
      edgeTuple_tupleSrc_tupleDst hn a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj]
    exact hadj

end GeneralArcCount

section HammingEdgeCount

private lemma card_zmod_ne_zero (k : ℕ) [NeZero k] :
    (Finset.univ.filter fun x : ZMod k ↦ x ≠ 0).card = k - 1 := by
  have h : (Finset.univ.filter fun x : ZMod k ↦ x ≠ 0) = Finset.univ.erase (0 : ZMod k) := by
    ext x; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private lemma card_hammingWeight_eq_aux {k : ℕ} [NeZero k] (n r : ℕ) :
    (Finset.univ.filter fun a : KTuple k n ↦ hammingWeight a = r).card =
      n.choose r * (k - 1) ^ r := by
  classical
  induction n generalizing r with
  | zero =>
    have h0 : ∀ a : KTuple k 0, hammingWeight a = 0 := fun a ↦ by simp [hammingWeight_def]
    cases r with
    | zero => simp [h0]
    | succ r => simp [h0]
  | succ n ih =>
    rw [card_filter_ktuple_succ]
    simp_rw [hammingWeight_equivSnoc_symm]
    cases r with
    | zero =>
      have hset :
          (Finset.univ.filter fun p : KTuple k n × ZMod k ↦
            hammingWeight p.1 + (if p.2 ≠ 0 then 1 else 0) = 0) =
          (Finset.univ.filter fun a : KTuple k n ↦ hammingWeight a = 0) ×ˢ {(0 : ZMod k)} := by
        ext ⟨a, x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
        by_cases hx : x = 0 <;> simp [hx]
      rw [hset, Finset.card_product, Finset.card_singleton, mul_one, ih 0]
      simp
    | succ r =>
      let S₀ := (Finset.univ.filter fun a : KTuple k n ↦ hammingWeight a = r + 1) ×ˢ {(0 : ZMod k)}
      let S₁ := (Finset.univ.filter fun a : KTuple k n ↦ hammingWeight a = r) ×ˢ
        (Finset.univ.filter fun x : ZMod k ↦ x ≠ 0)
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        rintro ⟨a, x⟩ h₀ h₁
        simp only [S₀, S₁, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and] at h₀ h₁
        exact h₁.2 h₀.2
      have hunion :
          (Finset.univ.filter fun p : KTuple k n × ZMod k ↦
            hammingWeight p.1 + (if p.2 ≠ 0 then 1 else 0) = r + 1) = S₀ ∪ S₁ := by
        ext ⟨a, x⟩
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x = 0 <;> simp [hx]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      simp only [S₀, S₁, Finset.card_product, Finset.card_singleton, mul_one,
        card_zmod_ne_zero, ih (r + 1), ih r, Nat.choose_succ_succ, pow_succ]
      ring

/-- The number of $k$-ary $n$-tuples of exact Hamming weight `r` is $\binom{n}{r}(k - 1)^r$. -/
theorem card_hammingWeight_eq {k n r : ℕ} [NeZero k] :
    (Finset.univ.filter fun a : KTuple k n ↦ hammingWeight a = r).card =
      n.choose r * (k - 1) ^ r :=
  card_hammingWeight_eq_aux n r

/-- The number of $k$-ary $n$-tuples with Hamming weight in `[r, s]` is
$\sum_{i=r}^s \binom{n}{i}(k - 1)^i$. -/
theorem card_hammingWeight_between {k n r s : ℕ} [NeZero k] :
    (Finset.univ.filter fun a : KTuple k n ↦ r ≤ hammingWeight a ∧ hammingWeight a ≤ s).card =
      ∑ i ∈ Finset.Icc r s, n.choose i * (k - 1) ^ i := by
  have hbi :
      (Finset.univ.filter fun a : KTuple k n ↦ r ≤ hammingWeight a ∧ hammingWeight a ≤ s) =
        (Finset.Icc r s).biUnion fun i ↦ Finset.univ.filter fun a : KTuple k n ↦
          hammingWeight a = i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hammingWeight a, ⟨h₁, h₂⟩, rfl⟩,
      fun ⟨_, ⟨h₁, h₂⟩, heq⟩ ↦ heq ▸ ⟨h₁, h₂⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun _ _ ↦ card_hammingWeight_eq
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a hai haj
    exact hij (hai.symm.trans haj)

/-- The number of arcs in the Hamming weight subdigraph $H_k^{r,s}(n-1)$ ($n \ge 2$) equals
$\sum_{i=r}^s \binom{n}{i}(k - 1)^i$ (see `card_hammingWeight_between` for all $n \ge 1$ in the
$n$-tuple edge representation). -/
theorem lemma_H_numbers {k n r s : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (hammingSubgraph (k := k) (n := n) hn r s).coe.arcCount =
      ∑ i ∈ Finset.Icc r s, n.choose i * (k - 1) ^ i := by
  change (weightSubgraph (k := k) hn hammingWeightQ (r : ℚ) (s : ℚ)).coe.arcCount = _
  rw [weightSubgraph_arcCount_eq_card_filter]
  simp only [hammingWeightQ_def, Nat.cast_le]
  exact card_hammingWeight_between

end HammingEdgeCount

/-- Concrete non-vacuity witness for Lemma 3.1: $H_3^{1,2}(2)$ has
$18$ directed arcs. -/
theorem witness_hammingCounts :
    (hammingSubgraph (k := 3) (n := 3) (by omega) 1 2).coe.arcCount = 18 := by
  rw [lemma_H_numbers (k := 3) (n := 3) (r := 1) (s := 2) (by omega)]
  rw [show Finset.Icc 1 2 = {1, 2} by decide]
  simp [Nat.choose]

end Papers.arxiv_2607_22350
