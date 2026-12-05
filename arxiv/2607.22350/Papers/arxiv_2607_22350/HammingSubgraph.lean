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

public import Papers.arxiv_2607_22350.WeightFunctions

/-!
# Hamming Weight Subgraphs of $k$-ary de Bruijn Digraphs

This module formalizes Section 3 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4):

1. **Hamming weight subdigraphs $H_k^{r,s}(n-1)$**: Definition 3.1 (`hammingSubgraph`), degree
   balance (`lemma_H_balanced`, Lemma 2.1(ii)), and the constant-weight successor rule
   (`lemma_H_successor_rule`, Lemma 3.2).
2. **Preliminary reachability in $H_k^{r,r+1}(n-1)$**: Lemma 3.3 (`lemma_H_prelims`,
   `lemma_H_prelims_i` through `lemma_H_prelims_iv`), reducing arbitrary edges to weights $r$ and
   $r+1$ and swapping a zero entry with its right neighbor.
3. **Complete Eulerian characterization (`theorem_Hamming_characterisation`, Theorem 3.4) and
   range corollary (`corollary_H_characterisation`, Corollary 3.5)**: $H_k^{r,r}(n-1)$ is Eulerian
   if and only if $r \in \{0, 1, n - 1, n\}$, $H_k^{r,r+1}(n-1)$ is Eulerian for every
   $0 \le r < n$, and $H_k^{r,s}(n-1)$ is Eulerian for every $0 \le r < s \le n$ (yielding
   cut-down de Bruijn sequences containing all $n$-tuples with Hamming weight in $[r, s]$).

## Main declarations

- `hammingSubgraph`, `stepTuple`
- `lemma_H_balanced`, `lemma_H_successor_rule`
- `lemma_H_prelims`, `lemma_H_prelims_i`, `lemma_H_prelims_ii`, `lemma_H_prelims_iii`,
  `lemma_H_prelims_iv`
- `theorem_Hamming_characterisation_i`, `theorem_Hamming_characterisation_ii`,
  `theorem_Hamming_characterisation`
- `corollary_H_characterisation`, `exists_hamming_cutDownDeBruijnSeq`

## Source correspondence

Corresponds to Section 3 of `arXiv:2607.22350v4` (with Lemma 3.1 `\label{lemma:H_numbers}`
formalized in `EdgeCounts.lean`):
- Definition 3.1 ($H_k^{r,s}(n-1)$) — `hammingSubgraph`.
- Lemma 2.1(ii) — `lemma_H_balanced`.
- Lemma 3.2 — `lemma_H_successor_rule`.
- Lemma 3.3 — `lemma_H_prelims`, `lemma_H_prelims_i`,
  `lemma_H_prelims_ii`, `lemma_H_prelims_iii`, `lemma_H_prelims_iv`.
- Theorem 3.4 — `theorem_Hamming_characterisation`.
- Corollary 3.5 — `corollary_H_characterisation`,
  `exists_hamming_cutDownDeBruijnSeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section StepAndHammingSubgraph

/-- Advance an $n$-tuple $(a_0, a_1, \dots, a_{n-1})$ by one step in $B_k(n-1)$ by dropping $a_0$
and appending symbol `y` at position $n - 1$. -/
@[expose]
def stepTuple {k n : ℕ} (a : KTuple k n) (y : ZMod k) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if hi : i.1 + 1 < n then coord a ⟨i.1 + 1, hi⟩ else y

lemma stepTuple_def {k n : ℕ} (a : KTuple k n) (y : ZMod k) :
    stepTuple a y =
      tupleOfFn fun i : Fin n ↦
        if hi : i.1 + 1 < n then coord a ⟨i.1 + 1, hi⟩ else y :=
  rfl

@[simp]
lemma coord_stepTuple_of_lt {k n : ℕ} (a : KTuple k n) (y : ZMod k) (i : Fin n)
    (hi : i.1 + 1 < n) :
    coord (stepTuple a y) i = coord a ⟨i.1 + 1, hi⟩ := by
  simp[stepTuple, hi]

@[simp]
lemma coord_stepTuple_last {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) (y : ZMod k) :
    coord (stepTuple a y) ⟨n - 1, by omega⟩ = y := by
  simp[stepTuple, show ¬(n - 1 + 1 < n) by omega]

lemma tupleSrc_stepTuple {k n : ℕ} (hn : 2 ≤ n) (a : KTuple k n) (y : ZMod k) :
    tupleSrc hn (stepTuple a y) = tupleDst hn a := by
  ext i
  have hi : i.1 + 1 < n := by have := i.2; omega
  simp[tupleSrc_def, tupleDst_def, stepTuple, hi]

lemma stepTuple_coord_zero {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    stepTuple a (coord a ⟨0, by omega⟩) = cyclicShift a := by
  ext i
  rw[coord_cyclicShift hn]
  by_cases hi : i.1 + 1 < n
  · rw[coord_stepTuple_of_lt a _ i hi]
    congr 1
    ext
    dsimp
    rw[Nat.mod_eq_of_lt hi]
  · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
    rw[hi_eq, coord_stepTuple_last hn]
    congr 1
    ext
    dsimp
    have hsum : n - 1 + 1 = n := by omega
    rw[hsum, Nat.mod_self]

lemma eq_stepTuple_of_tupleSrc_eq_tupleDst {k n : ℕ} (hn : 2 ≤ n) {a b : KTuple k n}
    (h : tupleSrc hn b = tupleDst hn a) :
    b = stepTuple a (coord b ⟨n - 1, by omega⟩) := by
  ext i
  by_cases hi : i.1 + 1 < n
  · rw[coord_stepTuple_of_lt a _ i hi]
    have hc := congrArg (fun u ↦ coord u ⟨i.1, by omega⟩) h
    simpa[coord_tupleSrc, coord_tupleDst] using hc
  · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
    rw[hi_eq, coord_stepTuple_last (by omega)]

lemma hammingWeight_stepTuple {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) (y : ZMod k) :
    hammingWeight (stepTuple a y) + (if coord a ⟨0, by omega⟩ ≠ 0 then 1 else 0) =
      hammingWeight a + (if y ≠ 0 then 1 else 0) := by
  have hcyc : hammingWeight (stepTuple a (coord a ⟨0, by omega⟩)) = hammingWeight a := by
    rw[stepTuple_coord_zero hn, hammingWeight_cyclicShift hn]
  have hupd :
      stepTuple a y = updateCoord (stepTuple a (coord a ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ y := by
    ext i
    by_cases hi : i.1 + 1 < n
    · have hne : i ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp[stepTuple, hi, hne]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
      rw[hi_eq]
      simp[stepTuple, show ¬(n - 1 + 1 < n) by omega]
  have hw := hammingWeight_updateCoord (stepTuple a (coord a ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ y
  rw[← hupd, hcyc, coord_stepTuple_last hn] at hw
  exact hw

/-- Definition 3.1: the Hamming weight subdigraph $H_k^{r,s}(n-1)$ of $B_k(n-1)$ ($n \ge 2$)
consisting of all arcs corresponding to $k$-ary $n$-tuples $\mathbf{a}$ with
$r \le w_h(\mathbf{a}) \le s$. -/
abbrev hammingSubgraph {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph :=
  weightSubgraph hn hammingWeightQ (r : ℚ) (s : ℚ)

lemma hammingSubgraph_adj {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) (u v : KTuple k (n - 1)) :
    (hammingSubgraph hn r s).Adj u v ↔
      DeBruijnAdj u v ∧
        r ≤ hammingWeight (edgeTuple hn u v) ∧ hammingWeight (edgeTuple hn u v) ≤ s := by
  simp only[hammingSubgraph, weightSubgraph_adj, hammingWeightQ_def, Nat.cast_le]

lemma hammingSubgraph_adj_tupleSrc_tupleDst_iff {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) (a : KTuple k n) :
    (hammingSubgraph hn r s).Adj (tupleSrc hn a) (tupleDst hn a) ↔
      r ≤ hammingWeight a ∧ hammingWeight a ≤ s := by
  simp only[hammingSubgraph, weightSubgraph_adj_tupleSrc_tupleDst_iff, hammingWeightQ_def,
    Nat.cast_le]

lemma hammingSubgraph_mono {k n : ℕ} (hn : 2 ≤ n) {r₁ s₁ r₂ s₂ : ℕ} (hr : r₂ ≤ r₁) (hs : s₁ ≤ s₂) :
    hammingSubgraph (k := k) hn r₁ s₁ ≤ hammingSubgraph (k := k) hn r₂ s₂ := by
  refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨u, huv | huv⟩ := hv
    · dsimp [hammingSubgraph, weightSubgraph_def] at huv
      exact ⟨u, .inl ((hammingSubgraph_adj hn r₂ s₂ v u).mpr
        ⟨huv.1, le_trans hr (Nat.cast_le.mp huv.2.1), le_trans (Nat.cast_le.mp huv.2.2) hs⟩)⟩
    · dsimp [hammingSubgraph, weightSubgraph_def] at huv
      exact ⟨u, .inr ((hammingSubgraph_adj hn r₂ s₂ u v).mpr
        ⟨huv.1, le_trans hr (Nat.cast_le.mp huv.2.1), le_trans (Nat.cast_le.mp huv.2.2) hs⟩)⟩
  · dsimp [hammingSubgraph, weightSubgraph_def] at huv
    rw[hammingSubgraph_adj hn r₂ s₂]
    exact ⟨huv.1, le_trans hr (Nat.cast_le.mp huv.2.1), le_trans (Nat.cast_le.mp huv.2.2) hs⟩

/-- Lemma 2.1(ii): if $k \ge 2$, $n \ge 2$, and $0 \le r \le s \le n$,
then $H_k^{r,s}(n-1)$ is balanced (valid for any `[NeZero k]` and any `r, s : ℕ`). -/
theorem lemma_H_balanced {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (r s : ℕ) :
    (hammingSubgraph (k := k) hn r s).coe.IsBalanced := by
  have hn1 : 1 ≤ n := by omega
  exact isBalanced_weightSubgraph_of_cyclicShift (k := k) hn hammingWeightQ
    (fun a ↦ by simp [hammingWeightQ_def, hammingWeight_cyclicShift hn1]) (r : ℚ) (s : ℚ)

/-- Lemma 3.2: in $H_k^{r,r}(n-1)$ ($n \ge 2$), if
$(a_0, a_1, \dots, a_{n-1})$ is an incoming arc to $(a_1, \dots, a_{n-1})$, then
$(a_1, a_2, \dots, a_n)$ is an outgoing arc if and only if either $a_0 = a_n = 0$ or both $a_0$
and $a_n$ are non-zero. -/
theorem lemma_H_successor_rule {k n : ℕ} (hn : 2 ≤ n) (r : ℕ) (a : KTuple k n) (y : ZMod k)
    (ha : (hammingSubgraph hn r r).Adj (tupleSrc hn a) (tupleDst hn a)) :
    (hammingSubgraph hn r r).Adj (tupleSrc hn (stepTuple a y)) (tupleDst hn (stepTuple a y)) ↔
      (coord a ⟨0, by omega⟩ = 0 ∧ y = 0) ∨ (coord a ⟨0, by omega⟩ ≠ 0 ∧ y ≠ 0) := by
  rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff] at ha ⊢
  have hwr : hammingWeight a = r := le_antisymm ha.2 ha.1
  have hstep := hammingWeight_stepTuple (by omega) a y
  constructor
  · intro hb
    have hwb : hammingWeight (stepTuple a y) = r := le_antisymm hb.2 hb.1
    by_cases ha0 : coord a ⟨0, by omega⟩ = 0 <;> by_cases hy : y = 0 <;> simp_all
  · rintro (⟨ha0, hy⟩ | ⟨ha0, hy⟩) <;> simp_all

end StepAndHammingSubgraph

section HammingPrelims

private lemma hammingWeightQ_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    hammingWeightQ (cyclicShift a) = hammingWeightQ a :=
  (isPermutationAgnostic_hammingWeightQ k n).cyclicShift hn a

private lemma hamming_differ_one {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) {a b : KTuple k n}
    (ha : r ≤ hammingWeight a ∧ hammingWeight a ≤ s)
    (hb : r ≤ hammingWeight b ∧ hammingWeight b ≤ s)
    (pos : Fin n) (hdiff : ∀ i : Fin n, i ≠ pos → coord a i = coord b i) :
    EdgeReachable (hammingSubgraph hn r s) hn a b := by
  have hr := edgeReachable_of_differ_at_most_one hn hammingWeightQ
    (isPermutationAgnostic_hammingWeightQ k n) (r : ℚ) (s : ℚ)
    (by simp only[hammingWeightQ_def, Nat.cast_le]; exact ha.1)
    (by simp only[hammingWeightQ_def, Nat.cast_le]; exact ha.2)
    (by simp only[hammingWeightQ_def, Nat.cast_le]; exact hb.1)
    (by simp only[hammingWeightQ_def, Nat.cast_le]; exact hb.2)
    pos hdiff
  simpa[hammingSubgraph] using hr

/-- Interchange coordinates `pos` and `pos + 1` of a $k$-ary $n$-tuple. -/
@[expose]
def swapAdj {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    KTuple k n :=
  updateCoord (updateCoord a pos (coord a ⟨pos.1 + 1, hpos⟩)) ⟨pos.1 + 1, hpos⟩ (coord a pos)

lemma coord_swapAdj_self {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    coord (swapAdj a pos hpos) pos = coord a ⟨pos.1 + 1, hpos⟩ := by
  have hne : pos ≠ ⟨pos.1 + 1, hpos⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp[swapAdj, hne]

lemma coord_swapAdj_succ {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    coord (swapAdj a pos hpos) ⟨pos.1 + 1, hpos⟩ = coord a pos := by
  simp[swapAdj]

lemma coord_swapAdj_of_ne {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n)
    {i : Fin n} (hi1 : i ≠ pos) (hi2 : i ≠ ⟨pos.1 + 1, hpos⟩) :
    coord (swapAdj a pos hpos) i = coord a i := by
  simp[swapAdj, hi1, hi2]

lemma hammingWeight_swapAdj {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    hammingWeight (swapAdj a pos hpos) = hammingWeight a := by
  let a₁ := updateCoord a pos (coord a ⟨pos.1 + 1, hpos⟩)
  have h1 := hammingWeight_updateCoord a pos (coord a ⟨pos.1 + 1, hpos⟩)
  have hne : pos ≠ ⟨pos.1 + 1, hpos⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 := hammingWeight_updateCoord a₁ ⟨pos.1 + 1, hpos⟩ (coord a pos)
  have ha₁_succ : coord a₁ ⟨pos.1 + 1, hpos⟩ = coord a ⟨pos.1 + 1, hpos⟩ := by
    simp[a₁, hne.symm]
  rw[ha₁_succ] at h2
  change hammingWeight (updateCoord a₁ ⟨pos.1 + 1, hpos⟩ (coord a pos)) = hammingWeight a
  have h1' : hammingWeight a₁ + (if coord a pos ≠ 0 then 1 else 0) =
      hammingWeight a + (if coord a ⟨pos.1 + 1, hpos⟩ ≠ 0 then 1 else 0) := h1
  omega

/-- Lemma 3.3(i): any edge `a` in $H_k^{r, r+1}(n-1)$ reaches some
edge `a'` of Hamming weight $r$ in $H_k^{r, r+1}(n-1)$. -/
theorem lemma_H_prelims_i {k n : ℕ} (hn : 2 ≤ n) (r : ℕ) {a : KTuple k n}
    (ha_lo : r ≤ hammingWeight a) (ha_hi : hammingWeight a ≤ r + 1) :
    ∃ a' : KTuple k n, hammingWeight a' = r ∧
      EdgeReachable (hammingSubgraph hn r (r + 1)) hn a a' := by
  by_cases hwr : hammingWeight a = r
  · exact ⟨a, hwr, .refl _ _ a⟩
  · have hwr1 : hammingWeight a = r + 1 := by omega
    obtain ⟨pos, hpos⟩ := exists_coord_ne_zero_of_hammingWeight_pos (by omega : 0 < hammingWeight a)
    let a' := updateCoord a pos 0
    have hwa' : hammingWeight a' = r := by
      have hw := hammingWeight_updateCoord a pos 0
      simp only[hpos, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true] at hw
      dsimp [a']
      omega
    refine ⟨a', hwa', hamming_differ_one hn r (r + 1) ⟨ha_lo, ha_hi⟩ (by omega) pos ?_⟩
    intro i hi
    simp only[a', coord_updateCoord, hi, ↓reduceIte]

/-- Lemma 3.3(ii): for $r < n$ and $k \ge 2$, any edge `b` in
$H_k^{r, r+1}(n-1)$ is reachable from some edge `b'` of Hamming weight $r + 1$. -/
theorem lemma_H_prelims_ii {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) {r : ℕ} (hr : r < n)
    {b : KTuple k n} (hb_lo : r ≤ hammingWeight b) (hb_hi : hammingWeight b ≤ r + 1) :
    ∃ b' : KTuple k n, hammingWeight b' = r + 1 ∧
      EdgeReachable (hammingSubgraph hn r (r + 1)) hn b' b := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  by_cases hwr1 : hammingWeight b = r + 1
  · exact ⟨b, hwr1, .refl _ _ b⟩
  · have hwr : hammingWeight b = r := by omega
    obtain ⟨pos, hpos⟩ := exists_coord_eq_zero_of_hammingWeight_lt (by omega : hammingWeight b < n)
    have hone : (1 : ZMod k) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw[ZMod.val_one, ZMod.val_zero] at hv
      omega
    let b' := updateCoord b pos 1
    have hwb' : hammingWeight b' = r + 1 := by
      have hw := hammingWeight_updateCoord b pos 1
      simp only[hpos, hone, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hw
      dsimp [b']
      omega
    refine ⟨b', hwb', hamming_differ_one hn r (r + 1) (by omega) ⟨hb_lo, hb_hi⟩ pos ?_⟩
    intro i hi
    simp only[b', coord_updateCoord, hi, ↓reduceIte]

/-- Lemma 3.3(iii): if `a` has Hamming weight $r$ and $a_i = 0$
($i + 1 < n$), there is a directed path in $H_k^{r, r+1}(n-1)$ from `a` to the tuple obtained by
interchanging $a_i$ and $a_{i+1}$. -/
theorem lemma_H_prelims_iii {k n : ℕ} (hn : 2 ≤ n) (r : ℕ) {a : KTuple k n}
    (hwa : hammingWeight a = r) (pos : Fin n) (hpos : pos.1 + 1 < n)
    (ha_pos : coord a pos = 0) :
    EdgeReachable (hammingSubgraph hn r (r + 1)) hn a (swapAdj a pos hpos) := by
  let a₁ := updateCoord a pos (coord a ⟨pos.1 + 1, hpos⟩)
  have hwa₁_bounds : r ≤ hammingWeight a₁ ∧ hammingWeight a₁ ≤ r + 1 := by
    have hw := hammingWeight_updateCoord a pos (coord a ⟨pos.1 + 1, hpos⟩)
    simp only[ha_pos, ne_eq, not_true_eq_false, ↓reduceIte] at hw
    dsimp [a₁]
    by_cases hnext : coord a ⟨pos.1 + 1, hpos⟩ = 0 <;> simp_all
  have hswap_eq : swapAdj a pos hpos = updateCoord a₁ ⟨pos.1 + 1, hpos⟩ 0 := by
    simp[swapAdj, a₁, ha_pos]
  have hwswap : hammingWeight (swapAdj a pos hpos) = r := by
    rw[hammingWeight_swapAdj, hwa]
  have hstep1 : EdgeReachable (hammingSubgraph hn r (r + 1)) hn a a₁ :=
    hamming_differ_one hn r (r + 1) (by omega) hwa₁_bounds pos fun i hi ↦ by
      simp only[a₁, coord_updateCoord, hi, ↓reduceIte]
  have hstep2 : EdgeReachable (hammingSubgraph hn r (r + 1)) hn a₁ (swapAdj a pos hpos) :=
    hamming_differ_one hn r (r + 1) hwa₁_bounds (by omega) ⟨pos.1 + 1, hpos⟩ fun i hi ↦ by
      rw[hswap_eq]
      simp only[coord_updateCoord, hi, ↓reduceIte]
  have hadj1 : (hammingSubgraph hn r (r + 1)).Adj (tupleSrc hn a₁) (tupleDst hn a₁) :=
    (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) a₁).mpr hwa₁_bounds
  exact hstep1.trans hadj1 hstep2

/-- Lemma 3.3(iv): if `b` has Hamming weight $r + 1$ and $b_i = 0$
($i + 1 < n$), there is a directed path in $H_k^{r, r+1}(n-1)$ from the tuple obtained by
interchanging $b_i$ and $b_{i+1}$ to `b`. -/
theorem lemma_H_prelims_iv {k n : ℕ} (hn : 2 ≤ n) (r : ℕ) {b : KTuple k n}
    (hwb : hammingWeight b = r + 1) (pos : Fin n) (hpos : pos.1 + 1 < n)
    (hb_pos : coord b pos = 0) :
    EdgeReachable (hammingSubgraph hn r (r + 1)) hn (swapAdj b pos hpos) b := by
  let b₁ := updateCoord b ⟨pos.1 + 1, hpos⟩ 0
  have hwb₁_bounds : r ≤ hammingWeight b₁ ∧ hammingWeight b₁ ≤ r + 1 := by
    have hw := hammingWeight_updateCoord b ⟨pos.1 + 1, hpos⟩ 0
    simp only[ne_eq, not_true_eq_false, ↓reduceIte] at hw
    dsimp [b₁]
    by_cases hnext : coord b ⟨pos.1 + 1, hpos⟩ = 0 <;> simp_all
  have hwswap : hammingWeight (swapAdj b pos hpos) = r + 1 := by
    rw[hammingWeight_swapAdj, hwb]
  have hstep1 : EdgeReachable (hammingSubgraph hn r (r + 1)) hn (swapAdj b pos hpos) b₁ := by
    refine hamming_differ_one hn r (r + 1) (by omega) hwb₁_bounds pos fun i hi ↦ ?_
    by_cases hi2 : i = ⟨pos.1 + 1, hpos⟩
    · subst hi2
      simp only[b₁, coord_updateCoord, ↓reduceIte, coord_swapAdj_succ, hb_pos]
    · simp only[b₁, coord_updateCoord, hi2, ↓reduceIte,
        coord_swapAdj_of_ne b pos hpos hi hi2]
  have hstep2 : EdgeReachable (hammingSubgraph hn r (r + 1)) hn b₁ b :=
    hamming_differ_one hn r (r + 1) hwb₁_bounds (by omega) ⟨pos.1 + 1, hpos⟩ fun i hi ↦ by
      simp only[b₁, coord_updateCoord, hi, ↓reduceIte]
  have hadj1 : (hammingSubgraph hn r (r + 1)).Adj (tupleSrc hn b₁) (tupleDst hn b₁) :=
    (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) b₁).mpr hwb₁_bounds
  exact hstep1.trans hadj1 hstep2

/-- Lemma 3.3: bundled four-part reachability lemma in
$H_k^{r, r+1}(n-1)$ ($k \ge 2$, $n \ge 2$, $0 \le r < n$). -/
theorem lemma_H_prelims {k n r : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : r < n) :
    (∀ a : KTuple k n, r ≤ hammingWeight a → hammingWeight a ≤ r + 1 →
      ∃ a' : KTuple k n, hammingWeight a' = r ∧
        EdgeReachable (hammingSubgraph hn r (r + 1)) hn a a') ∧
    (∀ b : KTuple k n, r ≤ hammingWeight b → hammingWeight b ≤ r + 1 →
      ∃ b' : KTuple k n, hammingWeight b' = r + 1 ∧
        EdgeReachable (hammingSubgraph hn r (r + 1)) hn b' b) ∧
    (∀ a : KTuple k n, hammingWeight a = r →
      ∀ (pos : Fin n) (hpos : pos.1 + 1 < n), coord a pos = 0 →
        EdgeReachable (hammingSubgraph hn r (r + 1)) hn a (swapAdj a pos hpos)) ∧
    (∀ b : KTuple k n, hammingWeight b = r + 1 →
      ∀ (pos : Fin n) (hpos : pos.1 + 1 < n), coord b pos = 0 →
        EdgeReachable (hammingSubgraph hn r (r + 1)) hn (swapAdj b pos hpos) b) :=
  ⟨fun _ ha1 ha2 ↦ lemma_H_prelims_i hn r ha1 ha2,
   fun _ hb1 hb2 ↦ lemma_H_prelims_ii hk hn hr hb1 hb2,
   fun _ hwa pos hpos ha ↦ lemma_H_prelims_iii hn r hwa pos hpos ha,
   fun _ hwb pos hpos hb ↦ lemma_H_prelims_iv hn r hwb pos hpos hb⟩

end HammingPrelims

section HammingCharacterisation

private lemma card_fin_lt (n w : ℕ) (hw : w ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < w).card = w := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < w).card = (Finset.range w).card := by
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw[Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp[hm]
  rw[hcard, Finset.card_range]

/-- Canonical Hamming tuple $(1^r, 0^{n-r}) \in \mathbb{Z}_k^n$. -/
@[expose]
def canonicalHamming (k n r : ℕ) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦ if i.1 < r then 1 else 0

lemma hammingWeight_canonicalHamming {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ n) :
    hammingWeight (canonicalHamming k n r) = r := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  have hone : (1 : ZMod k) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw[ZMod.val_one, ZMod.val_zero] at hv
    omega
  rw[hammingWeight_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord (canonicalHamming k n r) i ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ i.1 < r := by
    ext i
    simp[canonicalHamming, hone]
  rw[hfilt]
  exact card_fin_lt n r hr

private lemma hammingSubgraph_nonempty {k n r s : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : r ≤ n)
    (hrs : r ≤ s) :
    Nonempty (hammingSubgraph (k := k) hn r s).verts := by
  let a := canonicalHamming k n r
  have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk hr
  have hadj : (hammingSubgraph (k := k) hn r s).Adj (tupleSrc hn a) (tupleDst hn a) := by
    rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
    dsimp [a]
    omega
  exact ⟨⟨tupleSrc hn a, (hammingSubgraph (k := k) hn r s).head_vert hadj⟩⟩

private def hasCyclicNonzeroRun {k n : ℕ} (r : ℕ) (a : KTuple k n) : Prop :=
  ∃ off : Fin n, ∀ j : Fin r,
    coord a ⟨(off.1 + j.1) % n, Nat.mod_lt _ (by have := off.2; omega)⟩ ≠ 0

private lemma hasCyclicNonzeroRun_invariant {k n r : ℕ} (hn : 2 ≤ n)
    {u v : KTuple k (n - 1)} (hadj : (hammingSubgraph hn r r).Adj u v) :
    hasCyclicNonzeroRun r (edgeTuple hn u v) →
      ∀ w : KTuple k (n - 1), (hammingSubgraph hn r r).Adj v w →
        hasCyclicNonzeroRun r (edgeTuple hn v w) := by
  rintro ⟨off, hoff⟩ w hvw
  let a := edgeTuple hn u v
  let b := edgeTuple hn v w
  have ha_adj : (hammingSubgraph hn r r).Adj (tupleSrc hn a) (tupleDst hn a) := by
    simpa[a, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hadj.1] using hadj
  have hb_adj : (hammingSubgraph hn r r).Adj (tupleSrc hn b) (tupleDst hn b) := by
    simpa[b, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hvw.1] using hvw
  have hsrc_dst : tupleSrc hn b = tupleDst hn a := by
    rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hadj.1]
  have hb_eq : b = stepTuple a (coord b ⟨n - 1, by omega⟩) :=
    eq_stepTuple_of_tupleSrc_eq_tupleDst hn hsrc_dst
  have hsucc := (lemma_H_successor_rule hn r a (coord b ⟨n - 1, by omega⟩) ha_adj).mp
    (hb_eq ▸ hb_adj)
  have hcoord_rel : ∀ i : Fin n,
      coord b i ≠ 0 ↔ coord a ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ≠ 0 := by
    intro i
    rw[hb_eq]
    by_cases hi : i.1 + 1 < n
    · rw[coord_stepTuple_of_lt a _ i hi]
      have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, hi⟩ := by
        ext; exact Nat.mod_eq_of_lt hi
      rw[hidx]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
      rw[hi_eq, coord_stepTuple_last (by omega)]
      have hidx : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; dsimp
        have hsum : n - 1 + 1 = n := by omega
        rw[hsum, Nat.mod_self]
      rw[hidx]
      rcases hsucc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp[h1, h2]
  refine ⟨⟨(off.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩, fun j ↦ ?_⟩
  rw[hcoord_rel]
  convert hoff j using 2
  ext
  dsimp
  have hsum : off.1 + (n - 1) + (j.1 + 1) = (off.1 + j.1) + n := by omega
  calc (((off.1 + (n - 1)) % n + j.1) % n + 1) % n
      = ((off.1 + (n - 1)) % n + j.1 + 1) % n :=
        Nat.mod_add_mod ((off.1 + (n - 1)) % n + j.1) n 1
    _ = ((off.1 + (n - 1)) % n + (j.1 + 1)) % n := by rw[Nat.add_assoc]
    _ = (off.1 + (n - 1) + (j.1 + 1)) % n :=
        Nat.mod_add_mod (off.1 + (n - 1)) n (j.1 + 1)
    _ = (off.1 + j.1) % n := by rw[hsum, Nat.add_mod_right]

private lemma reach_canonicalHamming_gen {k n : ℕ} (hk : 2 ≤ k) (w : ℕ) (hw : w ≤ n)
    (R : KTuple k n → KTuple k n → Prop)
    (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hswap : ∀ x, hammingWeight x = w → ∀ (p : Fin n) (hp : p.1 + 1 < n),
      coord x p = 0 → R x (swapAdj x p hp))
    (hsingle : ∀ x y, hammingWeight x = w → hammingWeight y = w → ∀ (pos : Fin n),
      (∀ i : Fin n, i ≠ pos → coord x i = coord y i) → R x y)
    {x : KTuple k n} (hwx : hammingWeight x = w) :
    R x (canonicalHamming k n w) := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  have hone : (1 : ZMod k) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw[ZMod.val_one, ZMod.val_zero] at hv
    omega
  have h_sort : ∀ (m : ℕ) (x : KTuple k n), hammingWeight x = w →
      (∑ i : Fin n, if coord x i ≠ 0 then i.1 else 0) ≤ m →
      ∃ y : KTuple k n, hammingWeight y = w ∧
        (∀ i : Fin n, w ≤ i.1 → coord y i = 0) ∧ R x y := by
    intro m
    induction m with
    | zero =>
      intro x hwx hpot
      refine ⟨x, hwx, fun i hi ↦ ?_, hrefl x⟩
      by_contra hnz
      let f : Fin n → ℕ := fun j ↦ if coord x j ≠ 0 then j.1 else 0
      have hterm : i.1 = f i := by simp[f, hnz]
      have hle : i.1 ≤ ∑ j : Fin n, f j := by
        rw[hterm]
        exact Finset.single_le_sum (fun j _ ↦ by dsimp [f]; split_ifs <;> omega) (Finset.mem_univ i)
      change i.1 ≤ ∑ j : Fin n, if coord x j ≠ 0 then j.1 else 0 at hle
      have hi_le : i.1 = 0 := by omega
      have hw0 : w = 0 := by omega
      subst hw0
      rw[hammingWeight_eq_zero_iff] at hwx
      exact hnz (hwx i)
    | succ m ih =>
      intro x hwx hpot
      by_cases hdone : ∀ i : Fin n, w ≤ i.1 → coord x i = 0
      · exact ⟨x, hwx, hdone, hrefl x⟩
      · push Not at hdone
        obtain ⟨j₀, hj₀_ge, hj₀_nz⟩ := hdone
        have hj₀_lt : j₀.1 < n := j₀.2
        have hex_zero_lt : ∃ i : Fin n, i.1 < w ∧ coord x i = 0 := by
          by_contra hall_nz
          push Not at hall_nz
          have hsub : insert j₀ (Finset.univ.filter fun i : Fin n ↦ i.1 < w) ⊆
              Finset.univ.filter fun i : Fin n ↦ coord x i ≠ 0 := by
            intro i hi
            simp only[Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rcases hi with rfl | hilt
            · exact hj₀_nz
            · exact hall_nz i hilt
          have hnotmem : j₀ ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < w := by
            simp[hj₀_ge]
          have hle := Finset.card_le_card hsub
          rw[Finset.card_insert_of_notMem hnotmem, card_fin_lt n w hw, ← hammingWeight_def,
            hwx] at hle
          omega
        obtain ⟨i₀, hi₀_lt, hi₀_z⟩ := hex_zero_lt
        have hi₀_lt_n : i₀.1 < n := i₀.2
        let S := Finset.univ.filter fun i : Fin n ↦ i.1 < j₀.1 ∧ coord x i = 0
        have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hi₀_z⟩⟩
        obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image S (fun i : Fin n ↦ i.1) hS_ne
        simp only[S, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
        have hp_lt_j₀ : p.1 < j₀.1 := hp_mem.1
        have hp_z : coord x p = 0 := hp_mem.2
        have hp_succ_lt : p.1 + 1 < n := by omega
        let q : Fin n := ⟨p.1 + 1, hp_succ_lt⟩
        have hq_val : q.1 = p.1 + 1 := rfl
        have hq_nz : coord x q ≠ 0 := by
          by_cases heq : p.1 + 1 = j₀.1
          · have hfin : q = j₀ := Fin.ext heq
            rwa [hfin]
          · intro hz
            have hmem' : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hz⟩
            have hle := hp_max q hmem'
            omega
        let x' := swapAdj x p hp_succ_lt
        have hwx' : hammingWeight x' = w := by rw[hammingWeight_swapAdj, hwx]
        have hstep : R x x' := hswap x hwx p hp_succ_lt hp_z
        have hpq : p ≠ q := by
          intro h
          have hv := congrArg Fin.val h
          omega
        have hpot_split (z : KTuple k n) :
            (∑ i : Fin n, if coord z i ≠ 0 then i.1 else 0) =
              (if coord z p ≠ 0 then p.1 else 0) +
                ((if coord z q ≠ 0 then q.1 else 0) +
                  ∑ i ∈ (Finset.univ.erase p).erase q, if coord z i ≠ 0 then i.1 else 0) := by
          rw[← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase (Finset.univ.erase p) _
              (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have herase_eq :
            (∑ i ∈ (Finset.univ.erase p).erase q, if coord x' i ≠ 0 then i.1 else 0) =
              ∑ i ∈ (Finset.univ.erase p).erase q, if coord x i ≠ 0 then i.1 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw[Finset.mem_erase, Finset.mem_erase] at hi
          simp[x', coord_swapAdj_of_ne x p hp_succ_lt hi.2.1 hi.1]
        have hx'_p : coord x' p ≠ 0 := by
          rw[coord_swapAdj_self]
          exact hq_nz
        have hx'_q : coord x' q = 0 := by
          rw[coord_swapAdj_succ]
          exact hp_z
        have hpot' : (∑ i : Fin n, if coord x' i ≠ 0 then i.1 else 0) ≤ m := by
          have h1 := hpot_split x
          have h2 := hpot_split x'
          rw[herase_eq] at h2
          simp only[hp_z, ne_eq, not_true_eq_false, ↓reduceIte, hq_nz, hx'_p, hx'_q,
            not_false_eq_true, Nat.zero_add] at h1 h2
          simp only[ne_eq] at hpot ⊢
          dsimp [q] at h1 h2
          omega
        obtain ⟨y, hwy, hy_zero, hxy⟩ := ih x' hwx' hpot'
        exact ⟨y, hwy, hy_zero, htrans x x' y hstep hxy⟩
  obtain ⟨y, hwy, hy_zero, hxy⟩ := h_sort _ x hwx le_rfl
  have hy_nz : ∀ i : Fin n, i.1 < w → coord y i ≠ 0 := by
    intro i hi hz
    have hsub : (Finset.univ.filter fun j : Fin n ↦ coord y j ≠ 0) ⊆
        (Finset.univ.filter fun j : Fin n ↦ j.1 < w).erase i := by
      intro j hj
      simp only[Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
      refine ⟨?_, ?_⟩
      · intro hji; subst hji; exact hj hz
      · by_contra hge
        exact hj (hy_zero j (by omega))
    have hmem_i : i ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < w := by simp[hi]
    have hle := Finset.card_le_card hsub
    rw[Finset.card_erase_of_mem hmem_i, card_fin_lt n w hw, ← hammingWeight_def, hwy] at hle
    omega
  let pref (t : ℕ) : KTuple k n :=
    tupleOfFn fun i : Fin n ↦ if i.1 < t then 1 else coord y i
  have hpref_w : ∀ t ≤ w, hammingWeight (pref t) = w := by
    intro t ht
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord (pref t) i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ coord y i ≠ 0 := by
      ext i
      simp only[pref, Finset.mem_filter, Finset.mem_univ, true_and, coord_tupleOfFn]
      split_ifs with hit
      · exact iff_of_true hone (hy_nz i (by omega))
      · exact Iff.rfl
    rw[hammingWeight_def, hfilt, ← hammingWeight_def, hwy]
  have hpref_reach : ∀ t ≤ w, R y (pref t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : pref 0 = y := by ext i; simp[pref]
      rw[h0]
      exact hrefl y
    | succ t ih =>
      intro ht
      let pos : Fin n := ⟨t, by omega⟩
      have hpos_val : pos.1 = t := rfl
      have hstep : R (pref t) (pref (t + 1)) := by
        refine hsingle (pref t) (pref (t + 1)) (hpref_w t (by omega)) (hpref_w (t + 1) ht) pos ?_
        intro i hi
        have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext (h.trans hpos_val.symm))
        have hi_lt : i.1 < n := i.2
        simp only[pref, coord_tupleOfFn]
        split_ifs <;> simp_all <;> omega
      exact htrans y (pref t) (pref (t + 1)) (ih (by omega)) hstep
  have hpref_end : pref w = canonicalHamming k n w := by
    ext i
    simp only[pref, canonicalHamming, coord_tupleOfFn]
    split_ifs with hi
    · rfl
    · exact hy_zero i (by omega)
  exact htrans x y (canonicalHamming k n w) hxy (hpref_end ▸ hpref_reach w le_rfl)

/-- Theorem 3.4(ii): for $k \ge 2$, $n \ge 2$, and
$0 \le r < n$, the consecutive-weight Hamming subdigraph $H_k^{r, r+1}(n-1)$ is Eulerian. -/
theorem theorem_Hamming_characterisation_ii {k n r : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hr : r < n) :
    IsEulerianSubgraph (hammingSubgraph (k := k) hn r (r + 1)) := by
  rw [isEulerianSubgraph_iff]
  classical
  let H := hammingSubgraph (k := k) hn r (r + 1)
  refine ⟨hammingSubgraph_nonempty hk hn (by omega) (by omega),
    lemma_H_balanced (k := k) hn r (r + 1), ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn hammingWeightQ
    (hammingWeightQ_cyclicShift (by omega)) (r : ℚ) ((r + 1 : ℕ) : ℚ)
  intro a b ha_lo ha_hi hb_lo hb_hi
  have ha_lo' : r ≤ hammingWeight a := Nat.cast_le.mp ha_lo
  have ha_hi' : hammingWeight a ≤ r + 1 := Nat.cast_le.mp ha_hi
  have hb_lo' : r ≤ hammingWeight b := Nat.cast_le.mp hb_lo
  have hb_hi' : hammingWeight b ≤ r + 1 := Nat.cast_le.mp hb_hi
  obtain ⟨a', hwa', haa'⟩ := lemma_H_prelims_i hn r ha_lo' ha_hi'
  obtain ⟨b', hwb', hbb'⟩ := lemma_H_prelims_ii hk hn hr hb_lo' hb_hi'
  have ha'_adj : H.Adj (tupleSrc hn a') (tupleDst hn a') :=
    (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) a').mpr (by omega)
  have hb'_adj : H.Adj (tupleSrc hn b') (tupleDst hn b') :=
    (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) b').mpr (by omega)
  have hcan0_adj :
      H.Adj (tupleSrc hn (canonicalHamming k n r)) (tupleDst hn (canonicalHamming k n r)) := by
    rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : r ≤ n)
    omega
  have hcan1_adj :
      H.Adj (tupleSrc hn (canonicalHamming k n (r + 1)))
        (tupleDst hn (canonicalHamming k n (r + 1))) := by
    rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : r + 1 ≤ n)
    omega
  have ha'_can : EdgeReachable H hn a' (canonicalHamming k n r) := by
    refine (reach_canonicalHamming_gen hk r (by omega)
      (fun x y ↦ hammingWeight x = r → EdgeReachable H hn x y ∧ hammingWeight y = r)
      (fun x hx ↦ ⟨.refl H hn x, hx⟩)
      (fun x y z hxy hyz hx ↦ ?_)
      (fun x hwx p hp hzp _ ↦ ⟨lemma_H_prelims_iii hn r hwx p hp hzp, by
        rw[hammingWeight_swapAdj, hwx]⟩)
      (fun x y hwx hwy pos hdiff _ ↦ ⟨hamming_differ_one hn r (r + 1)
        (by omega) (by omega) pos hdiff, hwy⟩) hwa' hwa').1
    obtain ⟨h1, hyw⟩ := hxy hx
    obtain ⟨h2, hzw⟩ := hyz hyw
    have hy_adj : H.Adj (tupleSrc hn y) (tupleDst hn y) :=
      (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) y).mpr (by omega)
    exact ⟨h1.trans hy_adj h2, hzw⟩
  have hcan_b' : EdgeReachable H hn (canonicalHamming k n (r + 1)) b' := by
    refine (reach_canonicalHamming_gen hk (r + 1) (by omega)
      (fun x y ↦ hammingWeight x = r + 1 → EdgeReachable H hn y x ∧ hammingWeight y = r + 1)
      (fun x hx ↦ ⟨.refl H hn x, hx⟩)
      (fun x y z hxy hyz hx ↦ ?_)
      (fun x hwx p hp hzp _ ↦ ⟨lemma_H_prelims_iv hn r hwx p hp hzp, by
        rw[hammingWeight_swapAdj, hwx]⟩)
      (fun x y hwx hwy pos hdiff _ ↦ ⟨hamming_differ_one hn r (r + 1)
        (by omega) (by omega) pos fun i hi ↦ (hdiff i hi).symm, hwy⟩) hwb' hwb').1
    obtain ⟨h1, hyw⟩ := hxy hx
    obtain ⟨h2, hzw⟩ := hyz hyw
    have hy_adj : H.Adj (tupleSrc hn y) (tupleDst hn y) :=
      (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) y).mpr (by omega)
    exact ⟨h2.trans hy_adj h1, hzw⟩
  have hcan_step : EdgeReachable H hn (canonicalHamming k n r) (canonicalHamming k n (r + 1)) := by
    have hw0 := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : r ≤ n)
    have hw1 := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : r + 1 ≤ n)
    refine hamming_differ_one hn r (r + 1) (by omega) (by omega) ⟨r, hr⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
    have hi_lt : i.1 < n := i.2
    simp only[canonicalHamming, coord_tupleOfFn]
    split_ifs <;> simp_all <;> omega
  exact (((haa'.trans ha'_adj ha'_can).trans hcan0_adj hcan_step).trans hcan1_adj hcan_b').trans
    hb'_adj hbb'

/-- Theorem 3.4(i): for $k \ge 2$, $n \ge 2$, and
$0 \le r \le n$, the constant-weight Hamming subdigraph $H_k^{r,r}(n-1)$ is Eulerian if and only
if $r \in \{0, 1, n - 1, n\}$. -/
theorem theorem_Hamming_characterisation_i {k n r : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hr : r ≤ n) :
    IsEulerianSubgraph (hammingSubgraph (k := k) hn r r) ↔
      r = 0 ∨ r = 1 ∨ r = n - 1 ∨ r = n := by
  have : Fact (1 < k) := ⟨by omega⟩
  let H := hammingSubgraph (k := k) hn r r
  constructor
  · intro ⟨_, _, hsc⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hr0, hr1, hrn1, hrn⟩ := hnot
    have hn4 : 4 ≤ n := by omega
    let a := canonicalHamming k n r
    let b : KTuple k n :=
      tupleOfFn fun i : Fin n ↦ if i.1 = 0 ∨ (2 ≤ i.1 ∧ i.1 < r + 1) then 1 else 0
    have hone : (1 : ZMod k) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw[ZMod.val_one, ZMod.val_zero] at hv
      omega
    have hwa : hammingWeight a = r := hammingWeight_canonicalHamming (k := k) (n := n) hk hr
    have hwb : hammingWeight b = r := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord b i ≠ 0) =
          Finset.univ.filter fun i : Fin n ↦ i.1 = 0 ∨ (2 ≤ i.1 ∧ i.1 ≤ r) := by
        ext i
        simp only[b, Finset.mem_filter, Finset.mem_univ, true_and, coord_tupleOfFn]
        split_ifs with hc
        · exact iff_of_true hone (by omega)
        · exact iff_of_false (by simp) (by omega)
      rw[hammingWeight_def, hfilt]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 = 0 ∨ (2 ≤ i.1 ∧ i.1 ≤ r)).card =
          (Finset.range r).card := by
        refine Finset.card_bij
          (fun (i : Fin n) _ ↦ if i.1 = 0 then 0 else i.1 - 1) ?_ ?_ ?_
        · intro i hi
          simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw[Finset.mem_range]
          rcases hi with h0 | ⟨h2, hle⟩
          · simp[h0]; omega
          · simp[show i.1 ≠ 0 by omega]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          ext
          rcases hi₁ with h1 | ⟨h1a, h1b⟩ <;> rcases hi₂ with h2 | ⟨h2a, h2b⟩
          · simp[h1, h2]
          · simp[h1, show i₂.1 ≠ 0 by omega] at h; omega
          · simp[show i₁.1 ≠ 0 by omega, h2] at h; omega
          · simp[show i₁.1 ≠ 0 by omega, show i₂.1 ≠ 0 by omega] at h; omega
        · intro t ht
          rw[Finset.mem_range] at ht
          by_cases ht0 : t = 0
          · refine ⟨⟨0, by omega⟩, ?_, by simp[ht0]⟩
            simp
          · refine ⟨⟨t + 1, by omega⟩, ?_, by simp[ht0]⟩
            simp only[Finset.mem_filter, Finset.mem_univ, true_and]
            right; omega
      rw[hcard, Finset.card_range]
    have hadj_a : H.Adj (tupleSrc hn a) (tupleDst hn a) := by
      rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
      omega
    have hadj_b : H.Adj (tupleSrc hn b) (tupleDst hn b) := by
      rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
      omega
    have hrun_a : hasCyclicNonzeroRun r a := by
      refine ⟨⟨0, by omega⟩, fun j ↦ ?_⟩
      have hjlt : j.1 < r := j.2
      simp[a, canonicalHamming, Nat.mod_eq_of_lt (by omega : j.1 < n), hjlt, hone]
    have hnotrun_b : ¬ hasCyclicNonzeroRun r b := by
      rintro ⟨off, hoff⟩
      have hoff_lt_n : off.1 < n := off.2
      by_cases hoff0 : off.1 = 0
      · have h1 := hoff ⟨1, by omega⟩
        simp[b, hoff0, Nat.mod_eq_of_lt (by omega : 1 < n)] at h1
      · by_cases hoff1 : off.1 = 1
        · have h0 := hoff ⟨0, by omega⟩
          simp[b, hoff1, Nat.mod_eq_of_lt (by omega : 1 < n)] at h0
        · by_cases hoff_lt : off.1 < r + 1
          · have hstep := hoff ⟨r + 1 - off.1, by omega⟩
            have hidx : (off.1 + (r + 1 - off.1)) % n = r + 1 := by
              have hsum : off.1 + (r + 1 - off.1) = r + 1 := by omega
              rw[hsum, Nat.mod_eq_of_lt (by omega)]
            simp[b, hidx] at hstep
          · have h0 := hoff ⟨0, by omega⟩
            simp only[b, coord_tupleOfFn, Nat.add_zero, Nat.mod_eq_of_lt hoff_lt_n] at h0
            split_ifs at h0 with hcond
            · omega
            · exact h0 rfl
    have hreach_verts := hsc ⟨tupleDst hn a, H.tail_vert hadj_a⟩ ⟨tupleDst hn b, H.tail_vert hadj_b⟩
    have hwalk : ∀ {u v : KTuple k (n - 1)} (hu : u ∈ H.verts) (hv : v ∈ H.verts),
        Relation.ReflTransGen H.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
        ∀ x : KTuple k (n - 1), H.Adj x u → hasCyclicNonzeroRun r (edgeTuple hn x u) →
        ∃ y : KTuple k (n - 1), H.Adj y v ∧ hasCyclicNonzeroRun r (edgeTuple hn y v) := by
      intro u v hu hv hrt
      generalize hx : (⟨u, hu⟩ : H.verts) = vx at hrt
      generalize hy : (⟨v, hv⟩ : H.verts) = vy at hrt
      induction hrt generalizing v with
      | refl =>
        intro x hxu hrun
        have huv := congrArg Subtype.val (hx.trans hy.symm)
        dsimp at huv
        subst huv
        exact ⟨x, hxu, hrun⟩
      | @tail w z _ hwz ih =>
        intro x hxu hrun
        have hvz := congrArg Subtype.val hy
        dsimp at hvz
        subst hvz
        obtain ⟨y, hyw, hrun_y⟩ := ih w.2 rfl x hxu hrun
        exact ⟨w.1, hwz, hasCyclicNonzeroRun_invariant hn hyw hrun_y z.1 hwz⟩
    have hrun_a' : hasCyclicNonzeroRun r (edgeTuple hn (tupleSrc hn a) (tupleDst hn a)) := by
      rwa [edgeTuple_tupleSrc_tupleDst]
    obtain ⟨y, hyb, hrun_y⟩ := hwalk (H.tail_vert hadj_a) (H.tail_vert hadj_b) hreach_verts
      (tupleSrc hn a) hadj_a hrun_a'
    let e := edgeTuple hn y (tupleDst hn b)
    have he_adj : H.Adj (tupleSrc hn e) (tupleDst hn e) := by
      simpa[e, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyb.1] using hyb
    have hwe : hammingWeight e = r := by
      rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff] at he_adj
      omega
    have he_pos : ∀ i : Fin n, 1 ≤ i.1 → coord e i = coord b i := by
      intro i hi1
      have hi_lt_n : i.1 < n := i.2
      by_cases hi : i.1 < n - 1
      · have h1 := coord_edgeTuple_castSucc hn y (tupleDst hn b) ⟨i.1, hi⟩
        have hadj_y : DeBruijnAdj y (tupleDst hn b) := H.adj_sub hyb
        rw[deBruijnAdj_iff_drop_eq_take (by omega)] at hadj_y
        have hget : (y.val.drop 1)[i.1 - 1]'(by simp [y.length_val]; omega) =
            ((tupleDst hn b).val.take (n - 1 - 1))[i.1 - 1]'(by
              simp [(tupleDst hn b).length_val]; omega) := by
          simp[hadj_y]
        simp only[List.getElem_drop, List.getElem_take, val_getElem_eq_coord] at hget
        have hidx1 : (⟨1 + (i.1 - 1), by omega⟩ : Fin (n - 1)) = ⟨i.1, hi⟩ := by
          ext; dsimp; omega
        rw[hidx1] at hget
        have hdst_b := coord_tupleDst hn b ⟨i.1 - 1, by omega⟩
        have hidx3 : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rw[hidx3] at hdst_b
        dsimp [e] at h1
        rw[h1, hget, hdst_b]
      · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        rw[hi_eq]
        dsimp [e]
        rw[coord_edgeTuple_last, coord_tupleDst]
        congr 1
        ext; dsimp; omega
    have he0_nz : coord e ⟨0, by omega⟩ ≠ 0 := by
      intro he0
      have hsub : (Finset.univ.filter fun i : Fin n ↦ coord e i ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin n ↦ coord b i ≠ 0).erase ⟨0, by omega⟩ := by
        intro i hi
        simp only[Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
        refine ⟨?_, ?_⟩
        · intro hi0; rw[hi0] at hi; exact hi he0
        · have hi1 : 1 ≤ i.1 := by
            by_contra hlt
            have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp; omega
            rw[hi0] at hi
            exact hi he0
          rwa [← he_pos i hi1]
      have hmem0 : (⟨0, by omega⟩ : Fin n) ∈
          Finset.univ.filter fun i : Fin n ↦ coord b i ≠ 0 := by
        simp[b, hone]
      have hle := Finset.card_le_card hsub
      rw[Finset.card_erase_of_mem hmem0, ← hammingWeight_def, ← hammingWeight_def, hwe, hwb] at hle
      omega
    have hrun_b : hasCyclicNonzeroRun r b := by
      rcases hrun_y with ⟨off, hoff⟩
      refine ⟨off, fun j ↦ ?_⟩
      have hj := hoff j
      by_cases hidx0 : (off.1 + j.1) % n = 0
      · have hidx_eq : (⟨(off.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext hidx0
        rw[hidx_eq]
        simp[b, hone]
      · have hidx_pos : 1 ≤ (⟨(off.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).1 := by
          dsimp; omega
        rw[← he_pos ⟨(off.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩ hidx_pos]
        exact hj
    exact hnotrun_b hrun_b
  · intro hcases
    rw [isEulerianSubgraph_iff]
    classical
    refine ⟨hammingSubgraph_nonempty hk hn hr le_rfl, lemma_H_balanced (k := k) hn r r, ?_⟩
    apply isStronglyConnected_weightSubgraph_of_edgeReachable hn hammingWeightQ
      (hammingWeightQ_cyclicShift (by omega)) (r : ℚ) (r : ℚ)
    intro a b ha_lo ha_hi hb_lo hb_hi
    have hwa : hammingWeight a = r := by
      have h1 : r ≤ hammingWeight a := by simpa[hammingWeightQ_def] using ha_lo
      have h2 : hammingWeight a ≤ r := by simpa[hammingWeightQ_def] using ha_hi
      omega
    have hwb : hammingWeight b = r := by
      have h1 : r ≤ hammingWeight b := by simpa[hammingWeightQ_def] using hb_lo
      have h2 : hammingWeight b ≤ r := by simpa[hammingWeightQ_def] using hb_hi
      omega
    rcases hcases with hr0 | hr1 | hrn1 | hrn
    · subst hr0
      have ha0 : a = b := by
        ext i
        rw[(hammingWeight_eq_zero_iff a).mp hwa i, (hammingWeight_eq_zero_iff b).mp hwb i]
      subst ha0
      exact .refl _ _ a
    · subst hr1
      obtain ⟨u, hu⟩ := exists_coord_ne_zero_of_hammingWeight_pos (by omega : 0 < hammingWeight a)
      obtain ⟨v, hv⟩ := exists_coord_ne_zero_of_hammingWeight_pos (by omega : 0 < hammingWeight b)
      have ha_other : ∀ i : Fin n, i ≠ u → coord a i = 0 := by
        intro i hi
        by_contra hnz
        have hsub : ({u, i} : Finset (Fin n)) ⊆
            Finset.univ.filter fun j : Fin n ↦ coord a j ≠ 0 := by
          intro j hj
          simp only[Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj ⊢
          rcases hj with rfl | rfl <;> assumption
        have hcard := Finset.card_le_card hsub
        rw[Finset.card_pair hi.symm, ← hammingWeight_def, hwa] at hcard
        omega
      have hb_other : ∀ i : Fin n, i ≠ v → coord b i = 0 := by
        intro i hi
        by_contra hnz
        have hsub : ({v, i} : Finset (Fin n)) ⊆
            Finset.univ.filter fun j : Fin n ↦ coord b j ≠ 0 := by
          intro j hj
          simp only[Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj ⊢
          rcases hj with rfl | rfl <;> assumption
        have hcard := Finset.card_le_card hsub
        rw[Finset.card_pair hi.symm, ← hammingWeight_def, hwb] at hcard
        omega
      have hiter : ∀ (m : ℕ) (z : KTuple k n),
          hammingWeightQ (cyclicShift^[m] z) = hammingWeightQ z := by
        intro m z
        induction m with
        | zero => rfl
        | succ m ih =>
          rw[Function.iterate_succ_apply', hammingWeightQ_cyclicShift (by omega), ih]
      let a' := cyclicShift^[u.1] a
      let b' := cyclicShift^[v.1 + 1] b
      have hwa' : hammingWeight a' = 1 := by
        have h := hiter u.1 a
        simpa[a', hammingWeightQ_def, hwa] using h
      have hwb' : hammingWeight b' = 1 := by
        have h := hiter (v.1 + 1) b
        simpa[b', hammingWeightQ_def, hwb] using h
      have hadj_a' : H.Adj (tupleSrc hn a') (tupleDst hn a') := by
        rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
        omega
      have hadj_b' : H.Adj (tupleSrc hn b') (tupleDst hn b') := by
        rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
        omega
      have hdst_src : tupleDst hn a' = tupleSrc hn b' := by
        ext i
        rw[coord_tupleDst, coord_tupleSrc]
        have hca : coord a' ⟨i.1 + 1, by have := i.2; omega⟩ =
            coord a ⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) u.1 a ⟨i.1 + 1, by have := i.2; omega⟩
        have hcb : coord b' ⟨i.1, by have := i.2; omega⟩ =
            coord b ⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ :=
          coord_iterate_cyclicShift (by omega) (v.1 + 1) b ⟨i.1, by have := i.2; omega⟩
        rw[hca, hcb]
        have ha0 : (⟨(i.1 + 1 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ u := by
          intro h
          have hv' := congrArg Fin.val h
          dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (u.1 + (i.1 + 1)) % n = u.1 := by
            have : u.1 + (i.1 + 1) = i.1 + 1 + u.1 := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - u.1)) % n) hmod
          have h1 : (u.1 + (i.1 + 1) + (n - u.1)) % n = (i.1 + 1) % n := by
            have : u.1 + (i.1 + 1) + (n - u.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (u.1 + (n - u.1)) % n = 0 := by
            have : u.1 + (n - u.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub
          omega
        have hb0 : (⟨(i.1 + (v.1 + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ v := by
          intro h
          have hv' := congrArg Fin.val h
          dsimp at hv'
          have hlt : i.1 + 1 < n := by have := i.2; omega
          have hmod : (v.1 + (i.1 + 1)) % n = v.1 := by
            have : v.1 + (i.1 + 1) = i.1 + (v.1 + 1) := by omega
            rw[this, hv']
          have hsub := congrArg (fun x ↦ (x + (n - v.1)) % n) hmod
          have h1 : (v.1 + (i.1 + 1) + (n - v.1)) % n = (i.1 + 1) % n := by
            have : v.1 + (i.1 + 1) + (n - v.1) = (i.1 + 1) + n := by omega
            rw[this, Nat.add_mod_right]
          have h2 : (v.1 + (n - v.1)) % n = 0 := by
            have : v.1 + (n - v.1) = n := by omega
            rw[this, Nat.mod_self]
          rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt hlt] at hsub
          omega
        rw[ha_other _ ha0, hb_other _ hb0]
      have h1 : EdgeReachable H hn a a' :=
        edgeReachable_iterate_cyclicShift hn hammingWeightQ (hammingWeightQ_cyclicShift (by omega))
          1 1 ha_lo ha_hi u.1
      have h2 : EdgeReachable H hn a' b' := .of_tupleDst_eq_tupleSrc hdst_src
      have h3 : EdgeReachable H hn b' b := by
        have hrem := edgeReachable_iterate_cyclicShift (a := b') hn hammingWeightQ
          (hammingWeightQ_cyclicShift (by omega)) 1 1
          (by simp[hammingWeightQ_def, hwb'])
          (by simp[hammingWeightQ_def, hwb'])
          (n - (v.1 + 1))
        have hcyc_eq : cyclicShift^[n - (v.1 + 1)] b' = b := by
          have hsum : n - (v.1 + 1) + (v.1 + 1) = n := by omega
          calc cyclicShift^[n - (v.1 + 1)] (cyclicShift^[v.1 + 1] b)
              = cyclicShift^[n - (v.1 + 1) + (v.1 + 1)] b :=
                (Function.iterate_add_apply cyclicShift _ _ b).symm
            _ = cyclicShift^[n] b := by rw[hsum]
            _ = b := iterate_cyclicShift_self (by omega) b
        rwa [hcyc_eq] at hrem
      exact (h1.trans hadj_a' h2).trans hadj_b' h3
    · subst hrn1
      obtain ⟨u, hu⟩ := exists_coord_eq_zero_of_hammingWeight_lt (by omega : hammingWeight a < n)
      obtain ⟨v, hv⟩ := exists_coord_eq_zero_of_hammingWeight_lt (by omega : hammingWeight b < n)
      have ha_other : ∀ i : Fin n, i ≠ u → coord a i ≠ 0 := by
        intro i hi hz
        have hsub : (Finset.univ.filter fun j : Fin n ↦ coord a j ≠ 0) ⊆
            (Finset.univ.erase u).erase i := by
          intro j hj
          simp only[Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true] at hj ⊢
          exact ⟨fun h ↦ hj (by rw[h]; exact hz), fun h ↦ hj (by rw[h]; exact hu)⟩
        have hle := Finset.card_le_card hsub
        rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
          ← hammingWeight_def, hwa] at hle
        omega
      have hb_other : ∀ i : Fin n, i ≠ v → coord b i ≠ 0 := by
        intro i hi hz
        have hsub : (Finset.univ.filter fun j : Fin n ↦ coord b j ≠ 0) ⊆
            (Finset.univ.erase v).erase i := by
          intro j hj
          simp only[Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true] at hj ⊢
          exact ⟨fun h ↦ hj (by rw[h]; exact hz), fun h ↦ hj (by rw[h]; exact hv)⟩
        have hle := Finset.card_le_card hsub
        rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
          ← hammingWeight_def, hwb] at hle
        omega
      let a' := cyclicShift^[u.1] a
      let b' := cyclicShift^[v.1] b
      have ha'_0 : coord a' ⟨0, by omega⟩ = 0 := by
        rw[coord_iterate_cyclicShift (by omega)]
        have hidx : (⟨(0 + u.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := by
          ext; dsimp; simp[Nat.mod_eq_of_lt u.2]
        rwa [hidx]
      have hb'_0 : coord b' ⟨0, by omega⟩ = 0 := by
        rw[coord_iterate_cyclicShift (by omega)]
        have hidx : (⟨(0 + v.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := by
          ext; dsimp; simp[Nat.mod_eq_of_lt v.2]
        rwa [hidx]
      have ha'_pos : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → coord a' i ≠ 0 := by
        intro i hi
        rw[coord_iterate_cyclicShift (by omega)]
        apply ha_other
        intro h
        have hv' := congrArg Fin.val h
        dsimp at hv'
        have hsub := congrArg (fun x ↦ (x + (n - u.1)) % n) hv'
        have h1 : (i.1 + u.1 + (n - u.1)) % n = i.1 % n := by
          have : i.1 + u.1 + (n - u.1) = i.1 + n := by omega
          rw[this, Nat.add_mod_right]
        have h2 : (u.1 + (n - u.1)) % n = 0 := by
          have : u.1 + (n - u.1) = n := by omega
          rw[this, Nat.mod_self]
        rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt i.2] at hsub
        exact hi (Fin.ext hsub)
      have hb'_pos : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → coord b' i ≠ 0 := by
        intro i hi
        rw[coord_iterate_cyclicShift (by omega)]
        apply hb_other
        intro h
        have hv' := congrArg Fin.val h
        dsimp at hv'
        have hsub := congrArg (fun x ↦ (x + (n - v.1)) % n) hv'
        have h1 : (i.1 + v.1 + (n - v.1)) % n = i.1 % n := by
          have : i.1 + v.1 + (n - v.1) = i.1 + n := by omega
          rw[this, Nat.add_mod_right]
        have h2 : (v.1 + (n - v.1)) % n = 0 := by
          have : v.1 + (n - v.1) = n := by omega
          rw[this, Nat.mod_self]
        rw[Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt i.2] at hsub
        exact hi (Fin.ext hsub)
      let mid (t : ℕ) : KTuple k n :=
        tupleOfFn fun i : Fin n ↦
          if i.1 = 0 then 0 else if i.1 ≤ t then coord b' i else coord a' i
      have hw_mid : ∀ t : ℕ, hammingWeight (mid t) = n - 1 := by
        intro t
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ coord (mid t) i ≠ 0) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext i
          rw[Finset.mem_filter, Finset.mem_erase]
          simp only[mid, coord_tupleOfFn, Finset.mem_univ, and_true, true_and]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            simp[hi_eq]
          · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
            simp only[hi0, ↓reduceIte, ne_eq, hi_ne, not_false_eq_true, iff_true]
            split_ifs
            · exact hb'_pos i hi_ne
            · exact ha'_pos i hi_ne
        rw[hammingWeight_def, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      have hmid_reach : ∀ t ≤ n - 1, EdgeReachable H hn a' (mid t) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : mid 0 = a' := by
            ext i
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              simp[mid, hi_eq, ha'_0]
            · simp[mid, hi0]
          rw[h0]
          exact .refl H hn a'
        | succ t ih =>
          intro ht
          have hstep := hamming_differ_one (a := mid t) (b := mid (t + 1)) hn (n - 1) (n - 1)
            (by have := hw_mid t; omega) (by have := hw_mid (t + 1); omega)
            ⟨t + 1, by omega⟩ fun i hi ↦ by
              have hne : i.1 ≠ t + 1 := fun h ↦ hi (Fin.ext h)
              have hi_lt : i.1 < n := i.2
              simp only[mid, coord_tupleOfFn]
              split_ifs <;> first | rfl | omega
          have hmid_adj : H.Adj (tupleSrc hn (mid t)) (tupleDst hn (mid t)) :=
            (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn (n - 1) (n - 1) (mid t)).mpr
              (by have := hw_mid t; omega)
          exact (ih (by omega)).trans hmid_adj hstep
      have hmid_end : mid (n - 1) = b' := by
        ext i
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          simp[mid, hi_eq, hb'_0]
        · have hle : i.1 ≤ n - 1 := by have := i.2; omega
          simp[mid, hi0, hle]
      have hwa'_eq : hammingWeight a' = n - 1 := by
        have h0 : mid 0 = a' := by
          ext i; by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; simp[mid, hi_eq, ha'_0]
          · simp[mid, hi0]
        rw[← h0]; exact hw_mid 0
      have hwb'_eq : hammingWeight b' = n - 1 := by
        rw[← hmid_end]; exact hw_mid (n - 1)
      have ha_a' : EdgeReachable H hn a a' :=
        edgeReachable_iterate_cyclicShift hn hammingWeightQ (hammingWeightQ_cyclicShift (by omega))
          ((n - 1 : ℕ) : ℚ) ((n - 1 : ℕ) : ℚ) ha_lo ha_hi u.1
      have ha'_adj : H.Adj (tupleSrc hn a') (tupleDst hn a') :=
        (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn (n - 1) (n - 1) a').mpr (by omega)
      have hb'_adj : H.Adj (tupleSrc hn b') (tupleDst hn b') :=
        (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn (n - 1) (n - 1) b').mpr (by omega)
      have hb'_b : EdgeReachable H hn b' b := by
        have hrem := edgeReachable_iterate_cyclicShift (a := b') hn hammingWeightQ
          (hammingWeightQ_cyclicShift (by omega)) ((n - 1 : ℕ) : ℚ) ((n - 1 : ℕ) : ℚ)
          (by simp[hammingWeightQ_def, hwb'_eq])
          (by simp[hammingWeightQ_def, hwb'_eq])
          (n - v.1)
        have hcyc_eq : cyclicShift^[n - v.1] b' = b := by
          have hsum : n - v.1 + v.1 = n := by omega
          calc cyclicShift^[n - v.1] (cyclicShift^[v.1] b)
              = cyclicShift^[n - v.1 + v.1] b :=
                (Function.iterate_add_apply cyclicShift _ _ b).symm
            _ = cyclicShift^[n] b := by rw[hsum]
            _ = b := iterate_cyclicShift_self (by omega) b
        rwa [hcyc_eq] at hrem
      exact (ha_a'.trans ha'_adj (hmid_end ▸ hmid_reach (n - 1) le_rfl)).trans hb'_adj hb'_b
    · cases hrn
      have ha_pos : ∀ i : Fin n, coord a i ≠ 0 := (hammingWeight_eq_self_iff a).mp hwa
      have hb_pos : ∀ i : Fin n, coord b i ≠ 0 := (hammingWeight_eq_self_iff b).mp hwb
      let mid (t : ℕ) : KTuple k n :=
        tupleOfFn fun i : Fin n ↦ if i.1 < t then coord b i else coord a i
      have hw_mid : ∀ t : ℕ, hammingWeight (mid t) = n := by
        intro t
        rw[hammingWeight_eq_self_iff]
        intro i
        simp only[mid, coord_tupleOfFn]
        split_ifs
        · exact hb_pos i
        · exact ha_pos i
      have hmid_reach : ∀ t ≤ n, EdgeReachable H hn a (mid t) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : mid 0 = a := by ext i; simp[mid]
          rw[h0]
          exact .refl H hn a
        | succ t ih =>
          intro ht
          have hstep := hamming_differ_one (a := mid t) (b := mid (t + 1)) hn n n
            (by have := hw_mid t; omega) (by have := hw_mid (t + 1); omega)
            ⟨t, by omega⟩ fun i hi ↦ by
              have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext h)
              have hi_lt : i.1 < n := i.2
              simp only[mid, coord_tupleOfFn]
              split_ifs <;> first | rfl | omega
          have hmid_adj : H.Adj (tupleSrc hn (mid t)) (tupleDst hn (mid t)) :=
            (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn n n (mid t)).mpr
              (by have := hw_mid t; omega)
          exact (ih (by omega)).trans hmid_adj hstep
      have hmid_end : mid n = b := by
        ext i
        simp[mid]
      exact hmid_end ▸ hmid_reach n le_rfl

/-- Theorem 3.4: complete characterization of
Eulerian constant-weight and consecutive-weight Hamming subdigraphs $H_k^{r,s}(n-1)$. -/
theorem theorem_Hamming_characterisation {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (∀ r : ℕ,
      IsEulerianSubgraph (hammingSubgraph (k := k) hn r r) ↔
        r = 0 ∨ r = 1 ∨ r = n - 1 ∨ r = n) ∧
    (∀ r < n, IsEulerianSubgraph (hammingSubgraph (k := k) hn r (r + 1))) := by
  refine ⟨fun r ↦ ?_, fun _ hr ↦ theorem_Hamming_characterisation_ii hk hn hr⟩
  by_cases hr : r ≤ n
  · exact theorem_Hamming_characterisation_i hk hn hr
  · refine ⟨?_, fun h ↦ by omega⟩
    rintro ⟨⟨v, u, huv | huv⟩, _, _⟩
    · have hw : r ≤ hammingWeight (edgeTuple hn v u) := by
        simpa [hammingWeightQ_def] using huv.2.1
      exact absurd (le_trans hw (hammingWeight_le _)) hr
    · have hw : r ≤ hammingWeight (edgeTuple hn u v) := by
        simpa [hammingWeightQ_def] using huv.2.1
      exact absurd (le_trans hw (hammingWeight_le _)) hr

/-- Corollary 3.5: for $k \ge 2$, $n \ge 2$, and
$0 \le r < s \le n$, the Hamming weight subdigraph $H_k^{r,s}(n-1)$ is Eulerian. -/
theorem corollary_H_characterisation {k n r s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hrs : r < s) (hsn : s ≤ n) :
    IsEulerianSubgraph (hammingSubgraph (k := k) hn r s) := by
  rw [isEulerianSubgraph_iff]
  classical
  let H := hammingSubgraph (k := k) hn r s
  refine ⟨hammingSubgraph_nonempty hk hn (by omega) (by omega),
    lemma_H_balanced (k := k) hn r s, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn hammingWeightQ
    (hammingWeightQ_cyclicShift (by omega)) (r : ℚ) (s : ℚ)
  have hstep : ∀ (t : ℕ) (htr : r ≤ t) (hts : t < s),
      EdgeReachable H hn (canonicalHamming k n t) (canonicalHamming k n (t + 1)) := by
    intro t htr hts
    have hwt := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : t ≤ n)
    have hwt1 := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : t + 1 ≤ n)
    refine hamming_differ_one hn r s (by omega) (by omega) ⟨t, by omega⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext h)
    have hi_lt : i.1 < n := i.2
    simp only[canonicalHamming, coord_tupleOfFn]
    split_ifs <;> first | rfl | omega
  have hchain : ∀ (u v : ℕ) (hru : r ≤ u) (huv : u ≤ v) (hvs : v ≤ s),
      EdgeReachable H hn (canonicalHamming k n u) (canonicalHamming k n v) := by
    intro u v hru huv hvs
    induction v with
    | zero =>
      have hu0 : u = 0 := by omega
      subst hu0
      exact .refl H hn _
    | succ v ih =>
      by_cases huv_eq : u = v + 1
      · subst huv_eq; exact .refl H hn _
      · have hcanv_adj : H.Adj (tupleSrc hn (canonicalHamming k n v))
            (tupleDst hn (canonicalHamming k n v)) := by
          rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
          have hwv := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : v ≤ n)
          omega
        exact (ih (by omega) (by omega)).trans hcanv_adj (hstep v (by omega) (by omega))
  have hstep_down : ∀ (t : ℕ) (htr : r ≤ t) (hts : t < s),
      EdgeReachable H hn (canonicalHamming k n (t + 1)) (canonicalHamming k n t) := by
    intro t htr hts
    have hwt := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : t ≤ n)
    have hwt1 := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : t + 1 ≤ n)
    refine hamming_differ_one hn r s (by omega) (by omega) ⟨t, by omega⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext h)
    have hi_lt : i.1 < n := i.2
    simp only[canonicalHamming, coord_tupleOfFn]
    split_ifs <;> first | rfl | omega
  have hchain_down : ∀ (u v : ℕ) (hrv : r ≤ v) (hvu : v ≤ u) (hus : u ≤ s),
      EdgeReachable H hn (canonicalHamming k n u) (canonicalHamming k n v) := by
    intro u v hrv hvu hus
    induction u with
    | zero =>
      have hv0 : v = 0 := by omega
      subst hv0
      exact .refl H hn _
    | succ u ih =>
      by_cases hvu_eq : v = u + 1
      · subst hvu_eq; exact .refl H hn _
      · have hcanu_adj : H.Adj (tupleSrc hn (canonicalHamming k n u))
            (tupleDst hn (canonicalHamming k n u)) := by
          rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
          have hwu := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : u ≤ n)
          omega
        exact (hstep_down u (by omega) (by omega)).trans hcanu_adj (ih (by omega) (by omega))
  have hlift_rt : ∀ {r' s' : ℕ} {u v : KTuple k (n - 1)}
      (hu : u ∈ (hammingSubgraph (k := k) hn r' s').verts)
      (hv : v ∈ (hammingSubgraph (k := k) hn r' s').verts),
      Relation.ReflTransGen (hammingSubgraph (k := k) hn r' s').coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      Relation.ReflTransGen (hammingSubgraph (k := k) hn r' s').Adj u v := by
    intro r' s' u v hu hv hrt
    generalize hx : (⟨u, hu⟩ : (hammingSubgraph (k := k) hn r' s').verts) = x at hrt
    generalize hy : (⟨v, hv⟩ : (hammingSubgraph (k := k) hn r' s').verts) = y at hrt
    induction hrt generalizing v with
    | refl =>
      have hxy := congrArg Subtype.val (hx.trans hy.symm)
      dsimp at hxy
      rw[hxy]
    | @tail p q _ hpq_adj ih =>
      have hvq := congrArg Subtype.val hy
      dsimp at hvq
      subst hvq
      exact (ih p.2 rfl).tail hpq_adj
  have hboth_can : ∀ (a : KTuple k n), r ≤ hammingWeight a → hammingWeight a ≤ s →
      EdgeReachable H hn a (canonicalHamming k n (hammingWeight a)) ∧
        EdgeReachable H hn (canonicalHamming k n (hammingWeight a)) a := by
    intro a ha_lo ha_hi
    let w := hammingWeight a
    have hw_def : w = hammingWeight a := rfl
    have hhw : w < s ∨ w = s := by omega
    rcases hhw with hw_lt | hw_eq
    · obtain ⟨_, _, hsc_w⟩ := theorem_Hamming_characterisation_ii hk hn (by omega : w < n)
      have ha_adj_w : (hammingSubgraph hn w (w + 1)).Adj (tupleSrc hn a) (tupleDst hn a) :=
        (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn w (w + 1) a).mpr (by omega)
      have hcan_adj_w : (hammingSubgraph hn w (w + 1)).Adj
          (tupleSrc hn (canonicalHamming k n w)) (tupleDst hn (canonicalHamming k n w)) := by
        rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
        have hw' := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : w ≤ n)
        omega
      have hsub_le : hammingSubgraph (k := k) hn w (w + 1) ≤ H :=
        hammingSubgraph_mono hn (by omega) (by omega)
      have hrt1 := hlift_rt _ _
        (hsc_w ⟨tupleDst hn a, (hammingSubgraph (k := k) hn w (w + 1)).tail_vert ha_adj_w⟩
          ⟨tupleSrc hn (canonicalHamming k n w),
            (hammingSubgraph (k := k) hn w (w + 1)).head_vert hcan_adj_w⟩)
      have hrt2 := hlift_rt _ _
        (hsc_w ⟨tupleDst hn (canonicalHamming k n w),
            (hammingSubgraph (k := k) hn w (w + 1)).tail_vert hcan_adj_w⟩
          ⟨tupleSrc hn a, (hammingSubgraph (k := k) hn w (w + 1)).head_vert ha_adj_w⟩)
      exact ⟨EdgeReachable.mono hsub_le (.inr hrt1), EdgeReachable.mono hsub_le (.inr hrt2)⟩
    · have hw_pos : 1 ≤ w := by omega
      obtain ⟨_, _, hsc_w⟩ := theorem_Hamming_characterisation_ii hk hn (by omega : w - 1 < n)
      have hsub_eq : hammingSubgraph (k := k) hn (w - 1) ((w - 1) + 1) =
          hammingSubgraph (k := k) hn (w - 1) w := by
        congr 1; omega
      have ha_adj_w : (hammingSubgraph hn (w - 1) w).Adj (tupleSrc hn a) (tupleDst hn a) := by
        rw[← hsub_eq, hammingSubgraph_adj_tupleSrc_tupleDst_iff]
        omega
      have hcan_adj_w : (hammingSubgraph hn (w - 1) w).Adj
          (tupleSrc hn (canonicalHamming k n w)) (tupleDst hn (canonicalHamming k n w)) := by
        rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
        have hw' := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : w ≤ n)
        omega
      have hsub_le' : hammingSubgraph (k := k) hn (w - 1) w ≤ H :=
        hammingSubgraph_mono hn (by omega) (by omega)
      have hsc_w' : (hammingSubgraph (k := k) hn (w - 1) w).coe.IsStronglyConnected :=
        hsub_eq ▸ hsc_w
      have hrt1 := hlift_rt _ _
        (hsc_w' ⟨tupleDst hn a, (hammingSubgraph (k := k) hn (w - 1) w).tail_vert ha_adj_w⟩
          ⟨tupleSrc hn (canonicalHamming k n w),
            (hammingSubgraph (k := k) hn (w - 1) w).head_vert hcan_adj_w⟩)
      have hrt2 := hlift_rt _ _
        (hsc_w' ⟨tupleDst hn (canonicalHamming k n w),
            (hammingSubgraph (k := k) hn (w - 1) w).tail_vert hcan_adj_w⟩
          ⟨tupleSrc hn a, (hammingSubgraph (k := k) hn (w - 1) w).head_vert ha_adj_w⟩)
      exact ⟨EdgeReachable.mono hsub_le' (.inr hrt1), EdgeReachable.mono hsub_le' (.inr hrt2)⟩
  intro a b ha_lo ha_hi hb_lo hb_hi
  have ha_lo' : r ≤ hammingWeight a := by simpa[hammingWeightQ_def] using ha_lo
  have ha_hi' : hammingWeight a ≤ s := by simpa[hammingWeightQ_def] using ha_hi
  have hb_lo' : r ≤ hammingWeight b := by simpa[hammingWeightQ_def] using hb_lo
  have hb_hi' : hammingWeight b ≤ s := by simpa[hammingWeightQ_def] using hb_hi
  obtain ⟨ha_to, _⟩ := hboth_can a ha_lo' ha_hi'
  obtain ⟨_, hb_from⟩ := hboth_can b hb_lo' hb_hi'
  have hcan_a_adj : H.Adj (tupleSrc hn (canonicalHamming k n (hammingWeight a)))
      (tupleDst hn (canonicalHamming k n (hammingWeight a))) := by
    rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : hammingWeight a ≤ n)
    omega
  have hcan_b_adj : H.Adj (tupleSrc hn (canonicalHamming k n (hammingWeight b)))
      (tupleDst hn (canonicalHamming k n (hammingWeight b))) := by
    rw[hammingSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : hammingWeight b ≤ n)
    omega
  have hmid : EdgeReachable H hn (canonicalHamming k n (hammingWeight a))
      (canonicalHamming k n (hammingWeight b)) := by
    by_cases hle : hammingWeight a ≤ hammingWeight b
    · exact hchain (hammingWeight a) (hammingWeight b) ha_lo' hle hb_hi'
    · exact hchain_down (hammingWeight a) (hammingWeight b) hb_lo' (by omega) ha_hi'
  exact (ha_to.trans hcan_a_adj hmid).trans hcan_b_adj hb_from

/-- Application of Corollary 3.5: for $k \ge 2$, $n \ge 2$, and $0 \le r < s \le n$, there exists
a periodic cut-down de Bruijn sequence whose $n$-tuples are precisely those $k$-ary $n$-tuples
with Hamming weight in $[r, s]$. -/
theorem exists_hamming_cutDownDeBruijnSeq {k n r s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hrs : r < s) (hsn : s ≤ n) :
    ∃ (m : ℕ) (seq : ℕ → ZMod k),
      1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
      ∀ a : KTuple k n,
        (∃ i < m, windowTuple n seq i = a) ↔ r ≤ hammingWeight a ∧ hammingWeight a ≤ s := by
  obtain ⟨m, seq, hm, hseq, hmem⟩ := exists_cutDownDeBruijnSeq_of_isEulerian hn
    (hammingSubgraph hn r s) rfl (corollary_H_characterisation hk hn hrs hsn)
    ⟨canonicalHamming k n r, (hammingSubgraph_adj_tupleSrc_tupleDst_iff hn r s _).mpr (by
      have hw := hammingWeight_canonicalHamming (k := k) (n := n) hk (by omega : r ≤ n)
      omega)⟩
  refine ⟨m, seq, hm, hseq, fun a ↦ ?_⟩
  rw[hmem a, hammingSubgraph_adj_tupleSrc_tupleDst_iff]

end HammingCharacterisation

end Papers.arxiv_2607_22350
