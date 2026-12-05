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
# Digit-Sum Weight Subgraphs of $k$-ary de Bruijn Digraphs

This module formalizes Section 4 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4):

1. **Digit-sum subdigraphs $S_k^{r,s}(n-1)$**: Definition 4.1 (`digitSumSubgraph`), degree balance
   (`lemma_S_balanced`, Lemma 2.1(ii)), and the constant-digit-sum successor rule
   (`lemma_S_successor_rule`, Lemma 4.3).
2. **Preliminary reachability in $S_k^{r,r+1}(n-1)$**: Lemma 4.4 (`lemma_S_prelims_i` through
   `lemma_S_prelims_iv`), reducing arbitrary edges to digit sums $r$ and $r+1$ and shifting one
   unit of digit value from position $i + 1$ to position $i$ (`transferDigit`).
3. **Theorem 4.5(ii) (`theorem_S_characteristic_ii`)**: Eulerian characterization for
   $S_k^{r,r+1}(n-1)$ for all $k \ge 2$, $n \ge 2$, and $0 \le r < n(k - 1)$.

## Main declarations

- `digitSumSubgraph`, `transferDigit`, `canonicalDigitSum`
- `lemma_S_balanced`, `lemma_S_successor_rule`
- `lemma_S_prelims`, `lemma_S_prelims_i`, `lemma_S_prelims_ii`, `lemma_S_prelims_iii`,
  `lemma_S_prelims_iv`
- `theorem_S_characteristic_ii`

## Source correspondence

Corresponds to the first half of Section 4 of `arXiv:2607.22350v4` (with Lemma 4.2
`\label{lemma:S_numbers}` formalized in `DigitSumCounts.lean`, and Theorem 4.5(i), Theorem 4.5,
Corollary 4.6, and Result 4.1 formalized in `DigitSumCharacterization.lean`):
- Definition 4.1 ($S_k^{r,s}(n-1)$) — `digitSumSubgraph`.
- Lemma 2.1(ii) — `lemma_S_balanced`.
- Lemma 4.3 — `lemma_S_successor_rule`.
- Lemma 4.4 — `lemma_S_prelims`, `lemma_S_prelims_i`,
  `lemma_S_prelims_ii`, `lemma_S_prelims_iii`, `lemma_S_prelims_iv`.
- Theorem 4.5(ii) — `theorem_S_characteristic_ii`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section DigitSumSubgraphDef

lemma digitSum_stepTuple {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) (y : ZMod k) :
    digitSum (stepTuple a y) + (coord a ⟨0, by omega⟩).val = digitSum a + y.val := by
  have hcyc : digitSum (stepTuple a (coord a ⟨0, by omega⟩)) = digitSum a := by
    rw[stepTuple_coord_zero hn, digitSum_cyclicShift hn]
  have hupd :
      stepTuple a y = updateCoord (stepTuple a (coord a ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ y := by
    ext i
    by_cases hi : i.1 + 1 < n
    · have hne : i ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp[stepTuple_def, hi, hne]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
      rw[hi_eq]
      simp[stepTuple_def, show ¬(n - 1 + 1 < n) by omega]
  have hw := digitSum_updateCoord (stepTuple a (coord a ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ y
  rw[← hupd, hcyc, coord_stepTuple_last hn] at hw
  exact hw

/-- Definition 4.1: the digit-sum subdigraph $S_k^{r,s}(n-1)$ of $B_k(n-1)$ ($n \ge 2$)
consisting of all arcs corresponding to $k$-ary $n$-tuples $\mathbf{a}$ with
$r \le w_s(\mathbf{a}) \le s$. -/
abbrev digitSumSubgraph {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph :=
  weightSubgraph hn digitSumQ (r : ℚ) (s : ℚ)

lemma digitSumSubgraph_adj {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) (u v : KTuple k (n - 1)) :
    (digitSumSubgraph hn r s).Adj u v ↔
      DeBruijnAdj u v ∧
        r ≤ digitSum (edgeTuple hn u v) ∧ digitSum (edgeTuple hn u v) ≤ s := by
  simp only[digitSumSubgraph, weightSubgraph_adj, digitSumQ_def, Nat.cast_le]

lemma digitSumSubgraph_adj_tupleSrc_tupleDst_iff {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ)
    (a : KTuple k n) :
    (digitSumSubgraph hn r s).Adj (tupleSrc hn a) (tupleDst hn a) ↔
      r ≤ digitSum a ∧ digitSum a ≤ s := by
  simp only[digitSumSubgraph, weightSubgraph_adj_tupleSrc_tupleDst_iff, digitSumQ_def, Nat.cast_le]

/-- Lemma 2.1(ii): if $k \ge 2$, $n \ge 2$, and
$0 \le r \le s \le n(k-1)$, then $S_k^{r,s}(n-1)$ is balanced (valid for any `[NeZero k]` and any
`r, s : ℕ`). -/
theorem lemma_S_balanced {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (r s : ℕ) :
    (digitSumSubgraph (k := k) hn r s).coe.IsBalanced := by
  have hn1 : 1 ≤ n := by omega
  exact isBalanced_weightSubgraph_of_cyclicShift (k := k) hn digitSumQ
    (fun a ↦ by simp [digitSumQ_def, digitSum_cyclicShift hn1]) (r : ℚ) (s : ℚ)

/-- Lemma 4.3: in $S_k^{r,r}(n-1)$ ($n \ge 2$), if
$(a_0, a_1, \dots, a_{n-1})$ is an incoming arc to $(a_1, \dots, a_{n-1})$, then
$(a_1, a_2, \dots, a_n)$ is an outgoing arc if and only if $a_n = a_0$. -/
theorem lemma_S_successor_rule {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (r : ℕ) (a : KTuple k n)
    (y : ZMod k)
    (ha : (digitSumSubgraph (k := k) hn r r).Adj (tupleSrc hn a) (tupleDst hn a)) :
    (digitSumSubgraph (k := k) hn r r).Adj
      (tupleSrc hn (stepTuple a y)) (tupleDst hn (stepTuple a y)) ↔
      y = coord a ⟨0, by omega⟩ := by
  rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff] at ha ⊢
  have hwr : digitSum a = r := le_antisymm ha.2 ha.1
  have hstep := digitSum_stepTuple (by omega) a y
  constructor
  · intro hb
    have hwb : digitSum (stepTuple a y) = r := le_antisymm hb.2 hb.1
    exact ZMod.val_injective k (by omega)
  · rintro rfl
    omega

end DigitSumSubgraphDef

section DigitSumPrelims

lemma digitSumQ_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    digitSumQ (cyclicShift a) = digitSumQ a :=
  (isPermutationAgnostic_digitSumQ k n).cyclicShift hn a

lemma digitSum_differ_one {k n : ℕ} (hn : 2 ≤ n) (r s : ℕ) {a b : KTuple k n}
    (ha : r ≤ digitSum a ∧ digitSum a ≤ s)
    (hb : r ≤ digitSum b ∧ digitSum b ≤ s)
    (pos : Fin n) (hdiff : ∀ i : Fin n, i ≠ pos → coord a i = coord b i) :
    EdgeReachable (digitSumSubgraph (k := k) hn r s) hn a b := by
  have hr := edgeReachable_of_differ_at_most_one hn digitSumQ
    (isPermutationAgnostic_digitSumQ k n) (r : ℚ) (s : ℚ)
    (by simp only[digitSumQ_def, Nat.cast_le]; exact ha.1)
    (by simp only[digitSumQ_def, Nat.cast_le]; exact ha.2)
    (by simp only[digitSumQ_def, Nat.cast_le]; exact hb.1)
    (by simp only[digitSumQ_def, Nat.cast_le]; exact hb.2)
    pos hdiff
  simpa[digitSumSubgraph] using hr

private lemma zmod_val_add_one_of_lt {k : ℕ} (hk : 2 ≤ k) (x : ZMod k) (hx : x.val < k - 1) :
    (x + 1).val = x.val + 1 := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  rw[ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_sub_one_of_pos {k : ℕ} (hk : 2 ≤ k) (x : ZMod k) (hx : 0 < x.val) :
    (x - 1).val = x.val - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hlt : (x - 1).val < k - 1 := by
    have h1 := ZMod.val_lt (x - 1)
    by_contra hge
    have heq : (x - 1).val = k - 1 := by omega
    have hadd : (x - 1 + 1).val = 0 := by
      have : Fact (1 < k) := ⟨by omega⟩
      rw[ZMod.val_add, ZMod.val_one, heq, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
    have hsub : x - 1 + 1 = x := sub_add_cancel x 1
    rw[hsub] at hadd
    omega
  have hadd := zmod_val_add_one_of_lt hk (x - 1) hlt
  have hsub : x - 1 + 1 = x := sub_add_cancel x 1
  rw[hsub] at hadd
  omega

/-- Transfer one unit of digit value from coordinate `pos + 1` to coordinate `pos`. -/
@[expose]
def transferDigit {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) : KTuple k n :=
  updateCoord (updateCoord a pos (coord a pos + 1)) ⟨pos.1 + 1, hpos⟩
    (coord a ⟨pos.1 + 1, hpos⟩ - 1)

lemma coord_transferDigit_self {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    coord (transferDigit a pos hpos) pos = coord a pos + 1 := by
  have hne : pos ≠ ⟨pos.1 + 1, hpos⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp[transferDigit, hne]

lemma coord_transferDigit_succ {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n) :
    coord (transferDigit a pos hpos) ⟨pos.1 + 1, hpos⟩ = coord a ⟨pos.1 + 1, hpos⟩ - 1 := by
  simp[transferDigit]

lemma coord_transferDigit_of_ne {k n : ℕ} (a : KTuple k n) (pos : Fin n) (hpos : pos.1 + 1 < n)
    {i : Fin n} (hi1 : i ≠ pos) (hi2 : i ≠ ⟨pos.1 + 1, hpos⟩) :
    coord (transferDigit a pos hpos) i = coord a i := by
  simp[transferDigit, hi1, hi2]

lemma digitSum_transferDigit {k n : ℕ} (hk : 2 ≤ k) (a : KTuple k n) (pos : Fin n)
    (hpos : pos.1 + 1 < n) (h1 : (coord a pos).val < k - 1)
    (h2 : 0 < (coord a ⟨pos.1 + 1, hpos⟩).val) :
    digitSum (transferDigit a pos hpos) = digitSum a := by
  let a₁ := updateCoord a pos (coord a pos + 1)
  have hd1 := digitSum_updateCoord a pos (coord a pos + 1)
  rw[zmod_val_add_one_of_lt hk _ h1] at hd1
  have hne : pos ≠ ⟨pos.1 + 1, hpos⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have ha₁_succ : coord a₁ ⟨pos.1 + 1, hpos⟩ = coord a ⟨pos.1 + 1, hpos⟩ := by
    simp[a₁, hne.symm]
  have hd2 := digitSum_updateCoord a₁ ⟨pos.1 + 1, hpos⟩ (coord a ⟨pos.1 + 1, hpos⟩ - 1)
  rw[ha₁_succ, zmod_val_sub_one_of_pos hk _ h2] at hd2
  change digitSum (updateCoord a₁ ⟨pos.1 + 1, hpos⟩ (coord a ⟨pos.1 + 1, hpos⟩ - 1)) = digitSum a
  have hd1' : digitSum a₁ + (coord a pos).val = digitSum a + ((coord a pos).val + 1) := hd1
  omega

/-- Lemma 4.4(i): any edge `a` in $S_k^{r, r+1}(n-1)$ reaches some
edge `a'` of digit sum $r$ in $S_k^{r, r+1}(n-1)$. -/
theorem lemma_S_prelims_i {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (r : ℕ) {a : KTuple k n}
    (ha_lo : r ≤ digitSum a) (ha_hi : digitSum a ≤ r + 1) :
    ∃ a' : KTuple k n, digitSum a' = r ∧
      EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a a' := by
  by_cases hwr : digitSum a = r
  · exact ⟨a, hwr, .refl _ _ a⟩
  · have hwr1 : digitSum a = r + 1 := by omega
    have hex_pos : ∃ pos : Fin n, 0 < (coord a pos).val := by
      by_contra hall
      push Not at hall
      have hsum0 : digitSum a = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨pos, hpos⟩ := hex_pos
    let a' := updateCoord a pos (coord a pos - 1)
    have hwa' : digitSum a' = r := by
      have hd := digitSum_updateCoord a pos (coord a pos - 1)
      rw[zmod_val_sub_one_of_pos hk _ hpos] at hd
      dsimp [a']
      omega
    refine ⟨a', hwa',
      digitSum_differ_one (a := a) (b := a') hn r (r + 1) ⟨ha_lo, ha_hi⟩ (by omega) pos ?_⟩
    intro i hi
    simp only[a', coord_updateCoord, hi, ↓reduceIte]

/-- Lemma 4.4(ii): for $r < n(k-1)$, any edge `b` in
$S_k^{r, r+1}(n-1)$ is reachable from some edge `b'` of digit sum $r + 1$. -/
theorem lemma_S_prelims_ii {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) {r : ℕ}
    (hr : r < n * (k - 1)) {b : KTuple k n} (hb_lo : r ≤ digitSum b) (hb_hi : digitSum b ≤ r + 1) :
    ∃ b' : KTuple k n, digitSum b' = r + 1 ∧
      EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn b' b := by
  by_cases hwr1 : digitSum b = r + 1
  · exact ⟨b, hwr1, .refl _ _ b⟩
  · have hwr : digitSum b = r := by omega
    have hex_lt : ∃ pos : Fin n, (coord b pos).val < k - 1 := by
      by_contra hall
      push Not at hall
      have hge : n * (k - 1) ≤ digitSum b := by
        calc n * (k - 1) = ∑ _i : Fin n, (k - 1) := by simp
          _ ≤ ∑ i : Fin n, (coord b i).val := Finset.sum_le_sum fun i _ ↦ hall i
      omega
    obtain ⟨pos, hpos⟩ := hex_lt
    let b' := updateCoord b pos (coord b pos + 1)
    have hwb' : digitSum b' = r + 1 := by
      have hd := digitSum_updateCoord b pos (coord b pos + 1)
      rw[zmod_val_add_one_of_lt hk _ hpos] at hd
      dsimp [b']
      omega
    refine ⟨b', hwb',
      digitSum_differ_one (a := b') (b := b) hn r (r + 1) (by omega) ⟨hb_lo, hb_hi⟩ pos ?_⟩
    intro i hi
    simp only[b', coord_updateCoord, hi, ↓reduceIte]

/-- Lemma 4.4(iii): if `a` has digit sum $r$, $a_i < k - 1$, and
$a_{i+1} > 0$, there is a directed path in $S_k^{r, r+1}(n-1)$ from `a` to
`transferDigit a pos hpos`. -/
theorem lemma_S_prelims_iii {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (r : ℕ) {a : KTuple k n}
    (hwa : digitSum a = r) (pos : Fin n) (hpos : pos.1 + 1 < n)
    (h1 : (coord a pos).val < k - 1) (h2 : 0 < (coord a ⟨pos.1 + 1, hpos⟩).val) :
    EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a (transferDigit a pos hpos) := by
  let a₁ := updateCoord a pos (coord a pos + 1)
  have hwa₁ : digitSum a₁ = r + 1 := by
    have hd := digitSum_updateCoord a pos (coord a pos + 1)
    rw[zmod_val_add_one_of_lt hk _ h1] at hd
    dsimp [a₁]
    omega
  have hw_tr : digitSum (transferDigit a pos hpos) = r := by
    rw[digitSum_transferDigit hk a pos hpos h1 h2, hwa]
  have hstep1 : EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a a₁ :=
    digitSum_differ_one (a := a) (b := a₁) hn r (r + 1) (by omega) (by omega) pos fun i hi ↦ by
      simp only[a₁, coord_updateCoord, hi, ↓reduceIte]
  have hstep2 :
      EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a₁ (transferDigit a pos hpos) :=
    digitSum_differ_one (a := a₁) (b := transferDigit a pos hpos) hn r (r + 1)
      (by omega) (by omega) ⟨pos.1 + 1, hpos⟩ fun i hi ↦ by
        simp only[transferDigit, a₁, coord_updateCoord, hi, ↓reduceIte]
  have hadj1 :
      (digitSumSubgraph (k := k) hn r (r + 1)).Adj (tupleSrc hn a₁) (tupleDst hn a₁) :=
    (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) a₁).mpr (by omega)
  exact hstep1.trans hadj1 hstep2

/-- Lemma 4.4(iv): if `b` has digit sum $r + 1$, $b_i < k - 1$, and
$b_{i+1} > 0$, there is a directed path in $S_k^{r, r+1}(n-1)$ from `transferDigit b pos hpos`
to `b`. -/
theorem lemma_S_prelims_iv {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (r : ℕ) {b : KTuple k n}
    (hwb : digitSum b = r + 1) (pos : Fin n) (hpos : pos.1 + 1 < n)
    (h1 : (coord b pos).val < k - 1) (h2 : 0 < (coord b ⟨pos.1 + 1, hpos⟩).val) :
    EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn (transferDigit b pos hpos) b := by
  let b₁ := updateCoord b ⟨pos.1 + 1, hpos⟩ (coord b ⟨pos.1 + 1, hpos⟩ - 1)
  have hwb₁ : digitSum b₁ = r := by
    have hd := digitSum_updateCoord b ⟨pos.1 + 1, hpos⟩ (coord b ⟨pos.1 + 1, hpos⟩ - 1)
    rw[zmod_val_sub_one_of_pos hk _ h2] at hd
    dsimp [b₁]
    omega
  have hw_tr : digitSum (transferDigit b pos hpos) = r + 1 := by
    rw[digitSum_transferDigit hk b pos hpos h1 h2, hwb]
  have hstep1 :
      EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn (transferDigit b pos hpos) b₁ := by
    refine digitSum_differ_one (a := transferDigit b pos hpos) (b := b₁) hn r (r + 1)
      (by omega) (by omega) pos fun i hi ↦ ?_
    by_cases hi2 : i = ⟨pos.1 + 1, hpos⟩
    · subst hi2
      simp only[b₁, coord_updateCoord, ↓reduceIte, coord_transferDigit_succ]
    · simp only[b₁, coord_updateCoord, hi2, ↓reduceIte,
        coord_transferDigit_of_ne b pos hpos hi hi2]
  have hstep2 : EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn b₁ b :=
    digitSum_differ_one (a := b₁) (b := b) hn r (r + 1) (by omega) (by omega)
      ⟨pos.1 + 1, hpos⟩ fun i hi ↦ by
        simp only[b₁, coord_updateCoord, hi, ↓reduceIte]
  have hadj1 :
      (digitSumSubgraph (k := k) hn r (r + 1)).Adj (tupleSrc hn b₁) (tupleDst hn b₁) :=
    (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) b₁).mpr (by omega)
  exact hstep1.trans hadj1 hstep2

/-- Lemma 4.4: bundled four-part reachability lemma in
$S_k^{r, r+1}(n-1)$ ($k \ge 2$, $n \ge 2$, $0 \le r < n(k - 1)$). -/
theorem lemma_S_prelims {k n r : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : r < n * (k - 1)) :
    (∀ a : KTuple k n, r ≤ digitSum a → digitSum a ≤ r + 1 →
      ∃ a' : KTuple k n, digitSum a' = r ∧
        EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a a') ∧
    (∀ b : KTuple k n, r ≤ digitSum b → digitSum b ≤ r + 1 →
      ∃ b' : KTuple k n, digitSum b' = r + 1 ∧
        EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn b' b) ∧
    (∀ a : KTuple k n, digitSum a = r →
      ∀ (pos : Fin n) (hpos : pos.1 + 1 < n),
        (coord a pos).val < k - 1 → 0 < (coord a ⟨pos.1 + 1, hpos⟩).val →
        EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn a
          (transferDigit a pos hpos)) ∧
    (∀ b : KTuple k n, digitSum b = r + 1 →
      ∀ (pos : Fin n) (hpos : pos.1 + 1 < n),
        (coord b pos).val < k - 1 → 0 < (coord b ⟨pos.1 + 1, hpos⟩).val →
        EdgeReachable (digitSumSubgraph (k := k) hn r (r + 1)) hn
          (transferDigit b pos hpos) b) :=
  ⟨fun _ ha1 ha2 ↦ lemma_S_prelims_i hk hn r ha1 ha2,
   fun _ hb1 hb2 ↦ lemma_S_prelims_ii hk hn hr hb1 hb2,
   fun _ hwa pos hpos h1 h2 ↦ lemma_S_prelims_iii hk hn r hwa pos hpos h1 h2,
   fun _ hwb pos hpos h1 h2 ↦ lemma_S_prelims_iv hk hn r hwb pos hpos h1 h2⟩

end DigitSumPrelims

section DigitSumCharacterisation

/-- Canonical digit-sum tuple $((k-1)^s, t, 0^{n-s-1}) \in \mathbb{Z}_k^n$ for
$r = s(k - 1) + t$ ($0 \le t < k - 1$). -/
@[expose]
def canonicalDigitSum (k n r : ℕ) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦
    if i.1 < r / (k - 1) then ((k - 1 : ℕ) : ZMod k)
    else if i.1 = r / (k - 1) then ((r % (k - 1) : ℕ) : ZMod k)
    else 0

lemma canonicalDigitSum_def (k n r : ℕ) :
    canonicalDigitSum k n r =
      tupleOfFn fun i : Fin n ↦
        if i.1 < r / (k - 1) then ((k - 1 : ℕ) : ZMod k)
        else if i.1 = r / (k - 1) then ((r % (k - 1) : ℕ) : ZMod k)
        else 0 :=
  rfl

private lemma card_fin_lt (n w : ℕ) (hw : w ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < w).card = w := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < w).card = (Finset.range w).card := by
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      rw[Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw[hbij, Finset.card_range]

lemma digitSum_canonicalDigitSum {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ n * (k - 1)) :
    digitSum (canonicalDigitSum k n r) = r := by
  have : NeZero k := ⟨by omega⟩
  have hkm1 : 0 < k - 1 := by omega
  have hrem_lt : r % (k - 1) < k := lt_trans (Nat.mod_lt r hkm1) (by omega)
  have hkm1_lt : k - 1 < k := by omega
  let q := r / (k - 1)
  have hq_le : q ≤ n := by
    dsimp [q]
    by_contra hgt
    have hmul : n * (k - 1) + (k - 1) ≤ (r / (k - 1)) * (k - 1) := by
      have h1 := Nat.mul_le_mul_right (k - 1) (show n + 1 ≤ r / (k - 1) by omega)
      linarith
    have hdiv := Nat.div_mul_le_self r (k - 1)
    omega
  rcases Nat.eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · have hmul_ge : n * (k - 1) ≤ r := by
      have := Nat.div_mul_le_self r (k - 1)
      dsimp [q] at hq_eq
      rw[hq_eq] at this
      omega
    have hr_eq : r = n * (k - 1) := le_antisymm hr hmul_ge
    rw[digitSum_def]
    calc ∑ i : Fin n, (coord (canonicalDigitSum k n r) i).val
        = ∑ _i : Fin n, (k - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hilt : i.1 < r / (k - 1) := by dsimp [q] at hq_eq; omega
          simp[canonicalDigitSum, hilt, ZMod.val_natCast_of_lt hkm1_lt]
      _ = r := by simp[hr_eq]
  · let idx : Fin n := ⟨q, hq_lt⟩
    rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    have hidx_val : (coord (canonicalDigitSum k n r) idx).val = r % (k - 1) := by
      simp[canonicalDigitSum, idx, q, ZMod.val_natCast_of_lt hrem_lt]
    have herase :
        ∑ i ∈ Finset.univ.erase idx, (coord (canonicalDigitSum k n r) i).val =
          (Finset.univ.filter fun i : Fin n ↦ i.1 < q).card * (k - 1) := by
      have h1 :
          ∑ i ∈ Finset.univ.erase idx, (coord (canonicalDigitSum k n r) i).val =
            ∑ i ∈ Finset.univ.erase idx, (if i.1 < q then k - 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ q := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only[canonicalDigitSum, coord_tupleOfFn, q, hne, ↓reduceIte]
        split_ifs
        · exact ZMod.val_natCast_of_lt hkm1_lt
        · exact ZMod.val_zero
      rw[h1, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase idx).filter (fun i : Fin n ↦ i.1 < q) =
          Finset.univ.filter (fun i : Fin n ↦ i.1 < q) := by
        ext i
        simp only[Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hi ↦ by
          have := congrArg Fin.val hi; dsimp [idx] at this; omega, h⟩⟩
      rw[hfilt, Finset.sum_const, smul_eq_mul]
    rw[hidx_val, herase, card_fin_lt n q hq_le]
    dsimp [q]
    have hdiv := Nat.div_add_mod r (k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv
    omega

lemma digitSumSubgraph_nonempty {k n r s : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hr : r ≤ n * (k - 1)) (hrs : r ≤ s) :
    Nonempty (digitSumSubgraph (k := k) hn r s).verts := by
  let a := canonicalDigitSum k n r
  have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk hr
  have hadj : (digitSumSubgraph (k := k) hn r s).Adj (tupleSrc hn a) (tupleDst hn a) := by
    rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    dsimp [a]
    omega
  exact ⟨⟨tupleSrc hn a, (digitSumSubgraph (k := k) hn r s).head_vert hadj⟩⟩

private lemma canonicalDigitSum_of_no_transfer {k n r : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hr : r ≤ n * (k - 1)) {y : KTuple k n} (hwy : digitSum y = r)
    (hdone : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      ¬((coord y i).val < k - 1 ∧ 0 < (coord y ⟨i.1 + 1, hi⟩).val)) :
    y = canonicalDigitSum k n r := by
  have hkm1_lt : k - 1 < k := by omega
  have hrem_lt : r % (k - 1) < k := lt_trans (Nat.mod_lt r (by omega)) (by omega)
  have hstep_imp : ∀ (m : ℕ) (hm : m + 1 < n),
      (coord y ⟨m, by omega⟩).val < k - 1 → (coord y ⟨m + 1, hm⟩).val = 0 := by
    intro m hm hlt
    have hnot := hdone ⟨m, by omega⟩ hm
    by_contra hnz
    exact hnot ⟨hlt, Nat.pos_of_ne_zero hnz⟩
  have hge_zero : ∀ (a b : ℕ) (hab : a < b) (hb : b < n),
      (coord y ⟨a, by omega⟩).val < k - 1 → (coord y ⟨b, hb⟩).val = 0 := by
    intro a b hab hb ha_lt
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases ha_eq : a = b
      · subst ha_eq; exact hstep_imp a hb ha_lt
      · have hb0 := ih (by omega) (by omega)
        exact hstep_imp b hb (by omega)
  have hlt_km1 : ∀ (a b : ℕ) (hab : a < b) (hb : b < n),
      0 < (coord y ⟨b, hb⟩).val → (coord y ⟨a, by omega⟩).val = k - 1 := by
    intro a b hab hb hb_pos
    have hlt := ZMod.val_lt (coord y ⟨a, by omega⟩)
    by_contra hne
    have hzero := hge_zero a b hab hb (by omega)
    omega
  let q := r / (k - 1)
  have hq_le : q ≤ n := by
    dsimp [q]
    by_contra hgt
    have hmul : n * (k - 1) + (k - 1) ≤ (r / (k - 1)) * (k - 1) := by
      have h1 := Nat.mul_le_mul_right (k - 1) (show n + 1 ≤ r / (k - 1) by omega)
      linarith
    have hdiv := Nat.div_mul_le_self r (k - 1)
    omega
  have hprefix : ∀ (i : Fin n), i.1 < q → (coord y i).val = k - 1 := by
    intro i hi
    by_contra hne
    have hlt := ZMod.val_lt (coord y i)
    have hzero : ∀ j : Fin n, i.1 < j.1 → (coord y j).val = 0 := by
      intro j hij
      have hi_lt : (coord y ⟨i.1, by omega⟩).val < k - 1 := by
        simpa using (show (coord y i).val < k - 1 by omega)
      exact hge_zero i.1 j.1 hij j.2 hi_lt
    have hle_sum : digitSum y ≤ (coord y i).val + i.1 * (k - 1) := by
      calc digitSum y = ∑ j : Fin n, (coord y j).val := rfl
        _ ≤ ∑ j : Fin n, (if j.1 < i.1 then k - 1 else if j = i then (coord y i).val else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hj hji
          · have := ZMod.val_lt (coord y j); omega
          · subst hji; exact le_rfl
          · have hij_ne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
            rw[hzero j (by omega)]
        _ = (coord y i).val +
            ∑ j ∈ Finset.univ.erase i,
              (if j.1 < i.1 then k - 1 else if j = i then (coord y i).val else 0) := by
          rw[← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp
        _ = (coord y i).val +
            ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin n ↦ j.1 < i.1), (k - 1) := by
          congr 1
          have hcongr :
              ∑ j ∈ Finset.univ.erase i,
                (if j.1 < i.1 then k - 1 else if j = i then (coord y i).val else 0) =
              ∑ j ∈ Finset.univ.erase i, (if j.1 < i.1 then k - 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by simp[(Finset.mem_erase.mp hj).1]
          rw[hcongr, ← Finset.sum_filter]
        _ = (coord y i).val + i.1 * (k - 1) := by
          have hfilt : (Finset.univ.erase i).filter (fun j : Fin n ↦ j.1 < i.1) =
              Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by
            ext j
            simp only[Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hji ↦ by
              have := congrArg Fin.val hji; omega, h⟩⟩
          rw[hfilt, Finset.sum_const, smul_eq_mul, card_fin_lt n i.1 (by omega)]
    have hmul : i.1 * (k - 1) + (k - 1) ≤ (r / (k - 1)) * (k - 1) := by
      have h1 := Nat.mul_le_mul_right (k - 1)
        (show i.1 + 1 ≤ r / (k - 1) by dsimp [q] at hi; omega)
      linarith
    have hdiv := Nat.div_mul_le_self r (k - 1)
    omega
  ext i
  simp only[canonicalDigitSum, coord_tupleOfFn]
  split_ifs with hlt heq
  · apply ZMod.val_injective k
    rw[hprefix i hlt, ZMod.val_natCast_of_lt hkm1_lt]
  · have hq_lt : q < n := by have := i.2; omega
    have hsuffix : ∀ j : Fin n, q < j.1 → (coord y j).val = 0 := by
      intro j hj
      by_contra hnz
      have hi_eq := hlt_km1 i.1 j.1 (by omega) j.2 (Nat.pos_of_ne_zero hnz)
      have hge_sum : q * (k - 1) + (k - 1) ≤ digitSum y := by
        calc q * (k - 1) + (k - 1) = (q + 1) * (k - 1) := by ring
          _ = (Finset.univ.filter fun u : Fin n ↦ u.1 < q + 1).card * (k - 1) := by
              rw[card_fin_lt n (q + 1) (by omega)]
          _ = ∑ u : Fin n, (if u.1 < q + 1 then k - 1 else 0) := by
              rw[← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u : Fin n, (coord y u).val := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              split_ifs with hu
              · by_cases huq : u.1 < q
                · rw[hprefix u huq]
                · have hueq : u = i := Fin.ext (by omega)
                  rw[hueq, hi_eq]
              · exact Nat.zero_le _
      have hdiv := Nat.div_add_mod r (k - 1)
      have hrem_bound := Nat.mod_lt r (by omega : 0 < k - 1)
      rw[Nat.mul_comm (k - 1)] at hdiv
      dsimp [q] at hge_sum
      omega
    have hi_eq_idx : i = ⟨q, hq_lt⟩ := Fin.ext heq
    rw[digitSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hwy
    have herase_sum : ∑ j ∈ Finset.univ.erase i, (coord y j).val = q * (k - 1) := by
      have h1 : ∑ j ∈ Finset.univ.erase i, (coord y j).val =
          ∑ j ∈ Finset.univ.erase i, (if j.1 < q then k - 1 else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ q := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by omega))
        split_ifs with hjq
        · exact hprefix j hjq
        · exact hsuffix j (by omega)
      rw[h1, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase i).filter (fun j : Fin n ↦ j.1 < q) =
          Finset.univ.filter (fun j : Fin n ↦ j.1 < q) := by
        ext j
        simp only[Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hji ↦ by
          have := congrArg Fin.val hji; omega, h⟩⟩
      rw[hfilt, Finset.sum_const, smul_eq_mul, card_fin_lt n q hq_le]
    have hdiv := Nat.div_add_mod r (k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv
    apply ZMod.val_injective k
    rw[ZMod.val_natCast_of_lt hrem_lt]
    dsimp [q] at herase_sum
    omega
  · apply ZMod.val_injective k
    rw[ZMod.val_zero]
    by_contra hnz
    have hq_lt : q < n := by have := i.2; omega
    have hle_sum : q * (k - 1) + (k - 1) ≤ digitSum y := by
      calc q * (k - 1) + (k - 1) = (q + 1) * (k - 1) := by ring
        _ = (Finset.univ.filter fun u : Fin n ↦ u.1 < q + 1).card * (k - 1) := by
            rw[card_fin_lt n (q + 1) (by omega)]
        _ = ∑ u : Fin n, (if u.1 < q + 1 then k - 1 else 0) := by
            rw[← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u : Fin n, (coord y u).val := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            split_ifs with hu
            · exact le_of_eq (hlt_km1 u.1 i.1 (by omega) i.2 (Nat.pos_of_ne_zero hnz)).symm
            · exact Nat.zero_le _
    have hdiv := Nat.div_add_mod r (k - 1)
    have hrem_bound := Nat.mod_lt r (by omega : 0 < k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv
    change r / (k - 1) * (k - 1) + (k - 1) ≤ digitSum y at hle_sum
    omega

private lemma reach_canonicalDigitSum_gen {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n) (w : ℕ)
    (hw : w ≤ n * (k - 1))
    (R : KTuple k n → KTuple k n → Prop)
    (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (htr : ∀ x, digitSum x = w → ∀ (p : Fin n) (hp : p.1 + 1 < n),
      (coord x p).val < k - 1 → 0 < (coord x ⟨p.1 + 1, hp⟩).val → R x (transferDigit x p hp))
    {x : KTuple k n} (hwx : digitSum x = w) :
    R x (canonicalDigitSum k n w) := by
  have _ := hn
  have h_sort : ∀ (m : ℕ) (x : KTuple k n), digitSum x = w →
      (∑ i : Fin n, i.1 * (coord x i).val) ≤ m →
      ∃ y : KTuple k n, digitSum y = w ∧
        (∀ (i : Fin n) (hi : i.1 + 1 < n),
          ¬((coord y i).val < k - 1 ∧ 0 < (coord y ⟨i.1 + 1, hi⟩).val)) ∧ R x y := by
    intro m
    induction m with
    | zero =>
      intro x hwx hpot
      refine ⟨x, hwx, fun i hi ⟨_, hpos⟩ ↦ ?_, hrefl x⟩
      let f : Fin n → ℕ := fun j ↦ j.1 * (coord x j).val
      have hle : (i.1 + 1) * (coord x ⟨i.1 + 1, hi⟩).val ≤ ∑ j : Fin n, f j :=
        Finset.single_le_sum (f := f) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨i.1 + 1, hi⟩)
      change (i.1 + 1) * (coord x ⟨i.1 + 1, hi⟩).val ≤ ∑ j : Fin n, j.1 * (coord x j).val at hle
      nlinarith
    | succ m ih =>
      intro x hwx hpot
      by_cases hdone : ∀ (i : Fin n) (hi : i.1 + 1 < n),
          ¬((coord x i).val < k - 1 ∧ 0 < (coord x ⟨i.1 + 1, hi⟩).val)
      · exact ⟨x, hwx, hdone, hrefl x⟩
      · push Not at hdone
        obtain ⟨p, hp, h1, h2⟩ := hdone
        let q : Fin n := ⟨p.1 + 1, hp⟩
        have hq_val : q.1 = p.1 + 1 := rfl
        let x' := transferDigit x p hp
        have hwx' : digitSum x' = w := by rw[digitSum_transferDigit hk x p hp h1 h2, hwx]
        have hstep : R x x' := htr x hwx p hp h1 h2
        have hpq : p ≠ q := by
          intro h; have hv := congrArg Fin.val h; omega
        have hpot_split (z : KTuple k n) :
            (∑ i : Fin n, i.1 * (coord z i).val) =
              p.1 * (coord z p).val +
                (q.1 * (coord z q).val +
                  ∑ i ∈ (Finset.univ.erase p).erase q, i.1 * (coord z i).val) := by
          rw[← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase (Finset.univ.erase p) _
              (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have herase_eq :
            (∑ i ∈ (Finset.univ.erase p).erase q, i.1 * (coord x' i).val) =
              ∑ i ∈ (Finset.univ.erase p).erase q, i.1 * (coord x i).val := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw[Finset.mem_erase, Finset.mem_erase] at hi
          simp[x', coord_transferDigit_of_ne x p hp hi.2.1 hi.1]
        have hx'_p : (coord x' p).val = (coord x p).val + 1 := by
          rw[coord_transferDigit_self, zmod_val_add_one_of_lt hk _ h1]
        have hx'_q : (coord x' q).val = (coord x q).val - 1 := by
          rw[coord_transferDigit_succ, zmod_val_sub_one_of_pos hk _ h2]
        have hpot' : (∑ i : Fin n, i.1 * (coord x' i).val) ≤ m := by
          have s1 := hpot_split x
          have s2 := hpot_split x'
          rw[herase_eq, hx'_p, hx'_q] at s2
          have hq_sub : q.1 * ((coord x q).val - 1) + q.1 = q.1 * (coord x q).val := by
            have hq_pos : 0 < (coord x q).val := h2
            cases hqv : (coord x q).val with
            | zero => omega
            | succ d => simp[Nat.mul_succ]
          nlinarith
        obtain ⟨y, hwy, hy_done, hxy⟩ := ih x' hwx' hpot'
        exact ⟨y, hwy, hy_done, htrans x x' y hstep hxy⟩
  obtain ⟨y, hwy, hy_done, hxy⟩ := h_sort _ x hwx le_rfl
  rw[canonicalDigitSum_of_no_transfer hk hw hwy hy_done] at hxy
  exact hxy

/-- Theorem 4.5(ii): for $n \ge 2$, $k \ge 2$, and
$0 \le r < (k - 1) n$, the consecutive-digit-sum subdigraph $S_k^{r, r+1}(n-1)$ is Eulerian. -/
theorem theorem_S_characteristic_ii {k n r : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hr : r < n * (k - 1)) :
    IsEulerianSubgraph (digitSumSubgraph (k := k) hn r (r + 1)) := by
  rw [isEulerianSubgraph_iff]
  classical
  let S := digitSumSubgraph (k := k) hn r (r + 1)
  refine ⟨digitSumSubgraph_nonempty hk hn (by omega) (by omega),
    lemma_S_balanced (k := k) hn r (r + 1), ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn digitSumQ
    (digitSumQ_cyclicShift (by omega)) (r : ℚ) ((r + 1 : ℕ) : ℚ)
  intro a b ha_lo ha_hi hb_lo hb_hi
  have ha_lo' : r ≤ digitSum a := Nat.cast_le.mp ha_lo
  have ha_hi' : digitSum a ≤ r + 1 := Nat.cast_le.mp ha_hi
  have hb_lo' : r ≤ digitSum b := Nat.cast_le.mp hb_lo
  have hb_hi' : digitSum b ≤ r + 1 := Nat.cast_le.mp hb_hi
  obtain ⟨a', hwa', haa'⟩ := lemma_S_prelims_i hk hn r ha_lo' ha_hi'
  obtain ⟨b', hwb', hbb'⟩ := lemma_S_prelims_ii hk hn hr hb_lo' hb_hi'
  have ha'_adj : S.Adj (tupleSrc hn a') (tupleDst hn a') :=
    (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) a').mpr (by omega)
  have hb'_adj : S.Adj (tupleSrc hn b') (tupleDst hn b') :=
    (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) b').mpr (by omega)
  have hcan0_adj :
      S.Adj (tupleSrc hn (canonicalDigitSum k n r)) (tupleDst hn (canonicalDigitSum k n r)) := by
    rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : r ≤ n * (k - 1))
    omega
  have hcan1_adj :
      S.Adj (tupleSrc hn (canonicalDigitSum k n (r + 1)))
        (tupleDst hn (canonicalDigitSum k n (r + 1))) := by
    rw[digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : r + 1 ≤ n * (k - 1))
    omega
  have ha'_can : EdgeReachable S hn a' (canonicalDigitSum k n r) := by
    refine (reach_canonicalDigitSum_gen hk hn r (by omega)
      (fun x y ↦ digitSum x = r → EdgeReachable S hn x y ∧ digitSum y = r)
      (fun x hx ↦ ⟨.refl S hn x, hx⟩)
      (fun x y z hxy hyz hx ↦ ?_)
      (fun x hwx p hp h1 h2 _ ↦ ⟨lemma_S_prelims_iii hk hn r hwx p hp h1 h2, by
        rw[digitSum_transferDigit hk x p hp h1 h2, hwx]⟩) hwa' hwa').1
    obtain ⟨h1, hyw⟩ := hxy hx
    obtain ⟨h2, hzw⟩ := hyz hyw
    have hy_adj : S.Adj (tupleSrc hn y) (tupleDst hn y) :=
      (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) y).mpr (by omega)
    exact ⟨h1.trans hy_adj h2, hzw⟩
  have hcan_b' : EdgeReachable S hn (canonicalDigitSum k n (r + 1)) b' := by
    refine (reach_canonicalDigitSum_gen hk hn (r + 1) (by omega)
      (fun x y ↦ digitSum x = r + 1 → EdgeReachable S hn y x ∧ digitSum y = r + 1)
      (fun x hx ↦ ⟨.refl S hn x, hx⟩)
      (fun x y z hxy hyz hx ↦ ?_)
      (fun x hwx p hp h1 h2 _ ↦ ⟨lemma_S_prelims_iv hk hn r hwx p hp h1 h2, by
        rw[digitSum_transferDigit hk x p hp h1 h2, hwx]⟩) hwb' hwb').1
    obtain ⟨h1, hyw⟩ := hxy hx
    obtain ⟨h2, hzw⟩ := hyz hyw
    have hy_adj : S.Adj (tupleSrc hn y) (tupleDst hn y) :=
      (digitSumSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1) y).mpr (by omega)
    exact ⟨h2.trans hy_adj h1, hzw⟩
  have hcan_step :
      EdgeReachable S hn (canonicalDigitSum k n r) (canonicalDigitSum k n (r + 1)) := by
    have hw0 := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : r ≤ n * (k - 1))
    have hw1 := digitSum_canonicalDigitSum (k := k) (n := n) hk (by omega : r + 1 ≤ n * (k - 1))
    have hq_lt : r / (k - 1) < n := by
      by_contra hge
      have hmul : n * (k - 1) ≤ (r / (k - 1)) * (k - 1) :=
        Nat.mul_le_mul_right (k - 1) (by omega)
      have hdiv := Nat.div_mul_le_self r (k - 1)
      nlinarith
    refine digitSum_differ_one (a := canonicalDigitSum k n r) (b := canonicalDigitSum k n (r + 1))
      hn r (r + 1) (by omega) (by omega) ⟨r / (k - 1), hq_lt⟩ fun i hi ↦ ?_
    have hne : i.1 ≠ r / (k - 1) := fun h ↦ hi (Fin.ext h)
    have hdiv0 := Nat.div_add_mod r (k - 1)
    have hdiv1 := Nat.div_add_mod (r + 1) (k - 1)
    rw[Nat.mul_comm (k - 1)] at hdiv0 hdiv1
    have hm0 := Nat.mod_lt r (by omega : 0 < k - 1)
    have hm1 := Nat.mod_lt (r + 1) (by omega : 0 < k - 1)
    by_cases hwrap : (r + 1) % (k - 1) = 0
    · have hq1 : (r + 1) / (k - 1) = r / (k - 1) + 1 := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have := Nat.mul_le_mul_right (k - 1) (show (r + 1) / (k - 1) ≤ r / (k - 1) by omega)
          omega
        · have h1 :=
            Nat.mul_le_mul_right (k - 1) (show r / (k - 1) + 2 ≤ (r + 1) / (k - 1) by omega)
          have h2 :
              (r / (k - 1)) * (k - 1) + 2 * (k - 1) ≤ ((r + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum, coord_tupleOfFn, hq1, hwrap, Nat.cast_zero]
      by_cases hilt : i.1 < r / (k - 1)
      · have hilt1 : i.1 < r / (k - 1) + 1 := by omega
        simp[hilt, hilt1]
      · have hilt' : ¬ i.1 < r / (k - 1) + 1 := by omega
        simp[hilt, hilt', hne]
    · have hdiv_eq : (r + 1) / (k - 1) = r / (k - 1) := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show (r + 1) / (k - 1) + 1 ≤ r / (k - 1) by omega)
          have hm' : ((r + 1) / (k - 1)) * (k - 1) + (k - 1) ≤ (r / (k - 1)) * (k - 1) := by
            linarith
          omega
        · have hm := Nat.mul_le_mul_right (k - 1)
            (show r / (k - 1) + 1 ≤ (r + 1) / (k - 1) by omega)
          have hm' : (r / (k - 1)) * (k - 1) + (k - 1) ≤ ((r + 1) / (k - 1)) * (k - 1) := by
            linarith
          omega
      simp only[canonicalDigitSum, coord_tupleOfFn, hdiv_eq, hne, ↓reduceIte]
  exact (((haa'.trans ha'_adj ha'_can).trans hcan0_adj hcan_step).trans hcan1_adj hcan_b').trans
    hb'_adj hbb'


end DigitSumCharacterisation

end Papers.arxiv_2607_22350
