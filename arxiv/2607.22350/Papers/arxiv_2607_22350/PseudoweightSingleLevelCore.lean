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
public import Mathlib.Data.List.Cycle

/-!
# Single-Level Pseudoweight Subgraphs of $k$-ary de Bruijn Digraphs

This module formalizes the first part of Section 5 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4), providing the core definitions
and structural lemmas for constant-pseudoweight subdigraphs $P_k^{r,s}(n-1)$:

1. **Pseudoweight subdigraphs $P_k^{r,s}(n-1)$**: Definition 5.1 (`pseudoWeightSubgraph`), degree
   balance (`lemma_P_balanced`, Lemma 2.1(ii)), and the constant-pseudoweight successor rule
   (`lemma_P_successor_rule`, Lemma 5.3).
2. **Necklace equivalence and component invariants**: Definition 1.3 (`necklaceClass`,
   `IsCyclicShiftOf` realized via Mathlib's `Cycle`), `isCyclicShiftOf_of_isEulerian_odd`
   (odd-$k$ Eulerian component invariant), `nonHalfValCount`, and
   `nonHalfValCount_eq_of_isEulerian_even` (even-$k$ non-$\{0, k/2\}$ symbol-count invariant).

## Main declarations

- `pseudoWeightSubgraph`, `lemma_P_balanced`, `lemma_P_successor_rule`
- `necklaceClass`, `IsCyclicShiftOf`, `isCyclicShiftOf_iff_exists_iterate`,
  `isCyclicShiftOf_of_isEulerian_odd`
- `nonHalfValCount`, `nonHalfValCount_eq_of_isEulerian_even`

## Source correspondence

Corresponds to Definition 1.3 (`necklaceClass`, `IsCyclicShiftOf`, realized via Mathlib's
`Cycle`), Definition 5.1, Lemma 2.1(ii), Lemma 5.3, and the shared Eulerian component invariants
for Theorem 5.4 of `arXiv:2607.22350v4` (positive constructions and the
full characterization follow in `PseudoweightPositiveBasic.lean`,
`PseudoweightPositiveDuality.lean`, `PseudoweightSingleLevel.lean`, and
`PseudoweightConstant*.lean`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section PseudoWeightSubgraphDef

/-- Definition 5.1: the pseudoweight subdigraph $P_k^{r,s}(n-1)$ of $B_k(n-1)$ ($n \ge 2$)
consisting of all arcs corresponding to $k$-ary $n$-tuples $\mathbf{a}$ with
$r \le w_p(\mathbf{a}) \le s$. -/
abbrev pseudoWeightSubgraph {k n : ℕ} (hn : 2 ≤ n) (r s : ℚ) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph :=
  weightSubgraph hn pseudoWeight r s

lemma pseudoWeightSubgraph_adj {k n : ℕ} (hn : 2 ≤ n) (r s : ℚ) (u v : KTuple k (n - 1)) :
    (pseudoWeightSubgraph hn r s).Adj u v ↔
      DeBruijnAdj u v ∧
        r ≤ pseudoWeight (edgeTuple hn u v) ∧ pseudoWeight (edgeTuple hn u v) ≤ s := by
  simp only[pseudoWeightSubgraph, weightSubgraph_adj]

lemma pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff {k n : ℕ} (hn : 2 ≤ n) (r s : ℚ)
    (a : KTuple k n) :
    (pseudoWeightSubgraph hn r s).Adj (tupleSrc hn a) (tupleDst hn a) ↔
      r ≤ pseudoWeight a ∧ pseudoWeight a ≤ s := by
  simp only[pseudoWeightSubgraph, weightSubgraph_adj_tupleSrc_tupleDst_iff]

lemma pseudoWeight_stepTuple {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) (y : ZMod k) :
    pseudoWeight (stepTuple a y) + pseudoSymbolWeight k (coord a ⟨0, by omega⟩) =
      pseudoWeight a + pseudoSymbolWeight k y := by
  have hcyc : pseudoWeight (stepTuple a (coord a ⟨0, by omega⟩)) = pseudoWeight a := by
    rw[stepTuple_coord_zero hn, pseudoWeight_cyclicShift hn]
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
  have hw :=
    pseudoWeight_updateCoord (stepTuple a (coord a ⟨0, by omega⟩)) ⟨n - 1, by omega⟩ y
  rw[← hupd, hcyc, coord_stepTuple_last hn] at hw
  exact hw

/-- Lemma 2.1(ii): if $k > 2$, $n \ge 2$, and $n \le r \le s \le n(k-1)$,
then $P_k^{r,s}(n-1)$ is balanced (valid for any `[NeZero k]` and any `r, s : ℚ`). -/
theorem lemma_P_balanced {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (r s : ℚ) :
    (pseudoWeightSubgraph (k := k) hn r s).coe.IsBalanced := by
  have hn1 : 1 ≤ n := by omega
  exact isBalanced_weightSubgraph_of_cyclicShift (k := k) hn pseudoWeight
    (fun a ↦ pseudoWeight_cyclicShift hn1 a) r s

/-- Lemma 5.3: in $P_k^{r,r}(n-1)$ ($k > 2, n \ge 2$), if
$(a_0, a_1, \dots, a_{n-1})$ is an incoming arc to $(a_1, \dots, a_{n-1})$, then
$(a_1, a_2, \dots, a_n)$ is an outgoing arc if and only if $a_n \in \{0, k/2\}$ when $k$ is even
and $a_0 \in \{0, k/2\}$, and $a_n = a_0$ otherwise. -/
theorem lemma_P_successor_rule {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (r : ℚ)
    (a : KTuple k n) (y : ZMod k)
    (ha : (pseudoWeightSubgraph hn r r).Adj (tupleSrc hn a) (tupleDst hn a)) :
    (pseudoWeightSubgraph hn r r).Adj
      (tupleSrc hn (stepTuple a y)) (tupleDst hn (stepTuple a y)) ↔
      if Even k ∧ (coord a ⟨0, by omega⟩ = 0 ∨ (coord a ⟨0, by omega⟩).val = k / 2) then
        y = 0 ∨ y.val = k / 2
      else
        y = coord a ⟨0, by omega⟩ := by
  rw[pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff] at ha ⊢
  have hwr : pseudoWeight a = r := le_antisymm ha.2 ha.1
  have hstep := pseudoWeight_stepTuple (by omega) a y
  have hiff :
      (r ≤ pseudoWeight (stepTuple a y) ∧ pseudoWeight (stepTuple a y) ≤ r) ↔
        pseudoSymbolWeight k y = pseudoSymbolWeight k (coord a ⟨0, by omega⟩) := by
    constructor
    · intro hb
      have hwb : pseudoWeight (stepTuple a y) = r := le_antisymm hb.2 hb.1
      linarith
    · intro hsym
      have hwb : pseudoWeight (stepTuple a y) = r := by linarith
      exact ⟨le_of_eq hwb.symm, le_of_eq hwb⟩
  rw[hiff]
  rcases Nat.even_or_odd k with heven | hodd
  · rw[pseudoSymbolWeight_eq_iff_of_even (by omega) heven]
    split_ifs with hcond
    · constructor
      · rintro (rfl | ⟨hy, _⟩)
        · exact hcond.2
        · exact hy
      · intro hy
        exact .inr ⟨hy, hcond.2⟩
    · have hnot : ¬(coord a ⟨0, by omega⟩ = 0 ∨ (coord a ⟨0, by omega⟩).val = k / 2) :=
        fun h ↦ hcond ⟨heven, h⟩
      constructor
      · rintro (rfl | ⟨_, ha0⟩)
        · rfl
        · exact (hnot ha0).elim
      · intro hy
        exact .inl hy
  · have hnoteven : ¬Even k := Nat.not_even_iff_odd.mpr hodd
    simp only[hnoteven, false_and, ↓reduceIte]
    exact (pseudoSymbolWeight_inj_of_odd (by omega) hodd).eq_iff

end PseudoWeightSubgraphDef

section SingleLevelHelpers

lemma pseudoWeightQ_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (a : KTuple k n) :
    pseudoWeight (cyclicShift a) = pseudoWeight a :=
  (isPermutationAgnostic_pseudoWeight k n).cyclicShift hn a

lemma pseudoWeight_differ_one {k n : ℕ} (hn : 2 ≤ n) (r s : ℚ) {a b : KTuple k n}
    (ha : r ≤ pseudoWeight a ∧ pseudoWeight a ≤ s)
    (hb : r ≤ pseudoWeight b ∧ pseudoWeight b ≤ s)
    (pos : Fin n) (hdiff : ∀ i : Fin n, i ≠ pos → coord a i = coord b i) :
    EdgeReachable (pseudoWeightSubgraph hn r s) hn a b :=
  edgeReachable_of_differ_at_most_one hn pseudoWeight
    (isPermutationAgnostic_pseudoWeight k n) r s ha.1 ha.2 hb.1 hb.2 pos hdiff

lemma pseudoWeightSubgraph_nonempty {k n : ℕ} (hn : 2 ≤ n) {r s : ℚ}
    {a : KTuple k n} (ha_lo : r ≤ pseudoWeight a) (ha_hi : pseudoWeight a ≤ s) :
    Nonempty (pseudoWeightSubgraph (k := k) hn r s).verts := by
  have hadj : (pseudoWeightSubgraph hn r s).Adj (tupleSrc hn a) (tupleDst hn a) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r s a).mpr ⟨ha_lo, ha_hi⟩
  exact ⟨⟨tupleSrc hn a, (pseudoWeightSubgraph hn r s).head_vert hadj⟩⟩

/-- The necklace equivalence class of a $k$-ary $n$-tuple in Mathlib's `Cycle (ZMod k)`. -/
@[expose]
def necklaceClass {k n : ℕ} (a : KTuple k n) : Cycle (ZMod k) :=
  (a.val : Cycle (ZMod k))

/-- Necklace equivalence: `a` and `b` represent the same cyclic-shift class in `Cycle (ZMod k)`. -/
@[expose]
def IsCyclicShiftOf {k n : ℕ} (a b : KTuple k n) : Prop :=
  (a.val : Cycle (ZMod k)) = (b.val : Cycle (ZMod k))

private lemma val_iterate_cyclicShift {k n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : KTuple k n) :
    (cyclicShift^[m] a).val = a.val.rotate m := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · rw [(cyclicShift^[m] a).length_val, List.length_rotate, a.length_val]
  · have hi : i < n := by rwa [(cyclicShift^[m] a).length_val] at hi₁
    rw [val_getElem_eq_coord _ i hi₁, coord_iterate_cyclicShift hn m a, List.getElem_rotate]
    have hlen : a.val.length = n := a.length_val
    have hidx : (i + m) % a.val.length < a.val.length := Nat.mod_lt _ (by omega)
    rw [val_getElem_eq_coord a ((i + m) % a.val.length) hidx]
    congr 1; ext; simp [hlen]

lemma isCyclicShiftOf_iff_exists_iterate {k n : ℕ} (hn : 1 ≤ n) (a b : KTuple k n) :
    IsCyclicShiftOf a b ↔ ∃ m : ℕ, b = cyclicShift^[m] a := by
  rw [IsCyclicShiftOf, Cycle.coe_eq_coe]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, DeBruijnVertex.ext ?_⟩
    rw [val_iterate_cyclicShift hn m a, hm]
  · rintro ⟨m, rfl⟩
    exact ⟨m, (val_iterate_cyclicShift hn m a).symm⟩

lemma IsCyclicShiftOf.refl {k n : ℕ} (a : KTuple k n) : IsCyclicShiftOf a a :=
  rfl

lemma IsCyclicShiftOf.step {k n : ℕ} {a b : KTuple k n} (h : IsCyclicShiftOf a b) :
    IsCyclicShiftOf a (cyclicShift b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcb : cyclicShift b = b := ext_coord fun i ↦ Fin.elim0 i
    rwa [hcb]
  · rw [isCyclicShiftOf_iff_exists_iterate hn] at h ⊢
    obtain ⟨m, rfl⟩ := h
    exact ⟨m + 1, (Function.iterate_succ_apply' cyclicShift m a).symm⟩

lemma IsCyclicShiftOf.symm {k n : ℕ} {a b : KTuple k n} (h : IsCyclicShiftOf a b) :
    IsCyclicShiftOf b a :=
  Eq.symm h

lemma IsCyclicShiftOf.edgeReachable {k n : ℕ} (hn : 2 ≤ n) (r s : ℚ) {a b : KTuple k n}
    (ha_lo : r ≤ pseudoWeight a) (ha_hi : pseudoWeight a ≤ s) (h : IsCyclicShiftOf a b) :
    EdgeReachable (pseudoWeightSubgraph hn r s) hn a b := by
  rw [isCyclicShiftOf_iff_exists_iterate (by omega)] at h
  obtain ⟨m, rfl⟩ := h
  exact edgeReachable_iterate_cyclicShift hn pseudoWeight
    (pseudoWeightQ_cyclicShift (by omega)) r s ha_lo ha_hi m

lemma IsCyclicShiftOf.coord_count {k n : ℕ} (hn : 1 ≤ n) (P : ZMod k → Prop) [DecidablePred P]
    {a b : KTuple k n} (h : IsCyclicShiftOf a b) :
    (Finset.univ.filter fun i : Fin n ↦ P (coord b i)).card =
      (Finset.univ.filter fun i : Fin n ↦ P (coord a i)).card := by
  rw [isCyclicShiftOf_iff_exists_iterate hn] at h
  obtain ⟨m, rfl⟩ := h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw[Function.iterate_succ_apply', ← ih]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
    · intro i hi
      simp only[Finset.mem_filter, Finset.mem_univ, true_and, coord_cyclicShift hn] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      have hsub := congrArg (fun x ↦ (x + (n - 1)) % n) hv
      have h1 : (i₁.1 + 1 + (n - 1)) % n = i₁.1 % n := by
        have : i₁.1 + 1 + (n - 1) = i₁.1 + n := by omega
        rw[this, Nat.add_mod_right]
      have h2 : (i₂.1 + 1 + (n - 1)) % n = i₂.1 % n := by
        have : i₂.1 + 1 + (n - 1) = i₂.1 + n := by omega
        rw[this, Nat.add_mod_right]
      rw[Nat.mod_add_mod, Nat.mod_add_mod, h1, h2, Nat.mod_eq_of_lt i₁.2,
        Nat.mod_eq_of_lt i₂.2] at hsub
      exact Fin.ext hsub
    · intro j hj
      simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let i : Fin n := ⟨(j.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hi_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
        ext; dsimp [i]
        have hsum : j.1 + (n - 1) + 1 = j.1 + n := by omega
        rw[Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      refine ⟨i, ?_, hi_eq⟩
      simp only[Finset.mem_filter, Finset.mem_univ, true_and, coord_cyclicShift hn, hi_eq]
      exact hj

/-- When $k$ is odd ($k \ge 3$), any strongly connected constant-pseudoweight subdigraph
$P_k^{r,r}(n-1)$ has all its edges in a single necklace. -/
lemma isCyclicShiftOf_of_isEulerian_odd {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) (r : ℚ) (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r))
    {a b : KTuple k n} (ha : pseudoWeight a = r) (hb : pseudoWeight b = r) :
    IsCyclicShiftOf a b := by
  classical
  let P := pseudoWeightSubgraph (k := k) hn r r
  obtain ⟨_, _, hsc⟩ := hEul
  have hadj_a : P.Adj (tupleSrc hn a) (tupleDst hn a) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r a).mpr ⟨le_of_eq ha.symm, le_of_eq ha⟩
  have hadj_b : P.Adj (tupleSrc hn b) (tupleDst hn b) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r b).mpr ⟨le_of_eq hb.symm, le_of_eq hb⟩
  have hreach := (hsc
    ⟨tupleDst hn a, P.tail_vert hadj_a⟩ ⟨tupleSrc hn b, P.head_vert hadj_b⟩).tail
      (show P.coe.Adj ⟨tupleSrc hn b, P.head_vert hadj_b⟩ ⟨tupleDst hn b, P.tail_vert hadj_b⟩ from
        hadj_b)
  have hwalk : ∀ {u v : KTuple k (n - 1)} (hu : u ∈ P.verts) (hv : v ∈ P.verts),
      Relation.ReflTransGen P.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ x : KTuple k (n - 1), P.Adj x u → IsCyclicShiftOf a (edgeTuple hn x u) →
      ∃ y : KTuple k (n - 1), P.Adj y v ∧ IsCyclicShiftOf a (edgeTuple hn y v) := by
    intro u v hu hv hrt
    generalize hx : (⟨u, hu⟩ : P.verts) = vx at hrt
    generalize hy : (⟨v, hv⟩ : P.verts) = vy at hrt
    induction hrt generalizing v with
    | refl =>
      intro x hxu hshift
      have huv := congrArg Subtype.val (hx.trans hy.symm)
      dsimp at huv
      subst huv
      exact ⟨x, hxu, hshift⟩
    | @tail w z _ hwz ih =>
      intro x hxu hshift
      have hvz := congrArg Subtype.val hy
      dsimp at hvz
      subst hvz
      obtain ⟨y, hyw, hy_shift⟩ := ih w.2 rfl x hxu hshift
      let e₁ := edgeTuple hn y w.1
      let e₂ := edgeTuple hn w.1 z.1
      have he₁_adj : P.Adj (tupleSrc hn e₁) (tupleDst hn e₁) := by
        simpa[e₁, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1] using hyw
      have he₂_adj : P.Adj (tupleSrc hn e₂) (tupleDst hn e₂) := by
        simpa[e₂, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hwz.1] using hwz
      have hsrc_dst : tupleSrc hn e₂ = tupleDst hn e₁ := by
        rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1]
      have he₂_eq : e₂ = stepTuple e₁ (coord e₂ ⟨n - 1, by omega⟩) :=
        eq_stepTuple_of_tupleSrc_eq_tupleDst hn hsrc_dst
      have hsucc := (lemma_P_successor_rule hk hn r e₁ (coord e₂ ⟨n - 1, by omega⟩) he₁_adj).mp
        (he₂_eq ▸ he₂_adj)
      have hnoteven : ¬Even k := Nat.not_even_iff_odd.mpr hodd
      simp only[hnoteven, false_and, ↓reduceIte] at hsucc
      have hcyc : e₂ = cyclicShift e₁ := by
        rw[he₂_eq, hsucc, stepTuple_coord_zero (by omega)]
      exact ⟨w.1, hwz, by rw[show edgeTuple hn w.1 z.1 = e₂ from rfl, hcyc]; exact hy_shift.step⟩
  obtain ⟨y, hyb, hy_shift⟩ :=
    hwalk (P.tail_vert hadj_a) (P.tail_vert hadj_b) hreach (tupleSrc hn a) hadj_a
      (by rw[edgeTuple_tupleSrc_tupleDst]; exact .refl a)
  let e := edgeTuple hn y (tupleDst hn b)
  have htail : ∀ i : Fin n, 1 ≤ i.1 → coord e i = coord b i := by
    intro i hi1
    have hdst : tupleDst hn e = tupleDst hn b := tupleDst_edgeTuple hn hyb.1
    have hc := congrArg (fun t ↦ coord t ⟨i.1 - 1, by omega⟩) hdst
    simp only[coord_tupleDst] at hc
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
    rwa [hidx] at hc
  have heq_b : e = b := by
    have he_w : pseudoWeight e = r := by
      have hadj : P.Adj (tupleSrc hn e) (tupleDst hn e) := by
        simpa[e, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyb.1] using hyb
      rw[pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff] at hadj
      exact le_antisymm hadj.2 hadj.1
    have h0 : coord e ⟨0, by omega⟩ = coord b ⟨0, by omega⟩ := by
      have hsum_eq : pseudoWeight e = pseudoWeight b := he_w.trans hb.symm
      rw[pseudoWeight_def, pseudoWeight_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hsum_eq
      have her_eq :
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight k (coord e i) =
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight k (coord b i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw[htail i (by omega)]
      rw[her_eq] at hsum_eq
      exact pseudoSymbolWeight_inj_of_odd hk hodd (add_right_cancel hsum_eq)
    ext i
    by_cases hi0 : i.1 = 0
    · exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ h0
    · exact htail i (by omega)
  exact heq_b ▸ hy_shift

/-- Count of occurrences of a symbol `c ∉ {0, k/2}` in a $k$-ary $n$-tuple. -/
@[expose]
def nonHalfValCount {k n : ℕ} (c : ZMod k) (a : KTuple k n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ coord a i = c).card

lemma nonHalfValCount_def {k n : ℕ} (c : ZMod k) (a : KTuple k n) :
    nonHalfValCount c a = (Finset.univ.filter fun i : Fin n ↦ coord a i = c).card :=
  rfl

lemma nonHalfValCount_stepTuple {k n : ℕ} (hn : 2 ≤ n) (c : ZMod k) (hc0 : c ≠ 0)
    (hchalf : c.val ≠ k / 2) (a : KTuple k n) (y : ZMod k)
    (hrule :
      if Even k ∧ (coord a ⟨0, by omega⟩ = 0 ∨ (coord a ⟨0, by omega⟩).val = k / 2) then
        y = 0 ∨ y.val = k / 2
      else
        y = coord a ⟨0, by omega⟩) :
    nonHalfValCount c (stepTuple a y) = nonHalfValCount c a := by
  have hyc : coord (stepTuple a y) ⟨n - 1, by omega⟩ = c ↔ coord a ⟨0, by omega⟩ = c := by
    rw[coord_stepTuple_last (by omega)]
    split_ifs at hrule with hcond
    · constructor
      · rintro rfl
        rcases hrule with hy0 | hyh
        · exact (hc0 hy0).elim
        · exact (hchalf hyh).elim
      · rintro rfl
        rcases hcond.2 with ha0 | hah
        · exact (hc0 ha0).elim
        · exact (hchalf hah).elim
    · rw[hrule]
  rw[nonHalfValCount, nonHalfValCount]
  refine Finset.card_bij
    (fun (i : Fin n) _ ↦ if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    split_ifs with hlt
    · simpa[stepTuple_def, hlt] using hi
    · have hi_eq : i = ⟨n - 1, by omega⟩ := by ext; have := i.2; dsimp; omega
      rw[hi_eq] at hi
      exact hyc.mp hi
  · intro i₁ _ i₂ _ h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
    · ext; have := i₁.2; have := i₂.2; omega
  · intro j hj
    simp only[Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · simp only[Finset.mem_filter, Finset.mem_univ, true_and]
        exact hyc.mpr (hj_eq ▸ hj)
      · simp[show ¬(n - 1 + 1 < n) by omega, hj_eq]
    · let i : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
      have hi_lt : i.1 + 1 < n := by dsimp [i]; have := j.2; omega
      have hi_eq : (⟨i.1 + 1, hi_lt⟩ : Fin n) = j := by ext; dsimp [i]; omega
      refine ⟨i, ?_, by simp[hi_lt, hi_eq]⟩
      simp only[Finset.mem_filter, Finset.mem_univ, true_and]
      have hstep : coord (stepTuple a y) i = coord a j := by
        simp[stepTuple_def, hi_lt, hi_eq]
      rwa [hstep]

/-- When $k$ is even ($k \ge 4$), any strongly connected constant-pseudoweight subdigraph
$P_k^{r,r}(n-1)$ preserves `nonHalfValCount c` for every $c \notin \{0, k/2\}$. -/
lemma nonHalfValCount_eq_of_isEulerian_even {k n : ℕ} [NeZero k] (hk : 4 ≤ k) (heven : Even k)
    (hn : 2 ≤ n) (r : ℚ) (hEul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r))
    (c : ZMod k) (hc0 : c ≠ 0) (hchalf : c.val ≠ k / 2)
    {a b : KTuple k n} (ha : pseudoWeight a = r) (hb : pseudoWeight b = r) :
    nonHalfValCount c a = nonHalfValCount c b := by
  classical
  let P := pseudoWeightSubgraph (k := k) hn r r
  obtain ⟨_, _, hsc⟩ := hEul
  have hadj_a : P.Adj (tupleSrc hn a) (tupleDst hn a) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r a).mpr ⟨le_of_eq ha.symm, le_of_eq ha⟩
  have hadj_b : P.Adj (tupleSrc hn b) (tupleDst hn b) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r b).mpr ⟨le_of_eq hb.symm, le_of_eq hb⟩
  have hreach := (hsc
    ⟨tupleDst hn a, P.tail_vert hadj_a⟩ ⟨tupleSrc hn b, P.head_vert hadj_b⟩).tail
      (show P.coe.Adj ⟨tupleSrc hn b, P.head_vert hadj_b⟩ ⟨tupleDst hn b, P.tail_vert hadj_b⟩ from
        hadj_b)
  have hwalk : ∀ {u v : KTuple k (n - 1)} (hu : u ∈ P.verts) (hv : v ∈ P.verts),
      Relation.ReflTransGen P.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ x : KTuple k (n - 1), P.Adj x u →
        nonHalfValCount c (edgeTuple hn x u) = nonHalfValCount c a →
        ∃ y : KTuple k (n - 1), P.Adj y v ∧
          nonHalfValCount c (edgeTuple hn y v) = nonHalfValCount c a := by
    intro u v hu hv hrt
    generalize hx : (⟨u, hu⟩ : P.verts) = vx at hrt
    generalize hy : (⟨v, hv⟩ : P.verts) = vy at hrt
    induction hrt generalizing v with
    | refl =>
      intro x hxu hcnt
      have huv := congrArg Subtype.val (hx.trans hy.symm)
      dsimp at huv
      subst huv
      exact ⟨x, hxu, hcnt⟩
    | @tail w z _ hwz ih =>
      intro x hxu hcnt
      have hvz := congrArg Subtype.val hy
      dsimp at hvz
      subst hvz
      obtain ⟨y, hyw, hy_cnt⟩ := ih w.2 rfl x hxu hcnt
      let e₁ := edgeTuple hn y w.1
      let e₂ := edgeTuple hn w.1 z.1
      have he₁_adj : P.Adj (tupleSrc hn e₁) (tupleDst hn e₁) := by
        simpa[e₁, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1] using hyw
      have he₂_adj : P.Adj (tupleSrc hn e₂) (tupleDst hn e₂) := by
        simpa[e₂, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hwz.1] using hwz
      have hsrc_dst : tupleSrc hn e₂ = tupleDst hn e₁ := by
        rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyw.1]
      have he₂_eq : e₂ = stepTuple e₁ (coord e₂ ⟨n - 1, by omega⟩) :=
        eq_stepTuple_of_tupleSrc_eq_tupleDst hn hsrc_dst
      have hsucc :=
        (lemma_P_successor_rule (by omega) hn r e₁ (coord e₂ ⟨n - 1, by omega⟩) he₁_adj).mp
          (he₂_eq ▸ he₂_adj)
      have he₂_cnt : nonHalfValCount c e₂ = nonHalfValCount c e₁ := by
        rw[he₂_eq]
        exact nonHalfValCount_stepTuple hn c hc0 hchalf e₁ _ hsucc
      exact ⟨w.1, hwz, by rw[show edgeTuple hn w.1 z.1 = e₂ from rfl, he₂_cnt, hy_cnt]⟩
  obtain ⟨y, hyb, hy_cnt⟩ :=
    hwalk (P.tail_vert hadj_a) (P.tail_vert hadj_b) hreach (tupleSrc hn a) hadj_a
      (by rw[edgeTuple_tupleSrc_tupleDst])
  let e := edgeTuple hn y (tupleDst hn b)
  have htail : ∀ i : Fin n, 1 ≤ i.1 → coord e i = coord b i := by
    intro i hi1
    have hdst : tupleDst hn e = tupleDst hn b := tupleDst_edgeTuple hn hyb.1
    have hc := congrArg (fun t ↦ coord t ⟨i.1 - 1, by omega⟩) hdst
    simp only[coord_tupleDst] at hc
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
    rwa [hidx] at hc
  have hcnt_eb : nonHalfValCount c e = nonHalfValCount c b := by
    have he_w : pseudoWeight e = r := by
      have hadj : P.Adj (tupleSrc hn e) (tupleDst hn e) := by
        simpa[e, tupleSrc_edgeTuple, tupleDst_edgeTuple hn hyb.1] using hyb
      rw[pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff] at hadj
      exact le_antisymm hadj.2 hadj.1
    have hsym0 : pseudoSymbolWeight k (coord e ⟨0, by omega⟩) =
        pseudoSymbolWeight k (coord b ⟨0, by omega⟩) := by
      have hsum_eq : pseudoWeight e = pseudoWeight b := he_w.trans hb.symm
      rw[pseudoWeight_def, pseudoWeight_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hsum_eq
      have her_eq :
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight k (coord e i) =
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight k (coord b i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw[htail i (by omega)]
      rw[her_eq] at hsum_eq
      exact add_right_cancel hsum_eq
    have heq0 : coord e ⟨0, by omega⟩ = c ↔ coord b ⟨0, by omega⟩ = c := by
      have hw_e : pseudoSymbolWeight k (coord e ⟨0, by omega⟩) = pseudoSymbolWeight k c ↔
          coord e ⟨0, by omega⟩ = c := by
        rw[pseudoSymbolWeight_eq_iff_of_even (by omega) heven]
        constructor
        · rintro (h | ⟨_, hc_half⟩)
          · exact h
          · exact (hc_half.elim (fun h0 ↦ hc0 h0) (fun hh ↦ hchalf hh)).elim
        · intro h; exact .inl h
      have hw_b : pseudoSymbolWeight k (coord b ⟨0, by omega⟩) = pseudoSymbolWeight k c ↔
          coord b ⟨0, by omega⟩ = c := by
        rw[pseudoSymbolWeight_eq_iff_of_even (by omega) heven]
        constructor
        · rintro (h | ⟨_, hc_half⟩)
          · exact h
          · exact (hc_half.elim (fun h0 ↦ hc0 h0) (fun hh ↦ hchalf hh)).elim
        · intro h; exact .inl h
      rw[← hw_e, ← hw_b, hsym0]
    rw[nonHalfValCount, nonHalfValCount]
    congr 1
    ext i
    simp only[Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi0 : i.1 = 0
    · exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ heq0
    · rw[htail i (by omega)]
  rw[← hcnt_eb]
  exact hy_cnt.symm

end SingleLevelHelpers

end Papers.arxiv_2607_22350
