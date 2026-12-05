module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25286.EvenOrderSubgraph
public import Papers.arxiv_2603_25286.OrderTwo

/-!
# Maximal Negative Avoiding Sequences of Even Order and Main Existence Theorem

This module completes Section 7, the Section 4 partition and de Bruijn merge observation, and the
main existence theorem of Mitchell and Wild, *Negative Avoiding Sequences* (`arXiv:2603.25286`)
under standard Lean axioms:

1. **Even-order subgraph $Z_k(n)$**: adjoining the cumulative-sum lifted self-negative circuits
   $\mathbf{a}_x$ (`0 < x < k/2`) to $D^{-1}(W_k(n - 1))$ yields an antinegative Eulerian subgraph
   $Z_k(n)$ of $B_k(n)$ with $(k^{n+1} - \delta^{n+1})/2$ edges for $k \ge 3$ and odd $n \ge 3$.
2. **Main existence theorem and de Bruijn merge**: maximal $\mathcal{NAS}_k(n)$ exist for all
   $k \ge 3$ and $n \ge 2$; every maximal $\mathcal{NAS}_k(n)$ $S$, $-S$, and `selfNegativeSet k n`
   partition $\mathbb{Z}_k^n$, and merging $E_n(S)$, $E_n(-S)$, and $T_k(n - 1)$ yields a $k$-ary
   de Bruijn sequence of span $n$ and period $k^n$.
3. **Concrete example ($k = n = 3$)**: $|D^{-1}(F_3(3))| = 39$, $\mathbf{a}_1 = \{1111\}$,
   $|E(Z_3(3))| = 40$, and a $40$-symbol maximal $\mathcal{NAS}_3(4)$ cycle realizing $Z_3(3)$.
4. **V1 pointwise-shift counterexample ($k = 4, n = 3$)**: for *every* Eulerian $3$-window
   sequence $\mathbf{a}$ of period $8$ in $T_4(2)$, the literal v1 pointwise shifts omit $1111$
   and place both $1113$ and $3331 = -1113$ into the $x = 1$ shift (confirming why v2
   `NAS_combined_260423_w_bbl.tex` uses cumulative sums $\mathbf{b}_x$).

## Main declarations

- `evenOrderEdges`, `evenOrderSubgraph`, `isAntinegative_evenOrderSubgraph`,
  `edgeCount_evenOrderSubgraph`, `isEulerianSubgraph_evenOrderSubgraph`,
  `exists_maximal_NAS_succ_of_odd`, `exists_maximal_NAS_of_even_ge_four`
- `exists_maximal_NAS`, `maximalNAS_partition_univ`, `exists_deBruijnWindowSeq`
- `ncard_preimage_oddOrderEdges_three_three`, `liftedSelfNegEdges_three_three_one`,
  `evenOrderEdges_three_three_eq`, `ncard_evenOrderEdges_three_three`, `exampleList_3_4`,
  `edgeSetOf_example_3_4`, `isMaximalNAS_example_3_4`
- `literalShiftedSeq`, `literalShiftedEdges`, `literalShiftedEdges_four_three_not_partition`,
  `literalShiftedEdges_four_three_contains_neg_pair`,
  `literal_evenOrderSubgraph_four_three_not_isAntinegative`,
  `literal_evenOrderSubgraph_four_three_canonical_not_isAntinegative`

## Source correspondence (`NAS_combined_260423_w_bbl.tex`)

- Abstract & Section 7: `exists_maximal_NAS`.
- Section 4: `maximalNAS_partition_univ`, `exists_deBruijnWindowSeq`.
- Section 7, $Z_k(n)$ and Theorem 7.2 (`\label{theorem:maximal_NAS_neven_kodd}`):
  `evenOrderEdges`, `evenOrderSubgraph`, `isAntinegative_evenOrderSubgraph`,
  `edgeCount_evenOrderSubgraph`, `isEulerianSubgraph_evenOrderSubgraph`,
  `exists_maximal_NAS_succ_of_odd`, `exists_maximal_NAS_of_even_ge_four`.
- Section 7, Example 7.1: `ncard_preimage_oddOrderEdges_three_three`,
  `liftedSelfNegEdges_three_three_one`, `evenOrderEdges_three_three_eq`,
  `ncard_evenOrderEdges_three_three`, `exampleList_3_4`, `edgeSetOf_example_3_4`,
  `isMaximalNAS_example_3_4`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section EvenOrderSubgraphConstruction

/-- The edge label set of `Z_k(n)` in `B_k(n)`, formed by uniting `D⁻¹(F_k(n))` with the
cumulative-sum lifted self-negative circuits `a_x` over `0 < x < k / 2`
(`0 < x.val ∧ 2 * x.val < k`). -/
def evenOrderEdges (k n : ℕ) : Set (Fin (n + 1) → ZMod k) :=
  lempelMap ⁻¹' oddOrderEdges k n ∪
    ⋃ (x : ZMod k) (_ : 0 < x.val ∧ 2 * x.val < k), liftedSelfNegEdges k n x

/-- Definitional unfolding of `evenOrderEdges`. -/
lemma evenOrderEdges_def (k n : ℕ) : evenOrderEdges k n = lempelMap ⁻¹' oddOrderEdges k n ∪
    ⋃ (x : ZMod k) (_ : 0 < x.val ∧ 2 * x.val < k), liftedSelfNegEdges k n x := by rfl

/-- Membership characterization for `evenOrderEdges`. -/
@[simp, grind =]
theorem mem_evenOrderEdges_iff {k n : ℕ} {e : Fin (n + 1) → ZMod k} :
    e ∈ evenOrderEdges k n ↔ e ∈ lempelMap ⁻¹' oddOrderEdges k n ∨
      ∃ x : ZMod k, (0 < x.val ∧ 2 * x.val < k) ∧ e ∈ liftedSelfNegEdges k n x := by
  simp only [evenOrderEdges_def, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- The subgraph `Z_k(n)` of `B_k(n)` induced by `evenOrderEdges k n`. -/
def evenOrderSubgraph (k n : ℕ) : (deBruijnDigraphZMod k n).Subgraph :=
  subgraphOfEdges k n (evenOrderEdges k n)

/-- Definitional unfolding of `evenOrderSubgraph`. -/
lemma evenOrderSubgraph_def (k n : ℕ) :
    evenOrderSubgraph k n = subgraphOfEdges k n (evenOrderEdges k n) := by rfl

/-- For `1 ≤ n`, the edge label set of `evenOrderSubgraph k n` is `evenOrderEdges k n`. -/
@[simp]
theorem edgeSetOf_evenOrderSubgraph {k n : ℕ} (hn : 1 ≤ n) :
    edgeSetOf (evenOrderSubgraph k n) = evenOrderEdges k n := by
  rw [evenOrderSubgraph_def, edgeSetOf_subgraphOfEdges hn]

private lemma windowPred_succ {k d : ℕ} (hd : 1 ≤ d) (S : ℕ → ZMod k) (t : ℕ) :
    windowPred (by omega : 1 ≤ d + 1) S t = window S (d + 1) t := by
  ext r; refine Fin.cases ?_ (fun j ↦ ?_) r
  · rw [show (0 : Fin (d + 1)) = (⟨0, hd⟩ : Fin d).castSucc from rfl,
      ← edgeSrc_apply (windowPred (by omega : 1 ≤ d + 1) S t),
      edgeSrc_windowPred (by omega : 2 ≤ d + 1)]; simp [window_apply]
  · rw [← edgeTgt_apply (windowPred (by omega : 1 ≤ d + 1) S t),
      edgeTgt_windowPred (by omega : 2 ≤ d + 1)]
    simp only [window_apply, Fin.val_succ]; congr 1; omega

private lemma subgraphOfEdges_mono {k m : ℕ} {E₁ E₂ : Set (Fin (m + 1) → ZMod k)} (hsub : E₁ ⊆ E₂) :
    subgraphOfEdges k m E₁ ≤ subgraphOfEdges k m E₂ :=
  ⟨fun _ ⟨e, he, hv⟩ ↦ ⟨e, hsub he, hv⟩,
    fun _ _ ⟨hadj, e, he, hx, hy⟩ ↦ ⟨hadj, e, hsub he, hx, hy⟩⟩

private lemma preimage_oddOrderEdges_subgraph_eq {k m : ℕ} (hm : 1 ≤ m) :
    subgraphOfEdges k (m + 1) (lempelMap ⁻¹' oddOrderEdges k (m + 1)) =
      lempelPreimage (oddOrderSubgraph k m) := by
  rw [subgraphOfEdges_preimage_lempelMap hm, oddOrderSubgraph_def, oddOrderSubgraphOf_def,
    oddOrderEdges_def]

private lemma offset_ne_neg_of_lt_half {k : ℕ} [NeZero k] {x y : ZMod k}
    (hx : 0 < x.val ∧ 2 * x.val < k) (hy : 0 < y.val ∧ 2 * y.val < k) : -x ≠ y := fun hxy ↦ by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hx; omega
  have hneg : (-x).val = k - x.val := by
    rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ False.elim (hx0 h)]
  have := congrArg ZMod.val hxy; have := ZMod.val_lt x; omega

/-- For `3 ≤ k` and odd `n ≥ 3`, `evenOrderSubgraph k n` (`Z_k(n)`) is antinegative in `B_k(n)`. -/
theorem isAntinegative_evenOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    IsAntinegative (evenOrderSubgraph k n) := by
  have : NeZero k := ⟨by omega⟩
  rw [isAntinegative_iff_edgeSetOf (by omega), edgeSetOf_evenOrderSubgraph (by omega)]
  intro e he hne; rw [mem_evenOrderEdges_iff] at he hne
  rcases he with he_pre | ⟨x, hx, hex⟩
  · rcases hne with hne_pre | ⟨y, _, hney⟩
    · have hant := (isAntinegative_iff_edgeSetOf (by omega : 1 ≤ n - 1)).mp
        (isAntinegative_oddOrderSubgraph hk hn3 hodd)
      rw [edgeSetOf_oddOrderSubgraph (by omega), show n - 1 + 1 = n by omega] at hant
      rw [Set.mem_preimage] at he_pre hne_pre; rw [lempelMap_neg] at hne_pre
      exact hant (lempelMap e) he_pre hne_pre
    · have he_lift : e ∈ liftedSelfNegEdges k n (-y) := by
        rw [← neg_image_liftedSelfNegEdges hk (by omega) y]; exact ⟨-e, hney, neg_neg e⟩
      exact Set.disjoint_left.mp
        (disjoint_preimage_oddOrderEdges_liftedSelfNegEdges hk hn3 hodd (-y)) he_pre he_lift
  · have hne_lift : -e ∈ liftedSelfNegEdges k n (-x) := by
      rw [← neg_image_liftedSelfNegEdges hk (by omega) x]; exact ⟨e, hex, rfl⟩
    rcases hne with hne_pre | ⟨y, hy, hney⟩
    · exact Set.disjoint_left.mp
        (disjoint_preimage_oddOrderEdges_liftedSelfNegEdges hk hn3 hodd (-x)) hne_pre hne_lift
    · exact Set.disjoint_left.mp
        (liftedSelfNegEdges_disjoint hk (by omega) (offset_ne_neg_of_lt_half hx hy)) hne_lift hney

private lemma card_offsetFinset {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    #(Finset.univ.filter (fun x : ZMod k ↦ 0 < x.val ∧ 2 * x.val < k)) = (k - 1) / 2 := by
  let I : Finset (ZMod k) := Finset.univ.filter (fun x : ZMod k ↦ 0 < x.val ∧ 2 * x.val < k)
  have himg : I.image ZMod.val = Finset.Icc 1 ((k - 1) / 2) := by
    ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc]
    refine ⟨fun ⟨x, hx, hxm⟩ ↦ by omega, fun hm ↦ ⟨(m : ZMod k), ?_, ?_⟩⟩
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [← Finset.card_image_of_injective I (ZMod.val_injective k), himg, Nat.card_Icc]; omega

private lemma ncard_biUnion_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (S : Finset (ZMod k)) :
    (⋃ x ∈ S, liftedSelfNegEdges k n x).ncard = #S * selfNegPeriod k n := by
  classical
  have : NeZero k := ⟨by omega⟩
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hunion : (⋃ x ∈ insert a S, liftedSelfNegEdges k n x) =
        liftedSelfNegEdges k n a ∪ ⋃ x ∈ S, liftedSelfNegEdges k n x := by ext e; simp
    have hdisj : Disjoint (liftedSelfNegEdges k n a) (⋃ x ∈ S, liftedSelfNegEdges k n x) :=
      Set.disjoint_iUnion₂_right.mpr fun y hy ↦
        liftedSelfNegEdges_disjoint hk hn (fun h ↦ ha (h ▸ hy))
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_liftedSelfNegEdges hk hn a, ih, Finset.card_insert_of_notMem ha, Nat.succ_mul,
      Nat.add_comm]

/-- For `3 ≤ k` and odd `n ≥ 3`, `evenOrderSubgraph k n` has `nasBound k (n + 1)` edges. -/
theorem edgeCount_evenOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    edgeCount (evenOrderSubgraph k n) = nasBound k (n + 1) := by
  have : NeZero k := ⟨by omega⟩
  let I : Finset (ZMod k) := Finset.univ.filter (fun x : ZMod k ↦ 0 < x.val ∧ 2 * x.val < k)
  have hU_eq : (⋃ (x : ZMod k) (_ : 0 < x.val ∧ 2 * x.val < k), liftedSelfNegEdges k n x) =
      ⋃ x ∈ I, liftedSelfNegEdges k n x := by ext e; simp [I]
  have hdisj : Disjoint (lempelMap ⁻¹' oddOrderEdges k n) (⋃ x ∈ I, liftedSelfNegEdges k n x) :=
    Set.disjoint_iUnion₂_right.mpr fun x _ ↦
      disjoint_preimage_oddOrderEdges_liftedSelfNegEdges hk hn3 hodd x
  have hpre_card : (lempelMap ⁻¹' oddOrderEdges k n).ncard =
      (k ^ (n + 1) - k * (if Odd k then 1 else 2 ^ n)) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have h1 : (lempelMap ⁻¹' oddOrderEdges k (m + 1)).ncard =
        edgeCount (subgraphOfEdges k (m + 1) (lempelMap ⁻¹' oddOrderEdges k (m + 1))) := by
      rw [edgeCount_def, edgeSetOf_subgraphOfEdges (by omega)]
    rw [h1, preimage_oddOrderEdges_subgraph_eq (by omega)]
    exact edgeCount_lempelPreimage_oddOrderSubgraph hk hn3 hodd
  rw [edgeCount_def, edgeSetOf_evenOrderSubgraph (by omega), evenOrderEdges_def, hU_eq,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpre_card,
    ncard_biUnion_liftedSelfNegEdges hk (by omega) I, card_offsetFinset hk]; clear hpre_card
  rcases Nat.even_or_odd k with hke | hko
  · rw [selfNegPeriod_of_even hke n, nasBound_of_even hke (n + 1)]
    simp only [Nat.not_odd_iff_even.mpr hke, ↓reduceIte]
    obtain ⟨r, rfl⟩ := even_iff_exists_two_mul.mp hke
    have hpow_le : 2 ^ n ≤ (2 * r) ^ n := Nat.pow_le_pow_left (by omega) n
    have hpow1 : (2 * r) ^ (n + 1) = 2 * (r * (2 * r) ^ n) := by rw [pow_succ']; ring
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have hm2 : 2 * r * 2 ^ n = 2 * (r * 2 ^ n) := by ring
    have hr_le : r * 2 ^ n ≤ r * (2 * r) ^ n := Nat.mul_le_mul_left r hpow_le
    have h2_le : 2 ^ n ≤ r * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    have hdist : r * 2 ^ n = (r - 1) * 2 ^ n + 2 ^ n := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.add_mul, Nat.one_mul]
    rw [show (2 * r - 1) / 2 = r - 1 by omega,
      show (2 * r) ^ (n + 1) - 2 * r * 2 ^ n = 2 * (r * (2 * r) ^ n - r * 2 ^ n) by
        rw [hpow1, hm2]; omega,
      show (2 * r) ^ (n + 1) - 2 ^ (n + 1) = 2 * (r * (2 * r) ^ n - 2 ^ n) by
        rw [hpow1, hpow2]; omega,
      Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    omega
  · rw [selfNegPeriod_of_odd hko n, nasBound_of_odd hko (n + 1)]
    simp only [hko, ↓reduceIte, Nat.mul_one]
    obtain ⟨r, rfl⟩ := hko; obtain ⟨A, hA⟩ := Odd.pow (n := n + 1) ⟨r, rfl⟩
    have hkle := Nat.le_self_pow (by omega : n + 1 ≠ 0) (2 * r + 1); rw [hA] at hkle ⊢; omega

private lemma isBalanced_biUnion_liftedSelfNegEdges {k n : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hn : 2 ≤ n) (S : Finset (ZMod k)) :
    (subgraphOfEdges k n (⋃ x ∈ S, liftedSelfNegEdges k n x)).spanningCoe.IsBalanced := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [show (subgraphOfEdges k n (⋃ x ∈ (∅ : Finset (ZMod k)),
        liftedSelfNegEdges k n x)).spanningCoe = ⊥ by
      ext x y; simp [subgraphOfEdges_adj_iff (by omega : 1 ≤ n)]]
    exact Digraph.isBalanced_bot
  | @insert a S ha ih =>
    have hunion : (⋃ x ∈ insert a S, liftedSelfNegEdges k n x) =
        liftedSelfNegEdges k n a ∪ ⋃ x ∈ S, liftedSelfNegEdges k n x := by ext e; simp
    have hdisj : Disjoint (liftedSelfNegEdges k n a) (⋃ x ∈ S, liftedSelfNegEdges k n x) :=
      Set.disjoint_iUnion₂_right.mpr fun y hy ↦
        liftedSelfNegEdges_disjoint hk hn (fun h ↦ ha (h ▸ hy))
    rw [hunion, spanningCoe_subgraphOfEdges_union]
    exact (isEulerianSubgraph_liftedSelfNegSubgraph hk hn a).1.sup_of_disjoint
      (disjoint_spanningCoe_subgraphOfEdges (by omega) hdisj) ih

/-- For `3 ≤ k` and odd `n ≥ 3`, `evenOrderSubgraph k n` (`Z_k(n)`) is an Eulerian subgraph of
`B_k(n)`. -/
theorem isEulerianSubgraph_evenOrderSubgraph {k n : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    IsEulerianSubgraph (evenOrderSubgraph k n) := by
  classical
  let P := lempelMap ⁻¹' oddOrderEdges k n
  let I : Finset (ZMod k) := Finset.univ.filter (fun x : ZMod k ↦ 0 < x.val ∧ 2 * x.val < k)
  have hU_eq : (⋃ (x : ZMod k) (_ : 0 < x.val ∧ 2 * x.val < k), liftedSelfNegEdges k n x) =
      ⋃ x ∈ I, liftedSelfNegEdges k n x := by ext e; simp [I]
  have hG₀_eul : IsEulerianSubgraph (subgraphOfEdges k n P) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    dsimp only [P]; rw [preimage_oddOrderEdges_subgraph_eq (by omega)]
    exact isEulerianSubgraph_lempelPreimage_oddOrderSubgraph hk hn3 hodd
  have hdisj : Disjoint P (⋃ x ∈ I, liftedSelfNegEdges k n x) :=
    Set.disjoint_iUnion₂_right.mpr fun x _ ↦
      disjoint_preimage_oddOrderEdges_liftedSelfNegEdges hk hn3 hodd x
  have hbal : (evenOrderSubgraph k n).spanningCoe.IsBalanced := by
    rw [evenOrderSubgraph_def, evenOrderEdges_def, hU_eq, spanningCoe_subgraphOfEdges_union]
    exact hG₀_eul.1.sup_of_disjoint (disjoint_spanningCoe_subgraphOfEdges (by omega) hdisj)
      (isBalanced_biUnion_liftedSelfNegEdges hk (by omega) I)
  let G := evenOrderSubgraph k n; let G₀ := subgraphOfEdges k n P
  have hle₀ : G₀ ≤ G := by
    dsimp only [G, G₀]; rw [evenOrderSubgraph_def, evenOrderEdges_def]
    exact subgraphOfEdges_mono Set.subset_union_left
  obtain ⟨⟨r₀, hr₀⟩⟩ := hG₀_eul.2.nonempty; have hr₀G : r₀ ∈ G.verts := hle₀.1 hr₀
  have hreach_root : ∀ v : G.verts, G.coe.toSimpleGraphInclusive.Reachable v ⟨r₀, hr₀G⟩ := by
    rintro ⟨v, hv⟩
    obtain ⟨e, he, hve⟩ : ∃ e ∈ evenOrderEdges k n, edgeSrc e = v ∨ edgeTgt e = v := by
      dsimp only [G] at hv; rwa [evenOrderSubgraph_def] at hv
    rcases mem_evenOrderEdges_iff.mp he with he_pre | ⟨x, hx, hex⟩
    · exact reachable_coe_of_le hle₀ ⟨e, he_pre, hve⟩ hr₀
        (hG₀_eul.2.preconnected ⟨v, e, he_pre, hve⟩ ⟨r₀, hr₀⟩)
    · let Gx := subgraphOfEdges k n (liftedSelfNegEdges k n x)
      have hlex : Gx ≤ G := by
        dsimp only [Gx, G]; rw [evenOrderSubgraph_def]
        exact subgraphOfEdges_mono fun d hd ↦ mem_evenOrderEdges_iff.mpr (.inr ⟨x, hx, hd⟩)
      obtain ⟨w, hwx, hw₀, _⟩ := exists_shared_vert_liftedSelfNegEdges hk (by omega : 2 ≤ n) x
      have hGx_conn := (isEulerianSubgraph_liftedSelfNegSubgraph hk (by omega : 2 ≤ n) x).2
      exact (reachable_coe_of_le hlex ⟨e, hex, hve⟩ hwx
        (hGx_conn.preconnected ⟨v, e, hex, hve⟩ ⟨w, hwx⟩)).trans
        (reachable_coe_of_le hle₀ hw₀ hr₀ (hG₀_eul.2.preconnected ⟨w, hw₀⟩ ⟨r₀, hr₀⟩))
  have : Nonempty G.verts := ⟨⟨r₀, hr₀G⟩⟩
  exact ⟨hbal, SimpleGraph.Connected.mk fun u v ↦ (hreach_root u).trans (hreach_root v).symm⟩

/-- For `3 ≤ k` and odd `n ≥ 3`, there exists a maximal `k`-ary Negative Avoiding Sequence of
even span `n + 1`. -/
theorem exists_maximal_NAS_succ_of_odd {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    ExistsMaximalNAS k (n + 1) := by
  have : NeZero k := ⟨by omega⟩
  have heul := isEulerianSubgraph_evenOrderSubgraph hk hn3 hodd
  have hm_pos : 1 ≤ nasBound k (n + 1) := by
    obtain ⟨⟨_, hv⟩⟩ := heul.2.nonempty; rw [evenOrderSubgraph_def] at hv; obtain ⟨e, he, _⟩ := hv
    rw [← edgeCount_evenOrderSubgraph hk hn3 hodd, edgeCount_def,
      edgeSetOf_evenOrderSubgraph (by omega)]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩
  obtain ⟨S, hnas, _⟩ := exists_isNAS_of_eulerianSubgraph (n := n + 1) (by omega) hm_pos
    (isAntinegative_evenOrderSubgraph hk hn3 hodd) heul (edgeCount_evenOrderSubgraph hk hn3 hodd)
  exact ⟨nasBound k (n + 1), S, hnas, rfl⟩

/-- For `3 ≤ k` and even `n ≥ 4`, there exists a maximal `k`-ary Negative Avoiding Sequence of
span `n`. -/
theorem exists_maximal_NAS_of_even_ge_four {k n : ℕ} (hk : 3 ≤ k) (hn4 : 4 ≤ n)
    (heven : Even n) : ExistsMaximalNAS k n := by
  obtain ⟨q, rfl⟩ := even_iff_exists_two_mul.mp heven
  exact (show 2 * q - 1 + 1 = 2 * q by omega) ▸
    exists_maximal_NAS_succ_of_odd hk (by omega) ⟨q - 1, by omega⟩

end EvenOrderSubgraphConstruction

section MainExistenceAndDeBruijnMerge

/-- Main existence theorem: for every alphabet size `k ≥ 3` and every span `n ≥ 2`, there exists
a maximal `k`-ary Negative Avoiding Sequence of span `n`. -/
theorem exists_maximal_NAS {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) : ExistsMaximalNAS k n := by
  by_cases hn2 : n = 2
  · subst hn2; exact exists_maximal_NAS_two hk
  · rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨q, hq⟩ := even_iff_exists_two_mul.mp heven
      exact exists_maximal_NAS_of_even_ge_four hk (by omega) heven
    · exact exists_maximal_NAS_of_odd hk (by omega) hodd

private lemma two_mul_nasBound_add_selfNeg {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    2 * nasBound k n + (selfNegativeSet k n).ncard = k ^ n := by
  rw [ncard_selfNegativeSet hk n, nasBound_def]
  rcases Nat.even_or_odd k with hke | hko
  · simp only [Nat.not_odd_iff_even.mpr hke, ↓reduceIte]
    obtain ⟨r, rfl⟩ := even_iff_exists_two_mul.mp hke
    have hpow_le : 2 ^ n ≤ (2 * r) ^ n := Nat.pow_le_pow_left (by omega) n
    have hkn : (2 * r) ^ n = 2 * (r * (2 * r) ^ (n - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      ring
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [show (2 * r) ^ n - 2 ^ n = 2 * (r * (2 * r) ^ (n - 1) - 2 ^ (n - 1)) by omega,
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)]; omega
  · simp only [hko, ↓reduceIte]; obtain ⟨A, hA⟩ := hko.pow (n := n)
    have := Nat.one_le_pow n k (by omega); omega

/-- For any maximal `k`-ary Negative Avoiding Sequence `S` (`3 ≤ k`) of span `n` and period `m`,
the `n`-windows of `S`, the `n`-windows of `-S`, and `selfNegativeSet k n` are pairwise disjoint
and partition `Fin n → ZMod k` (so `S` and `-S` together contain all non-self-negative
`n`-tuples). -/
theorem maximalNAS_partition_univ {k n m : ℕ} (hk : 3 ≤ k) {S : ℕ → ZMod k}
    (hmax : IsMaximalNAS k n m S) :
    Disjoint { window S n i | i < m } { window (fun t ↦ -S t) n i | i < m } ∧
      Disjoint { window S n i | i < m } (selfNegativeSet k n) ∧
      Disjoint { window (fun t ↦ -S t) n i | i < m } (selfNegativeSet k n) ∧
      { window S n i | i < m } ∪ { window (fun t ↦ -S t) n i | i < m } ∪
        selfNegativeSet k n = Set.univ ∧
      { window S n i | i < m } ∪ { window (fun t ↦ -S t) n i | i < m } =
        (selfNegativeSet k n)ᶜ := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨hnas, hm_eq⟩ := hmax; have hm_pos : 0 < m := hnas.1.1
  have hn1 : 1 ≤ n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    rw [nasBound_def] at hm_eq; simp only [pow_zero] at hm_eq; split_ifs at hm_eq <;> omega
  let A : Set (Fin n → ZMod k) := { window S n i | i < m }
  let B : Set (Fin n → ZMod k) := { window (fun t ↦ -S t) n i | i < m }
  let SN : Set (Fin n → ZMod k) := selfNegativeSet k n
  have hdAB : Disjoint A B := by
    rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩ ⟨j, _, hj⟩
    rw [window_neg] at hj; exact hnas.2 i j hj.symm
  have hdASN : Disjoint A SN := Set.disjoint_left.mpr fun _ ⟨i, _, hi⟩ hsn ↦
    hnas.2 i i (hi.symm ▸ mem_selfNegativeSet_iff.mp hsn)
  have hdBSN : Disjoint B SN := Set.disjoint_left.mpr fun _ ⟨i, _, hi⟩ hsn ↦
    hnas.neg.2 i i (hi.symm ▸ mem_selfNegativeSet_iff.mp hsn)
  have hcard_seq : ∀ {T : ℕ → ZMod k}, IsWindowSeq k n m T →
      { window T n i | i < m }.ncard = m := fun {T} hwin ↦ by
    have hinj : Set.InjOn (window T n) (Finset.range m) := fun i hi j hj hij ↦
      Nat.ModEq.eq_of_lt_of_lt (hwin.2.2 i j hij)
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    rw [show { window T n i | i < m } = ↑((Finset.range m).image (window T n)) by ext u; simp,
      Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hd_union : Disjoint (A ∪ B) SN := Set.disjoint_union_left.mpr ⟨hdASN, hdBSN⟩
  have hcard_tot : (A ∪ B ∪ SN).ncard = k ^ n := by
    rw [Set.ncard_union_eq hd_union (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdAB (Set.toFinite _) (Set.toFinite _),
      hcard_seq hnas.1, hcard_seq hnas.neg.1, hm_eq, ← Nat.two_mul]
    exact two_mul_nasBound_add_selfNeg hk hn1
  have huniv : A ∪ B ∪ SN = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [hcard_tot, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]) (Set.toFinite _)
  exact ⟨hdAB, hdASN, hdBSN, huniv, Set.ext fun u ↦
    ⟨fun hu hu_sn ↦ Set.disjoint_left.mp hd_union hu hu_sn,
      fun hu ↦ (huniv ▸ Set.mem_univ u : u ∈ A ∪ B ∪ SN).resolve_right hu⟩⟩

/-- Merging a maximal `NAS_k(n)` sequence, its negation, and the self-negative `n`-tuple sequence
yields a `k`-ary de Bruijn window sequence of span `n` and period `k ^ n` containing every
`n`-tuple over `ZMod k` (`3 ≤ k`, `2 ≤ n`). -/
theorem exists_deBruijnWindowSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ∃ S : ℕ → ZMod k,
      IsWindowSeq k n (k ^ n) S ∧ ∀ a : Fin n → ZMod k, ∃ i < k ^ n, window S n i = a := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨m, S₀, hmax⟩ := exists_maximal_NAS hk hn
  let S₁ : ℕ → ZMod k := fun t ↦ -S₀ t
  have hpart := maximalNAS_partition_univ hk hmax
  let E₁ : Set (Fin (d + 1) → ZMod k) := { window S₀ (d + 1) i | i < m }
  let E₂ : Set (Fin (d + 1) → ZMod k) := { window S₁ (d + 1) i | i < m }
  let E₃ : Set (Fin (d + 1) → ZMod k) := selfNegativeSet k (d + 1)
  have hG₁_eq : subgraphOfEdges k d E₁ = edgeGraph k (d + 1) m S₀ := by
    rw [edgeGraph_of_one_le (by omega : 1 ≤ d + 1)]; simp_rw [windowPred_succ hd]; rfl
  have hG₂_eq : subgraphOfEdges k d E₂ = edgeGraph k (d + 1) m S₁ := by
    rw [edgeGraph_of_one_le (by omega : 1 ≤ d + 1)]; simp_rw [windowPred_succ hd]; rfl
  have heul₁ : IsEulerianSubgraph (subgraphOfEdges k d E₁) :=
    hG₁_eq.symm ▸ (eulerianSubgraph_edgeGraph_of_isNAS hn hmax.1).2.1
  have heul₂ : IsEulerianSubgraph (subgraphOfEdges k d E₂) :=
    hG₂_eq.symm ▸ (eulerianSubgraph_edgeGraph_of_isNAS hn hmax.1.neg).2.1
  have heul₃ : IsEulerianSubgraph (subgraphOfEdges k d E₃) :=
    (selfNegSubgraph_def k d) ▸ isEulerianSubgraph_selfNegSubgraph hk hn
  let Gall := subgraphOfEdges k d (E₁ ∪ E₂ ∪ E₃)
  have hbal12 : (subgraphOfEdges k d (E₁ ∪ E₂)).spanningCoe.IsBalanced := by
    rw [spanningCoe_subgraphOfEdges_union]
    exact heul₁.1.sup_of_disjoint (disjoint_spanningCoe_subgraphOfEdges hd hpart.1) heul₂.1
  have hbal_all : Gall.spanningCoe.IsBalanced := by
    dsimp only [Gall]; rw [spanningCoe_subgraphOfEdges_union]
    exact hbal12.sup_of_disjoint (disjoint_spanningCoe_subgraphOfEdges hd
      (Set.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩)) heul₃.1
  have h1_ne_neg1 : (1 : ZMod k) ≠ -1 := fun h1 ↦ by
    have h2 : ((2 : ℕ) : ZMod k) = 0 := by
      have := add_eq_zero_iff_eq_neg.mpr h1; norm_num at this; exact this
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
  let e_pos : Fin (d + 1) → ZMod k := Fin.snoc 0 1
  have he_ab : e_pos ∈ E₁ ∪ E₂ := by
    change e_pos ∈ { window S₀ (d + 1) i | i < m } ∪ { window S₁ (d + 1) i | i < m }
    rw [hpart.2.2.2.2, Set.mem_compl_iff, mem_selfNegativeSet_iff]; intro heq
    have hlast := congrFun heq (Fin.last d)
    simp only [e_pos, Pi.neg_apply, Fin.snoc_last] at hlast; exact h1_ne_neg1 hlast
  have hneg_snoc : -e_pos = Fin.snoc 0 (-1) := by
    ext r; exact Fin.lastCases (by simp [e_pos]) (fun _ ↦ by simp [e_pos]) r
  have hsrc_snoc : ∀ c : ZMod k, edgeSrc (Fin.snoc (0 : Fin d → ZMod k) c) = 0 :=
    fun _ ↦ by ext; simp
  have h0_mem₁₂ : (0 : Fin d → ZMod k) ∈ (subgraphOfEdges k d E₁).verts ∧
      (0 : Fin d → ZMod k) ∈ (subgraphOfEdges k d E₂).verts := by
    rcases he_ab with ⟨i, hi, hwi⟩ | ⟨i, hi, hwi⟩
    · refine ⟨⟨e_pos, ⟨i, hi, hwi⟩, .inl (hsrc_snoc 1)⟩,
        ⟨Fin.snoc 0 (-1), ⟨i, hi, ?_⟩, .inl (hsrc_snoc (-1))⟩⟩
      rw [← hneg_snoc]; simp [S₁, window_neg, hwi]
    · refine ⟨⟨Fin.snoc 0 (-1), ⟨i, hi, ?_⟩, .inl (hsrc_snoc (-1))⟩,
        ⟨e_pos, ⟨i, hi, hwi⟩, .inl (hsrc_snoc 1)⟩⟩
      rw [← hneg_snoc]; simpa [S₁, window_neg] using congrArg Neg.neg hwi
  have h0_mem₃ : (0 : Fin d → ZMod k) ∈ (subgraphOfEdges k d E₃).verts :=
    ⟨0, by simp [E₃, mem_selfNegativeSet_iff], .inl (by ext; rfl)⟩
  have hle₁ : subgraphOfEdges k d E₁ ≤ Gall :=
    subgraphOfEdges_mono (Set.subset_union_left.trans Set.subset_union_left)
  have hle₂ : subgraphOfEdges k d E₂ ≤ Gall :=
    subgraphOfEdges_mono (Set.subset_union_right.trans Set.subset_union_left)
  have hle₃ : subgraphOfEdges k d E₃ ≤ Gall := subgraphOfEdges_mono Set.subset_union_right
  have h0_all : (0 : Fin d → ZMod k) ∈ Gall.verts := hle₃.1 h0_mem₃
  have hreach_all : ∀ v : Gall.verts, Gall.coe.toSimpleGraphInclusive.Reachable v ⟨0, h0_all⟩ := by
    rintro ⟨v, e, (he₁ | he₂) | he₃, hve⟩
    · exact reachable_coe_of_le hle₁ ⟨e, he₁, hve⟩ h0_mem₁₂.1
        (heul₁.2.preconnected ⟨v, e, he₁, hve⟩ ⟨0, h0_mem₁₂.1⟩)
    · exact reachable_coe_of_le hle₂ ⟨e, he₂, hve⟩ h0_mem₁₂.2
        (heul₂.2.preconnected ⟨v, e, he₂, hve⟩ ⟨0, h0_mem₁₂.2⟩)
    · exact reachable_coe_of_le hle₃ ⟨e, he₃, hve⟩ h0_mem₃
        (heul₃.2.preconnected ⟨v, e, he₃, hve⟩ ⟨0, h0_mem₃⟩)
  have : Nonempty Gall.verts := ⟨⟨0, h0_all⟩⟩
  have heul_all : IsEulerianSubgraph Gall :=
    ⟨hbal_all, SimpleGraph.Connected.mk fun u v ↦ (hreach_all u).trans (hreach_all v).symm⟩
  have hcard_all : edgeCount Gall = k ^ (d + 1) := by
    rw [edgeCount_def, edgeSetOf_subgraphOfEdges hd, hpart.2.2.2.1, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨S, hwin, hS_eq⟩ := exists_isWindowSeq_of_eulerianSubgraph hn
    (Nat.one_le_pow (d + 1) k (by omega)) heul_all hcard_all
  refine ⟨S, hwin, fun a ↦ ?_⟩
  have hmem : a ∈ edgeSetOf (edgeGraph k (d + 1) (k ^ (d + 1)) S) := by
    rw [hS_eq, edgeSetOf_subgraphOfEdges hd, hpart.2.2.2.1]; exact Set.mem_univ a
  rw [edgeSetOf_edgeGraph hn] at hmem; obtain ⟨i, hi, hwi⟩ := hmem
  rw [windowPred_succ hd] at hwi; exact ⟨i, hi, hwi⟩

end MainExistenceAndDeBruijnMerge

section ExampleThreeThree

/-- For `k = 3` and `n = 3`, the Lempel preimage `D⁻¹(F_3(3))` contains `39` ternary `4`-tuples. -/
theorem ncard_preimage_oddOrderEdges_three_three :
    (lempelMap ⁻¹' oddOrderEdges 3 3).ncard = 39 := by
  have h1 : (lempelMap ⁻¹' oddOrderEdges 3 3).ncard =
      edgeCount (subgraphOfEdges 3 3 (lempelMap ⁻¹' oddOrderEdges 3 3)) := by
    rw [edgeCount_def, edgeSetOf_subgraphOfEdges (by decide)]
  rw [h1, preimage_oddOrderEdges_subgraph_eq (by decide : 1 ≤ 2),
    edgeCount_lempelPreimage_oddOrderSubgraph (k := 3) (n := 3) (by decide) (by decide)
      (by decide)]; decide

/-- For `k = 3` and `n = 3`, the lifted self-negative circuit at offset `x = 1` consists of the
single constant `4`-tuple `(1, 1, 1, 1)`. -/
theorem liftedSelfNegEdges_three_three_one :
    liftedSelfNegEdges 3 3 (1 : ZMod 3) = {![1, 1, 1, 1]} := by
  rw [liftedSelfNegEdges_of_odd (by decide) (by decide) (by decide) (1 : ZMod 3)]
  congr 1; ext r; fin_cases r <;> rfl

/-- Explicit decomposition `evenOrderEdges 3 3 = D⁻¹(F_3(3)) ∪ {(1, 1, 1, 1)}`. -/
theorem evenOrderEdges_three_three_eq :
    evenOrderEdges 3 3 = lempelMap ⁻¹' oddOrderEdges 3 3 ∪ {![1, 1, 1, 1]} := by
  ext e; rw [mem_evenOrderEdges_iff, Set.mem_union, Set.mem_singleton_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    have hx1 : x = (1 : ZMod 3) := by
      fin_cases x; exacts [absurd hx (by decide), rfl, absurd hx (by decide)]
    subst hx1; rwa [liftedSelfNegEdges_three_three_one, Set.mem_singleton_iff] at he
  · rintro rfl; refine ⟨1, by decide, ?_⟩
    rw [liftedSelfNegEdges_three_three_one, Set.mem_singleton_iff]

/-- The edge label set `evenOrderEdges 3 3` of `Z_3(3)` contains `40` ternary `4`-tuples. -/
theorem ncard_evenOrderEdges_three_three : (evenOrderEdges 3 3).ncard = 40 := by
  rw [← edgeSetOf_evenOrderSubgraph (by decide : 1 ≤ 3), ← edgeCount_def,
    edgeCount_evenOrderSubgraph (by decide) (by decide) (by decide),
    nasBound_of_odd (by decide)]; decide

/-- Explicit length-`40` cycle over `ZMod 3` tracing an Eulerian circuit of `Z_3(3)` and forming a
maximal `NAS_3(4)`. -/
def exampleList_3_4 : List (ZMod 3) :=
  [0, 0, 0, 1, 2, 2, 2, 0, 2, 2, 0, 1, 2, 1, 2, 0, 2, 0, 1, 1,
   2, 2, 0, 0, 1, 1, 1, 1, 2, 1, 1, 2, 0, 1, 0, 0, 1, 0, 1, 2]

/-- Definitional unfolding of `exampleList_3_4`. -/
lemma exampleList_3_4_def : exampleList_3_4 =
    [0, 0, 0, 1, 2, 2, 2, 0, 2, 2, 0, 1, 2, 1, 2, 0, 2, 0, 1, 1,
     2, 2, 0, 0, 1, 1, 1, 1, 2, 1, 1, 2, 0, 1, 0, 0, 1, 0, 1, 2] := by rfl

/-- Length of `exampleList_3_4`. -/
@[simp]
theorem length_exampleList_3_4 : exampleList_3_4.length = 40 := by rfl

private def tuple4Code (e : Fin 4 → ZMod 3) : ℕ :=
  (e 0).val + 3 * ((e 1).val + 3 * ((e 2).val + 3 * (e 3).val))

private lemma tuple4Code_injective : Function.Injective tuple4Code := fun a b hab ↦ by
  have := ZMod.val_lt (a 0); have := ZMod.val_lt (a 1)
  have := ZMod.val_lt (a 2); have := ZMod.val_lt (a 3)
  have := ZMod.val_lt (b 0); have := ZMod.val_lt (b 1)
  have := ZMod.val_lt (b 2); have := ZMod.val_lt (b 3)
  dsimp only [tuple4Code] at hab
  have h0 : a 0 = b 0 := ZMod.val_injective 3 (by omega)
  have h1 : a 1 = b 1 := ZMod.val_injective 3 (by omega)
  have h2 : a 2 = b 2 := ZMod.val_injective 3 (by omega)
  have h3 : a 3 = b 3 := ZMod.val_injective 3 (by omega)
  ext r; fin_cases r; exacts [h0, h1, h2, h3]

private def tuple3Code (u : Fin 3 → ZMod 3) : ℕ := (u 0).val + 3 * ((u 1).val + 3 * (u 2).val)

private lemma mem_circuitEdges_012_iff_code (u : Fin 3 → ZMod 3) :
    u ∈ circuitEdges (![0, 1, 2] : Fin 3 → ZMod 3) ↔
      tuple3Code u = 21 ∨ tuple3Code u = 7 ∨ tuple3Code u = 11 := by
  simp only [mem_circuitEdges_iff_fin (by omega : 0 < 3), funext_iff,
    cycShift_apply_of_pos (by omega : 0 < 3), tuple3Code]; revert u; decide

private lemma exampleList_3_4_checks :
    ((List.finRange 40).map (fun i : Fin 40 ↦
      tuple4Code (listWindowFin exampleList_3_4 (by decide) 4 i))).Nodup ∧
    ((List.finRange 40).all (fun i : Fin 40 ↦
      let e := listWindowFin exampleList_3_4 (by decide) 4 i
      let d := lempelMap e
      decide (twoTimesPseudoWeight d < 9 ∨
        (tuple3Code d = 21 ∨ tuple3Code d = 7 ∨ tuple3Code d = 11) ∨
        tuple4Code e = 40))) = true := by decide

private lemma exampleList_3_4_inj_and_mem :
    (∀ i j : Fin 40, listWindowFin exampleList_3_4 (by decide) 4 i =
        listWindowFin exampleList_3_4 (by decide) 4 j → i = j) ∧
      ∀ i : Fin 40, listWindowFin exampleList_3_4 (by decide) 4 i ∈ evenOrderEdges 3 3 := by
  obtain ⟨hnodup, hall⟩ := exampleList_3_4_checks
  refine ⟨fun i j hij ↦ (List.nodup_map_iff_inj_on (List.nodup_finRange 40)).mp hnodup i
      (List.mem_finRange i) j (List.mem_finRange j) (congrArg tuple4Code hij), fun i ↦ ?_⟩
  have hprop := of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_finRange i))
  rw [evenOrderEdges_three_three_eq, oddOrderEdges_three_three_eq, Set.mem_union,
    Set.mem_preimage, Set.mem_union, mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff,
    mem_circuitEdges_012_iff_code, Set.mem_singleton_iff]
  rcases hprop with hlt | hcirc | h40
  exacts [.inl (.inl hlt), .inl (.inr hcirc), .inr (tuple4Code_injective (by rw [h40]; decide))]

/-- The edge set of `edgeGraph 3 4 40 (listCycleSeq exampleList_3_4)` equals
`evenOrderEdges 3 3`. -/
theorem edgeSetOf_example_3_4 :
    edgeSetOf (edgeGraph 3 4 40 (listCycleSeq exampleList_3_4)) = evenOrderEdges 3 3 := by
  obtain ⟨hinj, hmem⟩ := exampleList_3_4_inj_and_mem
  let f : Fin 40 → (Fin 4 → ZMod 3) := listWindowFin exampleList_3_4 (by decide) 4
  have hlhs : edgeSetOf (edgeGraph 3 4 40 (listCycleSeq exampleList_3_4)) = Set.range f := by
    rw [edgeSetOf_edgeGraph (by decide : 2 ≤ 4)]
    ext e; simp only [f, Set.mem_ofPred_eq, windowPred_succ (by decide : 1 ≤ 3)]
    refine ⟨fun ⟨i, hi, hwi⟩ ↦ ⟨⟨i, hi⟩, ?_⟩, fun ⟨i, hwi⟩ ↦ ⟨i.1, i.2, ?_⟩⟩
    · rw [← hwi, window_listCycleSeq exampleList_3_4 (by decide) 4 i]
      exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hi).symm)
    · rw [← hwi, window_listCycleSeq exampleList_3_4 (by decide) 4 i.1]
      exact (congrArg _ (Fin.ext (Nat.mod_eq_of_lt i.2).symm)).symm
  have hsub : Set.range f ⊆ evenOrderEdges 3 3 := by rintro _ ⟨i, rfl⟩; exact hmem i
  have hcard : (Set.range f).ncard = (evenOrderEdges 3 3).ncard := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_evenOrderEdges_three_three]
  rw [hlhs]; exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]) (Set.toFinite _)

/-- `listCycleSeq exampleList_3_4` is a maximal `3`-ary Negative Avoiding Sequence of span `4`
and period `40`. -/
theorem isMaximalNAS_example_3_4 :
    IsMaximalNAS 3 4 40 (listCycleSeq exampleList_3_4) := by
  obtain ⟨hinj, hmem⟩ := exampleList_3_4_inj_and_mem
  have hant := (isAntinegative_iff_edgeSetOf (by decide : 1 ≤ 3)).mp
    (isAntinegative_evenOrderSubgraph (k := 3) (n := 3) (by decide) (by decide) (by decide))
  rw [edgeSetOf_evenOrderSubgraph (by decide)] at hant
  have hnas : IsNAS 3 4 exampleList_3_4.length (listCycleSeq exampleList_3_4) :=
    (isNAS_listCycleSeq_iff exampleList_3_4 (by decide)).mpr
      ⟨hinj, fun i j hij ↦ hant _ (hmem j) (hij ▸ hmem i)⟩
  exact ⟨hnas, by rw [nasBound_of_odd (by decide)]; decide⟩

end ExampleThreeThree

section PointwiseShiftErratum

/-- Literal pointwise-shifted sequence `i ↦ x + a i` over `ZMod k` (contrasting with the
cumulative-sum Lempel lift `liftedSelfNegSeq`). -/
def literalShiftedSeq {k : ℕ} (a : ℕ → ZMod k) (x : ZMod k) (i : ℕ) : ZMod k := x + a i

/-- Definitional unfolding of `literalShiftedSeq`. -/
lemma literalShiftedSeq_def {k : ℕ} (a : ℕ → ZMod k) (x : ZMod k) (i : ℕ) :
    literalShiftedSeq a x i = x + a i := by rfl

/-- Coordinate evaluation of `literalShiftedSeq`. -/
@[simp, grind =]
theorem literalShiftedSeq_apply {k : ℕ} (a : ℕ → ZMod k) (x : ZMod k) (i : ℕ) :
    literalShiftedSeq a x i = x + a i := by rfl

/-- The set of `(n + 1)`-windows `{ window (literalShiftedSeq a x) (n + 1) i | i < m }` of the
literal pointwise shift `x + a`. -/
def literalShiftedEdges {k : ℕ} (n m : ℕ) (a : ℕ → ZMod k) (x : ZMod k) :
    Set (Fin (n + 1) → ZMod k) :=
  { window (literalShiftedSeq a x) (n + 1) i | i < m }

/-- Definitional unfolding of `literalShiftedEdges`. -/
lemma literalShiftedEdges_def {k : ℕ} (n m : ℕ) (a : ℕ → ZMod k) (x : ZMod k) :
    literalShiftedEdges n m a x =
      { window (literalShiftedSeq a x) (n + 1) i | i < m } := by rfl

/-- Membership characterization for `literalShiftedEdges`. -/
@[simp, grind =]
theorem mem_literalShiftedEdges_iff {k n m : ℕ} {a : ℕ → ZMod k} {x : ZMod k}
    {e : Fin (n + 1) → ZMod k} :
    e ∈ literalShiftedEdges n m a x ↔
      ∃ i < m, window (literalShiftedSeq a x) (n + 1) i = e := by rfl

private lemma setOf_window_eq_selfNegativeSet_four_three {a : ℕ → ZMod 4}
    (hedge : edgeGraph 4 3 8 a = selfNegSubgraph 4 2) :
    { window a 3 i | i < 8 } = selfNegativeSet 4 3 := by
  have heq := congrArg edgeSetOf hedge
  rw [edgeSetOf_edgeGraph (by decide : 2 ≤ 3), edgeSetOf_selfNegSubgraph (by decide : 1 ≤ 2)]
    at heq
  simpa only [windowPred_succ (by decide : 1 ≤ 2)] using heq

private lemma symbol_zero_or_two_of_selfNegCircuit_four_three {a : ℕ → ZMod 4}
    (hwin : IsWindowSeq 4 3 8 a) (hedge : edgeGraph 4 3 8 a = selfNegSubgraph 4 2) (t : ℕ) :
    a t = 0 ∨ a t = 2 := by
  have hmem : window a 3 (t % 8) ∈ selfNegativeSet 4 3 := by
    rw [← setOf_window_eq_selfNegativeSet_four_three hedge]
    exact ⟨t % 8, Nat.mod_lt t (by decide), rfl⟩
  rw [window_mod hwin.2.1 3 t, mem_selfNegativeSet_iff] at hmem
  have h0 := congrFun hmem 0
  simp only [window_apply, Fin.val_zero, Nat.add_zero, Pi.neg_apply] at h0
  exact (by decide : ∀ z : ZMod 4, z = -z → z = 0 ∨ z = 2) (a t) h0

private lemma not_modEq_succ (i m : ℕ) (hm : 2 ≤ m) : ¬ (i ≡ i + 1 [MOD m]) := fun h ↦ by
  have hmod : i % m = (i + 1) % m := h; have := Nat.div_add_mod i m
  by_cases hlt : i % m + 1 < m
  · have : (i + 1) % m = i % m + 1 := by
      rw [show i + 1 = (i % m + 1) + m * (i / m) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt]
    omega
  · have : i % m + 1 = m := by have := Nat.mod_lt i (by omega : 0 < m); omega
    have : (i + 1) % m = 0 := by
      rw [show i + 1 = m * (i / m + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
    omega

/-- For every Eulerian `3`-window sequence `a` of period `8` in `T_4(2)`, `(1, 1, 1, 1)` belongs
to `D⁻¹(selfNegativeSet 4 3)` yet belongs to `literalShiftedEdges 3 8 a x` for no `x : ZMod 4`
(so the literal pointwise shifts do not partition `D⁻¹(a)`). -/
theorem literalShiftedEdges_four_three_not_partition {a : ℕ → ZMod 4}
    (hwin : IsWindowSeq 4 3 8 a) :
    (![1, 1, 1, 1] : Fin 4 → ZMod 4) ∈ lempelMap ⁻¹' selfNegativeSet 4 3 ∧
      ∀ x : ZMod 4, (![1, 1, 1, 1] : Fin 4 → ZMod 4) ∉ literalShiftedEdges 3 8 a x := by
  refine ⟨by rw [Set.mem_preimage, mem_selfNegativeSet_iff]; decide, fun x hx ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := mem_literalShiftedEdges_iff.mp hx
  have hcoord : ∀ r : Fin 4, a (i + r.1) = 1 - x := fun r ↦ by
    have hr := congrFun hi r; simp only [window_apply, literalShiftedSeq_apply] at hr
    rw [show (![1, 1, 1, 1] : Fin 4 → ZMod 4) r = 1 by fin_cases r <;> rfl] at hr
    exact eq_sub_of_add_eq' hr
  have hw_eq : window a 3 i = window a 3 (i + 1) := by
    ext j; fin_cases j
    · simpa using (hcoord 0).trans (hcoord 1).symm
    · simpa [Nat.add_assoc] using (hcoord 1).trans (hcoord 2).symm
    · simpa [Nat.add_assoc] using (hcoord 2).trans (hcoord 3).symm
  exact not_modEq_succ i 8 (by decide) (hwin.2.2 i (i + 1) hw_eq)

/-- For every Eulerian `3`-window sequence `a` of period `8` in `T_4(2)`, the `x = 1` literal
pointwise shift `literalShiftedEdges 3 8 a 1` contains both `(1, 1, 1, 3)` and its negation
`(3, 3, 3, 1) = -(1, 1, 1, 3)`. -/
theorem literalShiftedEdges_four_three_contains_neg_pair {a : ℕ → ZMod 4}
    (hwin : IsWindowSeq 4 3 8 a) (hedge : edgeGraph 4 3 8 a = selfNegSubgraph 4 2) :
    (![1, 1, 1, 3] : Fin 4 → ZMod 4) ∈ literalShiftedEdges 3 8 a 1 ∧
      (![3, 3, 3, 1] : Fin 4 → ZMod 4) ∈ literalShiftedEdges 3 8 a 1 ∧
      (![3, 3, 3, 1] : Fin 4 → ZMod 4) = -![1, 1, 1, 3] := by
  have hset := setOf_window_eq_selfNegativeSet_four_three hedge
  obtain ⟨i₀, hi₀, hw₀⟩ : (![0, 0, 0] : Fin 3 → ZMod 4) ∈ { window a 3 i | i < 8 } := by
    rw [hset, mem_selfNegativeSet_iff]; decide
  have ha0 : a i₀ = 0 := by simpa [window_apply] using congrFun hw₀ 0
  have ha1 : a (i₀ + 1) = 0 := by simpa [window_apply] using congrFun hw₀ 1
  have ha2 : a (i₀ + 2) = 0 := by simpa [window_apply] using congrFun hw₀ 2
  have ha3_ne : a (i₀ + 3) ≠ 0 := fun h0 ↦
    not_modEq_succ i₀ 8 (by decide) (hwin.2.2 i₀ (i₀ + 1) (by
      ext j; fin_cases j <;> simp [window_apply, Nat.add_assoc, ha0, ha1, ha2, h0]))
  have ha3 : a (i₀ + 3) = 2 :=
    (symbol_zero_or_two_of_selfNegCircuit_four_three hwin hedge (i₀ + 3)).resolve_left ha3_ne
  have h1113 : (![1, 1, 1, 3] : Fin 4 → ZMod 4) ∈ literalShiftedEdges 3 8 a 1 :=
    mem_literalShiftedEdges_iff.mpr ⟨i₀, hi₀, by
      ext r; rw [window_apply, literalShiftedSeq_apply]; fin_cases r <;> dsimp only
      exacts [by rw [Nat.add_zero, ha0]; decide, by rw [ha1]; decide,
        by rw [ha2]; decide, by rw [ha3]; decide]⟩
  obtain ⟨i₂, hi₂, hw₂⟩ : (![2, 2, 2] : Fin 3 → ZMod 4) ∈ { window a 3 i | i < 8 } := by
    rw [hset, mem_selfNegativeSet_iff]; decide
  have hb0' : a i₂ = 2 := by simpa [window_apply] using congrFun hw₂ 0
  have hb1 : a (i₂ + 1) = 2 := by simpa [window_apply] using congrFun hw₂ 1
  have hb2 : a (i₂ + 2) = 2 := by simpa [window_apply] using congrFun hw₂ 2
  have hb3_ne : a (i₂ + 3) ≠ 2 := fun h2 ↦
    not_modEq_succ i₂ 8 (by decide) (hwin.2.2 i₂ (i₂ + 1) (by
      ext j; fin_cases j <;> simp [window_apply, Nat.add_assoc, hb0', hb1, hb2, h2]))
  have hb3 : a (i₂ + 3) = 0 :=
    (symbol_zero_or_two_of_selfNegCircuit_four_three hwin hedge (i₂ + 3)).resolve_right hb3_ne
  have h3331 : (![3, 3, 3, 1] : Fin 4 → ZMod 4) ∈ literalShiftedEdges 3 8 a 1 :=
    mem_literalShiftedEdges_iff.mpr ⟨i₂, hi₂, by
      ext r; rw [window_apply, literalShiftedSeq_apply]; fin_cases r <;> dsimp only
      exacts [by rw [Nat.add_zero, hb0']; decide, by rw [hb1]; decide,
        by rw [hb2]; decide, by rw [hb3]; decide]⟩
  exact ⟨h1113, h3331, by decide⟩

/-- For every Eulerian `3`-window sequence `a` of period `8` in `T_4(2)`, the subgraph of `B_4(3)`
formed using the literal pointwise shifts `literalShiftedEdges 3 8 a x` over `0 < x < 2` fails to
be antinegative. -/
theorem literal_evenOrderSubgraph_four_three_not_isAntinegative {a : ℕ → ZMod 4}
    (hwin : IsWindowSeq 4 3 8 a) (hedge : edgeGraph 4 3 8 a = selfNegSubgraph 4 2) :
    ¬ IsAntinegative (subgraphOfEdges 4 3
      (lempelMap ⁻¹' oddOrderEdges 4 3 ∪
        ⋃ (x : ZMod 4) (_ : 0 < x.val ∧ 2 * x.val < 4), literalShiftedEdges 3 8 a x)) := by
  rw [isAntinegative_iff_edgeSetOf (by decide : 1 ≤ 3),
    edgeSetOf_subgraphOfEdges (by decide : 1 ≤ 3)]
  intro hant
  obtain ⟨h1113, h3331, hneg_eq⟩ := literalShiftedEdges_four_three_contains_neg_pair hwin hedge
  have hx1 : 0 < (1 : ZMod 4).val ∧ 2 * (1 : ZMod 4).val < 4 := by decide
  exact hant (![1, 1, 1, 3] : Fin 4 → ZMod 4) (.inr (Set.mem_iUnion₂.mpr ⟨1, hx1, h1113⟩))
    (hneg_eq ▸ .inr (Set.mem_iUnion₂.mpr ⟨1, hx1, h3331⟩))

/-- Unconditional specialization of `literal_evenOrderSubgraph_four_three_not_isAntinegative` to
the canonical Eulerian sequence `selfNegCircuitSeq 4 3` of `T_4(2)`. -/
theorem literal_evenOrderSubgraph_four_three_canonical_not_isAntinegative :
    ¬ IsAntinegative (subgraphOfEdges 4 3
      (lempelMap ⁻¹' oddOrderEdges 4 3 ∪
        ⋃ (x : ZMod 4) (_ : 0 < x.val ∧ 2 * x.val < 4),
          literalShiftedEdges 3 8 (selfNegCircuitSeq 4 3) x)) := by
  have hper8 : selfNegPeriod 4 3 = 8 := by rw [selfNegPeriod_of_even (by decide)]; decide
  exact literal_evenOrderSubgraph_four_three_not_isAntinegative
    (hper8 ▸ isWindowSeq_selfNegCircuitSeq (by decide) (by decide))
    (hper8 ▸ edgeGraph_selfNegCircuitSeq (by decide) (by decide))

end PointwiseShiftErratum

end Papers.arxiv_2603_25286
