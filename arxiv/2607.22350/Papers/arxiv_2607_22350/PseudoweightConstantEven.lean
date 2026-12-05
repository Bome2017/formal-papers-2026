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

public import Papers.arxiv_2607_22350.PseudoweightSingleLevel

/-!
# Single-Level Constant-Pseudoweight Characterization: Even-$k$ Case (Theorem 5.4)

This module proves the even-alphabet case of Theorem 5.4
of Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4),
together with block-tuple coordinate-count and weight helpers used across the constant-pseudoweight
characterization:

- `theorem_P_characteristic_a_even_k`: for even $k \ge 4$, $n \ge 2$, and $r \in \mathbb{N}$
  with $n \le r \le (k - 1)n$, $P_k^{r,r}(n-1)$ is Eulerian if and only if
  $r \in \{n, (k - 1)n, n + 1, (k - 1)n - 1\}$.

## Source correspondence

Corresponds to the even-$k$ case of Theorem 5.4 of
`arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

section BlockCounts

lemma card_filter_lt {n : ℕ} (s : ℕ) (hs : s ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < s).card = s := by
  calc (Finset.univ.filter fun i : Fin n ↦ i.1 < s).card
      = (Finset.range s).card := by
        refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
    _ = s := Finset.card_range s

lemma card_filter_gt {n : ℕ} (s : ℕ) (hs : s < n) :
    (Finset.univ.filter fun i : Fin n ↦ s < i.1).card = n - s - 1 := by
  calc (Finset.univ.filter fun i : Fin n ↦ s < i.1).card
      = (Finset.range (n - s - 1)).card := by
        refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - (s + 1)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := i.2; exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j + s + 1, by omega⟩, by simp⟩
    _ = n - s - 1 := Finset.card_range (n - s - 1)

private lemma card_filter_const_eq {k n : ℕ} (S : Finset (Fin n)) (t : KTuple k n) (a c : ZMod k)
    (h : ∀ i ∈ S, coord t i = a) :
    (S.filter fun i : Fin n ↦ coord t i = c).card = if a = c then S.card else 0 := by
  classical
  split_ifs with hac
  · rw [Finset.filter_true_of_mem fun i hi ↦ (h i hi).trans hac]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hci; exact hac ((h i hi).symm.trans hci)

lemma nonHalfValCount_blockTuple3 {k n : ℕ} (s : ℕ) (hs : s < n) (x y z c : ZMod k) :
    nonHalfValCount c (blockTuple3 (n := n) s x y z) =
      (if x = c then s else 0) + (if y = c then 1 else 0) +
        (if z = c then n - s - 1 else 0) := by
  classical
  rw [nonHalfValCount_def]
  let A := Finset.univ.filter fun i : Fin n ↦ i.1 < s
  let B : Finset (Fin n) := {⟨s, hs⟩}
  let C := Finset.univ.filter fun i : Fin n ↦ s < i.1
  have hsplit : (Finset.univ : Finset (Fin n)) = A ∪ (B ∪ C) := by
    ext i
    simp only [A, B, C, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]
    omega
  have hd1 : Disjoint A (B ∪ C) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hd2 : Disjoint B C := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [B, C, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  rw [card_filter_const_eq A _ x c fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [blockTuple3_def, hi],
    card_filter_const_eq B _ y c fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; simp [blockTuple3_def],
    card_filter_const_eq C _ z c fun i hi ↦ by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [blockTuple3_def, show ¬(i.1 < s) by omega, show i.1 ≠ s by omega]]
  rw [card_filter_lt s (by omega), Finset.card_singleton, card_filter_gt s hs]
  ring

lemma nonHalfValCount_blockTuple4 {k n : ℕ} (s : ℕ) (hs : s + 1 < n)
    (x y w z c : ZMod k) :
    nonHalfValCount c (blockTuple4 (n := n) s x y w z) =
      (if x = c then s else 0) + (if y = c then 1 else 0) +
        (if w = c then 1 else 0) + (if z = c then n - s - 2 else 0) := by
  classical
  rw [nonHalfValCount_def]
  let A := Finset.univ.filter fun i : Fin n ↦ i.1 < s
  let B : Finset (Fin n) := {⟨s, by omega⟩}
  let C : Finset (Fin n) := {⟨s + 1, hs⟩}
  let D := Finset.univ.filter fun i : Fin n ↦ s + 1 < i.1
  have hsplit : (Finset.univ : Finset (Fin n)) = A ∪ (B ∪ (C ∪ D)) := by
    ext i
    simp only [A, B, C, D, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]
    omega
  have hd1 : Disjoint A (B ∪ (C ∪ D)) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [A, B, C, D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
  have hd2 : Disjoint B (C ∪ D) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [B, C, D, Finset.mem_singleton, Fin.ext_iff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2; omega
  have hd3 : Disjoint C D := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [C, D, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd3)]
  rw [card_filter_const_eq A _ x c fun i hi ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [blockTuple4_def, hi],
    card_filter_const_eq B _ y c fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; simp [blockTuple4_def],
    card_filter_const_eq C _ w c fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; simp [blockTuple4_def],
    card_filter_const_eq D _ z c fun i hi ↦ by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [blockTuple4_def, show ¬(i.1 < s) by omega, show i.1 ≠ s by omega,
        show i.1 ≠ s + 1 by omega]]
  rw [card_filter_lt s (by omega), Finset.card_singleton, Finset.card_singleton,
    card_filter_gt (s + 1) hs]
  have hsub : n - (s + 1) - 1 = n - s - 2 := by omega
  rw [hsub]
  ring

lemma not_isCyclicShiftOf_blockTuple4_swap {k n u : ℕ} (hk : 5 ≤ k)
    (hn : 3 ≤ n) (hu2 : 2 ≤ u) (huk : u ≤ k - 2) :
    ¬IsCyclicShiftOf
      (blockTuple4 (n := n) 0 0 (u : ZMod k) 0 1)
      (blockTuple4 (n := n) 0 0 0 (u : ZMod k) 1) := by
  have : Fact (1 < k) := ⟨by omega⟩
  rw [isCyclicShiftOf_iff_exists_iterate (by omega)]
  rintro ⟨d, hd⟩
  have hu_nz : (u : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hu_ne1 : (u : ZMod k) ≠ 1 := by
    intro h1; have := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at this; omega
  have h0 := congrArg (fun t ↦ coord t ⟨0, by omega⟩) hd
  rw [coord_iterate_cyclicShift (by omega)] at h0
  have hb0 : coord (blockTuple4 (n := n) 0 0 0 (u : ZMod k) 1) ⟨0, by omega⟩ = 0 := by
    simp [blockTuple4_def]
  rw [hb0] at h0
  have hidx1 : (0 + d) % n = 1 := by
    by_contra hne1
    have ha_nz :
        coord (blockTuple4 (n := n) 0 0 (u : ZMod k) 0 1)
          ⟨(0 + d) % n, Nat.mod_lt _ (by omega)⟩ ≠ 0 := by
      simp only [blockTuple4_def, coord_tupleOfFn, Nat.not_lt_zero, ↓reduceIte, hne1]
      split_ifs
      · exact hu_nz
      · exact one_ne_zero
    exact ha_nz h0.symm
  have hidx2 : (1 + d) % n = 2 := by
    have hsplit : 1 + d = 1 + (0 + d) := by omega
    rw [hsplit, Nat.add_mod, hidx1, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
  have h1 := congrArg (fun t ↦ coord t ⟨1, by omega⟩) hd
  rw [coord_iterate_cyclicShift (by omega)] at h1
  have hb1 :
      coord (blockTuple4 (n := n) 0 0 0 (u : ZMod k) 1) ⟨1, by omega⟩ = (u : ZMod k) := by
    simp [blockTuple4_def]
  have ha1 :
      coord (blockTuple4 (n := n) 0 0 (u : ZMod k) 0 1)
        ⟨(1 + d) % n, Nat.mod_lt _ (by omega)⟩ = 1 := by
    simp [blockTuple4_def, hidx2]
  rw [hb1, ha1] at h1
  exact hu_ne1 h1

private def NoCyclicThreeOne {n : ℕ} (a : KTuple 4 n) : Prop :=
  ∀ i : Fin n, coord a i = 3 →
    coord a ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ≠ 1

private lemma noCyclicThreeOne_stepTuple {n : ℕ} (hn : 3 ≤ n) (r : ℚ) (a : KTuple 4 n)
    (y : ZMod 4) (ha : (pseudoWeightSubgraph (by omega : 2 ≤ n) r r).Adj
      (tupleSrc (by omega) a) (tupleDst (by omega) a))
    (hy : (pseudoWeightSubgraph (by omega : 2 ≤ n) r r).Adj
      (tupleSrc (by omega) (stepTuple a y)) (tupleDst (by omega) (stepTuple a y)))
    (hno : NoCyclicThreeOne a) :
    NoCyclicThreeOne (stepTuple a y) := by
  have hsucc := (lemma_P_successor_rule (by omega) (by omega : 2 ≤ n) r a y ha).mp hy
  intro i hi3 hnext1
  by_cases hi_last : i.1 = n - 1
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_last
    rw[hi_eq, coord_stepTuple_last (by omega)] at hi3
    have hmod0 : (i.1 + 1) % n = 0 := by rw[hi_last]; simp[show n - 1 + 1 = n by omega]
    have hj_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) =
        ⟨0, by omega⟩ := Fin.ext hmod0
    rw[hj_eq] at hnext1
    simp only[stepTuple_def, coord_tupleOfFn, show 0 + 1 < n by omega, ↓reduceDIte] at hnext1
    split_ifs at hsucc with hcond
    · rcases hsucc with rfl | h2
      · exact absurd hi3 (by decide)
      · rw[hi3] at h2; exact absurd h2 (by decide)
    · rw[hsucc] at hi3
      have h0 := hno ⟨0, by omega⟩ hi3
      have hmod1 : ((0 : ℕ) + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have hidx1 :
          (⟨((0 : ℕ) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨1, by omega⟩ := Fin.ext hmod1
      rw[hidx1] at h0
      exact h0 hnext1
  · have hi_lt : i.1 + 1 < n := by have := i.2; omega
    simp only[stepTuple_def, coord_tupleOfFn, hi_lt, ↓reduceDIte] at hi3
    have hmod_eq : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi_lt
    have hj_eq : (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) =
        ⟨i.1 + 1, hi_lt⟩ := Fin.ext hmod_eq
    rw[hj_eq] at hnext1
    by_cases hi_pen : i.1 + 1 = n - 1
    · have hj_last : (⟨i.1 + 1, hi_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hi_pen
      rw[hj_last, coord_stepTuple_last (by omega)] at hnext1
      split_ifs at hsucc with hcond
      · rcases hsucc with rfl | h2
        · exact absurd hnext1 (by decide)
        · rw[hnext1] at h2; exact absurd h2 (by decide)
      · rw[hsucc] at hnext1
        have hlast := hno ⟨n - 1, by omega⟩ (by
          have heq_idx : (⟨i.1 + 1, hi_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hi_pen
          rwa [heq_idx] at hi3)
        have hmod0 : ((n - 1) + 1) % n = 0 := by simp[show n - 1 + 1 = n by omega]
        have hidx0 :
            (⟨((n - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨0, by omega⟩ := Fin.ext hmod0
        rw[hidx0] at hlast
        exact hlast hnext1
    · have hi2_lt : i.1 + 2 < n := by omega
      simp only[stepTuple_def, coord_tupleOfFn, hi2_lt, ↓reduceDIte] at hnext1
      have hprev := hno ⟨i.1 + 1, hi_lt⟩ hi3
      have hmod2 : ((i.1 + 1) + 1) % n = i.1 + 2 := Nat.mod_eq_of_lt hi2_lt
      have hidx2 :
          (⟨((i.1 + 1) + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) =
            ⟨i.1 + 2, hi2_lt⟩ := Fin.ext hmod2
      rw[hidx2] at hprev
      exact hprev hnext1

private lemma not_isEulerian_four_three_one {n s : ℕ} (hn : 3 ≤ n) (hs1 : 1 ≤ s)
    (hsn : s + 1 < n) :
    let r : ℚ := (n : ℚ) + (s : ℚ) * 2 + 1
    ¬IsEulerianSubgraph (pseudoWeightSubgraph (k := 4) (by omega : 2 ≤ n) r r) := by
  classical
  intro r hEul
  let hn2 : 2 ≤ n := by omega
  let P := pseudoWeightSubgraph (k := 4) hn2 r r
  let a : KTuple 4 n := blockTuple3 (n := n) s 3 2 1
  let b : KTuple 4 n := blockTuple4 (n := n) s 3 1 2 1
  have hw3 : twoPseudoSymbolWeight 4 3 = 6 := by decide
  have hw2 : twoPseudoSymbolWeight 4 2 = 4 := by decide
  have hw1 : twoPseudoSymbolWeight 4 1 = 2 := by decide
  have ha : pseudoWeight a = r := by
    have h2 : twoPseudoWeight a = 2 * (n + s * 2 + 1) := by
      rw [twoPseudoWeight_blockTuple3 s (by omega), hw3, hw2, hw1]
      omega
    have hcast : ((2 * (n + s * 2 + 1) : ℕ) : ℚ) / 2 = r := by dsimp [r]; push_cast; ring
    rw[← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq]
    exact h2
  have hb : pseudoWeight b = r := by
    have h2 : twoPseudoWeight b = 2 * (n + s * 2 + 1) := by
      rw [twoPseudoWeight_blockTuple4 s hsn, hw3, hw1, hw2]
      omega
    have hcast : ((2 * (n + s * 2 + 1) : ℕ) : ℚ) / 2 = r := by dsimp [r]; push_cast; ring
    rw[← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq]
    exact h2
  have hno_a : NoCyclicThreeOne a := by
    intro i hi
    simp only[a, blockTuple3_def, coord_tupleOfFn] at hi
    split_ifs at hi with his hies
    · have hlt : i.1 + 1 < n := by omega
      have hidx :
          (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) =
            ⟨i.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hidx]
      simp only [a, blockTuple3_def, coord_tupleOfFn]
      split_ifs
      · decide
      · decide
      · exact absurd hsn (by omega)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hnot_b : ¬NoCyclicThreeOne b := by
    intro hno
    have hb_s1 : coord b ⟨s - 1, by omega⟩ = 3 := by
      simp[b, blockTuple4_def, show s - 1 < s by omega]
    have h0 := hno ⟨s - 1, by omega⟩ hb_s1
    have hmod : ((s - 1) + 1) % n = s := by
      rw[show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt (by omega)]
    have hidx :
        (⟨((s - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨s, by omega⟩ := Fin.ext hmod
    rw[hidx] at h0
    have hb_s : coord b ⟨s, by omega⟩ = 1 := by simp[b, blockTuple4_def]
    exact h0 hb_s
  obtain ⟨_, _, hsc⟩ := hEul
  have hadj_a : P.Adj (tupleSrc hn2 a) (tupleDst hn2 a) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn2 r r a).mpr ⟨le_of_eq ha.symm, le_of_eq ha⟩
  have hadj_b : P.Adj (tupleSrc hn2 b) (tupleDst hn2 b) :=
    (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn2 r r b).mpr ⟨le_of_eq hb.symm, le_of_eq hb⟩
  have hreach := (hsc
    ⟨tupleDst hn2 a, P.tail_vert hadj_a⟩ ⟨tupleSrc hn2 b, P.head_vert hadj_b⟩).tail
      (show P.coe.Adj ⟨tupleSrc hn2 b, P.head_vert hadj_b⟩ ⟨tupleDst hn2 b, P.tail_vert hadj_b⟩ from
        hadj_b)
  have hwalk : ∀ {u v : KTuple 4 (n - 1)} (hu : u ∈ P.verts) (hv : v ∈ P.verts),
      Relation.ReflTransGen P.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ x : KTuple 4 (n - 1), P.Adj x u → NoCyclicThreeOne (edgeTuple hn2 x u) →
      ∃ y : KTuple 4 (n - 1), P.Adj y v ∧ NoCyclicThreeOne (edgeTuple hn2 y v) := by
    intro u v hu hv hrt
    generalize hx : (⟨u, hu⟩ : P.verts) = vx at hrt
    generalize hy : (⟨v, hv⟩ : P.verts) = vy at hrt
    induction hrt generalizing v with
    | refl =>
      intro x hxu hinv
      have huv := congrArg Subtype.val (hx.trans hy.symm)
      dsimp at huv; subst huv
      exact ⟨x, hxu, hinv⟩
    | @tail w z _ hwz ih =>
      intro x hxu hinv
      have hvz := congrArg Subtype.val hy
      dsimp at hvz; subst hvz
      obtain ⟨y, hyw, hy_inv⟩ := ih w.2 rfl x hxu hinv
      let e₁ := edgeTuple hn2 y w.1
      let e₂ := edgeTuple hn2 w.1 z.1
      have he₁_adj : P.Adj (tupleSrc hn2 e₁) (tupleDst hn2 e₁) := by
        simpa[e₁, tupleSrc_edgeTuple, tupleDst_edgeTuple hn2 hyw.1] using hyw
      have he₂_adj : P.Adj (tupleSrc hn2 e₂) (tupleDst hn2 e₂) := by
        simpa[e₂, tupleSrc_edgeTuple, tupleDst_edgeTuple hn2 hwz.1] using hwz
      have hsrc_dst : tupleSrc hn2 e₂ = tupleDst hn2 e₁ := by
        rw[tupleSrc_edgeTuple, tupleDst_edgeTuple hn2 hyw.1]
      have he₂_eq : e₂ = stepTuple e₁ (coord e₂ ⟨n - 1, by omega⟩) :=
        eq_stepTuple_of_tupleSrc_eq_tupleDst hn2 hsrc_dst
      exact ⟨w.1, hwz, by
        rw[show edgeTuple hn2 w.1 z.1 = e₂ from rfl, he₂_eq]
        exact noCyclicThreeOne_stepTuple hn r e₁ _ he₁_adj (he₂_eq ▸ he₂_adj) hy_inv⟩
  obtain ⟨y, hyb, hy_inv⟩ :=
    hwalk (P.tail_vert hadj_a) (P.tail_vert hadj_b) hreach (tupleSrc hn2 a) hadj_a
      (by rw[edgeTuple_tupleSrc_tupleDst]; exact hno_a)
  let e := edgeTuple hn2 y (tupleDst hn2 b)
  have htail : ∀ i : Fin n, 1 ≤ i.1 → coord e i = coord b i := by
    intro i hi1
    have hdst : tupleDst hn2 e = tupleDst hn2 b := tupleDst_edgeTuple hn2 hyb.1
    have hc := congrArg (fun t ↦ coord t ⟨i.1 - 1, by omega⟩) hdst
    simp only[coord_tupleDst] at hc
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
    rwa [hidx] at hc
  have he0 : coord e ⟨0, by omega⟩ = 3 := by
    have he_w : pseudoWeight e = r := by
      have hadj : P.Adj (tupleSrc hn2 e) (tupleDst hn2 e) := by
        simpa[e, tupleSrc_edgeTuple, tupleDst_edgeTuple hn2 hyb.1] using hyb
      rw[pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff] at hadj
      exact le_antisymm hadj.2 hadj.1
    have hsum_eq : pseudoWeight e = pseudoWeight b := he_w.trans hb.symm
    rw[pseudoWeight_def, pseudoWeight_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hsum_eq
    have her_eq :
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight 4 (coord e i) =
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), pseudoSymbolWeight 4 (coord b i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw[htail i (by omega)]
    rw[her_eq] at hsum_eq
    have hsym0 := add_right_cancel hsum_eq
    have hb0 : coord b ⟨0, by omega⟩ = 3 := by simp[b, blockTuple4_def, show 0 < s by omega]
    rw[hb0] at hsym0
    have hsw : pseudoSymbolWeight 4 (coord e ⟨0, by omega⟩) = (3 : ℚ) := by
      have hb3 : pseudoSymbolWeight 4 (3 : ZMod 4) = 3 := by
        have h30 : (3 : ZMod 4) ≠ 0 := by decide
        have hv : (3 : ZMod 4).val = 3 := by decide
        rw [pseudoSymbolWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h30), hv]
        norm_num
      exact hsym0.trans hb3
    have h2 : twoPseudoSymbolWeight 4 (coord e ⟨0, by omega⟩) = 6 := by
      have hq := two_mul_pseudoSymbolWeight 4 (coord e ⟨0, by omega⟩)
      rw [hsw] at hq
      exact Nat.cast_injective (R := ℚ) (by push_cast; linarith)
    rw [twoPseudoSymbolWeight_def] at h2
    split_ifs at h2 with h0
    · omega
    · apply ZMod.val_injective 4
      have hv3 : (3 : ZMod 4).val = 3 := by decide
      omega
  have heq_eb : e = b := by
    ext i
    by_cases hi0 : i.1 = 0
    · have hb0 : coord b ⟨0, by omega⟩ = 3 := by simp[b, blockTuple4_def, show 0 < s by omega]
      exact (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ (he0.trans hb0.symm)
    · exact htail i (by omega)
  exact hnot_b (heq_eb ▸ hy_inv)

lemma natCast_ne_natCast_zmod {k a b : ℕ} (ha : a < k) (hb : b < k)
    (hab : a ≠ b) : (a : ZMod k) ≠ (b : ZMod k) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact hab this

private lemma zmod_natCast_ne_zero {k a : ℕ} [NeZero k] (ha1 : 1 ≤ a) (hak : a < k) :
    (a : ZMod k) ≠ 0 := by
  simpa using natCast_ne_natCast_zmod hak (NeZero.pos k) (by omega)

private lemma zmod_natCast_ne_one {k a : ℕ} (hk : 2 ≤ k) (ha1 : a ≠ 1) (hak : a < k) :
    (a : ZMod k) ≠ 1 := by
  simpa using natCast_ne_natCast_zmod hak hk ha1

lemma pseudoWeight_blockTuple3_1 {k n s u t : ℕ} (hk : 3 ≤ k)
    (hs : s < n) (hu1 : 1 ≤ u) (huk : u < k) (ht : t = 2 * n + 2 * (s * (k - 2)) + 2 * u - 2) :
    pseudoWeight (blockTuple3 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 1) =
      (t : ℚ) / 2 := by
  rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple3 s hs,
    twoPseudoSymbolWeight_natCast hk (k - 1) (by omega) (by omega),
    twoPseudoSymbolWeight_natCast hk u hu1 huk, twoPseudoSymbolWeight_one hk]
  have hmul : s * (2 * (k - 1)) = 2 * (s * (k - 2)) + 2 * s := by
    have hkm : k - 1 = (k - 2) + 1 := by omega
    rw [hkm]; ring
  omega

lemma pseudoWeight_blockTuple4_1 {k n s x y w t : ℕ} (hk : 3 ≤ k)
    (hs : s + 1 < n) (hx1 : 1 ≤ x) (hxk : x < k) (hy1 : 1 ≤ y) (hyk : y < k)
    (hw1 : 1 ≤ w) (hwk : w < k)
    (ht : t = 2 * n + 2 * (s * (x - 1)) + 2 * y + 2 * w - 4) :
    pseudoWeight (blockTuple4 (n := n) s (x : ZMod k) (y : ZMod k) (w : ZMod k) 1) =
      (t : ℚ) / 2 := by
  rw [pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple4 s hs,
    twoPseudoSymbolWeight_natCast hk x hx1 hxk, twoPseudoSymbolWeight_natCast hk y hy1 hyk,
    twoPseudoSymbolWeight_natCast hk w hw1 hwk, twoPseudoSymbolWeight_one hk]
  have hmul : s * (2 * x) = 2 * (s * (x - 1)) + 2 * s := by
    have hx_eq : x = (x - 1) + 1 := by omega
    conv_lhs => rw [hx_eq]
    ring
  omega

end BlockCounts

section Theorem5_1Even

/-- Theorem 5.4 (`\label{theorem:P_characteristic_a}`, even $k$): for even $k \ge 4$, $n \ge 2$,
and integer $r$ with $n \le r \le (k - 1)n$, $P_k^{r,r}(n-1)$ is Eulerian if and only if
$r \in \{n, (k - 1)n, n + 1, (k - 1)n - 1\}$. -/
theorem theorem_P_characteristic_a_even_k {k n r : ℕ} [NeZero k] (hk : 4 ≤ k) (heven : Even k)
    (hn : 2 ≤ n) (hr_lo : n ≤ r) (hr_hi : r ≤ (k - 1) * n) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r r) ↔
      r = n ∨ r = (k - 1) * n ∨ r = n + 1 ∨ r = (k - 1) * n - 1 := by
  have : Fact (1 < k) := ⟨by omega⟩
  constructor
  · intro hEul
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hk2_pos : 0 < k - 2 := by omega
    have h_ub : r - n < (k - 2) * n := by
      have hk1 : (k - 1) * n = (k - 2) * n + n := by
        rw [show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    let s := (r - n) / (k - 2)
    let t := (r - n) % (k - 2) + 1
    have hs_lt : s < n := Nat.div_lt_of_lt_mul h_ub
    have ht_lo : 1 ≤ t := by dsimp [t]; omega
    have ht_hi : t ≤ k - 2 := by
      have := Nat.mod_lt (r - n) hk2_pos; dsimp [t]; omega
    have hr_decomp : r = n + s * (k - 2) + t - 1 := by
      have hdiv_mod := Nat.div_add_mod (r - n) (k - 2)
      have hcomm : (k - 2) * s = s * (k - 2) := Nat.mul_comm _ _
      change (k - 2) * s + (r - n) % (k - 2) = r - n at hdiv_mod
      have ht_eq : t = (r - n) % (k - 2) + 1 := rfl
      omega
    let a := blockTuple3 (n := n) s ((k - 1 : ℕ) : ZMod k) (t : ZMod k) 1
    have ha : pseudoWeight a = (r : ℚ) := by
      have hcast : ((2 * r : ℕ) : ℚ) / 2 = (r : ℚ) := by push_cast; ring
      rw [← hcast]
      exact pseudoWeight_blockTuple3_1 (k := k) (by omega) hs_lt ht_lo (by omega) (by omega)
    by_cases hs0 : s = 0
    · have hr_s0 : r = n + t - 1 := by rw [hr_decomp, hs0, Nat.zero_mul, Nat.add_zero]
      have ht3 : 3 ≤ t := by omega
      have hk5 : 5 ≤ k := by omega
      let b := blockTuple4 (n := n) 0 (1 : ZMod k) ((t - 1 : ℕ) : ZMod k) (2 : ZMod k) 1
      have hb : pseudoWeight b = (r : ℚ) := by
        have hcast : ((2 * r : ℕ) : ℚ) / 2 = (r : ℚ) := by push_cast; ring
        rw [← hcast]
        simpa using pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := 0)
          (x := 1) (y := t - 1) (w := 2) (t := 2 * r)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      have hc1_half : (1 : ZMod k).val ≠ k / 2 := by rw [ZMod.val_one]; omega
      have hcnt := nonHalfValCount_eq_of_isEulerian_even hk heven hn (r : ℚ)
        hEul 1 one_ne_zero hc1_half ha hb
      rw [nonHalfValCount_blockTuple3 s hs_lt, nonHalfValCount_blockTuple4 0 (by omega)] at hcnt
      have hkm1_ne1 : ((k - 1 : ℕ) : ZMod k) ≠ 1 :=
        zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have ht_ne1 : (t : ZMod k) ≠ 1 := zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have htm1_ne1 : ((t - 1 : ℕ) : ZMod k) ≠ 1 :=
        zmod_natCast_ne_one (by omega) (by omega) (by omega)
      have h2_ne1 : (2 : ZMod k) ≠ 1 := by
        simpa using zmod_natCast_ne_one (k := k) (a := 2) (by omega) (by omega) (by omega)
      simp [hs0, hkm1_ne1, ht_ne1, htm1_ne1, h2_ne1] at hcnt
      omega
    · by_cases ht_lt : t < k - 2
      · let b := blockTuple4 (n := n) (s - 1) ((k - 1 : ℕ) : ZMod k)
          ((k - 2 : ℕ) : ZMod k) ((t + 1 : ℕ) : ZMod k) 1
        have hb : pseudoWeight b = (r : ℚ) := by
          have hcast : ((2 * r : ℕ) : ℚ) / 2 = (r : ℚ) := by push_cast; ring
          have hmul : s * (k - 2) = (s - 1) * (k - 2) + (k - 2) := by
            have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)).symm
            calc s * (k - 2) = ((s - 1) + 1) * (k - 2) := by rw [← hs_eq]
              _ = (s - 1) * (k - 2) + (k - 2) := by ring
          have hk_sub : (k - 1) - 1 = k - 2 := by omega
          have hnat : 2 * r = 2 * n + 2 * ((s - 1) * ((k - 1) - 1)) +
              2 * (k - 2) + 2 * (t + 1) - 4 := by rw [hk_sub]; omega
          rw [← hcast]
          exact pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := s - 1) (x := k - 1) (y := k - 2)
            (w := t + 1) (t := 2 * r) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hnat
        let c := ((k - 1 : ℕ) : ZMod k)
        have hc_nz : c ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
        have hc_half : c.val ≠ k / 2 := by
          rw [ZMod.val_natCast_of_lt (by omega)]
          rcases heven with ⟨half_k, rfl⟩
          omega
        have hcnt :=
          nonHalfValCount_eq_of_isEulerian_even hk heven hn (r : ℚ) hEul c hc_nz hc_half ha hb
        rw [nonHalfValCount_blockTuple3 s hs_lt,
          nonHalfValCount_blockTuple4 (s - 1) (by omega)] at hcnt
        have ht_ne : (t : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have h1_ne : (1 : ZMod k) ≠ c := by
          simpa using natCast_ne_natCast_zmod (k := k) (a := 1) (b := k - 1)
            (by omega) (by omega) (by omega)
        have hkm2_ne : ((k - 2 : ℕ) : ZMod k) ≠ c :=
          natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
        have hc_self : ((k - 1 : ℕ) : ZMod k) = c := rfl
        have htp1_eq_iff : (((t + 1 : ℕ) : ZMod k) = c) ↔ t + 1 = k - 1 := by
          constructor
          · intro h
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
            exact hv
          · intro h; simp [c, h]
        by_cases htp1 : ((t + 1 : ℕ) : ZMod k) = c
        · have ht_k2 : t + 1 = k - 1 := htp1_eq_iff.mp htp1
          exact absurd ht_lt (by omega)
        · simp only [hc_self, ht_ne, h1_ne, hkm2_ne, htp1, ↓reduceIte] at hcnt
          omega
      · have ht_eq : t = k - 2 := by omega
        have hs_lt2 : s + 1 < n := by
          have hk1 : (k - 1) * n = (k - 2) * n + n := by
            rw [show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
          have hkn_comm : (k - 2) * n = n * (k - 2) := Nat.mul_comm _ _
          have hs_add : (s + 1) * (k - 2) = s * (k - 2) + (k - 2) := by ring
          have hmul_lt : (s + 1) * (k - 2) < n * (k - 2) := by omega
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
        by_cases hk4 : k = 4
        · subst hk4
          have h2_eq : 4 - 2 = 2 := by decide
          have hr_eq_nat : r = n + s * 2 + 1 := by omega
          have hr_eq : (r : ℚ) = (n : ℚ) + (s : ℚ) * 2 + 1 := by exact_mod_cast hr_eq_nat
          rw [hr_eq] at hEul
          exact not_isEulerian_four_three_one (by omega) (by omega) hs_lt2 hEul
        · rcases heven with ⟨half_k, hk_half⟩
          have hk6 : 6 ≤ k := by omega
          let b := blockTuple4 (n := n) s ((k - 1 : ℕ) : ZMod k)
            ((k - 3 : ℕ) : ZMod k) (2 : ZMod k) 1
          have hb : pseudoWeight b = (r : ℚ) := by
            have hcast : ((2 * r : ℕ) : ℚ) / 2 = (r : ℚ) := by push_cast; ring
            have hk_sub : (k - 1) - 1 = k - 2 := by omega
            have hnat : 2 * r = 2 * n + 2 * (s * ((k - 1) - 1)) +
                2 * (k - 3) + 2 * 2 - 4 := by rw [hk_sub]; omega
            rw [← hcast]
            simpa using pseudoWeight_blockTuple4_1 (k := k) (n := n) (s := s)
              (x := k - 1) (y := k - 3) (w := 2) (t := 2 * r)
              (by omega) hs_lt2 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) hnat
          let c := ((k - 2 : ℕ) : ZMod k)
          have hc_nz : c ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
          have hc_half : c.val ≠ k / 2 := by rw [ZMod.val_natCast_of_lt (by omega)]; omega
          have hcnt :=
            nonHalfValCount_eq_of_isEulerian_even hk ⟨half_k, hk_half⟩ hn (r : ℚ)
              hEul c hc_nz hc_half ha hb
          rw [nonHalfValCount_blockTuple3 s hs_lt,
            nonHalfValCount_blockTuple4 s hs_lt2] at hcnt
          have hkm1_ne : ((k - 1 : ℕ) : ZMod k) ≠ c :=
            natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
          have h1_ne : (1 : ZMod k) ≠ c := by
            simpa using natCast_ne_natCast_zmod (k := k) (a := 1) (b := k - 2)
              (by omega) (by omega) (by omega)
          have hkm3_ne : ((k - 3 : ℕ) : ZMod k) ≠ c :=
            natCast_ne_natCast_zmod (by omega) (by omega) (by omega)
          have h2_ne : (2 : ZMod k) ≠ c := by
            simpa using natCast_ne_natCast_zmod (k := k) (a := 2) (b := k - 2)
              (by omega) (by omega) (by omega)
          simp [c, ht_eq, hkm1_ne, h1_ne, hkm3_ne, h2_ne] at hcnt
  · rintro (rfl | rfl | rfl | rfl)
    · exact isEulerian_pseudoWeight_case_i (by omega) hn _ (.inl rfl)
    · have hcast : (((k - 1) * n : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) * (n : ℚ) := by push_cast; ring
      rw [hcast]
      exact isEulerian_pseudoWeight_case_i (by omega) hn _ (.inr rfl)
    · have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      exact isEulerian_pseudoWeight_case_ii_low hk hn
    · have hcast : (((k - 1) * n - 1 : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) * (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ (k - 1) * n), Nat.cast_mul, Nat.cast_one]
      rw [hcast]
      exact isEulerian_pseudoWeight_case_ii_high hk hn

end Theorem5_1Even

end Papers.arxiv_2607_22350
