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

public import Papers.arxiv_2608_08296.Benefit
public import Papers.arxiv_2608_08296.SparsificationXor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Edge-Balanced Vertex Partition Solve Phase (`twoGraphSolveProg`)

This module implements and verifies the Han linear-work XOR-benefit solve phase of
`Lemma~\ref{lem:two-graph-sparsification}` (`main.tex` L363–419) on any induced subgraph slice.

## Main definitions

- `twoGraphSolveProg`: invokes `monomialLinearProg` on the `2 m'` directed-edge XOR constraints
  and computes `sideOut[i] = x[pairOf[v_i]] ^^^ inSigma[v_i]`.

## Main results

- `eval_twoGraphSolveProg`: proves the `5 m' / 12` induced-edge balance guarantee via
  `involution_telescoping_bound` and `balanced_split_five_twelfths`, with `O(n' + m')` work
  and `O(log (n' + 1) * log (2 m'))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Flattened-list indexing and padded degree-sum bridge lemmas -/

private theorem flatten_map_range_length {α : Type*} (L : ℕ → List α) :
    ∀ k : ℕ, ((List.range k).map L).flatten.length = ∑ i ∈ Finset.range k, (L i).length
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, Finset.sum_range_succ,
      flatten_map_range_length L k]

private theorem flatten_map_range_getElem {α : Type*} (L : ℕ → List α) :
    ∀ (k i q : ℕ), i < k → ∀ (hq : q < (L i).length),
      let idx := (∑ j ∈ Finset.range i, (L j).length) + q
      ∃ hIdx : idx < ((List.range k).map L).flatten.length,
        (((List.range k).map L).flatten)[idx]'hIdx = (L i)[q]'hq
  | 0, _, _, hi, _ => by omega
  | k + 1, i, q, hi, hq => by
    have hEq : ((List.range (k + 1)).map L).flatten =
        ((List.range k).map L).flatten ++ L k := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
    have hLenK := flatten_map_range_length L k
    by_cases hik : i < k
    · rcases flatten_map_range_getElem L k i q hik hq with ⟨hIdxK, hVal⟩
      refine ⟨by rw [hEq, List.length_append]; omega, ?_⟩
      simp only [hEq, List.getElem_append_left hIdxK]
      exact hVal
    · have hik' : i = k := by omega
      subst hik'
      refine ⟨by rw [hEq, List.length_append, hLenK]; omega, ?_⟩
      have hGe : ((List.range i).map L).flatten.length ≤
          (∑ j ∈ Finset.range i, (L j).length) + q := by rw [hLenK]; omega
      simp only [hEq, List.getElem_append_right hGe]
      congr 1; rw [hLenK]; omega

private theorem xorEval_flatten_map_range {pCount : ℕ} (L : ℕ → List (XorConstraint pCount))
    (x : Fin pCount → Bool) :
    ∀ k : ℕ, xorEval (((List.range k).map L).flatten) x =
      ∑ i ∈ Finset.range k, xorEval (L i) x
  | 0 => by simp [xorEval_nil]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, xorEval_append, Finset.sum_range_succ,
      xorEval_flatten_map_range L x k]

private theorem xorTwiceExp_append {pCount : ℕ} (cs₁ cs₂ : List (XorConstraint pCount)) :
    xorTwiceExp (cs₁ ++ cs₂) = xorTwiceExp cs₁ + xorTwiceExp cs₂ := by
  induction cs₁ with
  | nil => simp [xorTwiceExp_nil]
  | cons c rest ih =>
    simp only [List.cons_append, xorTwiceExp_cons, ih]; omega

private theorem xorTwiceExp_ge_length_of_forall {pCount : ℕ} (cs : List (XorConstraint pCount))
    (h : ∀ c ∈ cs, 1 ≤ c.twiceExp) :
    cs.length ≤ xorTwiceExp cs := by
  induction cs with
  | nil => simp [xorTwiceExp_nil]
  | cons c rest ih =>
    rw [List.length_cons, xorTwiceExp_cons]
    have h1 := h c (by simp)
    have h2 := ih fun c' hc' ↦ h c' (by simp [hc'])
    omega

private theorem sum_padded_pairs_eq {n n' : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {vAt : ℕ → Fin n} {perm : ℕ → ℕ}
    (hvMem : ∀ v : Fin n, v ∈ A ↔ ∃ i < n', vAt i = v)
    (hvInj : ∀ i₁ < n', ∀ i₂ < n', vAt i₁ = vAt i₂ → i₁ = i₂)
    (hPerm : IsStableSortPerm n' (fun i ↦ if i < n' then inducedDeg G A (vAt i) else 0) perm)
    (x : Fin ((n' + 1) / 2) → Bool)
    (side : Fin n → Bool)
    (hSide : ∀ (pos : ℕ) (hpos : pos < n'),
      side (vAt (perm pos)) =
        xor (x ⟨(pos + n' % 2) / 2, by omega⟩) (decide ((pos + n' % 2) % 2 = 1))) :
    let odd := n' % 2
    let pCount := (n' + 1) / 2
    let f : ℕ → ℕ := fun pPos ↦
      if odd ≤ pPos ∧ pPos - odd < n' then inducedDeg G A (vAt (perm (pPos - odd)))
      else if pPos < odd then 0 else inducedMaxDeg G A
    (∀ a b, a ≤ b → f a ≤ f b) ∧
    (∀ pPos < 2 * pCount, f pPos ≤ inducedMaxDeg G A) ∧
    (∑ u ∈ A.filter (fun v ↦ side v = false), inducedDeg G A u =
      ∑ p ∈ Finset.range pCount,
        if (if hp : p < pCount then x ⟨p, hp⟩ else false) then f (2 * p + 1) else f (2 * p)) ∧
    (∑ u ∈ A.filter (fun v ↦ side v = true), inducedDeg G A u =
      ∑ p ∈ Finset.range pCount,
        if (if hp : p < pCount then x ⟨p, hp⟩ else false) then f (2 * p) else f (2 * p + 1)) := by
  intro odd pCount f
  have hDegLeMax : ∀ pos < n', inducedDeg G A (vAt (perm pos)) ≤ inducedMaxDeg G A := fun pos hpos ↦
    inducedDeg_le_inducedMaxDeg G A ((hvMem _).mpr ⟨perm pos, hPerm.1 pos hpos, rfl⟩)
  have hfMono : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    by_cases habEq : a = b
    · subst habEq; exact le_refl _
    dsimp only [f]
    split_ifs with h1 h2 h3 h4 h5 h6
    · have hMono := hPerm.2.2.1 (a - odd) (b - odd) (by omega) h2.2
      simp only [hPerm.1 (a - odd) h1.2, hPerm.1 (b - odd) h2.2, ite_true] at hMono
      exact hMono
    · omega
    · exact hDegLeMax (a - odd) h1.2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · omega
    · exact le_refl _
  have hfMax : ∀ pPos < 2 * pCount, f pPos ≤ inducedMaxDeg G A := by
    intro pPos _
    dsimp only [f]
    split_ifs with h1 h2
    · exact hDegLeMax (pPos - odd) h1.2
    · exact Nat.zero_le _
    · exact le_refl _
  rcases hPerm.exists_perm with ⟨ePerm, hePerm⟩
  have hBij : ∀ (b : Bool),
      ∑ u ∈ A.filter (fun v ↦ side v = b), inducedDeg G A u =
        ∑ pos ∈ Finset.range n',
          if side (vAt (perm pos)) = b then inducedDeg G A (vAt (perm pos)) else 0 := by
    intro b
    let g : Fin n' → Fin n := fun pos ↦ vAt (perm pos.1)
    have hgInj : Function.Injective g := fun p₁ p₂ heq ↦ by
      have hPeq : perm p₁.1 = perm p₂.1 :=
        hvInj (perm p₁.1) (hPerm.1 p₁.1 p₁.2) (perm p₂.1) (hPerm.1 p₂.1 p₂.2) heq
      have hEeq : ePerm p₁ = ePerm p₂ := Fin.ext (by rw [hePerm, hePerm]; exact hPeq)
      exact ePerm.injective hEeq
    have hImg : Finset.univ.image g = A := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hvMem u]
      constructor
      · rintro ⟨pos, rfl⟩; exact ⟨perm pos.1, hPerm.1 pos.1 pos.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases hPerm.2.1 i hi with ⟨pos, hpos, hpi⟩
        exact ⟨⟨pos, hpos⟩, by simp [g, hpi]⟩
    rw [Finset.sum_filter]
    have hSumEq : (∑ u ∈ A, if side u = b then inducedDeg G A u else 0) =
        ∑ pos : Fin n', if side (g pos) = b then inducedDeg G A (g pos) else 0 := by
      have h1 := Finset.sum_image (f := fun u ↦ if side u = b then inducedDeg G A u else 0)
        (s := Finset.univ) (g := g) (fun a _ b' _ heq ↦ hgInj heq)
      rwa [hImg] at h1
    rw [hSumEq, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun pos hpos ↦ ?_
    simp [Finset.mem_range.mp hpos, g]
  have hTwoP : 2 * pCount = n' + odd := by omega
  have hPadEq : ∀ (b : Bool),
      (∑ pos ∈ Finset.range n',
        if side (vAt (perm pos)) = b then inducedDeg G A (vAt (perm pos)) else 0) =
      ∑ pPos ∈ Finset.range (2 * pCount),
        if hp : pPos < 2 * pCount then
          if xor (x ⟨pPos / 2, by omega⟩) (decide (pPos % 2 = 1)) = b then f pPos else 0
        else 0 := by
    intro b
    let term : ℕ → ℕ := fun pPos ↦
      if hp : pPos < 2 * pCount then
        if xor (x ⟨pPos / 2, by omega⟩) (decide (pPos % 2 = 1)) = b then f pPos else 0
      else 0
    change _ = ∑ pPos ∈ Finset.range (2 * pCount), term pPos
    by_cases hOdd : odd = 0
    · have h2p : 2 * pCount = n' := by omega
      rw [h2p]
      refine Finset.sum_congr rfl fun pos hpos ↦ ?_
      have hpn := Finset.mem_range.mp hpos
      have hp2 : pos < 2 * pCount := by omega
      have hs := hSide pos hpn
      have hOdd' : n' % 2 = 0 := hOdd
      simp only [hOdd', add_zero] at hs
      simp only [term, hp2, dite_true, hs, f, hOdd, Nat.zero_le, Nat.sub_zero, hpn,
        true_and, ite_true]
    · have hOdd1 : odd = 1 := by omega
      have h2p : 2 * pCount = n' + 1 := by omega
      rw [h2p, Finset.sum_range_succ']
      have hZero : term 0 = 0 := by
        have h0lt : 0 < 2 * pCount := by omega
        simp [term, h0lt, f, hOdd1]
      rw [hZero, add_zero]
      refine Finset.sum_congr rfl fun pos hpos ↦ ?_
      have hpn := Finset.mem_range.mp hpos
      have hs := hSide pos hpn
      have hp2 : pos + 1 < 2 * pCount := by omega
      have hfEq : f (pos + 1) = inducedDeg G A (vAt (perm pos)) := by
        simp [f, hOdd1, hpn]
      have hEq1 : pos + n' % 2 = pos + 1 := by omega
      simp only [term, hp2, dite_true, hfEq]
      simp only [hEq1] at hs
      rw [hs]
  have hPairSplit : ∀ (g : ℕ → ℕ),
      ∑ pPos ∈ Finset.range (2 * pCount), g pPos =
        ∑ p ∈ Finset.range pCount, (g (2 * p) + g (2 * p + 1)) := by
    intro g
    induction pCount with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  refine ⟨hfMono, hfMax, ?_, ?_⟩
  · rw [hBij false, hPadEq false, hPairSplit]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpk := Finset.mem_range.mp hp
    have h20 : 2 * p < 2 * pCount := by omega
    have h21 : 2 * p + 1 < 2 * pCount := by omega
    have hd0 : (2 * p) / 2 = p := by omega
    have hd1 : (2 * p + 1) / 2 = p := by omega
    have hm0 : (2 * p) % 2 = 0 := by omega
    have hm1 : (2 * p + 1) % 2 = 1 := by omega
    simp only [h20, h21, dite_true, hpk, hm0, hm1, zero_ne_one, decide_false, decide_true]
    have hx0 : x ⟨(2 * p) / 2, by omega⟩ = x ⟨p, hpk⟩ := congrArg x (Fin.ext hd0)
    have hx1 : x ⟨(2 * p + 1) / 2, by omega⟩ = x ⟨p, hpk⟩ := congrArg x (Fin.ext hd1)
    rw [hx0, hx1]
    cases x ⟨p, hpk⟩ <;> simp
  · rw [hBij true, hPadEq true, hPairSplit]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpk := Finset.mem_range.mp hp
    have h20 : 2 * p < 2 * pCount := by omega
    have h21 : 2 * p + 1 < 2 * pCount := by omega
    have hd0 : (2 * p) / 2 = p := by omega
    have hd1 : (2 * p + 1) / 2 = p := by omega
    have hm0 : (2 * p) % 2 = 0 := by omega
    have hm1 : (2 * p + 1) % 2 = 1 := by omega
    simp only [h20, h21, dite_true, hpk, hm0, hm1, zero_ne_one, decide_false, decide_true]
    have hx0 : x ⟨(2 * p) / 2, by omega⟩ = x ⟨p, hpk⟩ := congrArg x (Fin.ext hd0)
    have hx1 : x ⟨(2 * p + 1) / 2, by omega⟩ = x ⟨p, hpk⟩ := congrArg x (Fin.ext hd1)
    rw [hx0, hx1]
    cases x ⟨p, hpk⟩ <;> simp


/-- Balanced branch final phase: solves the `2 m'`-constraint XOR instance via
`monomialLinearProg` and writes `sideOut[i] = x[pairOf[v_i]] ^^^ inSigma[v_i]` into `arr 0`. -/
def twoGraphSolveProg : PRAMProg :=
  .seq (.call [.reg 6, .reg 2] [10, 11, 12, 13] [] [14] monomialLinearProg) <|
  .allocFill 0 15 (.reg 0)
    (.lxor
      (.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15)))))
      (.load 5 (.load 0 (.add (.reg 1) (.reg 15)))))


theorem eval_twoGraphSolveProg {w n n' actStart : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (Fin n)} {perm : ℕ → ℕ}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hn'Pos : 1 ≤ n')
    (hBound : 16 * (n + 2 * inducedEdgeCount G A + actStart + 2) < 2 ^ w)
    (hLowDeg : 3 * inducedMaxDeg G A ≤ 2 * inducedEdgeCount G A)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n') (he1 : s.env 1 = actStart)
    (he2 : s.env 2 = 2 * inducedEdgeCount G A) (he6 : s.env 6 = (n' + 1) / 2)
    (hFresh : ∀ reg ∈ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
      ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hAlloc10 : ∀ reg ∈ [10, 11, 12, 13], AllocUnder sc baseNext (s.arrEnv reg))
    (hSlice : SubgraphSlice G A w s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      actStart n')
    (hPerm : IsStableSortPerm n'
      (fun i ↦ if hi : i < n' then
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ else 0)
      perm)
    (hPairPos : ∀ pos < n',
      let v := s.mem (s.arrEnv 0) (actStart + perm pos)
      s.mem (s.arrEnv 4) v = (pos + n' % 2) / 2 ∧
      s.mem (s.arrEnv 5) v = (pos + n' % 2) % 2)
    (hOff : ∀ i ≤ n',
      s.mem (s.arrEnv 7) i =
        ∑ j ∈ Finset.range i,
          if hj : j < n' then
            inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + j), hSlice.act_lt j hj⟩
          else 0)
    (hXor : ∀ (i : ℕ) (hi : i < n'),
      let u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      let ld := s.mem (s.arrEnv 2) u.1
      let off_i := s.mem (s.arrEnv 7) i
      ∀ q < inducedDeg G A u,
        let nbr := s.mem (s.arrEnv 1) (ld + q)
        s.mem (s.arrEnv 10) (off_i + q) = s.mem (s.arrEnv 4) u.1 ∧
        s.mem (s.arrEnv 11) (off_i + q) = s.mem (s.arrEnv 4) nbr ∧
        s.mem (s.arrEnv 12) (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 0 else 1) ∧
        s.mem (s.arrEnv 13) (off_i + q) =
          (if s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr then 1 else 0)) :
    ∃ s' W D R T,
      Eval .crew w twoGraphSolveProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ i < n', s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      (∀ side : Fin n → Bool,
        (∀ (i : ℕ) (hi : i < n'),
          side ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ =
            decide (s'.mem (s'.arrEnv 0) i = 1)) →
        12 * inducedEdgeCount G (A.filter (fun v ↦ side v = false)) ≤ 5 * inducedEdgeCount G A ∧
        12 * inducedEdgeCount G (A.filter (fun v ↦ side v = true)) ≤ 5 * inducedEdgeCount G A) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ actStart ≤ p.2 ∧ p.2 < actStart + n') ∨
        (p.1 = s.arrEnv 4 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        (p.1 = s.arrEnv 5 ∧ ∃ v ∈ A, p.2 = v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 4000 * (n' + inducedEdgeCount G A + 2) ∧
      D ≤ 1750 * (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * inducedEdgeCount G A) + 1) := by
  set m' := inducedEdgeCount G A
  set pCount := (n' + 1) / 2
  have hn'Le : n' ≤ n := by
    rw [← hSlice.card_eq]; exact le_trans (Finset.card_le_univ A) (by simp)
  have hPairA : ∀ v ∈ A, s.mem (s.arrEnv 4) v.1 < pCount ∧ s.mem (s.arrEnv 5) v.1 ≤ 1 := by
    intro v hv
    rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
    rcases hPerm.2.1 i hi with ⟨pos, hpos, hpi⟩
    have hp := hPairPos pos hpos
    rw [hpi, hvi] at hp
    exact ⟨by rw [hp.1]; omega, by rw [hp.2]; omega⟩
  have hPairInj : ∀ u ∈ A, ∀ v ∈ A,
      s.mem (s.arrEnv 4) u.1 = s.mem (s.arrEnv 4) v.1 →
      s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) v.1 → u = v := by
    intro u hu v hv h4 h5
    rcases (hSlice.act_mem u).mp hu with ⟨i₁, hi₁, hvi₁⟩
    rcases (hSlice.act_mem v).mp hv with ⟨i₂, hi₂, hvi₂⟩
    rcases hPerm.2.1 i₁ hi₁ with ⟨p₁, hp₁, hpp₁⟩
    rcases hPerm.2.1 i₂ hi₂ with ⟨p₂, hp₂, hpp₂⟩
    have hP1 := hPairPos p₁ hp₁; rw [hpp₁, hvi₁] at hP1
    have hP2 := hPairPos p₂ hp₂; rw [hpp₂, hvi₂] at hP2
    have hpEq : p₁ = p₂ := by omega
    subst hpEq
    exact Fin.ext (hvi₁.symm.trans (by rw [← hpp₁, hpp₂]; exact hvi₂))
  -- Build the exact `List (XorConstraint pCount)` matching `arr 10..13`
  let vAt : ℕ → Fin n := fun i ↦ if hi : i < n' then
    ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ else ⟨0, by omega⟩
  let mkVertexList : ℕ → List (XorConstraint pCount) := fun i ↦
    if hi : i < n' then
      let u := vAt i
      let huA : u ∈ A := (hSlice.act_mem u).mpr ⟨i, hi, by simp [u, vAt, hi]⟩
      let ld := s.mem (s.arrEnv 2) u.1
      (List.range (inducedDeg G A u)).map fun q ↦
        if hq : q < inducedDeg G A u then
          have hqRd : ld + q < s.mem (s.arrEnv 3) u.1 := by
            have := hSlice.deg_eq huA; have := hSlice.del_le u huA; omega
          let wV : Fin n := ⟨s.mem (s.arrEnv 1) (ld + q),
            hSlice.adj_lt u huA (ld + q) (by omega) hqRd⟩
          have hwA : wV ∈ A := ((hSlice.adj_mem u huA wV).mpr ⟨ld + q, by omega, hqRd, rfl⟩).1
          edgeXorConstraint
            ⟨s.mem (s.arrEnv 4) u.1, (hPairA u huA).1⟩
            ⟨s.mem (s.arrEnv 4) wV.1, (hPairA wV hwA).1⟩
            (decide (s.mem (s.arrEnv 5) u.1 = 1))
            (decide (s.mem (s.arrEnv 5) wV.1 = 1))
        else edgeXorConstraint ⟨0, by omega⟩ ⟨0, by omega⟩ false false
    else []
  let cs : List (XorConstraint pCount) := ((List.range n').map mkVertexList).flatten
  have hMkLen : ∀ i, (mkVertexList i).length =
      if hi : i < n' then
        inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      else 0 := fun i ↦ by
    dsimp only [mkVertexList]
    split_ifs with hi
    · simp [vAt, hi]
    · rfl
  have hCsLen : cs.length = 2 * m' := by
    rw [flatten_map_range_length, ← hSlice.sum_deg_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    rw [hMkLen i]; simp only [hin, dite_true]
    exact (hSlice.deg_eq ((hSlice.act_mem _).mpr ⟨i, hin, rfl⟩)).symm
  have hSlotFind : ∀ e < 2 * m', ∃ i < n', ∃ hi : i < n',
      let u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      s.mem (s.arrEnv 7) i ≤ e ∧ e < s.mem (s.arrEnv 7) i + inducedDeg G A u := by
    intro e he
    have hEnd : s.mem (s.arrEnv 7) n' = 2 * m' := by
      rw [hOff n' (le_refl n'), ← hSlice.sum_deg_eq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin := Finset.mem_range.mp hi
      simp only [hin, dite_true]
      exact (hSlice.deg_eq ((hSlice.act_mem _).mpr ⟨i, hin, rfl⟩)).symm
    have hGen : ∀ k ≤ n', e < s.mem (s.arrEnv 7) k →
        ∃ i < k, ∃ hi : i < n',
          s.mem (s.arrEnv 7) i ≤ e ∧
          e < s.mem (s.arrEnv 7) i +
            inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ := by
      intro k hk
      induction k with
      | zero =>
        rw [hOff 0 (Nat.zero_le _)]; simp
      | succ k ih =>
        intro hlt
        have hStep : s.mem (s.arrEnv 7) (k + 1) = s.mem (s.arrEnv 7) k +
            inducedDeg G A ⟨s.mem (s.arrEnv 0) (actStart + k), hSlice.act_lt k (by omega)⟩ := by
          rw [hOff (k + 1) hk, hOff k (by omega), Finset.sum_range_succ]
          simp [show k < n' by omega]
        by_cases hltK : e < s.mem (s.arrEnv 7) k
        · rcases ih (by omega) hltK with ⟨i, hik, hi', h1, h2⟩
          exact ⟨i, by omega, hi', h1, h2⟩
        · exact ⟨k, by omega, by omega, by omega, by omega⟩
    exact hGen n' (le_refl n') (hEnd.symm ▸ he)
  have hCsIn : ∀ (e : ℕ) (he : e < 2 * m'),
      s.mem (s.arrEnv 10) e = (cs[e]'(hCsLen ▸ he)).u.1 ∧
      s.mem (s.arrEnv 11) e = (cs[e]'(hCsLen ▸ he)).v.1 ∧
      s.mem (s.arrEnv 12) e = (cs[e]'(hCsLen ▸ he)).wEq ∧
      s.mem (s.arrEnv 13) e = (cs[e]'(hCsLen ▸ he)).wNe := by
    intro e he
    rcases hSlotFind e he with ⟨i, _, hi, hge, hlt⟩
    set u : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    set q := e - s.mem (s.arrEnv 7) i
    have hqDeg : q < inducedDeg G A u := by omega
    have hqLen : q < (mkVertexList i).length := by rw [hMkLen i]; simp [hi, u, hqDeg]
    rcases flatten_map_range_getElem mkVertexList n' i q hi hqLen with ⟨hIdx, hGet⟩
    have hOffEq : ∑ j ∈ Finset.range i, (mkVertexList j).length = s.mem (s.arrEnv 7) i := by
      rw [hOff i (by omega)]
      exact Finset.sum_congr rfl fun j _ ↦ hMkLen j
    have heEq : (∑ j ∈ Finset.range i, (mkVertexList j).length) + q = e := by omega
    have hCsAt : cs[e]'(hCsLen ▸ he) = (mkVertexList i)[q]'hqLen := by
      have h1 : cs[(∑ j ∈ Finset.range i, (mkVertexList j).length) + q]'hIdx =
          (mkVertexList i)[q]'hqLen := hGet
      simpa [heEq] using h1
    have hXorE := hXor i hi q hqDeg
    have hEqIdx : s.mem (s.arrEnv 7) i + q = e := by omega
    rw [hEqIdx] at hXorE
    rw [hCsAt]
    have huA : u ∈ A := (hSlice.act_mem u).mpr ⟨i, hi, rfl⟩
    have hqRd : s.mem (s.arrEnv 2) u.1 + q < s.mem (s.arrEnv 3) u.1 := by
      have := hSlice.deg_eq huA; have := hSlice.del_le u huA; omega
    set nbr := s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) u.1 + q)
    have hNbrLt : nbr < n := hSlice.adj_lt u huA _ (by omega) hqRd
    set wV : Fin n := ⟨nbr, hNbrLt⟩
    have hwA : wV ∈ A := ((hSlice.adj_mem u huA wV).mpr ⟨_, by omega, hqRd, rfl⟩).1
    have hMkAt : (mkVertexList i)[q]'hqLen =
        edgeXorConstraint
          ⟨s.mem (s.arrEnv 4) u.1, (hPairA u huA).1⟩
          ⟨s.mem (s.arrEnv 4) nbr, (hPairA wV hwA).1⟩
          (decide (s.mem (s.arrEnv 5) u.1 = 1))
          (decide (s.mem (s.arrEnv 5) nbr = 1)) := by
      simp [mkVertexList, hi, hqDeg, vAt, u, nbr]
    rw [hMkAt]
    have hF := edgeXorConstraint_fields
      ⟨s.mem (s.arrEnv 4) u.1, (hPairA u huA).1⟩
      ⟨s.mem (s.arrEnv 4) nbr, (hPairA wV hwA).1⟩
      (decide (s.mem (s.arrEnv 5) u.1 = 1))
      (decide (s.mem (s.arrEnv 5) nbr = 1))
    have hDecEq : (decide (s.mem (s.arrEnv 5) u.1 = 1) = decide (s.mem (s.arrEnv 5) nbr = 1)) ↔
        (s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr) := by
      have hBit01 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → (decide (a = 1) = decide (b = 1) ↔ a = b) :=
        fun a b ha hb ↦ by interval_cases a <;> interval_cases b <;> decide
      exact hBit01 _ _ (hPairA u huA).2 (hPairA wV hwA).2
    refine ⟨by rw [hF.1]; exact hXorE.1, by rw [hF.2.1]; exact hXorE.2.1, ?_, ?_⟩
    · rw [hF.2.2.1, hXorE.2.2.1]
      by_cases hE : s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr <;> simp [hDecEq, hE, u]
    · rw [hF.2.2.2, hXorE.2.2.2]
      by_cases hE : s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) nbr <;> simp [hDecEq, hE, u]
  have hWSum : ∑ e ∈ Finset.range (2 * m'),
      (if h : e < 2 * m' then
        (cs[e]'(hCsLen ▸ h)).wEq + (cs[e]'(hCsLen ▸ h)).wNe else 0) < 2 ^ w := by
    have hEach : ∀ e ∈ Finset.range (2 * m'),
        (if h : e < 2 * m' then
          (cs[e]'(hCsLen ▸ h)).wEq + (cs[e]'(hCsLen ▸ h)).wNe else 0) = 1 := by
      intro e he
      have hem := Finset.mem_range.mp he
      have hc := hCsIn e hem
      rcases hSlotFind e hem with ⟨i, _, hi, hge, hlt⟩
      have hX := hXor i hi (e - s.mem (s.arrEnv 7) i) (by omega)
      have hEqIdx : s.mem (s.arrEnv 7) i + (e - s.mem (s.arrEnv 7) i) = e := by omega
      rw [hEqIdx] at hX
      simp only [hem, dite_true, ← hc.2.2.1, ← hc.2.2.2, hX.2.2.1, hX.2.2.2]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  -- Call monomialLinearProg on `(pCount, 2 m', arr 10..13)` → `arr 14 = x`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 6, WExpr.reg 2].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([10, 11, 12, 13].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = pCount := he6
  have hsc1_1 : sc1.env 1 = 2 * m' := he2
  have hsc1_a : sc1.arrEnv 0 = s.arrEnv 10 ∧ sc1.arrEnv 1 = s.arrEnv 11 ∧
      sc1.arrEnv 2 = s.arrEnv 12 ∧ sc1.arrEnv 3 = s.arrEnv 13 := ⟨rfl, rfl, rfl, rfl⟩
  rcases eval_monomialLinearProg (w := w) (n := pCount) (m := 2 * m') (cs := cs) (s := sc1)
      hw (by omega) hCsLen hWSum hsc1_0 hsc1_1
      (fun reg hreg hA ↦ by
        have hAu := AllocUnder.of_child hA
        interval_cases reg
        · exact hFresh 10 (by decide) (hsc1_a.1 ▸ hAu)
        · exact hFresh 11 (by decide) (hsc1_a.2.1 ▸ hAu)
        · exact hFresh 12 (by decide) (hsc1_a.2.2.1 ▸ hAu)
        · exact hFresh 13 (by decide) (hsc1_a.2.2.2 ▸ hAu))
      hCsIn with
    ⟨sb1, W1, D1, R1, T1, hEb1, _, _, hsb1A0, _, hsb101, ⟨hxTwice, _⟩, hTb1, hRb1, hW1, hD1⟩
  have hCall1 : Eval .crew w (.call [.reg 6, .reg 2] [10, 11, 12, 13] [] [14] monomialLinearProg)
      s _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [he6]; omega)
      · exact WExpr.fits_reg (by rw [he2]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [] ((List.range 0).map sb1.env)
      arrEnv := writeRegs s.arrEnv [14] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb1 fun hT ↦
      hAu (AllocUnder.of_child (hTb1 (aid, j) hT))
  have hs1_e0 : s1.env 0 = n' := he0
  have hs1_e1 : s1.env 1 = actStart := he1
  have hs1_a0 : s1.arrEnv 0 = s.arrEnv 0 := by simp [s1]
  have hs1_a4 : s1.arrEnv 4 = s.arrEnv 4 := by simp [s1]
  have hs1_a5 : s1.arrEnv 5 = s.arrEnv 5 := by simp [s1]
  have hs1_a14 : s1.arrEnv 14 = sb1.arrEnv 0 := by simp [s1]
  -- Allocate sideOut[i] = x[pairOf[v_i]] ^^^ inSigma[v_i]
  let sideE : WExpr :=
    .lxor
      (.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15)))))
      (.load 5 (.load 0 (.add (.reg 1) (.reg 15))))
  let outArr : ArrId := s1.nextArr :: s1.scope
  have hOutA : AllocUnder sc baseNext outArr :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
  have hSideSpec : ∀ (i : ℕ) (hi : i < n'),
      let v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      sideE.Fits w s1.mem s1.arrEnv (Function.update s1.env 15 i) ∧
      sideE.eval w s1.mem s1.arrEnv (Function.update s1.env 15 i) =
        (sb1.mem (sb1.arrEnv 0) (s.mem (s.arrEnv 4) v.1)) ^^^ (s.mem (s.arrEnv 5) v.1) := by
    intro i hi
    set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    have hvA : v ∈ A := (hSlice.act_mem v).mpr ⟨i, hi, rfl⟩
    have hPv := hPairA v hvA
    have hAddF : (WExpr.add (.reg 1) (.reg 15)).Fits w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) :=
      WExpr.fits_add (WExpr.fits_reg (by simp [hs1_e1]; omega))
        (WExpr.fits_reg (by simp; omega)) (by simp [hs1_e1]; omega)
    have hVEv : (WExpr.load 0 (.add (.reg 1) (.reg 15))).eval w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) = v.1 := by
      simp [hs1_e1, hs1_a0, hs1_pres _ _ (hFresh 0 (by decide)), v]
    have hVF : (WExpr.load 0 (.add (.reg 1) (.reg 15))).Fits w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) :=
      WExpr.fits_load hAddF (by
        change (WExpr.load 0 (.add (.reg 1) (.reg 15))).eval _ _ _ _ < 2 ^ w
        rw [hVEv]; have := v.isLt; omega)
    have hP4Ev : (WExpr.load 4 (.load 0 (.add (.reg 1) (.reg 15)))).eval w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) = s.mem (s.arrEnv 4) v.1 := by
      change s1.mem (s1.arrEnv 4) ((WExpr.load 0 (.add (.reg 1) (.reg 15))).eval _ _ _ _) = _
      rw [hVEv, hs1_a4, hs1_pres _ _ (hFresh 4 (by decide))]
    have hP4F : (WExpr.load 4 (.load 0 (.add (.reg 1) (.reg 15)))).Fits w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) :=
      WExpr.fits_load hVF (by
        change (WExpr.load 4 (.load 0 (.add (.reg 1) (.reg 15)))).eval _ _ _ _ < 2 ^ w
        rw [hP4Ev]; omega)
    have hXEv : (WExpr.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15))))).eval w s1.mem
        s1.arrEnv (Function.update s1.env 15 i) =
          sb1.mem (sb1.arrEnv 0) (s.mem (s.arrEnv 4) v.1) := by
      change s1.mem (s1.arrEnv 14)
        ((WExpr.load 4 (.load 0 (.add (.reg 1) (.reg 15)))).eval _ _ _ _) = _
      rw [hP4Ev, hs1_a14]
    have hXF : (WExpr.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15))))).Fits w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) :=
      WExpr.fits_load hP4F (by
        change (WExpr.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15))))).eval _ _ _ _ < 2 ^ w
        rw [hXEv]; have := hsb101 _ hPv.1; omega)
    have hS5Ev : (WExpr.load 5 (.load 0 (.add (.reg 1) (.reg 15)))).eval w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) = s.mem (s.arrEnv 5) v.1 := by
      change s1.mem (s1.arrEnv 5) ((WExpr.load 0 (.add (.reg 1) (.reg 15))).eval _ _ _ _) = _
      rw [hVEv, hs1_a5, hs1_pres _ _ (hFresh 5 (by decide))]
    have hS5F : (WExpr.load 5 (.load 0 (.add (.reg 1) (.reg 15)))).Fits w s1.mem s1.arrEnv
        (Function.update s1.env 15 i) :=
      WExpr.fits_load hVF (by
        change (WExpr.load 5 (.load 0 (.add (.reg 1) (.reg 15)))).eval _ _ _ _ < 2 ^ w
        rw [hS5Ev]; omega)
    refine ⟨WExpr.fits_lxor hXF hS5F, ?_⟩
    change (WExpr.load 14 (.load 4 (.load 0 (.add (.reg 1) (.reg 15))))).eval _ _ _ _ ^^^
        (WExpr.load 5 (.load 0 (.add (.reg 1) (.reg 15)))).eval _ _ _ _ = _
    rw [hXEv, hS5Ev]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
      (lenExpr := .reg 0) (initExpr := sideE) (s := s1)
      (WExpr.fits_reg (by rw [hs1_e0]; omega))
      (fun i hi ↦ by
        have hin : i < n' := by simpa [hs1_e0] using hi
        exact ⟨by omega, (hSideSpec i hin).1⟩) with ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 0 outArr, nextArr := s1.nextArr + 1 }
  let x : Fin pCount → Bool := fun p ↦ decide (sb1.mem (sb1.arrEnv 0) p.1 = 1)
  have hOutVal : ∀ (i : ℕ) (hi : i < n'),
      let v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
      s2.mem (s2.arrEnv 0) i =
        (xor (x ⟨s.mem (s.arrEnv 4) v.1, (hPairA v ((hSlice.act_mem v).mpr ⟨i, hi, rfl⟩)).1⟩)
          (decide (s.mem (s.arrEnv 5) v.1 = 1))).toNat := by
    intro i hi
    set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
    have hvA : v ∈ A := (hSlice.act_mem v).mpr ⟨i, hi, rfl⟩
    have hPv := hPairA v hvA
    have hX01 := hsb101 _ hPv.1
    change mem2 outArr i = _
    rw [hw2 i (by simpa [hs1_e0] using hi), (hSideSpec i hi).2]
    dsimp only [x]
    have hXor01 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
        a ^^^ b = (xor (decide (a = 1)) (decide (b = 1))).toNat :=
      fun a b ha hb ↦ by interval_cases a <;> interval_cases b <;> decide
    exact hXor01 _ _ hX01 hPv.2
  have hCostSide : sideE.cost = 12 := by decide
  have hL2 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n' := hs1_e0
  have hClogP : Nat.clog 2 (pCount + 1) ≤ Nat.clog 2 (n' + 1) := Nat.clog_mono_right 2 (by omega)
  have hDTotal : 1 + 1 + D1 + (1 + sideE.cost + 1) ≤
      1750 * (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1) := by
    have hD1' : D1 ≤ 1700 * ((Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1)) := by
      rw [← Nat.mul_assoc]
      exact le_trans hD1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have hPos : 1 ≤ (Nat.clog 2 (n' + 1) + 1) * (Nat.clog 2 (2 * m') + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [hCostSide, Nat.mul_assoc]
    omega
  refine ⟨s2, _, _, _, _, Eval.seq hCall1 hE2, hsc, by change s.nextArr < s.nextArr + 2; omega,
    by simpa [s2] using hOutA,
    fun aid j hAu ↦
      (ho2 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
        (hs1_pres aid j hAu),
    fun i hi ↦ by
      rw [hOutVal i hi]
      cases (xor _ _) <;> decide,
    ?_,
    fun p hp ↦ by
      rcases hp with h | h
      · exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child (hTb1 p h))
      · rw [h.1]; exact hOutA,
    fun p hp ↦ by
      rcases hp with h | h
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact False.elim hr'
        · rcases hRb1 p hrc with ⟨reg, hreg, hEq, _⟩ | hAu
          · right; right; right
            interval_cases reg
            · rw [hEq, hsc1_a.1]; exact hAlloc10 10 (by decide)
            · rw [hEq, hsc1_a.2.1]; exact hAlloc10 11 (by decide)
            · rw [hEq, hsc1_a.2.2.1]; exact hAlloc10 12 (by decide)
            · rw [hEq, hsc1_a.2.2.2]; exact hAlloc10 13 (by decide)
          · right; right; right; exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hAu)
      · rcases h with hr | ⟨i, hi, hri⟩
        · exact False.elim hr
        · have hin : i < n' := by simpa [hs1_e0] using hi
          set v : Fin n := ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hin⟩
          have hvA : v ∈ A := (hSlice.act_mem v).mpr ⟨i, hin, rfl⟩
          have hVEv : (WExpr.load 0 (.add (.reg 1) (.reg 15))).eval w s1.mem s1.arrEnv
              (Function.update s1.env 15 i) = v.1 := by
            simp [hs1_e1, hs1_a0, hs1_pres _ _ (hFresh 0 (by decide)), v]
          simp only [sideE, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1_e1, hs1_a0, hs1_a4, hs1_a5,
              hs1_a14, false_or, or_false] at hri
          rcases hri with ((h0 | h4) | h14) | (h0 | h5)
          · left; rw [h0]; exact ⟨rfl, by omega, by omega⟩
          · right; left; rw [h4, hs1_pres _ _ (hFresh 0 (by decide))]; exact ⟨rfl, v, hvA, rfl⟩
          · right; right; right
            rw [congrArg Prod.fst h14]
            exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hsb1A0)
          · left; rw [h0]; exact ⟨rfl, by omega, by omega⟩
          · right; right; left; rw [h5, hs1_pres _ _ (hFresh 0 (by decide))]
            exact ⟨rfl, v, hvA, rfl⟩,
    by
      rw [hL2, hCostSide]
      simp; omega,
    by
      simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      exact hDTotal⟩
  -- Prove the `5m'/12` edge balance guarantee
  intro side hSide
  have hSideA : ∀ (v : Fin n) (hv : v ∈ A),
      side v = xor (x ⟨s.mem (s.arrEnv 4) v.1, (hPairA v hv).1⟩)
        (decide (s.mem (s.arrEnv 5) v.1 = 1)) := by
    intro v hv
    rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
    have h1 := hSide i hi
    have hveq : (⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ : Fin n) = v := Fin.ext hvi
    rw [hveq, hOutVal i hi] at h1
    rw [h1]
    have hDecNat : ∀ b : Bool, decide (b.toNat = 1) = b := fun b ↦ by cases b <;> rfl
    rw [hDecNat]
    have hV1 : s.mem (s.arrEnv 0) (actStart + i) = v.1 := hvi
    have hXEq : x ⟨s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) (actStart + i)),
        (hPairA ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩
          ((hSlice.act_mem _).mpr ⟨i, hi, rfl⟩)).1⟩ =
        x ⟨s.mem (s.arrEnv 4) v.1, (hPairA v hv).1⟩ :=
      congrArg x (Fin.ext (by simp [hV1]))
    dsimp only
    rw [hXEq]
    exact congrArg (fun k ↦ xor (x ⟨s.mem (s.arrEnv 4) v.1, (hPairA v hv).1⟩)
      (decide (s.mem (s.arrEnv 5) k = 1))) hV1
  -- Step A: `m' ≤ 2 * cut`
  have hTwiceGe : 2 * m' ≤ xorTwiceExp cs := by
    rw [← hCsLen]
    refine xorTwiceExp_ge_length_of_forall cs fun c hc ↦ ?_
    simp only [cs, List.mem_flatten, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨l, ⟨i, hi, rfl⟩, hcl⟩
    simp only [mkVertexList, hi, dite_true, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨q, hq, rfl⟩
    simp only [hq, dite_true]
    set u := vAt i
    have huA : u ∈ A := (hSlice.act_mem u).mpr ⟨i, hi, by simp [u, vAt, hi]⟩
    have hqRd : s.mem (s.arrEnv 2) u.1 + q < s.mem (s.arrEnv 3) u.1 := by
      have := hSlice.deg_eq huA; have := hSlice.del_le u huA; omega
    set wV : Fin n := ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) u.1 + q),
      hSlice.adj_lt u huA _ (by omega) hqRd⟩
    have hwAdj := (hSlice.adj_mem u huA wV).mpr ⟨_, by omega, hqRd, rfl⟩
    refine edgeXorConstraint_twiceExp_ge_one _ _ _ _ fun hEq4 hEq5 ↦ ?_
    have h4 : s.mem (s.arrEnv 4) u.1 = s.mem (s.arrEnv 4) wV.1 := congrArg Fin.val hEq4
    have h5 : s.mem (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) wV.1 := by
      have hBit01 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → decide (a = 1) = decide (b = 1) → a = b :=
        fun a b ha hb ↦ by interval_cases a <;> interval_cases b <;> decide
      exact hBit01 _ _ (hPairA u huA).2 (hPairA wV hwAdj.1).2 hEq5
    exact G.loopless.irrefl u (hPairInj u huA wV hwAdj.1 h4 h5 ▸ hwAdj.2)
  have hEvalCut : xorEval cs x = 2 * inducedCutCount G A side := by
    rw [xorEval_flatten_map_range, inducedCutCount_eq_directed]
    let fA : Fin n' → Fin n := fun i ↦ ⟨s.mem (s.arrEnv 0) (actStart + i.1), hSlice.act_lt i.1 i.2⟩
    have hfInj : Function.Injective fA := fun i₁ i₂ heq ↦
      Fin.ext (hSlice.act_inj i₁.1 i₁.2 i₂.1 i₂.2 (congrArg Fin.val heq))
    have hImg : Finset.univ.image fA = A := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, hSlice.act_mem u]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, congrArg Fin.val hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, Fin.ext h⟩⟩
    have hSumEq : (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v ∧ side u ≠ side v then 1 else 0) =
        ∑ i : Fin n', ∑ v ∈ A, if G.Adj (fA i) v ∧ side (fA i) ≠ side v then 1 else 0 := by
      have h1 := Finset.sum_image
        (f := fun u ↦ ∑ v ∈ A, if G.Adj u v ∧ side u ≠ side v then 1 else 0)
        (s := Finset.univ) (g := fA) (fun a _ b _ h ↦ hfInj h)
      rwa [hImg] at h1
    rw [hSumEq, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin := Finset.mem_range.mp hi
    simp only [hin, dite_true]
    set u := fA ⟨i, hin⟩
    have huA : u ∈ A := (hSlice.act_mem u).mpr ⟨i, hin, rfl⟩
    rw [xorEval_eq_sum_fin, Finset.sum_fin_eq_sum_range]
    have hLenI : (mkVertexList i).length = inducedDeg G A u := by
      rw [hMkLen i]; simp [hin, u, fA]
    have hNeigh := hSlice.sum_neighbors_eq huA (fun v ↦ if side u ≠ side v then 1 else 0)
    have hDegEq : s.mem (s.arrEnv 3) u.1 - s.mem (s.arrEnv 2) u.1 = inducedDeg G A u :=
      hSlice.deg_eq huA
    rw [hDegEq] at hNeigh
    have hSumRhs : (∑ v ∈ A, if G.Adj u v then (if side u ≠ side v then 1 else 0) else 0) =
        ∑ v ∈ A, if G.Adj u v ∧ side u ≠ side v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ by by_cases h1 : G.Adj u v <;> simp [h1]
    rw [← hSumRhs, ← hNeigh]
    rw [show Finset.range (mkVertexList i).length = Finset.range (inducedDeg G A u) from
      congrArg Finset.range hLenI]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqd := Finset.mem_range.mp hq
    have hqRd : s.mem (s.arrEnv 2) u.1 + q < s.mem (s.arrEnv 3) u.1 := by
      have := hSlice.del_le u huA; omega
    have hNbrLt := hSlice.adj_lt u huA _ (by omega) hqRd
    set wV : Fin n := ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) u.1 + q), hNbrLt⟩
    have hwA : wV ∈ A := ((hSlice.adj_mem u huA wV).mpr ⟨_, by omega, hqRd, rfl⟩).1
    have hqLen : q < (mkVertexList i).length := hLenI ▸ hqd
    simp only [hqLen, dite_true, hNbrLt]
    have hMkAt : (mkVertexList i)[q]'hqLen =
        edgeXorConstraint
          ⟨s.mem (s.arrEnv 4) u.1, (hPairA u huA).1⟩
          ⟨s.mem (s.arrEnv 4) wV.1, (hPairA wV hwA).1⟩
          (decide (s.mem (s.arrEnv 5) u.1 = 1))
          (decide (s.mem (s.arrEnv 5) wV.1 = 1)) := by
      simp [mkVertexList, hin, hqd, vAt, u, fA, wV]
    change ((mkVertexList i)[q]'hqLen).eval x = _
    rw [hMkAt, edgeXorConstraint_eval, ← hSideA u huA, ← hSideA wV hwA]
  have hxTwice' : xorTwiceExp cs ≤ 2 * xorEval cs x := hxTwice
  have hCutGe : m' ≤ 2 * inducedCutCount G A side := by omega
  -- Step B: `2 * |m₀ - m₁| ≤ Δ`
  have hPad := sum_padded_pairs_eq (G := G) (A := A) (vAt := vAt) (perm := perm)
    (fun v ↦ by
      rw [hSlice.act_mem v]; constructor
      · rintro ⟨i, hi, hvi⟩; exact ⟨i, hi, Fin.ext (by simp [vAt, hi, hvi])⟩
      · rintro ⟨i, hi, hvi⟩; exact ⟨i, hi, by simpa [vAt, hi] using congrArg Fin.val hvi⟩)
    (fun i₁ h₁ i₂ h₂ heq ↦ hSlice.act_inj i₁ h₁ i₂ h₂
      (by simpa [vAt, h₁, h₂] using congrArg Fin.val heq))
    (by
      refine ⟨hPerm.1, hPerm.2.1, ?_, ?_⟩
      · intro p₁ p₂ hle hp₂
        have h := hPerm.2.2.1 p₁ p₂ hle hp₂
        simpa [vAt, hPerm.1 p₁ (by omega), hPerm.1 p₂ hp₂] using h
      · intro p₁ p₂ hlt hp₂ heq
        exact hPerm.2.2.2 p₁ p₂ hlt hp₂ (by
          simpa [vAt, hPerm.1 p₁ (by omega), hPerm.1 p₂ hp₂] using heq))
    x side
    (fun pos hpos ↦ by
      have hpLt := hPerm.1 pos hpos
      have hvA : vAt (perm pos) ∈ A := (hSlice.act_mem _).mpr ⟨perm pos, hpLt, by simp [vAt, hpLt]⟩
      have h1 := hSideA (vAt (perm pos)) hvA
      have hP := hPairPos pos hpos
      have hvVal : (vAt (perm pos)).1 = s.mem (s.arrEnv 0) (actStart + perm pos) := by
        simp [vAt, hpLt]
      have h4 : (⟨s.mem (s.arrEnv 4) (vAt (perm pos)).1, (hPairA _ hvA).1⟩ : Fin pCount) =
          ⟨(pos + n' % 2) / 2, by omega⟩ := Fin.ext (by dsimp only; rw [hvVal]; exact hP.1)
      have h5 : s.mem (s.arrEnv 5) (vAt (perm pos)).1 = (pos + n' % 2) % 2 := by
        rw [hvVal]; exact hP.2
      rw [h1, h4, h5])
  rcases hPad with ⟨hfMono, hfMax, hSumF, hSumT⟩
  have hDisc := involution_telescoping_bound hfMono hfMax
    (fun p ↦ if hp : p < pCount then x ⟨p, hp⟩ else false)
  have hCastF : (∑ p ∈ Finset.range pCount,
      if (if hp : p < pCount then x ⟨p, hp⟩ else false) = true then
        ((if n' % 2 ≤ 2 * p + 1 ∧ 2 * p + 1 - n' % 2 < n' then
            inducedDeg G A (vAt (perm (2 * p + 1 - n' % 2)))
          else if 2 * p + 1 < n' % 2 then 0 else inducedMaxDeg G A : ℕ) : ℤ)
      else
        ((if n' % 2 ≤ 2 * p ∧ 2 * p - n' % 2 < n' then
            inducedDeg G A (vAt (perm (2 * p - n' % 2)))
          else if 2 * p < n' % 2 then 0 else inducedMaxDeg G A : ℕ) : ℤ)) =
      ((∑ u ∈ A.filter (fun v ↦ side v = false), inducedDeg G A u : ℕ) : ℤ) := by
    rw [hSumF, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only; split_ifs <;> rfl
  have hCastT : (∑ p ∈ Finset.range pCount,
      if (if hp : p < pCount then x ⟨p, hp⟩ else false) = true then
        ((if n' % 2 ≤ 2 * p ∧ 2 * p - n' % 2 < n' then
            inducedDeg G A (vAt (perm (2 * p - n' % 2)))
          else if 2 * p < n' % 2 then 0 else inducedMaxDeg G A : ℕ) : ℤ)
      else
        ((if n' % 2 ≤ 2 * p + 1 ∧ 2 * p + 1 - n' % 2 < n' then
            inducedDeg G A (vAt (perm (2 * p + 1 - n' % 2)))
          else if 2 * p + 1 < n' % 2 then 0 else inducedMaxDeg G A : ℕ) : ℤ)) =
      ((∑ u ∈ A.filter (fun v ↦ side v = true), inducedDeg G A u : ℕ) : ℤ) := by
    rw [hSumT, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only; split_ifs <;> rfl
  rw [hCastF, hCastT, sum_inducedDeg_side_false, sum_inducedDeg_side_true] at hDisc
  have hBal : 2 * |(inducedEdgeCount G (A.filter (fun v ↦ side v = false)) : ℤ) -
      (inducedEdgeCount G (A.filter (fun v ↦ side v = true)) : ℤ)| ≤ (inducedMaxDeg G A : ℤ) := by
    have hEq : ((2 * inducedEdgeCount G (A.filter (fun v ↦ side v = false)) +
        inducedCutCount G A side : ℕ) : ℤ) -
      ((2 * inducedEdgeCount G (A.filter (fun v ↦ side v = true)) +
        inducedCutCount G A side : ℕ) : ℤ) =
      2 * ((inducedEdgeCount G (A.filter (fun v ↦ side v = false)) : ℤ) -
        (inducedEdgeCount G (A.filter (fun v ↦ side v = true)) : ℤ)) := by push_cast; ring
    rw [hEq, abs_mul] at hDisc
    simpa using hDisc
  exact balanced_split_five_twelfths hLowDeg (inducedEdgeCount_bipartition G A side).symm
    hCutGe hBal


end Papers.arxiv_2608_08296
