module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17224.StrongBinary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Analysis of Algorithms 1 and 2 under Strong Binary Valuations

Faithful formalization of Algorithm 1 (`BT`, `main.tex:204-214`) and Algorithm 2
(`\label{alg:tefxgenbival}`, `main.tex:227-259`) from Section 3 of Kui-Wang Choi and Minming Li,
*Temporal Fair Division of Indivisible Goods with Structured Constraints* (`arXiv:2607.17224`).

## Main definitions

* `Alg2State`, `Alg2State.init`, `Alg2State.toAlloc`, `alg2BT`, `alg2Step`, `Alg2GoodState`:
  state representation, backtrack subroutine, transition step, and inductive structural invariant
  for Algorithm 2.

## Main results

* `alg2_inv_selflarger`: **Invariant 1 (`\label{inv:tefxgenbival-selflarger}`,
  `main.tex:267-273`)**.
* `alg2_inv_diff`: **Invariant 2 (`\label{inv:tefxgenbival-diff}`, `main.tex:329-331`)**.
* `alg2_lemma_cond`: **Lemma (`\label{lemma:tefxgenbival-cond}`, `main.tex:292-301`)**.
* `alg2_lemma_condviolateefx`: **Lemma (`\label{lemma:tefxgenbival-condviolateefx}`,
  `main.tex:342-347`)**.
* `alg2GoodState_step`, `alg2GoodState_iterate`: every state reachable from `Alg2State.init` under
  `alg2Step W true` maintains `Alg2GoodState`.
* `alg2_not_tefx_counterexample`: compiling counterexample refuting
  `\label{lemma:tefxgenbival-efx}` (`main.tex:393-395`) on a 3-agent, 4-round instance.
* `alg2_nontermination_counterexample`: compiling counterexample refuting
  `\label{lemma:tefxgenbival-term}` (`main.tex:475-477`) on a 4-agent, 7-round instance where
  Algorithm 2 enters a 12-step periodic cycle.
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: State, Backtrack Subroutine, and Step Function -/

/-- State of Algorithm 2 (`\label{alg:tefxgenbival}`, `main.tex:227-259`): current round index
`round` (`0 ≤ round ≤ m`, terminal when `round = m`) and partial item-to-agent map `owner`. -/
@[ext]
structure Alg2State (n m : ℕ) where
  /-- Next round index to process (`0`-indexed; terminal when `round = m`). -/
  round : ℕ
  /-- Partial assignment of goods to agents (`some i` for allocated goods, `none` otherwise). -/
  owner : Fin m → Option (Fin n)
  deriving DecidableEq

/-- Initial empty state of Algorithm 2 at round `0`. -/
@[expose] def Alg2State.init (n m : ℕ) : Alg2State n m where
  round := 0
  owner _ := none

/-- Current partial `BundleAllocation` encoded by an `Alg2State`. -/
@[expose] def Alg2State.toAlloc {n m : ℕ} (s : Alg2State n m) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g : Fin m => s.owner g = some i
  pairwiseDisjoint _ _ hij := Finset.disjoint_left.2 fun g hi hj => by
    have h1 : s.owner g = some _ := (Finset.mem_filter.1 hi).2
    have h2 : s.owner g = some _ := (Finset.mem_filter.1 hj).2
    exact hij (Option.some.inj (h1.symm.trans h2))

@[simp] theorem Alg2State.mem_toAlloc_bundle {n m : ℕ} (s : Alg2State n m) (i : Fin n)
    (g : Fin m) :
    g ∈ s.toAlloc.bundle i ↔ s.owner g = some i := by
  simp [Alg2State.toAlloc]

/-- **Algorithm 1 (`BT`, `main.tex:204-214`)** combined with the round reset (`main.tex:253-254`):
deallocates all goods from `tStar` onward, assigns good `tStar` to agent `j`, and sets the next
round to `tStar + 1`. -/
@[expose] def alg2BT {n m : ℕ} (s : Alg2State n m) (tStar : Fin m) (j : Fin n) : Alg2State n m where
  round := tStar.val + 1
  owner g :=
    if g = tStar then some j
    else if g.val < tStar.val then s.owner g
    else none

/-- One iteration of the `while t ≤ T` loop of **Algorithm 2 (`\label{alg:tefxgenbival}`,
`main.tex:227-259`)** using smallest-index deterministic tie-breaking. When
`requireOwnedByI = true`, line 252 restricts `t*` to goods owned by `i` (matching `main.tex:507`);
when `false`, it uses the literal line 252 condition `v_i(O_{t*}) = v_j(O_{t*}) = 1`. -/
@[expose] def alg2Step {n m : ℕ} {R : Type*} [Semiring R] [LinearOrder R]
    (W : AdditiveValuation n m R) (requireOwnedByI : Bool) (s : Alg2State n m) : Alg2State n m :=
  if h : s.round < m then
    let g : Fin m := ⟨s.round, h⟩
    let S : Finset (Fin n) := Finset.univ.filter fun k => 0 < W.weight k g
    if hS : S.Nonempty then
      let f : Fin n → R := fun k => W.bundleVal k (s.toAlloc.bundle k)
      let minU : R := (S.image f).min' (hS.image f)
      let cands : Finset (Fin n) := S.filter fun k => f k = minU
      have hC : cands.Nonempty := by
        obtain ⟨k, hkS, hkmin⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image f) (hS.image f))
        exact ⟨k, Finset.mem_filter.2 ⟨hkS, hkmin⟩⟩
      let i : Fin n := cands.min' hC
      let s1 : Alg2State n m :=
        { round := s.round + 1
          owner := fun x => if x = g then some i else s.owner x }
      let viol : Finset (Fin n) := Finset.univ.filter fun j =>
        j ≠ i ∧
          W.bundleVal j (s1.toAlloc.bundle j) < W.bundleVal j (s1.toAlloc.bundle i) ∧
          W.bundleVal j (s1.toAlloc.bundle i) < W.bundleVal i (s1.toAlloc.bundle i)
      if hV : viol.Nonempty then
        let j : Fin n := viol.min' hV
        let tCands : Finset (Fin m) := Finset.univ.filter fun x =>
          x.val < s.round ∧ W.weight i x = 1 ∧ W.weight j x = 1 ∧
            (!requireOwnedByI || s.owner x = some i)
        if hT : tCands.Nonempty then
          alg2BT s1 (tCands.max' hT) j
        else s1
      else s1
    else s
  else s

/-- Number of goods arriving strictly before `g` assigned to agent `k` in state `s`. -/
@[expose] def countBefore {n m : ℕ} (s : Alg2State n m) (g : Fin m) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun x : Fin m => x.val < g.val ∧ s.owner x = some k).card

/-- Inductive structural invariant maintained at every reachable state of Algorithm 2
(`requireOwnedByI = true`) under strong binary valuations:
(1) `round ≤ m`, (2) allocated goods are exactly those `< round`,
(3) every allocated good is valued `1` by its owner, and
(4) when good `g` is owned by `i`, every agent `x` liking `g` had at least as many earlier goods
as `i`. -/
def Alg2GoodState {n m : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (W : AdditiveValuation n m R) (s : Alg2State n m) : Prop :=
  s.round ≤ m ∧
    (∀ g : Fin m, (s.owner g).isSome ↔ g.val < s.round) ∧
    (∀ (g : Fin m) (i : Fin n), s.owner g = some i → W.weight i g = 1) ∧
    (∀ (g : Fin m) (i x : Fin n), s.owner g = some i → W.weight x g = 1 →
      countBefore s g i ≤ countBefore s g x)

theorem alg2GoodState_init {n m : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (W : AdditiveValuation n m R) :
    Alg2GoodState W (Alg2State.init n m) :=
  ⟨Nat.zero_le m, fun _ => by simp [Alg2State.init],
    fun _ _ h => by simp [Alg2State.init] at h,
    fun _ _ _ h => by simp [Alg2State.init] at h⟩

/-! ### Part 2: Verification of Invariants 1–2 and Lemmas `cond`, `condviolateefx` -/

section Alg2Invariants

variable {n m : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
private theorem alg2_ownVal_eq_card {W : AdditiveValuation n m R} {s : Alg2State n m}
    (hpos : ∀ (g : Fin m) (i : Fin n), s.owner g = some i → W.weight i g = 1) (i : Fin n) :
    W.bundleVal i (s.toAlloc.bundle i) = ((s.toAlloc.bundle i).card : R) := by
  rw [AdditiveValuation.bundleVal]
  calc ∑ g ∈ s.toAlloc.bundle i, W.weight i g
      = ∑ _g ∈ s.toAlloc.bundle i, (1 : R) :=
        Finset.sum_congr rfl fun g hg => hpos g i ((Alg2State.mem_toAlloc_bundle s i g).1 hg)
    _ = ((s.toAlloc.bundle i).card : R) := by simp

/-- **Invariant 1 (`\label{inv:tefxgenbival-selflarger}`, `main.tex:267-273`)**: in any
`Alg2GoodState`, `v_i(A_i) ≥ v_j(A_i)`. -/
theorem alg2_inv_selflarger {W : AdditiveValuation n m R}
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) {s : Alg2State n m}
    (hgood : Alg2GoodState W s) (i j : Fin n) :
    W.bundleVal j (s.toAlloc.bundle i) ≤ W.bundleVal i (s.toAlloc.bundle i) := by
  rw [bundleVal_eq_card_filter_one hbin j, alg2_ownVal_eq_card hgood.2.2.1 i]
  exact Nat.cast_le.2 (Finset.card_filter_le _ _)

/-- **Invariant 2 (`\label{inv:tefxgenbival-diff}`, `main.tex:329-331`)**: in every state
satisfying `Alg2GoodState W s`, `v_i(A_j) ≤ v_i(A_i) + 1`. -/
theorem alg2_inv_diff {W : AdditiveValuation n m R}
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) {s : Alg2State n m}
    (hgood : Alg2GoodState W s) (i j : Fin n) :
    W.bundleVal i (s.toAlloc.bundle j) ≤ W.bundleVal i (s.toAlloc.bundle i) + 1 := by
  let L : Finset (Fin m) := (s.toAlloc.bundle j).filter fun g => W.weight i g = 1
  rw [bundleVal_eq_card_filter_one hbin i, alg2_ownVal_eq_card hgood.2.2.1 i]
  rcases L.eq_empty_or_nonempty with hL | hLne
  · have hcard0 : L.card = 0 := by simp [hL]
    change (L.card : R) ≤ _
    rw [hcard0, Nat.cast_zero]
    positivity
  · let gMax := L.max' hLne
    have hgMax_L : gMax ∈ L := L.max'_mem hLne
    have hgMax_j : s.owner gMax = some j :=
      (Alg2State.mem_toAlloc_bundle s j gMax).1 (Finset.mem_filter.1 hgMax_L).1
    have hgMax_i : W.weight i gMax = 1 := (Finset.mem_filter.1 hgMax_L).2
    have hL_erase_sub : L.erase gMax ⊆
        Finset.univ.filter fun x : Fin m => x.val < gMax.val ∧ s.owner x = some j := by
      intro x hx
      obtain ⟨hne, hxL⟩ := Finset.mem_erase.1 hx
      have hle : x ≤ gMax := L.le_max' x hxL
      have hlt : x.val < gMax.val := lt_of_le_of_ne hle (fun hv => hne (Fin.ext hv))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hlt,
        (Alg2State.mem_toAlloc_bundle s j x).1 (Finset.mem_filter.1 hxL).1⟩
    have hL_le : L.card ≤ countBefore s gMax j + 1 := by
      have h1 : (L.erase gMax).card ≤ countBefore s gMax j := Finset.card_le_card hL_erase_sub
      have h2 : (L.erase gMax).card + 1 = L.card := Finset.card_erase_add_one hgMax_L
      omega
    have hmin_le : countBefore s gMax j ≤ countBefore s gMax i :=
      hgood.2.2.2 gMax j i hgMax_j hgMax_i
    have hbefore_le : countBefore s gMax i ≤ (s.toAlloc.bundle i).card :=
      Finset.card_le_card fun x hx =>
        (Alg2State.mem_toAlloc_bundle s i x).2 (Finset.mem_filter.1 hx).2.2
    change (L.card : R) ≤ ((s.toAlloc.bundle i).card : R) + 1
    have hnat : L.card ≤ (s.toAlloc.bundle i).card + 1 := by omega
    exact_mod_cast hnat

/-- **Lemma (`\label{lemma:tefxgenbival-cond}`, `main.tex:292-301`)**: whenever the backtracking
condition `v_i(A_i) < v_i(A_j) < v_j(A_j)` occurs in an `Alg2GoodState`, there exist distinct
goods `g, g' ∈ A_j` such that `v_i(g) = v_j(g) = 1`, `v_i(g') = 0`, `v_j(g') = 1`, and `g < g'`. -/
theorem alg2_lemma_cond {W : AdditiveValuation n m R}
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) {s : Alg2State n m}
    (hgood : Alg2GoodState W s) {i j : Fin n}
    (h1 : W.bundleVal i (s.toAlloc.bundle i) < W.bundleVal i (s.toAlloc.bundle j))
    (h2 : W.bundleVal i (s.toAlloc.bundle j) < W.bundleVal j (s.toAlloc.bundle j)) :
    ∃ g g' : Fin m,
      g ∈ s.toAlloc.bundle j ∧ g' ∈ s.toAlloc.bundle j ∧ g ≠ g' ∧
        W.weight i g = 1 ∧ W.weight j g = 1 ∧
        W.weight i g' = 0 ∧ W.weight j g' = 1 ∧
        g < g' := by
  let L : Finset (Fin m) := (s.toAlloc.bundle j).filter fun x => W.weight i x = 1
  rw [alg2_ownVal_eq_card hgood.2.2.1 i, bundleVal_eq_card_filter_one hbin i] at h1
  rw [bundleVal_eq_card_filter_one hbin i, alg2_ownVal_eq_card hgood.2.2.1 j] at h2
  have h1_nat : (s.toAlloc.bundle i).card < L.card := Nat.cast_lt.1 h1
  have h2_nat : L.card < (s.toAlloc.bundle j).card := Nat.cast_lt.1 h2
  have hLne : L.Nonempty := Finset.card_pos.1 (by omega)
  let g := L.max' hLne
  have hgL : g ∈ L := L.max'_mem hLne
  have hgj : g ∈ s.toAlloc.bundle j := (Finset.mem_filter.1 hgL).1
  have hgi : W.weight i g = 1 := (Finset.mem_filter.1 hgL).2
  have hgj_w : W.weight j g = 1 := hgood.2.2.1 g j ((Alg2State.mem_toAlloc_bundle s j g).1 hgj)
  let Z : Finset (Fin m) := (s.toAlloc.bundle j).filter fun x => W.weight i x = 0
  have hZne : Z.Nonempty := by
    by_contra hZ
    rw [Finset.not_nonempty_iff_eq_empty] at hZ
    have hsub : s.toAlloc.bundle j ⊆ L := fun x hx => by
      refine Finset.mem_filter.2 ⟨hx, (hbin i x).resolve_left fun hx0 => ?_⟩
      have hmem : x ∈ Z := Finset.mem_filter.2 ⟨hx, hx0⟩
      rw [hZ] at hmem
      exact Finset.notMem_empty x hmem
    exact not_lt_of_ge (Finset.card_le_card hsub) h2_nat
  obtain ⟨g', hg'Z⟩ := hZne
  have hg'j : g' ∈ s.toAlloc.bundle j := (Finset.mem_filter.1 hg'Z).1
  have hg'i : W.weight i g' = 0 := (Finset.mem_filter.1 hg'Z).2
  have hg'j_w : W.weight j g' = 1 := hgood.2.2.1 g' j ((Alg2State.mem_toAlloc_bundle s j g').1 hg'j)
  have hne : g ≠ g' := fun h => one_ne_zero (by rw [← hgi, h, hg'i])
  refine ⟨g, g', hgj, hg'j, hne, hgi, hgj_w, hg'i, hg'j_w, ?_⟩
  by_contra hnotlt
  have hlt_rev : g' < g := lt_of_le_of_ne (not_lt.1 hnotlt) hne.symm
  have hsub : insert g' (L.erase g) ⊆
      Finset.univ.filter fun x : Fin m => x.val < g.val ∧ s.owner x = some j := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hlt_rev,
        (Alg2State.mem_toAlloc_bundle s j x).1 hg'j⟩
    · obtain ⟨hxne, hxL⟩ := Finset.mem_erase.1 hx'
      have hxlt : x.val < g.val := lt_of_le_of_ne (L.le_max' x hxL) (fun e => hxne (Fin.ext e))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hxlt,
        (Alg2State.mem_toAlloc_bundle s j x).1 (Finset.mem_filter.1 hxL).1⟩
  have hg'_not : g' ∉ L.erase g := fun h => by
    have h1' : W.weight i g' = 1 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).2
    exact one_ne_zero (h1'.symm.trans hg'i)
  have hcard1 : L.card ≤ countBefore s g j := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hg'_not, Finset.card_erase_add_one hgL] at hc
    exact hc
  have hcard2 : countBefore s g j ≤ countBefore s g i :=
    hgood.2.2.2 g j i ((Alg2State.mem_toAlloc_bundle s j g).1 hgj) hgi
  have hcard3 : countBefore s g i ≤ (s.toAlloc.bundle i).card :=
    Finset.card_le_card fun x hx =>
      (Alg2State.mem_toAlloc_bundle s i x).2 (Finset.mem_filter.1 hx).2.2
  omega

/-- **Lemma (`\label{lemma:tefxgenbival-condviolateefx}`, `main.tex:342-347`)**: in any
`Alg2GoodState`, the partial allocation violates EFX if and only if there exist two agents `i, j`
such that `v_i(A_i) < v_i(A_j) < v_j(A_j)`. -/
theorem alg2_lemma_condviolateefx {W : AdditiveValuation n m R}
    (hbin : ∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) {s : Alg2State n m}
    (hgood : Alg2GoodState W s) :
    ¬ IsEFX W s.toAlloc ↔
      ∃ i j : Fin n,
        W.bundleVal i (s.toAlloc.bundle i) < W.bundleVal i (s.toAlloc.bundle j) ∧
          W.bundleVal i (s.toAlloc.bundle j) < W.bundleVal j (s.toAlloc.bundle j) := by
  constructor
  · intro hnotEFX
    rw [isEFX_iff] at hnotEFX
    push Not at hnotEFX
    obtain ⟨i, j, g, hgj, hlt⟩ := hnotEFX
    rcases hbin i g with hg0 | hg1
    · have hsdiff :
          W.bundleVal i (s.toAlloc.bundle j \ {g}) = W.bundleVal i (s.toAlloc.bundle j) := by
        have hadd := W.bundleVal_sdiff_singleton_add (i := i) hgj
        rw [hg0, add_zero] at hadd
        exact hadd
      rw [hsdiff] at hlt
      refine ⟨i, j, hlt, ?_⟩
      rw [bundleVal_eq_card_filter_one hbin i, alg2_ownVal_eq_card hgood.2.2.1 j]
      refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.filter_subset _ _, fun heq => ?_⟩))
      have hgm : g ∈ (s.toAlloc.bundle j).filter fun x => W.weight i x = 1 := heq.symm ▸ hgj
      exact one_ne_zero ((Finset.mem_filter.1 hgm).2.symm.trans hg0)
    · exfalso
      have hadd := W.bundleVal_sdiff_singleton_add (i := i) hgj
      rw [hg1] at hadd
      have hdiff := alg2_inv_diff hbin hgood i j
      have hlt' : W.bundleVal i (s.toAlloc.bundle i) + 1 < W.bundleVal i (s.toAlloc.bundle j) := by
        rw [← hadd]
        exact add_lt_add_left hlt 1
      exact not_lt_of_ge hdiff hlt'
  · rintro ⟨i, j, h1, h2⟩ hEFX
    obtain ⟨_, g', _, hg'j, _, _, _, hg'i, _, _⟩ := alg2_lemma_cond hbin hgood h1 h2
    have hle := hEFX i j g' hg'j
    simp only [AdditiveValuation.toMonotoneValuation_val] at hle
    have hadd := W.bundleVal_sdiff_singleton_add (i := i) hg'j
    rw [hg'i, add_zero] at hadd
    rw [hadd] at hle
    exact not_lt_of_ge hle h1

/-- Helper: a greedy forward step assigning `g = ⟨s.round, hlt⟩` to a minimum-utility agent `i`
liking `g` preserves `Alg2GoodState`. -/
private theorem alg2GoodState_fwdStep {W : AdditiveValuation n m R} {s : Alg2State n m}
    (hgood : Alg2GoodState W s) (hlt : s.round < m) {i : Fin n}
    (hi_one : W.weight i ⟨s.round, hlt⟩ = 1)
    (hi_min : ∀ y : Fin n, W.weight y ⟨s.round, hlt⟩ = 1 →
      W.bundleVal i (s.toAlloc.bundle i) ≤ W.bundleVal y (s.toAlloc.bundle y)) :
    Alg2GoodState W
      ⟨s.round + 1, fun x => if x = ⟨s.round, hlt⟩ then some i else s.owner x⟩ := by
  let g : Fin m := ⟨s.round, hlt⟩
  let s1 : Alg2State n m := ⟨s.round + 1, fun x => if x = g then some i else s.owner x⟩
  have hcb_le (z : Fin m) (hz : z.val ≤ s.round) (a : Fin n) :
      countBefore s1 z a = countBefore s z a := by
    rw [countBefore, countBefore]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1]
    constructor
    · rintro ⟨huz, hu⟩
      have hug : u ≠ g := fun e => by
        have : u.val = s.round := congrArg Fin.val e
        omega
      exact ⟨huz, by simpa [hug] using hu⟩
    · rintro ⟨huz, hu⟩
      have hug : u ≠ g := fun e => by
        have : u.val = s.round := congrArg Fin.val e
        omega
      exact ⟨huz, by simp [hug, hu]⟩
  refine ⟨show s.round + 1 ≤ m by omega, fun x => ?_, fun x k hxk => ?_, fun x k y hxk hwy => ?_⟩
  · dsimp only [s1]
    split_ifs with hxg
    · subst hxg; simp
    · have hxne : x.val ≠ s.round := fun e => hxg (Fin.ext e)
      rw [hgood.2.1 x]
      omega
  · dsimp only [s1] at hxk
    split_ifs at hxk with hxg
    · subst hxg
      exact (Option.some.inj hxk).symm ▸ hi_one
    · exact hgood.2.2.1 x k hxk
  · dsimp only [s1] at hxk
    split_ifs at hxk with hxg
    · subst hxg
      have hk : i = k := Option.some.inj hxk
      subst hk
      rw [hcb_le g le_rfl i, hcb_le g le_rfl y]
      have hcb_card (a : Fin n) : countBefore s g a = (s.toAlloc.bundle a).card := by
        rw [countBefore]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Alg2State.mem_toAlloc_bundle,
          and_iff_right_iff_imp]
        intro hu
        exact (hgood.2.1 u).1 (by simp [hu])
      rw [hcb_card i, hcb_card y]
      have hmin := hi_min y hwy
      rw [alg2_ownVal_eq_card hgood.2.2.1 i, alg2_ownVal_eq_card hgood.2.2.1 y] at hmin
      exact Nat.cast_le.1 hmin
    · have hx_lt : x.val < s.round := (hgood.2.1 x).1 (by simp [hxk])
      rw [hcb_le x hx_lt.le k, hcb_le x hx_lt.le y]
      exact hgood.2.2.2 x k y hxk hwy

/-- `Alg2GoodState` is preserved by every step of Algorithm 2 (`requireOwnedByI = true`). -/
theorem alg2GoodState_step {W : AdditiveValuation n m R}
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g)
    {s : Alg2State n m} (hgood : Alg2GoodState W s) :
    Alg2GoodState W (alg2Step W true s) := by
  unfold alg2Step
  by_cases hlt : s.round < m
  · rw [dite_eq_left hlt]
    set g : Fin m := ⟨s.round, hlt⟩
    set S : Finset (Fin n) := Finset.univ.filter fun k => 0 < W.weight k g
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS]
      dsimp only
      set f : Fin n → R := fun k => W.bundleVal k (s.toAlloc.bundle k)
      set minU : R := (S.image f).min' (hS.image f)
      set cands : Finset (Fin n) := S.filter fun k => f k = minU
      have hC : cands.Nonempty := by
        obtain ⟨k, hkS, hkmin⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image f) (hS.image f))
        exact ⟨k, Finset.mem_filter.2 ⟨hkS, hkmin⟩⟩
      set i : Fin n := cands.min' hC
      have hiS : i ∈ S := (Finset.mem_filter.1 (cands.min'_mem hC)).1
      have hi_one : W.weight i g = 1 :=
        (hSB.1 i g).resolve_left fun h0 => lt_irrefl 0 (h0 ▸ (Finset.mem_filter.1 hiS).2)
      have hi_min : ∀ y : Fin n, W.weight y g = 1 → f i ≤ f y := fun y hwy => by
        have hyS : y ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ y, by rw [hwy]; exact zero_lt_one⟩
        have hieq : f i = minU := (Finset.mem_filter.1 (cands.min'_mem hC)).2
        rw [hieq]
        exact Finset.min'_le (S.image f) (f y) (Finset.mem_image_of_mem f hyS)
      set s1 : Alg2State n m := ⟨s.round + 1, fun x => if x = g then some i else s.owner x⟩
      have hs1_good : Alg2GoodState W s1 := alg2GoodState_fwdStep hgood hlt hi_one hi_min
      set viol : Finset (Fin n) := Finset.univ.filter fun j =>
        j ≠ i ∧
          W.bundleVal j (s1.toAlloc.bundle j) < W.bundleVal j (s1.toAlloc.bundle i) ∧
          W.bundleVal j (s1.toAlloc.bundle i) < W.bundleVal i (s1.toAlloc.bundle i)
      by_cases hV : viol.Nonempty
      · rw [dite_eq_left hV]
        set j : Fin n := viol.min' hV
        set tCands : Finset (Fin m) := Finset.univ.filter fun x =>
          x.val < s.round ∧ W.weight i x = 1 ∧ W.weight j x = 1 ∧
            (!true || s.owner x = some i)
        by_cases hT : tCands.Nonempty
        · rw [dite_eq_left hT]
          set tStar : Fin m := tCands.max' hT
          have htStar_mem := (Finset.mem_filter.1 (tCands.max'_mem hT)).2
          have htStar_lt : tStar.val < s.round := htStar_mem.1
          have htStar_wj : W.weight j tStar = 1 := htStar_mem.2.2.1
          have htStar_own : s.owner tStar = some i := by simpa using htStar_mem.2.2.2
          have hviol_j := (Finset.mem_filter.1 (viol.min'_mem hV)).2
          have hji : j ≠ i := hviol_j.1
          -- Prove `countBefore s tStar j ≤ countBefore s tStar i`.
          have hcount_ji : countBefore s tStar j ≤ countBefore s tStar i := by
            have h1 := hviol_j.2.1
            rw [alg2_ownVal_eq_card hs1_good.2.2.1 j, bundleVal_eq_card_filter_one hSB.1 j] at h1
            have hlt_card : (s1.toAlloc.bundle j).card <
                ((s1.toAlloc.bundle i).filter fun x => W.weight j x = 1).card := Nat.cast_lt.1 h1
            have hsub_i : (s1.toAlloc.bundle i).filter (fun x => W.weight j x = 1) ⊆
                insert tStar (Finset.univ.filter fun x : Fin m =>
                  x.val < tStar.val ∧ s.owner x = some i) := by
              intro x hx
              obtain ⟨hxi, hxj⟩ := Finset.mem_filter.1 hx
              have hxown : s1.owner x = some i := (Alg2State.mem_toAlloc_bundle s1 i x).1 hxi
              rcases eq_or_ne x g with rfl | hxg
              · exfalso
                have hmin_j : W.bundleVal i (s.toAlloc.bundle i) ≤
                    W.bundleVal j (s.toAlloc.bundle j) := hi_min j hxj
                have hs1_j : s1.toAlloc.bundle j = s.toAlloc.bundle j := by
                  ext y
                  simp only [Alg2State.mem_toAlloc_bundle, s1]
                  split_ifs with hyg
                  · subst hyg
                    have hnone : s.owner g ≠ some j := fun h =>
                      lt_irrefl _ ((hgood.2.1 g).1 (by simp [h]))
                    exact ⟨fun h => absurd (Option.some.inj h) hji.symm, fun h => absurd h hnone⟩
                  · rfl
                have hs1_i : s1.toAlloc.bundle i = insert g (s.toAlloc.bundle i) := by
                  ext y
                  simp only [Alg2State.mem_toAlloc_bundle, s1, Finset.mem_insert]
                  split_ifs with hyg <;> simp [hyg]
                have hgi_not : g ∉ s.toAlloc.bundle i := fun h =>
                  lt_irrefl _ ((hgood.2.1 g).1 (by simp [(Alg2State.mem_toAlloc_bundle s i g).1 h]))
                have hv2 : W.bundleVal i (s1.toAlloc.bundle i) =
                    W.bundleVal i (s.toAlloc.bundle i) + 1 := by
                  rw [hs1_i, W.bundleVal_insert hgi_not, hi_one]
                have h2 : W.bundleVal j (s1.toAlloc.bundle i) <
                    W.bundleVal i (s1.toAlloc.bundle i) := hviol_j.2.2
                rw [alg2_ownVal_eq_card hgood.2.2.1 i, alg2_ownVal_eq_card hgood.2.2.1 j] at hmin_j
                rw [bundleVal_eq_card_filter_one hSB.1 j, hv2,
                  alg2_ownVal_eq_card hgood.2.2.1 i] at h2
                rw [hs1_j] at hlt_card
                have hle_n : (s.toAlloc.bundle i).card ≤ (s.toAlloc.bundle j).card :=
                  Nat.cast_le.1 hmin_j
                have h2_n : ((s1.toAlloc.bundle i).filter fun y => W.weight j y = 1).card <
                    (s.toAlloc.bundle i).card + 1 :=
                  Nat.cast_lt.1 (by simpa [Nat.cast_add] using h2)
                omega
              · have hown : s.owner x = some i := by simpa [s1, hxg] using hxown
                have hx_lt_round : x.val < s.round := (hgood.2.1 x).1 (by simp [hown])
                have hx_tc : x ∈ tCands := Finset.mem_filter.2
                  ⟨Finset.mem_univ x, hx_lt_round, hgood.2.2.1 x i hown, hxj, by simp [hown]⟩
                have hx_le : x ≤ tStar := tCands.le_max' x hx_tc
                rcases hx_le.eq_or_lt with rfl | hxlt
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_filter.2 ⟨Finset.mem_univ x, hxlt, hown⟩)
            have hcard_i : ((s1.toAlloc.bundle i).filter fun x => W.weight j x = 1).card ≤
                countBefore s tStar i + 1 :=
              (Finset.card_le_card hsub_i).trans (Finset.card_insert_le _ _)
            have hcard_j : countBefore s tStar j ≤ (s1.toAlloc.bundle j).card := by
              refine Finset.card_le_card fun x hx => ?_
              obtain ⟨hxlt, hxown⟩ := (Finset.mem_filter.1 hx).2
              have hxg : x ≠ g := fun h => by
                have : x.val = s.round := congrArg Fin.val h
                omega
              exact (Alg2State.mem_toAlloc_bundle s1 j x).2 (by simp [s1, hxg, hxown])
            omega
          have hcb_eq (z : Fin m) (hz : z.val ≤ tStar.val) (a : Fin n) :
              countBefore (alg2BT s1 tStar j) z a = countBefore s z a := by
            rw [countBefore, countBefore]
            apply congrArg Finset.card
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [alg2BT]
            constructor
            · rintro ⟨huz, hu⟩
              have hu_lt : u.val < tStar.val := lt_of_lt_of_le huz hz
              have hu_ne : u ≠ tStar := fun e => by subst e; exact lt_irrefl _ hu_lt
              have hu_neg : u ≠ g := fun e => by
                have : u.val = s.round := congrArg Fin.val e
                omega
              simp only [ite_eq_right hu_ne, ite_eq_left hu_lt, s1, ite_eq_right hu_neg] at hu
              exact ⟨huz, hu⟩
            · rintro ⟨huz, hu⟩
              have hu_lt : u.val < tStar.val := lt_of_lt_of_le huz hz
              have hu_ne : u ≠ tStar := fun e => by subst e; exact lt_irrefl _ hu_lt
              have hu_neg : u ≠ g := fun e => by
                have : u.val = s.round := congrArg Fin.val e
                omega
              exact ⟨huz, by simp [hu_ne, hu_lt, s1, hu_neg, hu]⟩
          refine ⟨show tStar.val + 1 ≤ m by omega, fun x => ?_, fun x k hxk => ?_,
            fun x k y hxk hwy => ?_⟩
          · dsimp only [alg2BT]
            split_ifs with h1 h2
            · subst h1; simp
            · have hxl : x.val < s.round := lt_trans h2 htStar_lt
              have hxg : x ≠ g := fun e => by
                have : x.val = s.round := congrArg Fin.val e
                omega
              simp [s1, hxg, (hgood.2.1 x).2 hxl, Nat.lt_succ_of_lt h2]
            · have hnot : ¬ x.val < tStar.val + 1 := fun hlt' =>
                h1 (Fin.ext (by omega))
              simp [hnot]
          · dsimp only [alg2BT] at hxk
            split_ifs at hxk with h1 h2
            · subst h1
              exact (Option.some.inj hxk).symm ▸ htStar_wj
            · have hxg : x ≠ g := fun e => by
                have : x.val = s.round := congrArg Fin.val e
                omega
              exact hgood.2.2.1 x k (by simpa [s1, hxg] using hxk)
          · dsimp only [alg2BT] at hxk
            split_ifs at hxk with h1 h2
            · subst h1
              have hk : k = j := (Option.some.inj hxk).symm
              subst hk
              rw [hcb_eq tStar le_rfl j, hcb_eq tStar le_rfl y]
              exact hcount_ji.trans (hgood.2.2.2 tStar i y htStar_own hwy)
            · rw [hcb_eq x h2.le k, hcb_eq x h2.le y]
              have hxg : x ≠ g := fun e => by
                have : x.val = s.round := congrArg Fin.val e
                omega
              exact hgood.2.2.2 x k y (by simpa [s1, hxg] using hxk) hwy
        · rw [dite_eq_right hT]
          exact hs1_good
      · rw [dite_eq_right hV]
        exact hs1_good
    · rw [dite_eq_right hS]
      exact hgood
  · rw [dite_eq_right hlt]
    exact hgood

/-- Every state reachable from `Alg2State.init` under `alg2Step W true` satisfies
`Alg2GoodState`. -/
theorem alg2GoodState_iterate {W : AdditiveValuation n m R}
    (hSB : (∀ i g, W.weight i g = 0 ∨ W.weight i g = 1) ∧ ∀ g, ∃ i, 0 < W.weight i g)
    (k : ℕ) :
    Alg2GoodState W ((alg2Step W true)^[k] (Alg2State.init n m)) := by
  induction k with
  | zero => exact alg2GoodState_init W
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact alg2GoodState_step hSB ih

end Alg2Invariants

/-! ### Part 3: Compiling Disproofs of `lemma:tefxgenbival-efx` and `lemma:tefxgenbival-term` -/

section Alg2Counterexamples

private def castNatVal {n m : ℕ} (W : AdditiveValuation n m ℕ) : AdditiveValuation n m ℝ where
  weight i g := (W.weight i g : ℝ)
  weight_nonneg _ _ := Nat.cast_nonneg _

private theorem bundleVal_castNatVal {n m : ℕ} (W : AdditiveValuation n m ℕ) (i : Fin n)
    (S : Finset (Fin m)) :
    (castNatVal W).bundleVal i S = (W.bundleVal i S : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert g T hg ih =>
    rw [AdditiveValuation.bundleVal_insert _ hg, AdditiveValuation.bundleVal_insert _ hg, ih]
    simp [castNatVal]

private theorem alg2Step_castNatVal {n m : ℕ} (W : AdditiveValuation n m ℕ)
    (req : Bool) (s : Alg2State n m) :
    alg2Step (castNatVal W) req s = alg2Step W req s := by
  unfold alg2Step
  by_cases hlt : s.round < m
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    set g : Fin m := ⟨s.round, hlt⟩
    set S₁ : Finset (Fin n) := Finset.univ.filter fun k => 0 < (castNatVal W).weight k g
    set S₂ : Finset (Fin n) := Finset.univ.filter fun k => 0 < W.weight k g
    have hS_eq : S₁ = S₂ := by
      ext k; simp [S₁, S₂, castNatVal]
    by_cases hS₂ : S₂.Nonempty
    · have hS₁ : S₁.Nonempty := hS_eq ▸ hS₂
      rw [dite_eq_left hS₁, dite_eq_left hS₂]
      dsimp only
      set fR : Fin n → ℝ := fun k => (castNatVal W).bundleVal k (s.toAlloc.bundle k)
      set fN : Fin n → ℕ := fun k => W.bundleVal k (s.toAlloc.bundle k)
      have hf (k : Fin n) : fR k = (fN k : ℝ) := bundleVal_castNatVal W k _
      have hmin_eq : (S₁.image fR).min' (hS₁.image fR) =
          (((S₂.image fN).min' (hS₂.image fN)) : ℝ) := by
        apply le_antisymm
        · obtain ⟨k, hkS, hkEq⟩ := Finset.mem_image.1 (Finset.min'_mem (S₂.image fN) (hS₂.image fN))
          rw [← hkEq, ← hf k]
          exact Finset.min'_le (S₁.image fR) (fR k) (Finset.mem_image_of_mem fR (hS_eq.symm ▸ hkS))
        · rw [Finset.le_min'_iff]
          rintro _ hy
          obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.1 hy
          rw [hf k]
          exact Nat.cast_le.2 (Finset.min'_le (S₂.image fN) (fN k)
            (Finset.mem_image_of_mem fN (hS_eq ▸ hkS)))
      have hcands_eq : (S₁.filter fun k => fR k = (S₁.image fR).min' (hS₁.image fR)) =
          (S₂.filter fun k => fN k = (S₂.image fN).min' (hS₂.image fN)) := by
        ext k
        simp only [Finset.mem_filter, hmin_eq, hf k, Nat.cast_inj]
        exact and_congr_left' (by rw [hS_eq])
      have hCR : (S₁.filter fun k => fR k = (S₁.image fR).min' (hS₁.image fR)).Nonempty := by
        obtain ⟨k, hkS, hkmin⟩ := Finset.mem_image.1 (Finset.min'_mem (S₁.image fR) (hS₁.image fR))
        exact ⟨k, Finset.mem_filter.2 ⟨hkS, hkmin⟩⟩
      have hCN : (S₂.filter fun k => fN k = (S₂.image fN).min' (hS₂.image fN)).Nonempty := by
        obtain ⟨k, hkS, hkmin⟩ := Finset.mem_image.1 (Finset.min'_mem (S₂.image fN) (hS₂.image fN))
        exact ⟨k, Finset.mem_filter.2 ⟨hkS, hkmin⟩⟩
      have hi_eq :
          (S₁.filter fun k => fR k = (S₁.image fR).min' (hS₁.image fR)).min' hCR =
          (S₂.filter fun k => fN k = (S₂.image fN).min' (hS₂.image fN)).min' hCN := by
        congr 1
      set iR := (S₁.filter fun k => fR k = (S₁.image fR).min' (hS₁.image fR)).min' hCR
      set iN := (S₂.filter fun k => fN k = (S₂.image fN).min' (hS₂.image fN)).min' hCN
      set s1R : Alg2State n m := ⟨s.round + 1, fun x => if x = g then some iR else s.owner x⟩
      set s1N : Alg2State n m := ⟨s.round + 1, fun x => if x = g then some iN else s.owner x⟩
      have hs1_eq : s1R = s1N := by simp [s1R, s1N, hi_eq]
      set violR : Finset (Fin n) := Finset.univ.filter fun j =>
        j ≠ iR ∧
          (castNatVal W).bundleVal j (s1R.toAlloc.bundle j) <
            (castNatVal W).bundleVal j (s1R.toAlloc.bundle iR) ∧
          (castNatVal W).bundleVal j (s1R.toAlloc.bundle iR) <
            (castNatVal W).bundleVal iR (s1R.toAlloc.bundle iR)
      set violN : Finset (Fin n) := Finset.univ.filter fun j =>
        j ≠ iN ∧
          W.bundleVal j (s1N.toAlloc.bundle j) < W.bundleVal j (s1N.toAlloc.bundle iN) ∧
          W.bundleVal j (s1N.toAlloc.bundle iN) < W.bundleVal iN (s1N.toAlloc.bundle iN)
      have hviol_eq : violR = violN := by
        ext j
        simp only [violR, violN, Finset.mem_filter, Finset.mem_univ, true_and, hi_eq, hs1_eq,
          bundleVal_castNatVal, Nat.cast_lt]
      by_cases hV₂ : violN.Nonempty
      · have hV₁ : violR.Nonempty := hviol_eq ▸ hV₂
        rw [dite_eq_left hV₁, dite_eq_left hV₂]
        have hj_eq : violR.min' hV₁ = violN.min' hV₂ := by congr 1
        set tCandsR : Finset (Fin m) := Finset.univ.filter fun x =>
          x.val < s.round ∧ (castNatVal W).weight iR x = 1 ∧
            (castNatVal W).weight (violR.min' hV₁) x = 1 ∧ (!req || s.owner x = some iR)
        set tCandsN : Finset (Fin m) := Finset.univ.filter fun x =>
          x.val < s.round ∧ W.weight iN x = 1 ∧
            W.weight (violN.min' hV₂) x = 1 ∧ (!req || s.owner x = some iN)
        have htc_eq : tCandsR = tCandsN := by
          ext x
          simp only [tCandsR, tCandsN, Finset.mem_filter, Finset.mem_univ, true_and, hi_eq, hj_eq,
            castNatVal, Nat.cast_eq_one]
        by_cases hT₂ : tCandsN.Nonempty
        · have hT₁ : tCandsR.Nonempty := htc_eq ▸ hT₂
          rw [dite_eq_left hT₁, dite_eq_left hT₂]
          have hmax_eq : tCandsR.max' hT₁ = tCandsN.max' hT₂ := by congr 1
          rw [hs1_eq, hmax_eq, hj_eq]
        · have hT₁ : ¬ tCandsR.Nonempty := htc_eq ▸ hT₂
          rw [dite_eq_right hT₁, dite_eq_right hT₂, hs1_eq]
      · have hV₁ : ¬ violR.Nonempty := hviol_eq ▸ hV₂
        rw [dite_eq_right hV₁, dite_eq_right hV₂, hs1_eq]
    · have hS₁ : ¬ S₁.Nonempty := hS_eq ▸ hS₂
      rw [dite_eq_right hS₁, dite_eq_right hS₂]
  · rw [dite_eq_right hlt, dite_eq_right hlt]

private theorem alg2Step_iterate_castNatVal {n m : ℕ} (W : AdditiveValuation n m ℕ)
    (req : Bool) (k : ℕ) :
    (alg2Step (castNatVal W) req)^[k] (Alg2State.init n m) =
      (alg2Step W req)^[k] (Alg2State.init n m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, alg2Step_castNatVal]

/-- 3-agent, 4-round strong binary instance `((0,1,1), (1,1,0), (1,1,0), (1,0,0))` on `ℕ`. -/
def alg2NotTEFXNatVal : AdditiveValuation 3 4 ℕ where
  weight i g :=
    match g, i with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 0
    | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨3, _⟩, ⟨2, _⟩ => 0
  weight_nonneg _ _ := Nat.zero_le _

/-- 3-agent, 4-round strong binary instance `((0,1,1), (1,1,0), (1,1,0), (1,0,0))` on `ℝ`
refuting `\label{lemma:tefxgenbival-efx}` (`main.tex:393-395`). -/
def alg2NotTEFXInstance : TemporalInstance 3 4 4 ℝ where
  val := castNatVal alg2NotTEFXNatVal
  arrival := id

theorem alg2NotTEFXInstance_isStrongBinary : alg2NotTEFXInstance.IsStrongBinary := by
  rw [TemporalInstance.isStrongBinary_iff]
  have hnat : (∀ (i : Fin 3) (g : Fin 4),
      alg2NotTEFXNatVal.weight i g = 0 ∨ alg2NotTEFXNatVal.weight i g = 1) ∧
      (∀ g : Fin 4, ∃ i : Fin 3, 0 < alg2NotTEFXNatVal.weight i g) := by decide
  refine ⟨fun i g => ?_, fun g => ?_⟩
  · rcases hnat.1 i g with h | h
    · left; simp [alg2NotTEFXInstance, castNatVal, h]
    · right; simp [alg2NotTEFXInstance, castNatVal, h]
  · obtain ⟨i, hi⟩ := hnat.2 g
    exact ⟨i, by simp only [alg2NotTEFXInstance, castNatVal]; exact_mod_cast hi⟩

private theorem alg2NotTEFX_steps_nat (req : Bool) :
    ((alg2Step alg2NotTEFXNatVal req)^[5] (Alg2State.init 3 4)).round = 4 ∧
      ((alg2Step alg2NotTEFXNatVal req)^[5] (Alg2State.init 3 4)).owner =
        fun g : Fin 4 => match g with
          | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 0 | ⟨2, _⟩ => some 1 | ⟨3, _⟩ => some 0 := by
  cases req <;> decide

/-- **Disproof of `\label{lemma:tefxgenbival-efx}` (`main.tex:393-395`)**: on the 3-agent, 4-round
strong binary instance `((0,1,1), (1,1,0), (1,1,0), (1,0,0))`, Algorithm 2 terminates in 5 loop
iterations (under both `requireOwnedByI = true` and `false`) and returns `[1, 0, 1, 0]`, which
violates EFX at rounds 3 and 4 (agent 2 envies agent 1 after removing good 2). -/
theorem alg2_not_tefx_counterexample (req : Bool) :
    let s := (alg2Step alg2NotTEFXInstance.val req)^[5] (Alg2State.init 3 4)
    alg2NotTEFXInstance.IsStrongBinary ∧
      s.round = 4 ∧
      ¬ alg2NotTEFXInstance.IsTEFX s.toAlloc := by
  refine ⟨alg2NotTEFXInstance_isStrongBinary, ?_, ?_⟩
  · dsimp only [alg2NotTEFXInstance]
    rw [alg2Step_iterate_castNatVal]
    exact (alg2NotTEFX_steps_nat req).1
  · rw [TemporalInstance.isTEFX_iff]
    intro hTEFX
    set s := (alg2Step alg2NotTEFXInstance.val req)^[5] (Alg2State.init 3 4)
    have hown : s.owner = fun g : Fin 4 => match g with
        | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 0 | ⟨2, _⟩ => some 1 | ⟨3, _⟩ => some 0 := by
      dsimp only [s, alg2NotTEFXInstance]
      rw [alg2Step_iterate_castNatVal]
      exact (alg2NotTEFX_steps_nat req).2
    have hmem2 : (2 : Fin 4) ∈ (alg2NotTEFXInstance.prefixAlloc s.toAlloc 3).bundle 1 := by
      simp [alg2NotTEFXInstance, hown]
    have hEFX := hTEFX 3 2 1 2 hmem2
    simp only [AdditiveValuation.toMonotoneValuation_val] at hEFX
    have hB1 : (alg2NotTEFXInstance.prefixAlloc s.toAlloc 3).bundle 1 = {0, 2} := by
      ext g; fin_cases g <;> simp [alg2NotTEFXInstance, hown]
    have hB2 : (alg2NotTEFXInstance.prefixAlloc s.toAlloc 3).bundle 2 = ∅ := by
      ext g; fin_cases g <;> simp [alg2NotTEFXInstance, hown]
    have hsdiff : ({0, 2} : Finset (Fin 4)) \ {2} = {0} := by decide
    rw [hB1, hB2, hsdiff] at hEFX
    simp only [AdditiveValuation.bundleVal_singleton, AdditiveValuation.bundleVal_empty,
      alg2NotTEFXInstance, castNatVal, alg2NotTEFXNatVal] at hEFX
    norm_num at hEFX

/-- 4-agent, 7-round strong binary instance
`((1,1,0,0), (0,0,1,1), (1,0,1,0), (0,1,0,0), (1,1,0,0), (0,1,0,0), (0,0,1,0))` on `ℕ`. -/
def alg2LoopNatVal : AdditiveValuation 4 7 ℕ where
  weight i g :=
    match g, i with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 1 | ⟨1, _⟩, _ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 1 | ⟨2, _⟩, _ => 0
    | ⟨3, _⟩, ⟨1, _⟩ => 1 | ⟨3, _⟩, _ => 0
    | ⟨4, _⟩, ⟨0, _⟩ => 1 | ⟨4, _⟩, ⟨1, _⟩ => 1 | ⟨4, _⟩, _ => 0
    | ⟨5, _⟩, ⟨1, _⟩ => 1 | ⟨5, _⟩, _ => 0
    | ⟨6, _⟩, ⟨2, _⟩ => 1 | ⟨6, _⟩, _ => 0
  weight_nonneg _ _ := Nat.zero_le _

/-- 4-agent, 7-round strong binary instance on `ℝ` refuting `\label{lemma:tefxgenbival-term}`
(`main.tex:475-477`). -/
def alg2LoopInstance : TemporalInstance 4 7 7 ℝ where
  val := castNatVal alg2LoopNatVal
  arrival := id

theorem alg2LoopInstance_isStrongBinary : alg2LoopInstance.IsStrongBinary := by
  rw [TemporalInstance.isStrongBinary_iff]
  have hnat : (∀ (i : Fin 4) (g : Fin 7),
      alg2LoopNatVal.weight i g = 0 ∨ alg2LoopNatVal.weight i g = 1) ∧
      (∀ g : Fin 7, ∃ i : Fin 4, 0 < alg2LoopNatVal.weight i g) := by decide
  refine ⟨fun i g => ?_, fun g => ?_⟩
  · rcases hnat.1 i g with h | h
    · left; simp [alg2LoopInstance, castNatVal, h]
    · right; simp [alg2LoopInstance, castNatVal, h]
  · obtain ⟨i, hi⟩ := hnat.2 g
    exact ⟨i, by simp only [alg2LoopInstance, castNatVal]; exact_mod_cast hi⟩

private theorem alg2Loop_cycle_nat (req : Bool) :
    (alg2Step alg2LoopNatVal req)^[13] (Alg2State.init 4 7) =
      (alg2Step alg2LoopNatVal req)^[1] (Alg2State.init 4 7) ∧
      ∀ r : Fin 13, ((alg2Step alg2LoopNatVal req)^[r.val] (Alg2State.init 4 7)).round < 7 := by
  cases req <;> decide

/-- **Disproof of `\label{lemma:tefxgenbival-term}` (`main.tex:475-477`)**: on the 4-agent, 7-round
strong binary instance `alg2LoopInstance`, Algorithm 2 enters an exact 12-step periodic cycle
(`step^[13] s₀ = step^[1] s₀`) and never reaches the termination condition `round = 7`
(under both `requireOwnedByI = true` and `false`). -/
theorem alg2_nontermination_counterexample (req : Bool) :
    alg2LoopInstance.IsStrongBinary ∧
      ∀ k : ℕ, ((alg2Step alg2LoopInstance.val req)^[k] (Alg2State.init 4 7)).round < 7 := by
  refine ⟨alg2LoopInstance_isStrongBinary, fun k => ?_⟩
  dsimp only [alg2LoopInstance]
  rw [alg2Step_iterate_castNatVal]
  obtain ⟨hcyc, hlt⟩ := alg2Loop_cycle_nat req
  have hper (q r : ℕ) :
      (alg2Step alg2LoopNatVal req)^[1 + 12 * q + r] (Alg2State.init 4 7) =
        (alg2Step alg2LoopNatVal req)^[1 + r] (Alg2State.init 4 7) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : 1 + 12 * (q + 1) + r = 12 + (1 + 12 * q + r) := by omega
      rw [hstep, Function.iterate_add_apply, ih]
      have h1 : 12 + (1 + r) = r + 13 := by omega
      rw [← Function.iterate_add_apply, h1, Function.iterate_add_apply, hcyc,
        ← Function.iterate_add_apply, add_comm]
  rcases k with _ | k'
  · exact hlt ⟨0, by decide⟩
  · have hdiv : k' + 1 = 1 + 12 * (k' / 12) + k' % 12 := by omega
    rw [hdiv, hper]
    exact hlt ⟨1 + k' % 12, by omega⟩

end Alg2Counterexamples

end Papers.arxiv_2607_17224
