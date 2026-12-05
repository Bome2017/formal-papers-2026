module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.Transportation
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Greedy Northwest-Corner Algorithm, Primal Feasibility, and Integrality

This module formalizes the greedy northwest-corner rule for balanced transportation problems from
Section 2 of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto Torrejon, *Revisiting
transportation problems under Monge costs with applications to the Discrete Ordered Median Problem*
(`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.NwDir`, `Papers.arxiv_2602_15151.NwState`,
  `Papers.arxiv_2602_15151.nwInitState`, `Papers.arxiv_2602_15151.nwStep`,
  `Papers.arxiv_2602_15151.nwStateAt`, `Papers.arxiv_2602_15151.nwStateAt_terminal`:
  execution state, single-step transition, iterated states, and finite termination.
- `Papers.arxiv_2602_15151.nwCell`, `Papers.arxiv_2602_15151.nwStepVal`,
  `Papers.arxiv_2602_15151.nwMove`, `Papers.arxiv_2602_15151.nwPath`,
  `Papers.arxiv_2602_15151.nwMatrix`: visited cells, shipped quantities, step directions,
  staircase support set, and transportation matrix.
- `Papers.arxiv_2602_15151.nwCell_prefixSum_row_le_col_succ`,
  `Papers.arxiv_2602_15151.nwCell_prefixSum_col_le_row_succ`,
  `Papers.arxiv_2602_15151.nwMove_eq_down_iff`,
  `Papers.arxiv_2602_15151.nwMove_eq_right_iff`: prefix-sum bounds and step characterizations.
- `Papers.arxiv_2602_15151.nwMatrix_mem_transportPolytope`,
  `Papers.arxiv_2602_15151.isPrimalFeasible_nwMatrix`,
  `Papers.arxiv_2602_15151.nwMatrix_int_of_int`: primal feasibility on
  `Matrix.transportPolytope` and integrality for integer supply and demand vectors.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 123–180`): balanced
transportation LP `\eqref{transportation}` (`lines 139–150`) and Algorithm 1
(`\label{NW_corner_rule}`, `lines 153–180`). All proofs rely solely on standard Lean axioms.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_15151

/-! ### 1. Iterative northwest-corner algorithm and execution invariant -/

/-- Movement direction recorded at each step of the northwest-corner rule (`down` vs. `right`). -/
inductive NwDir : Type
  | down : NwDir
  | right : NwDir
  deriving DecidableEq, Repr

/-- Execution state of the northwest-corner rule tracking remaining supplies, remaining demands,
and `0`-indexed active grid coordinates `(row, col)`. -/
@[ext]
structure NwState (p q : ℕ) where
  /-- Remaining supply vector `δ¹`. -/
  remSupply : Fin p → ℝ
  /-- Remaining demand vector `δ²`. -/
  remDemand : Fin q → ℝ
  /-- Current `0`-indexed row coordinate `a_1`. -/
  row : ℕ
  /-- Current `0`-indexed column coordinate `a_2`. -/
  col : ℕ

/-- Initial state starting at `(0, 0)` with full supplies and demands. -/
def nwInitState {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) : NwState p q :=
  ⟨s, d, 0, 0⟩

/-- Unapplied definitional equation for `nwInitState`. -/
lemma nwInitState_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwInitState s d = ⟨s, d, 0, 0⟩ := by rfl

/-- Initial remaining supplies of `nwInitState`. -/
@[simp, grind =]
lemma nwInitState_remSupply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    (nwInitState s d).remSupply = s := by rfl

/-- Initial remaining demands of `nwInitState`. -/
@[simp, grind =]
lemma nwInitState_remDemand {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    (nwInitState s d).remDemand = d := by rfl

/-- Initial row index of `nwInitState`. -/
@[simp, grind =]
lemma nwInitState_row {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    (nwInitState s d).row = 0 := by rfl

/-- Initial column index of `nwInitState`. -/
@[simp, grind =]
lemma nwInitState_col {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    (nwInitState s d).col = 0 := by rfl

/-- One iteration of the northwest-corner loop: ships `min (δ¹_i) (δ²_j)` at `(row, col)`, updates
remaining supplies and demands, and moves `down` when `δ¹_i` becomes `0` with `row + 1 < p` and
`right` otherwise. -/
noncomputable def nwStep {p q : ℕ} (st : NwState p q) :
    ((ℕ × ℕ) × ℝ) × NwDir × NwState p q :=
  if h : st.row < p ∧ st.col < q then
    let i : Fin p := ⟨st.row, h.1⟩
    let j : Fin q := ⟨st.col, h.2⟩
    let val : ℝ := min (st.remSupply i) (st.remDemand j)
    let δ1' : Fin p → ℝ := Function.update st.remSupply i (st.remSupply i - val)
    let δ2' : Fin q → ℝ := Function.update st.remDemand j (st.remDemand j - val)
    if δ1' i = 0 ∧ st.row + 1 < p then
      (((st.row, st.col), val), .down, ⟨δ1', δ2', st.row + 1, st.col⟩)
    else
      (((st.row, st.col), val), .right, ⟨δ1', δ2', st.row, st.col + 1⟩)
  else
    (((st.row, st.col), 0), .right, ⟨st.remSupply, st.remDemand, st.row, st.col + 1⟩)

/-- Unapplied definitional equation for `nwStep`. -/
lemma nwStep_def {p q : ℕ} :
    nwStep (p := p) (q := q) = fun st ↦
      if h : st.row < p ∧ st.col < q then
        let i : Fin p := ⟨st.row, h.1⟩
        let j : Fin q := ⟨st.col, h.2⟩
        let val : ℝ := min (st.remSupply i) (st.remDemand j)
        let δ1' : Fin p → ℝ := Function.update st.remSupply i (st.remSupply i - val)
        let δ2' : Fin q → ℝ := Function.update st.remDemand j (st.remDemand j - val)
        if δ1' i = 0 ∧ st.row + 1 < p then
          (((st.row, st.col), val), .down, ⟨δ1', δ2', st.row + 1, st.col⟩)
        else
          (((st.row, st.col), val), .right, ⟨δ1', δ2', st.row, st.col + 1⟩)
      else
        (((st.row, st.col), 0), .right, ⟨st.remSupply, st.remDemand, st.row, st.col + 1⟩) := by
  rfl

/-- Evaluation of `nwStep` when `(st.row, st.col)` lies within the `p × q` grid. -/
lemma nwStep_of_lt {p q : ℕ} (st : NwState p q) (hr : st.row < p) (hc : st.col < q) :
    nwStep st =
      let i : Fin p := ⟨st.row, hr⟩
      let j : Fin q := ⟨st.col, hc⟩
      let val : ℝ := min (st.remSupply i) (st.remDemand j)
      let δ1' : Fin p → ℝ := Function.update st.remSupply i (st.remSupply i - val)
      let δ2' : Fin q → ℝ := Function.update st.remDemand j (st.remDemand j - val)
      if δ1' i = 0 ∧ st.row + 1 < p then
        (((st.row, st.col), val), .down, ⟨δ1', δ2', st.row + 1, st.col⟩)
      else
        (((st.row, st.col), val), .right, ⟨δ1', δ2', st.row, st.col + 1⟩) := by
  rw [nwStep_def]
  dsimp only
  split_ifs with h1 <;> first | rfl | exact absurd ⟨hr, hc⟩ h1

/-- State of the northwest-corner algorithm after `t` loop iterations. -/
noncomputable def nwStateAt {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) : ℕ → NwState p q
  | 0 => nwInitState s d
  | t + 1 => (nwStep (nwStateAt s d t)).2.2

/-- Unapplied characterization of `nwStateAt` via `Function.iterate`. -/
lemma nwStateAt_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwStateAt s d = fun t ↦ (fun st ↦ (nwStep st).2.2)^[t] (nwInitState s d) := by
  ext t : 1
  induction t with
  | zero => rfl
  | succ t ih => simp [nwStateAt, Function.iterate_succ_apply', ih]

/-- Initial iteration state `nwStateAt s d 0`. -/
@[simp, grind =]
lemma nwStateAt_zero {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwStateAt s d 0 = nwInitState s d := by rfl

/-- Step recurrence for `nwStateAt`. -/
@[simp, grind =]
lemma nwStateAt_succ {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (t : ℕ) :
    nwStateAt s d (t + 1) = (nwStep (nwStateAt s d t)).2.2 := by rfl

/-- Equivalence between `nwStateAt` and `Function.iterate` of `(nwStep ·).2.2`. -/
theorem nwStateAt_eq_iterate {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (t : ℕ) :
    nwStateAt s d t = (fun st ↦ (nwStep st).2.2)^[t] (nwInitState s d) := by
  exact congrFun (nwStateAt_def s d) t

private structure NwInv {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (t : ℕ) : Prop where
  row_lt : (nwStateAt s d t).row < p
  col_lt : (nwStateAt s d t).col < q
  row_add_col : (nwStateAt s d t).row + (nwStateAt s d t).col = t
  max_le_s :
    max (TauCeti.prefixSum (nwStateAt s d t).row s)
      (TauCeti.prefixSum (nwStateAt s d t).col d) ≤
    TauCeti.prefixSum ((nwStateAt s d t).row + 1) s
  max_le_d :
    max (TauCeti.prefixSum (nwStateAt s d t).row s)
      (TauCeti.prefixSum (nwStateAt s d t).col d) ≤
    TauCeti.prefixSum ((nwStateAt s d t).col + 1) d
  remSupply_lt : ∀ k : Fin p, k.val < (nwStateAt s d t).row → (nwStateAt s d t).remSupply k = 0
  remSupply_eq :
    (nwStateAt s d t).remSupply ⟨(nwStateAt s d t).row, row_lt⟩ =
      TauCeti.prefixSum ((nwStateAt s d t).row + 1) s -
        max (TauCeti.prefixSum (nwStateAt s d t).row s)
          (TauCeti.prefixSum (nwStateAt s d t).col d)
  remSupply_gt : ∀ k : Fin p, (nwStateAt s d t).row < k.val → (nwStateAt s d t).remSupply k = s k
  remDemand_lt : ∀ l : Fin q, l.val < (nwStateAt s d t).col → (nwStateAt s d t).remDemand l = 0
  remDemand_eq :
    (nwStateAt s d t).remDemand ⟨(nwStateAt s d t).col, col_lt⟩ =
      TauCeti.prefixSum ((nwStateAt s d t).col + 1) d -
        max (TauCeti.prefixSum (nwStateAt s d t).row s)
          (TauCeti.prefixSum (nwStateAt s d t).col d)
  remDemand_gt : ∀ l : Fin q, (nwStateAt s d t).col < l.val → (nwStateAt s d t).remDemand l = d l

private lemma rem_update_advance {n : ℕ} (rem x : Fin n → ℝ) {idx : ℕ} (hidx : idx < n)
    (M : ℝ) (h_lt : ∀ k : Fin n, k.val < idx → rem k = 0)
    (h_eq : rem ⟨idx, hidx⟩ = TauCeti.prefixSum (idx + 1) x - M)
    (h_gt : ∀ k : Fin n, idx < k.val → rem k = x k) :
    let A' := TauCeti.prefixSum (idx + 1) x
    let rem' := Function.update rem ⟨idx, hidx⟩ (rem ⟨idx, hidx⟩ - (A' - M))
    (∀ k : Fin n, k.val < idx + 1 → rem' k = 0) ∧
      (∀ hidx1 : idx + 1 < n, rem' ⟨idx + 1, hidx1⟩ = TauCeti.prefixSum (idx + 2) x - A') ∧
      (∀ k : Fin n, idx + 1 < k.val → rem' k = x k) := by
  refine ⟨fun k hk ↦ ?_, fun hidx1 ↦ ?_, fun k hk ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with heq | hlt
    · rw [show k = ⟨idx, hidx⟩ from Fin.ext heq, Function.update_self, h_eq]; ring
    · rw [Function.update_of_ne (by intro h; exact hlt.ne (congrArg Fin.val h))]
      exact h_lt k hlt
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]), h_gt ⟨idx + 1, hidx1⟩ (Nat.lt_succ_self _),
      TauCeti.prefixSum_succ hidx1]
    ring
  · rw [Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)]
    exact h_gt k (by omega)

private lemma rem_update_stay {n : ℕ} (rem x : Fin n → ℝ) {idx : ℕ} (hidx : idx < n)
    (A' M B' : ℝ) (h_lt : ∀ k : Fin n, k.val < idx → rem k = 0)
    (h_eq : rem ⟨idx, hidx⟩ = A' - M) (h_gt : ∀ k : Fin n, idx < k.val → rem k = x k) :
    let rem' := Function.update rem ⟨idx, hidx⟩ (rem ⟨idx, hidx⟩ - (B' - M))
    (∀ k : Fin n, k.val < idx → rem' k = 0) ∧
      rem' ⟨idx, hidx⟩ = A' - B' ∧
      (∀ k : Fin n, idx < k.val → rem' k = x k) := by
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [Function.update_of_ne (by intro h; exact hk.ne (congrArg Fin.val h))]
    exact h_lt k hk
  · rw [Function.update_self, h_eq]; ring
  · rw [Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)]
    exact h_gt k hk

private lemma nwInv_of_next {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ} {t : ℕ}
    {st' : NwState p q} (hnext : nwStateAt s d (t + 1) = st')
    (hr' : st'.row < p) (hc' : st'.col < q) (hrc' : st'.row + st'.col = t + 1)
    (hms' : max (TauCeti.prefixSum st'.row s) (TauCeti.prefixSum st'.col d) ≤
      TauCeti.prefixSum (st'.row + 1) s)
    (hmd' : max (TauCeti.prefixSum st'.row s) (TauCeti.prefixSum st'.col d) ≤
      TauCeti.prefixSum (st'.col + 1) d)
    (hslt' : ∀ k : Fin p, k.val < st'.row → st'.remSupply k = 0)
    (hseq' : st'.remSupply ⟨st'.row, hr'⟩ = TauCeti.prefixSum (st'.row + 1) s -
      max (TauCeti.prefixSum st'.row s) (TauCeti.prefixSum st'.col d))
    (hsgt' : ∀ k : Fin p, st'.row < k.val → st'.remSupply k = s k)
    (hdlt' : ∀ l : Fin q, l.val < st'.col → st'.remDemand l = 0)
    (hdeq' : st'.remDemand ⟨st'.col, hc'⟩ = TauCeti.prefixSum (st'.col + 1) d -
      max (TauCeti.prefixSum st'.row s) (TauCeti.prefixSum st'.col d))
    (hdgt' : ∀ l : Fin q, st'.col < l.val → st'.remDemand l = d l) :
    NwInv s d (t + 1) := by
  subst hnext; exact ⟨hr', hc', hrc', hms', hmd', hslt', hseq', hsgt', hdlt', hdeq', hdgt'⟩

private theorem nwInv_of_lt {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    ∀ t < p + q - 1, NwInv s d t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨hp, hq, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [TauCeti.prefixSum_zero, TauCeti.prefixSum_succ hp, hs ⟨0, hp⟩]
    · simp [TauCeti.prefixSum_zero, TauCeti.prefixSum_succ hq, hd ⟨0, hq⟩]
    · intro k hk; simp at hk
    · simp [TauCeti.prefixSum_zero, TauCeti.prefixSum_succ hp]
    · intro k _; rfl
    · intro l hl; simp at hl
    · simp [TauCeti.prefixSum_zero, TauCeti.prefixSum_succ hq]
    · intro l _; rfl
  | succ t ih =>
    have inv := ih (by omega)
    set st := nwStateAt s d t
    set r := st.row
    set c := st.col
    have hr : r < p := inv.row_lt
    have hc : c < q := inv.col_lt
    have hrc : r + c = t := inv.row_add_col
    set M := max (TauCeti.prefixSum r s) (TauCeti.prefixSum c d)
    set A := TauCeti.prefixSum (r + 1) s
    set B := TauCeti.prefixSum (c + 1) d
    have hMA : M ≤ A := inv.max_le_s
    have hMB : M ≤ B := inv.max_le_d
    have hval : min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩) = min A B - M := by
      rw [inv.remSupply_eq, inv.remDemand_eq]
      change min (A - M) (B - M) = min A B - M
      simp only [min_def]; split_ifs <;> linarith
    have hstep := nwStep_of_lt st hr hc
    by_cases hcond :
        Function.update st.remSupply ⟨r, hr⟩
            (st.remSupply ⟨r, hr⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩))
            ⟨r, hr⟩ = 0 ∧ r + 1 < p
    · have hnext : nwStateAt s d (t + 1) =
          ⟨Function.update st.remSupply ⟨r, hr⟩
              (st.remSupply ⟨r, hr⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩)),
           Function.update st.remDemand ⟨c, hc⟩
              (st.remDemand ⟨c, hc⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩)),
           r + 1, c⟩ := by
        rw [nwStateAt_succ, hstep]; dsimp only
        split_ifs with h'
        · rfl
        · exact absurd hcond h'
      have hδ0 := hcond.1
      have hr1 := hcond.2
      rw [Function.update_self, hval, inv.remSupply_eq] at hδ0
      change (A - M) - (min A B - M) = 0 at hδ0
      have hAB : A ≤ B := by
        by_contra hlt; push Not at hlt; rw [min_eq_right hlt.le] at hδ0; linarith
      have hminAB : min A B = A := min_eq_left hAB
      have hM' : max A (TauCeti.prefixSum c d) = A :=
        max_eq_left ((le_max_right (TauCeti.prefixSum r s) (TauCeti.prefixSum c d)).trans hMA)
      have hs_upd := rem_update_advance st.remSupply s hr M
        inv.remSupply_lt inv.remSupply_eq inv.remSupply_gt
      have hd_upd := rem_update_stay st.remDemand d hc B M A
        inv.remDemand_lt inv.remDemand_eq inv.remDemand_gt
      refine nwInv_of_next hnext hr1 hc (by dsimp; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only; rw [hM', TauCeti.prefixSum_succ hr1]; linarith [hs ⟨r + 1, hr1⟩]
      · dsimp only; rwa [hM']
      · dsimp only; rw [hval, hminAB]; exact hs_upd.1
      · dsimp only; rw [hval, hminAB, hM']; exact hs_upd.2.1 hr1
      · dsimp only; rw [hval, hminAB]; exact hs_upd.2.2
      · dsimp only; rw [hval, hminAB]; exact hd_upd.1
      · dsimp only; rw [hval, hminAB, hM']; exact hd_upd.2.1
      · dsimp only; rw [hval, hminAB]; exact hd_upd.2.2
    · have hnext : nwStateAt s d (t + 1) =
          ⟨Function.update st.remSupply ⟨r, hr⟩
              (st.remSupply ⟨r, hr⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩)),
           Function.update st.remDemand ⟨c, hc⟩
              (st.remDemand ⟨c, hc⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩)),
           r, c + 1⟩ := by
        rw [nwStateAt_succ, hstep]; dsimp only
        split_ifs with h'
        · exact absurd h' hcond
        · rfl
      have hc1 : c + 1 < q := by
        by_contra hcq
        have hr1 : r + 1 < p := by omega
        have hBs : B = ∑ i, s i := by
          rw [show B = TauCeti.prefixSum (c + 1) d from rfl, show c + 1 = q by omega,
            TauCeti.prefixSum_of_le le_rfl, ← hmass]
        have hAB : A ≤ B := by
          rw [hBs, ← TauCeti.prefixSum_of_le (le_rfl : p ≤ p)]
          exact TauCeti.monotone_prefixSum (x := s) hs (by omega)
        apply hcond; refine ⟨?_, hr1⟩
        rw [Function.update_self, hval, inv.remSupply_eq, min_eq_left hAB]
        change (A - M) - (A - M) = 0; ring
      have hBA : B ≤ A := by
        by_cases hr1 : r + 1 < p
        · have hδne : Function.update st.remSupply ⟨r, hr⟩
              (st.remSupply ⟨r, hr⟩ - min (st.remSupply ⟨r, hr⟩) (st.remDemand ⟨c, hc⟩))
              ⟨r, hr⟩ ≠ 0 := fun h0 ↦ hcond ⟨h0, hr1⟩
          rw [Function.update_self, hval, inv.remSupply_eq] at hδne
          change (A - M) - (min A B - M) ≠ 0 at hδne
          by_contra hlt; push Not at hlt; apply hδne; rw [min_eq_left hlt.le]; ring
        · have hAs : A = TauCeti.prefixSum q d := by
            rw [show A = TauCeti.prefixSum (r + 1) s from rfl, show r + 1 = p by omega,
              TauCeti.prefixSum_of_le le_rfl, hmass, TauCeti.prefixSum_of_le le_rfl]
          rw [hAs]; exact TauCeti.monotone_prefixSum (x := d) hd (by omega)
      have hminAB : min A B = B := min_eq_right hBA
      have hM' : max (TauCeti.prefixSum r s) B = B :=
        max_eq_right ((le_max_left (TauCeti.prefixSum r s) (TauCeti.prefixSum c d)).trans hMB)
      have hs_upd := rem_update_stay st.remSupply s hr A M B
        inv.remSupply_lt inv.remSupply_eq inv.remSupply_gt
      have hd_upd := rem_update_advance st.remDemand d hc M
        inv.remDemand_lt inv.remDemand_eq inv.remDemand_gt
      refine nwInv_of_next hnext hr hc1 (by dsimp; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only; rwa [hM']
      · dsimp only; rw [hM', TauCeti.prefixSum_succ hc1]; linarith [hd ⟨c + 1, hc1⟩]
      · dsimp only; rw [hval, hminAB]; exact hs_upd.1
      · dsimp only; rw [hval, hminAB, hM']; exact hs_upd.2.1
      · dsimp only; rw [hval, hminAB]; exact hs_upd.2.2
      · dsimp only; rw [hval, hminAB]; exact hd_upd.1
      · dsimp only; rw [hval, hminAB, hM']; exact hd_upd.2.1 hc1
      · dsimp only; rw [hval, hminAB]; exact hd_upd.2.2

/-- For balanced nonnegative supplies and demands, the northwest-corner `while col < q` loop stays
in-bounds for all `t < p + q - 1` and terminates at step `T = p + q - 1` with `col = q` and zero
remaining supplies and demands. -/
theorem nwStateAt_terminal {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    (nwStateAt s d (p + q - 1)).row = p - 1 ∧
      (nwStateAt s d (p + q - 1)).col = q ∧
      (nwStateAt s d (p + q - 1)).remSupply = 0 ∧
      (nwStateAt s d (p + q - 1)).remDemand = 0 := by
  have inv := nwInv_of_lt hp hq hs hd hmass (p + q - 2) (by omega)
  set st := nwStateAt s d (p + q - 2)
  have hr : st.row < p := inv.row_lt
  have hc : st.col < q := inv.col_lt
  have hrc : st.row + st.col = p + q - 2 := inv.row_add_col
  have hreq : st.row = p - 1 := by omega
  have hceq : st.col = q - 1 := by omega
  have hAB : TauCeti.prefixSum (st.row + 1) s = TauCeti.prefixSum (st.col + 1) d := by
    rw [show st.row + 1 = p by omega, show st.col + 1 = q by omega,
      TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, hmass]
  have heq_rem : st.remSupply ⟨st.row, hr⟩ = st.remDemand ⟨st.col, hc⟩ := by
    rw [inv.remSupply_eq, inv.remDemand_eq, hAB]
  rw [show p + q - 1 = (p + q - 2) + 1 by omega, nwStateAt_succ, nwStep_of_lt st hr hc]
  dsimp only
  split_ifs with hcond
  · omega
  · refine ⟨hreq, by dsimp; omega, ?_, ?_⟩
    · ext k; dsimp only
      rcases eq_or_lt_of_le (show k.val ≤ st.row by omega) with hkr | hkr
      · rw [show k = ⟨st.row, hr⟩ from Fin.ext hkr, Function.update_self, heq_rem, min_self,
          sub_self, Pi.zero_apply]
      · rw [Function.update_of_ne (by intro h; exact hkr.ne (congrArg Fin.val h)),
          inv.remSupply_lt k hkr, Pi.zero_apply]
    · ext l; dsimp only
      rcases eq_or_lt_of_le (show l.val ≤ st.col by omega) with hlc | hlc
      · rw [show l = ⟨st.col, hc⟩ from Fin.ext hlc, Function.update_self, ← heq_rem, min_self,
          sub_self, Pi.zero_apply]
      · rw [Function.update_of_ne (by intro h; exact hlc.ne (congrArg Fin.val h)),
          inv.remDemand_lt l hlc, Pi.zero_apply]

/-! ### 2. Output sequence `nwCell`, `nwStepVal`, `nwMove`, `nwPath`, and `nwMatrix` -/

/-- Active grid cell `a^t ∈ Fin p × Fin q` visited at `0`-indexed step `t < p + q - 1`. -/
noncomputable def nwCell {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (hq : 0 < q) (t : Fin (p + q - 1)) : Fin p × Fin q :=
  let st := nwStateAt s d t.val
  (⟨if st.row < p then st.row else 0, by split_ifs with h <;> [exact h; exact hp]⟩,
   ⟨if st.col < q then st.col else 0, by split_ifs with h <;> [exact h; exact hq]⟩)

/-- Unapplied definitional equation for `nwCell`. -/
lemma nwCell_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    nwCell s d hp hq = fun t ↦
      let st := nwStateAt s d t.val
      (⟨if st.row < p then st.row else 0, by split_ifs with h <;> [exact h; exact hp]⟩,
       ⟨if st.col < q then st.col else 0, by split_ifs with h <;> [exact h; exact hq]⟩) := by
  rfl

/-- Pointwise evaluation of `nwCell`. -/
@[grind =]
lemma nwCell_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (hq : 0 < q) (t : Fin (p + q - 1)) :
    nwCell s d hp hq t =
      (⟨if (nwStateAt s d t.val).row < p then (nwStateAt s d t.val).row else 0,
        by split_ifs with h <;> [exact h; exact hp]⟩,
       ⟨if (nwStateAt s d t.val).col < q then (nwStateAt s d t.val).col else 0,
        by split_ifs with h <;> [exact h; exact hq]⟩) := by
  rfl

/-- Quantity `x_{a^t}` shipped at `0`-indexed step `t < p + q - 1`. -/
noncomputable def nwStepVal {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (t : Fin (p + q - 1)) : ℝ :=
  (nwStep (nwStateAt s d t.val)).1.2

/-- Unapplied definitional equation for `nwStepVal`. -/
lemma nwStepVal_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwStepVal s d = fun t ↦ (nwStep (nwStateAt s d t.val)).1.2 := by rfl

/-- Pointwise evaluation of `nwStepVal`. -/
@[simp, grind =]
lemma nwStepVal_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (t : Fin (p + q - 1)) :
    nwStepVal s d t = (nwStep (nwStateAt s d t.val)).1.2 := by rfl

/-- Movement direction `η_t` taken at `0`-indexed transition `t < p + q - 2`. -/
noncomputable def nwMove {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (t : Fin (p + q - 2)) : NwDir :=
  (nwStep (nwStateAt s d t.val)).2.1

/-- Unapplied definitional equation for `nwMove`. -/
lemma nwMove_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwMove s d = fun t ↦ (nwStep (nwStateAt s d t.val)).2.1 := by rfl

/-- Pointwise evaluation of `nwMove`. -/
@[simp, grind =]
lemma nwMove_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (t : Fin (p + q - 2)) :
    nwMove s d t = (nwStep (nwStateAt s d t.val)).2.1 := by rfl

/-- Set of grid cells `𝒜 = {a^1, …, a^T}` traversed by the northwest-corner algorithm. -/
def nwPath {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) : Set (Fin p × Fin q) :=
  {ij | ∃ t : Fin (p + q - 1), nwCell s d ij.1.pos ij.2.pos t = ij}

/-- Unapplied definitional equation for `nwPath`. -/
lemma nwPath_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwPath s d = {ij | ∃ t : Fin (p + q - 1), nwCell s d ij.1.pos ij.2.pos t = ij} := by rfl

/-- Membership characterization for `nwPath`. -/
@[grind =]
lemma mem_nwPath_iff {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ} {ij : Fin p × Fin q} :
    ij ∈ nwPath s d ↔ ∃ t : Fin (p + q - 1), nwCell s d ij.1.pos ij.2.pos t = ij := by rfl

/-- For `0 < p` and `0 < q`, `nwPath s d` equals `Set.range (nwCell s d hp hq)`. -/
theorem nwPath_eq_range {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    nwPath s d = Set.range (nwCell s d hp hq) := by
  ext ij; rfl

/-- Every cell visited by `nwCell` belongs to `nwPath`. -/
@[simp]
theorem nwCell_mem_nwPath {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (hq : 0 < q) (t : Fin (p + q - 1)) :
    nwCell s d hp hq t ∈ nwPath s d := by
  exact ⟨t, rfl⟩

/-- Transportation matrix assembled from the northwest-corner trajectory. -/
noncomputable def nwMatrix {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    ∑ t : Fin (p + q - 1) with nwCell s d i.pos j.pos t = (i, j), nwStepVal s d t

/-- Unapplied definitional equation for `nwMatrix`. -/
lemma nwMatrix_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwMatrix s d = Matrix.of fun i j ↦
      ∑ t : Fin (p + q - 1) with nwCell s d i.pos j.pos t = (i, j), nwStepVal s d t := by rfl

/-- Entrywise evaluation of `nwMatrix`. -/
@[grind =]
lemma nwMatrix_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (i : Fin p) (j : Fin q) :
    nwMatrix s d i j =
      ∑ t : Fin (p + q - 1) with nwCell s d i.pos j.pos t = (i, j), nwStepVal s d t := by rfl

/-- Entrywise evaluation of `nwMatrix` using any witnesses `hp : 0 < p` and `hq : 0 < q`. -/
lemma nwMatrix_apply_eq {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (hq : 0 < q) (i : Fin p) (j : Fin q) :
    nwMatrix s d i j =
      ∑ t : Fin (p + q - 1) with nwCell s d hp hq t = (i, j), nwStepVal s d t := by rfl

private lemma nwCell_fst_val_eq_row {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    (nwCell s d hp hq t).1.val = (nwStateAt s d t.val).row := by
  have hr := (nwInv_of_lt hp hq hs hd hmass t.val t.isLt).row_lt
  simp [nwCell_apply, hr]

private lemma nwCell_snd_val_eq_col {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    (nwCell s d hp hq t).2.val = (nwStateAt s d t.val).col := by
  have hc := (nwInv_of_lt hp hq hs hd hmass t.val t.isLt).col_lt
  simp [nwCell_apply, hc]

/-- Initial cell `a^1 = (0, 0)` of the northwest-corner trajectory. -/
@[simp]
theorem nwCell_zero {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (hq : 0 < q) :
    nwCell s d hp hq ⟨0, by omega⟩ = (⟨0, hp⟩, ⟨0, hq⟩) := by
  ext <;> simp [nwCell_apply, hp, hq]

/-- The northwest corner `(0, 0)` belongs to `nwPath s d` whenever `0 < p` and `0 < q`. -/
theorem zero_mem_nwPath {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    (⟨0, hp⟩, ⟨0, hq⟩) ∈ nwPath s d := by
  rw [← nwCell_zero s d hp hq]
  exact nwCell_mem_nwPath s d hp hq ⟨0, by omega⟩

/-- At step `t`, the `0`-indexed coordinates of `nwCell` sum to `t`. -/
theorem nwCell_add_eq {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    (nwCell s d hp hq t).1.val + (nwCell s d hp hq t).2.val = t.val := by
  rw [nwCell_fst_val_eq_row hp hq hs hd hmass, nwCell_snd_val_eq_col hp hq hs hd hmass]
  exact (nwInv_of_lt hp hq hs hd hmass t.val t.isLt).row_add_col

/-- Terminal cell `a^T = (p - 1, q - 1)` of the northwest-corner trajectory. -/
theorem nwCell_last {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    nwCell s d hp hq ⟨p + q - 2, by omega⟩ = (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩) := by
  set t : Fin (p + q - 1) := ⟨p + q - 2, by omega⟩
  have ht_val : t.val = p + q - 2 := rfl
  have hsum := nwCell_add_eq hp hq hs hd hmass t
  have hi := (nwCell s d hp hq t).1.isLt
  have hj := (nwCell s d hp hq t).2.isLt
  ext <;> dsimp <;> omega

/-- The southeast corner `(p - 1, q - 1)` belongs to `nwPath s d` for balanced nonnegative data. -/
theorem last_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩) ∈ nwPath s d := by
  rw [← nwCell_last hp hq hs hd hmass]
  exact nwCell_mem_nwPath s d hp hq ⟨p + q - 2, by omega⟩

/-- The visited-cell sequence `nwCell s d hp hq` is injective for balanced nonnegative data. -/
theorem nwCell_injective {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    Function.Injective (nwCell s d hp hq) := by
  intro t₁ t₂ h
  apply Fin.ext
  rw [← nwCell_add_eq hp hq hs hd hmass t₁, ← nwCell_add_eq hp hq hs hd hmass t₂, h]

/-- Membership `(i, j) ∈ nwPath s d` holds iff `nwCell` visits `(i, j)` at step `i.val + j.val`. -/
theorem mem_nwPath_iff_nwCell_add {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) (j : Fin q) :
    (i, j) ∈ nwPath s d ↔ nwCell s d hp hq ⟨i.val + j.val, by omega⟩ = (i, j) := by
  rw [nwPath_eq_range s d hp hq, Set.mem_range]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨⟨i.val + j.val, by omega⟩, h⟩⟩
  have hsum := nwCell_add_eq hp hq hs hd hmass t
  rw [ht] at hsum
  have hteq : t = ⟨i.val + j.val, by omega⟩ := Fin.ext hsum.symm
  rwa [← hteq]

/-- Closed-form prefix-sum expression for `nwStepVal` on balanced nonnegative inputs. -/
theorem nwStepVal_eq {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    nwStepVal s d t =
      min (TauCeti.prefixSum ((nwCell s d hp hq t).1.val + 1) s)
          (TauCeti.prefixSum ((nwCell s d hp hq t).2.val + 1) d) -
        max (TauCeti.prefixSum (nwCell s d hp hq t).1.val s)
          (TauCeti.prefixSum (nwCell s d hp hq t).2.val d) := by
  have inv := nwInv_of_lt hp hq hs hd hmass t.val t.isLt
  rw [nwStepVal_apply, nwStep_of_lt _ inv.row_lt inv.col_lt,
    nwCell_fst_val_eq_row hp hq hs hd hmass, nwCell_snd_val_eq_col hp hq hs hd hmass]
  dsimp only
  split_ifs <;>
  · dsimp only; rw [inv.remSupply_eq, inv.remDemand_eq]
    simp only [min_def]; split_ifs <;> linarith

/-- Every shipped quantity `nwStepVal s d t` is nonnegative for balanced nonnegative data. -/
theorem nwStepVal_nonneg {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    0 ≤ nwStepVal s d t := by
  have inv := nwInv_of_lt hp hq hs hd hmass t.val t.isLt
  rw [nwStepVal_eq hp hq hs hd hmass t, nwCell_fst_val_eq_row hp hq hs hd hmass,
    nwCell_snd_val_eq_col hp hq hs hd hmass]
  have hle := le_min inv.max_le_s inv.max_le_d
  linarith

/-- Along the northwest-corner trajectory, the supply prefix sum before `(nwCell t).1` does not
exceed the demand prefix sum through `(nwCell t).2`. -/
theorem nwCell_prefixSum_row_le_col_succ {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    TauCeti.prefixSum (nwCell s d hp hq t).1.val s ≤
      TauCeti.prefixSum ((nwCell s d hp hq t).2.val + 1) d := by
  have inv := nwInv_of_lt hp hq hs hd hmass t.val t.isLt
  rw [nwCell_fst_val_eq_row hp hq hs hd hmass, nwCell_snd_val_eq_col hp hq hs hd hmass]
  exact (le_max_left _ _).trans inv.max_le_d

/-- Along the northwest-corner trajectory, the demand prefix sum before `(nwCell t).2` does not
exceed the supply prefix sum through `(nwCell t).1`. -/
theorem nwCell_prefixSum_col_le_row_succ {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    TauCeti.prefixSum (nwCell s d hp hq t).2.val d ≤
      TauCeti.prefixSum ((nwCell s d hp hq t).1.val + 1) s := by
  have inv := nwInv_of_lt hp hq hs hd hmass t.val t.isLt
  rw [nwCell_fst_val_eq_row hp hq hs hd hmass, nwCell_snd_val_eq_col hp hq hs hd hmass]
  exact (le_max_right _ _).trans inv.max_le_s

/-- Characterization of a downward move `nwMove s d t = .down` in terms of prefix sums. -/
theorem nwMove_eq_down_iff {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 2)) :
    nwMove s d t = .down ↔
      (nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1 < p ∧
        TauCeti.prefixSum ((nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1) s ≤
          TauCeti.prefixSum ((nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1) d := by
  set t₀ : Fin (p + q - 1) := ⟨t.val, by omega⟩
  have inv := nwInv_of_lt hp hq hs hd hmass t.val t₀.isLt
  rw [nwMove_apply, nwStep_of_lt _ inv.row_lt inv.col_lt,
    nwCell_fst_val_eq_row hp hq hs hd hmass t₀, nwCell_snd_val_eq_col hp hq hs hd hmass t₀]
  dsimp only
  set r := (nwStateAt s d t.val).row
  set c := (nwStateAt s d t.val).col
  set M := max (TauCeti.prefixSum r s) (TauCeti.prefixSum c d)
  set A := TauCeti.prefixSum (r + 1) s
  set B := TauCeti.prefixSum (c + 1) d
  have hδ : Function.update (nwStateAt s d t.val).remSupply ⟨r, inv.row_lt⟩
      ((nwStateAt s d t.val).remSupply ⟨r, inv.row_lt⟩ -
        min ((nwStateAt s d t.val).remSupply ⟨r, inv.row_lt⟩)
          ((nwStateAt s d t.val).remDemand ⟨c, inv.col_lt⟩)) ⟨r, inv.row_lt⟩ =
      A - min A B := by
    rw [Function.update_self, inv.remSupply_eq, inv.remDemand_eq]
    change (A - M) - min (A - M) (B - M) = A - min A B
    simp only [min_def]; split_ifs <;> linarith
  split_ifs with hcond
  · simp only [true_iff]; rw [hδ] at hcond; refine ⟨hcond.2, ?_⟩
    by_contra hlt; push Not at hlt; have h0 := hcond.1; rw [min_eq_right hlt.le] at h0; linarith
  · simp only [false_iff]; rintro ⟨hr1, hAB⟩; apply hcond; refine ⟨?_, hr1⟩
    rw [hδ, min_eq_left hAB, sub_self]

/-- Characterization of a rightward move `nwMove s d t = .right` in terms of prefix sums. -/
theorem nwMove_eq_right_iff {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 2)) :
    nwMove s d t = .right ↔
      TauCeti.prefixSum ((nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1) d <
          TauCeti.prefixSum ((nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1) s ∨
        (nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1 = p := by
  have hcases : nwMove s d t = .right ↔ nwMove s d t ≠ .down := by cases nwMove s d t <;> simp
  rw [hcases, ne_eq, nwMove_eq_down_iff hp hq hs hd hmass t]
  have hi := (nwCell s d hp hq ⟨t.val, by omega⟩).1.isLt
  constructor
  · intro h
    by_cases hr1 : (nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1 < p
    · left; by_contra hle; push Not at hle; exact h ⟨hr1, hle⟩
    · right; omega
  · rintro (hlt | heq) ⟨hr1, hle⟩ <;> [linarith; omega]

private lemma nwStateAt_succ_coords {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 2)) :
    (nwMove s d t = .down →
      (nwStateAt s d (t.val + 1)).row = (nwStateAt s d t.val).row + 1 ∧
      (nwStateAt s d (t.val + 1)).col = (nwStateAt s d t.val).col) ∧
    (nwMove s d t = .right →
      (nwStateAt s d (t.val + 1)).row = (nwStateAt s d t.val).row ∧
      (nwStateAt s d (t.val + 1)).col = (nwStateAt s d t.val).col + 1) := by
  have inv₀ := nwInv_of_lt hp hq hs hd hmass t.val (by omega)
  have hstep := nwStep_of_lt (nwStateAt s d t.val) inv₀.row_lt inv₀.col_lt
  rw [nwMove_apply, nwStateAt_succ, hstep]
  dsimp only
  split_ifs <;> simp

/-- A downward move at step `t` implies `(nwCell t).1 + 1 < p`. -/
theorem nwCell_fst_lt_of_down {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t : Fin (p + q - 2)} (h : nwMove s d t = .down) :
    (nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1 < p :=
  ((nwMove_eq_down_iff hp hq hs hd hmass t).mp h).1

/-- Transition of `nwCell` across a downward move `nwMove s d t = .down`. -/
theorem nwCell_succ_of_down {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t : Fin (p + q - 2)} (h : nwMove s d t = .down) :
    nwCell s d hp hq ⟨t.val + 1, by omega⟩ =
      (⟨(nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1,
          nwCell_fst_lt_of_down hp hq hs hd hmass h⟩,
       (nwCell s d hp hq ⟨t.val, by omega⟩).2) := by
  obtain ⟨hr, hc⟩ := (nwStateAt_succ_coords hp hq hs hd hmass t).1 h
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [nwCell_fst_val_eq_row hp hq hs hd hmass ⟨t.val + 1, by omega⟩, hr,
      ← nwCell_fst_val_eq_row hp hq hs hd hmass ⟨t.val, by omega⟩]
  · rw [nwCell_snd_val_eq_col hp hq hs hd hmass ⟨t.val + 1, by omega⟩, hc,
      ← nwCell_snd_val_eq_col hp hq hs hd hmass ⟨t.val, by omega⟩]

/-- A rightward move at step `t` implies `(nwCell t).2 + 1 < q`. -/
theorem nwCell_snd_lt_of_right {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t : Fin (p + q - 2)} (h : nwMove s d t = .right) :
    (nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1 < q := by
  have hc := ((nwStateAt_succ_coords hp hq hs hd hmass t).2 h).2
  have inv₁ := nwInv_of_lt hp hq hs hd hmass (t.val + 1) (by omega)
  rw [nwCell_snd_val_eq_col hp hq hs hd hmass ⟨t.val, by omega⟩, ← hc]
  exact inv₁.col_lt

/-- Transition of `nwCell` across a rightward move `nwMove s d t = .right`. -/
theorem nwCell_succ_of_right {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t : Fin (p + q - 2)} (h : nwMove s d t = .right) :
    nwCell s d hp hq ⟨t.val + 1, by omega⟩ =
      ((nwCell s d hp hq ⟨t.val, by omega⟩).1,
       ⟨(nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1,
          nwCell_snd_lt_of_right hp hq hs hd hmass h⟩) := by
  obtain ⟨hr, hc⟩ := (nwStateAt_succ_coords hp hq hs hd hmass t).2 h
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [nwCell_fst_val_eq_row hp hq hs hd hmass ⟨t.val + 1, by omega⟩, hr,
      ← nwCell_fst_val_eq_row hp hq hs hd hmass ⟨t.val, by omega⟩]
  · rw [nwCell_snd_val_eq_col hp hq hs hd hmass ⟨t.val + 1, by omega⟩, hc,
      ← nwCell_snd_val_eq_col hp hq hs hd hmass ⟨t.val, by omega⟩]

/-- Off the northwest-corner path `nwPath s d`, entries of `nwMatrix s d` vanish. -/
theorem nwMatrix_apply_of_notMem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    {i : Fin p} {j : Fin q} (h : (i, j) ∉ nwPath s d) :
    nwMatrix s d i j = 0 := by
  rw [nwMatrix_apply]
  exact Finset.sum_eq_zero fun t ht ↦ False.elim (h ⟨t, (Finset.mem_filter.mp ht).2⟩)

/-- Along the northwest-corner path, `nwMatrix` recovers the shipped step quantity `nwStepVal`. -/
theorem nwMatrix_nwCell {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 1)) :
    nwMatrix s d (nwCell s d hp hq t).1 (nwCell s d hp hq t).2 = nwStepVal s d t := by
  rw [nwMatrix_apply_eq s d hp hq]
  refine Finset.sum_eq_single t (fun t' ht' hne ↦ ?_) (fun ht ↦ ?_)
  · exact False.elim (hne (nwCell_injective hp hq hs hd hmass (Finset.mem_filter.mp ht').2))
  · exact False.elim (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))

/-! ### 3. Primal feasibility and integrality of `nwMatrix` -/

/-- All entries of `nwMatrix s d` are nonnegative for balanced nonnegative inputs. -/
theorem nwMatrix_nonneg {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (i : Fin p) (j : Fin q) :
    0 ≤ nwMatrix s d i j := by
  rw [nwMatrix_apply]
  exact Finset.sum_nonneg fun t _ ↦ nwStepVal_nonneg i.pos j.pos hs hd hmass t

private lemma rem_eq_sub_sum {N : ℕ} {α : Type*} [DecidableEq α]
    (rem : ℕ → α → ℝ) (coord : Fin N → α) (stepVal : Fin N → ℝ) (init : α → ℝ)
    (h0 : ∀ a, rem 0 a = init a)
    (hstep : ∀ (k : ℕ) (hk : k < N) (a : α),
      rem (k + 1) a = rem k a - if coord ⟨k, hk⟩ = a then stepVal ⟨k, hk⟩ else 0)
    (a : α) :
    ∀ k ≤ N, rem k a = init a - ∑ t : Fin N with t.val < k ∧ coord t = a, stepVal t := by
  intro k hk
  induction k with
  | zero => simp [h0 a]
  | succ k ih =>
    have hklt : k < N := by omega
    have hsum : (∑ t : Fin N with t.val < k + 1 ∧ coord t = a, stepVal t) =
        (∑ t : Fin N with t.val < k ∧ coord t = a, stepVal t) +
          if coord ⟨k, hklt⟩ = a then stepVal ⟨k, hklt⟩ else 0 := by
      simp only [Finset.sum_filter]
      have hlhs := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
        (fun t ↦ if t.val < k + 1 ∧ coord t = a then stepVal t else 0) (Finset.mem_univ ⟨k, hklt⟩)
      have hrhs := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
        (fun t ↦ if t.val < k ∧ coord t = a then stepVal t else 0) (Finset.mem_univ ⟨k, hklt⟩)
      rw [← hlhs, ← hrhs]
      have hrest : (∑ t ∈ Finset.univ.erase ⟨k, hklt⟩,
          if t.val < k + 1 ∧ coord t = a then stepVal t else 0) =
          ∑ t ∈ Finset.univ.erase ⟨k, hklt⟩,
            if t.val < k ∧ coord t = a then stepVal t else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hne : t.val ≠ k := fun hv ↦ (Finset.mem_erase.mp ht).1 (Fin.ext hv)
        simp only [show t.val < k + 1 ↔ t.val < k by omega]
      rw [hrest]
      simp only [Nat.lt_succ_self, true_and, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
      ring
    rw [hstep k hklt a, ih (by omega), hsum]; ring

private lemma nwStepVal_eq_min_rem {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (k : ℕ) (hk : k < p + q - 1) :
    have inv := nwInv_of_lt hp hq hs hd hmass k hk
    nwStepVal s d ⟨k, hk⟩ =
      min ((nwStateAt s d k).remSupply ⟨(nwStateAt s d k).row, inv.row_lt⟩)
        ((nwStateAt s d k).remDemand ⟨(nwStateAt s d k).col, inv.col_lt⟩) := by
  have inv := nwInv_of_lt hp hq hs hd hmass k hk
  rw [nwStepVal_apply, nwStep_of_lt _ inv.row_lt inv.col_lt]; dsimp only; split_ifs <;> rfl

private lemma remSupply_eq_sub_sum {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) :
    ∀ k ≤ p + q - 1, (nwStateAt s d k).remSupply i =
      s i - ∑ t : Fin (p + q - 1) with t.val < k ∧ (nwCell s d hp hq t).1 = i,
        nwStepVal s d t := by
  refine rem_eq_sub_sum (fun k ↦ (nwStateAt s d k).remSupply)
    (fun t ↦ (nwCell s d hp hq t).1) (nwStepVal s d) s (fun _ ↦ rfl) (fun k hk a ↦ ?_) i
  have inv := nwInv_of_lt hp hq hs hd hmass k hk
  have hcell : ⟨(nwStateAt s d k).row, inv.row_lt⟩ = (nwCell s d hp hq ⟨k, hk⟩).1 :=
    Fin.ext (nwCell_fst_val_eq_row hp hq hs hd hmass ⟨k, hk⟩).symm
  have hmin := nwStepVal_eq_min_rem hp hq hs hd hmass k hk
  rw [nwStateAt_succ, nwStep_of_lt _ inv.row_lt inv.col_lt]
  dsimp only
  by_cases hca : (nwCell s d hp hq ⟨k, hk⟩).1 = a
  · simp only [hca, ↓reduceIte]
    split_ifs <;> dsimp only <;> rw [← hmin, hcell, hca, Function.update_self]
  · simp only [hca, ↓reduceIte]
    split_ifs <;> dsimp only <;>
      rw [← hmin, hcell, Function.update_of_ne (Ne.symm hca), sub_zero]

private lemma remDemand_eq_sub_sum {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (j : Fin q) :
    ∀ k ≤ p + q - 1, (nwStateAt s d k).remDemand j =
      d j - ∑ t : Fin (p + q - 1) with t.val < k ∧ (nwCell s d hp hq t).2 = j,
        nwStepVal s d t := by
  refine rem_eq_sub_sum (fun k ↦ (nwStateAt s d k).remDemand)
    (fun t ↦ (nwCell s d hp hq t).2) (nwStepVal s d) d (fun _ ↦ rfl) (fun k hk a ↦ ?_) j
  have inv := nwInv_of_lt hp hq hs hd hmass k hk
  have hcell : ⟨(nwStateAt s d k).col, inv.col_lt⟩ = (nwCell s d hp hq ⟨k, hk⟩).2 :=
    Fin.ext (nwCell_snd_val_eq_col hp hq hs hd hmass ⟨k, hk⟩).symm
  have hmin := nwStepVal_eq_min_rem hp hq hs hd hmass k hk
  rw [nwStateAt_succ, nwStep_of_lt _ inv.row_lt inv.col_lt]
  dsimp only
  by_cases hca : (nwCell s d hp hq ⟨k, hk⟩).2 = a
  · simp only [hca, ↓reduceIte]
    split_ifs <;> dsimp only <;> rw [← hmin, hcell, hca, Function.update_self]
  · simp only [hca, ↓reduceIte]
    split_ifs <;> dsimp only <;>
      rw [← hmin, hcell, Function.update_of_ne (Ne.symm hca), sub_zero]

/-- Row sums of `nwMatrix s d` match `s` for balanced nonnegative supplies and demands. -/
theorem sum_nwMatrix_row {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (i : Fin p) :
    ∑ j : Fin q, nwMatrix s d i j = s i := by
  have hp : 0 < p := i.pos
  have hterm := congrFun (nwStateAt_terminal hp hq hs hd hmass).2.2.1 i
  rw [remSupply_eq_sub_sum hp hq hs hd hmass i (p + q - 1) le_rfl, Pi.zero_apply] at hterm
  have hflt : (Finset.univ.filter fun t : Fin (p + q - 1) ↦
      t.val < p + q - 1 ∧ (nwCell s d hp hq t).1 = i) =
      (Finset.univ.filter fun t : Fin (p + q - 1) ↦ (nwCell s d hp hq t).1 = i) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact t.isLt
  rw [hflt] at hterm
  calc ∑ j : Fin q, nwMatrix s d i j
      = ∑ j : Fin q, ∑ t : Fin (p + q - 1),
          if nwCell s d hp hq t = (i, j) then nwStepVal s d t else 0 := by
        simp [nwMatrix_apply_eq s d hp hq, Finset.sum_filter]
    _ = ∑ t : Fin (p + q - 1), ∑ j : Fin q,
          if nwCell s d hp hq t = (i, j) then nwStepVal s d t else 0 := Finset.sum_comm
    _ = ∑ t : Fin (p + q - 1),
          if (nwCell s d hp hq t).1 = i then nwStepVal s d t else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases hi : (nwCell s d hp hq t).1 = i <;> simp [Prod.ext_iff, hi]
    _ = ∑ t : Fin (p + q - 1) with (nwCell s d hp hq t).1 = i, nwStepVal s d t := by
        rw [Finset.sum_filter]
    _ = s i := by linarith

/-- Column sums of `nwMatrix s d` match `d` for balanced nonnegative supplies and demands. -/
theorem sum_nwMatrix_col {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (j : Fin q) :
    ∑ i : Fin p, nwMatrix s d i j = d j := by
  have hq : 0 < q := j.pos
  have hterm := congrFun (nwStateAt_terminal hp hq hs hd hmass).2.2.2 j
  rw [remDemand_eq_sub_sum hp hq hs hd hmass j (p + q - 1) le_rfl, Pi.zero_apply] at hterm
  have hflt : (Finset.univ.filter fun t : Fin (p + q - 1) ↦
      t.val < p + q - 1 ∧ (nwCell s d hp hq t).2 = j) =
      (Finset.univ.filter fun t : Fin (p + q - 1) ↦ (nwCell s d hp hq t).2 = j) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact t.isLt
  rw [hflt] at hterm
  calc ∑ i : Fin p, nwMatrix s d i j
      = ∑ i : Fin p, ∑ t : Fin (p + q - 1),
          if nwCell s d hp hq t = (i, j) then nwStepVal s d t else 0 := by
        simp [nwMatrix_apply_eq s d hp hq, Finset.sum_filter]
    _ = ∑ t : Fin (p + q - 1), ∑ i : Fin p,
          if nwCell s d hp hq t = (i, j) then nwStepVal s d t else 0 := Finset.sum_comm
    _ = ∑ t : Fin (p + q - 1),
          if (nwCell s d hp hq t).2 = j then nwStepVal s d t else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases hj : (nwCell s d hp hq t).2 = j <;> simp [Prod.ext_iff, hj]
    _ = ∑ t : Fin (p + q - 1) with (nwCell s d hp hq t).2 = j, nwStepVal s d t := by
        rw [Finset.sum_filter]
    _ = d j := by linarith

/-- `nwMatrix s d` has row marginals `s` and column marginals `d` on balanced nonnegative inputs. -/
theorem nwMatrix_hasMarginals {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    Matrix.HasMarginals (nwMatrix s d) s d :=
  (Matrix.hasMarginals_def _ _ _).mpr
    ⟨sum_nwMatrix_row hq hs hd hmass, sum_nwMatrix_col hp hs hd hmass⟩

/-- The northwest-corner matrix `nwMatrix s d` belongs to `Matrix.transportPolytope s d` for
balanced nonnegative supplies and demands. -/
theorem nwMatrix_mem_transportPolytope {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    nwMatrix s d ∈ Matrix.transportPolytope s d :=
  Matrix.mem_transportPolytope.mpr
    ⟨nwMatrix_nonneg hs hd hmass, nwMatrix_hasMarginals hp hq hs hd hmass⟩

/-- Standard-form linear-programming primal feasibility of `nwMatrix s d`. -/
theorem isPrimalFeasible_nwMatrix {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    LinearProgramming.IsPrimalFeasible (Matrix.transportIncMatrix ℝ (Fin p) (Fin q))
      (Sum.elim s d) (Function.uncurry (nwMatrix s d)) :=
  Matrix.isPrimalFeasible_transportIncMatrix_iff.mpr
    (nwMatrix_mem_transportPolytope hp hq hs hd hmass)

private lemma exists_int_update_sub {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ i, ∃ z : ℤ, (z : ℝ) = f i) (i₀ : Fin n) (z : ℤ) (i : Fin n) :
    ∃ w : ℤ, (w : ℝ) = Function.update f i₀ (f i₀ - (z : ℝ)) i := by
  by_cases hi : i = i₀
  · subst hi; obtain ⟨za, hza⟩ := hf i
    rw [Function.update_self, ← hza]
    exact ⟨za - z, by push_cast; ring⟩
  · rw [Function.update_of_ne hi]; exact hf i

private lemma nwStateAt_int_of_int {p q : ℕ} (s₀ : Fin p → ℤ) (d₀ : Fin q → ℤ) :
    ∀ t : ℕ,
      (∀ i, ∃ z : ℤ,
        (z : ℝ) = (nwStateAt (fun i ↦ (s₀ i : ℝ)) (fun j ↦ (d₀ j : ℝ)) t).remSupply i) ∧
      (∀ j, ∃ z : ℤ,
        (z : ℝ) = (nwStateAt (fun i ↦ (s₀ i : ℝ)) (fun j ↦ (d₀ j : ℝ)) t).remDemand j) := by
  intro t
  induction t with
  | zero => exact ⟨fun i ↦ ⟨s₀ i, rfl⟩, fun j ↦ ⟨d₀ j, rfl⟩⟩
  | succ t ih =>
    rcases ih with ⟨ihs, ihd⟩
    set st := nwStateAt (fun i ↦ (s₀ i : ℝ)) (fun j ↦ (d₀ j : ℝ)) t
    rw [nwStateAt_succ, nwStep_def]; dsimp only
    split_ifs with h hcond
    · obtain ⟨za, hza⟩ := ihs ⟨st.row, h.1⟩
      obtain ⟨zb, hzb⟩ := ihd ⟨st.col, h.2⟩
      have hmin : min (st.remSupply ⟨st.row, h.1⟩) (st.remDemand ⟨st.col, h.2⟩) =
          ((min za zb : ℤ) : ℝ) := by rw [← hza, ← hzb, Int.cast_min]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only <;> rw [hmin]
      · exact exists_int_update_sub ihs ⟨st.row, h.1⟩ (min za zb) i
      · exact exists_int_update_sub ihd ⟨st.col, h.2⟩ (min za zb) j
    · obtain ⟨za, hza⟩ := ihs ⟨st.row, h.1⟩
      obtain ⟨zb, hzb⟩ := ihd ⟨st.col, h.2⟩
      have hmin : min (st.remSupply ⟨st.row, h.1⟩) (st.remDemand ⟨st.col, h.2⟩) =
          ((min za zb : ℤ) : ℝ) := by rw [← hza, ← hzb, Int.cast_min]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only <;> rw [hmin]
      · exact exists_int_update_sub ihs ⟨st.row, h.1⟩ (min za zb) i
      · exact exists_int_update_sub ihd ⟨st.col, h.2⟩ (min za zb) j
    · exact ⟨ihs, ihd⟩

/-- When the supply and demand vectors are integer-valued, the northwest-corner solution
`nwMatrix` has integer entries (`intPoints (Fin p × Fin q)`). -/
theorem nwMatrix_int_of_int {p q : ℕ} (s₀ : Fin p → ℤ) (d₀ : Fin q → ℤ) :
    Function.uncurry (nwMatrix (fun i ↦ (s₀ i : ℝ)) (fun j ↦ (d₀ j : ℝ))) ∈
      intPoints (Fin p × Fin q) := by
  set s : Fin p → ℝ := fun i ↦ (s₀ i : ℝ)
  set d : Fin q → ℝ := fun j ↦ (d₀ j : ℝ)
  have hstepInt : ∀ t : Fin (p + q - 1), ∃ z : ℤ, (z : ℝ) = nwStepVal s d t := by
    intro t
    obtain ⟨ihs, ihd⟩ := nwStateAt_int_of_int s₀ d₀ t.val
    rw [nwStepVal_apply, nwStep_def]; dsimp only
    split_ifs with h hcond
    · obtain ⟨za, hza⟩ := ihs ⟨(nwStateAt s d t.val).row, h.1⟩
      obtain ⟨zb, hzb⟩ := ihd ⟨(nwStateAt s d t.val).col, h.2⟩
      exact ⟨min za zb, by dsimp; rw [← hza, ← hzb, Int.cast_min]⟩
    · obtain ⟨za, hza⟩ := ihs ⟨(nwStateAt s d t.val).row, h.1⟩
      obtain ⟨zb, hzb⟩ := ihd ⟨(nwStateAt s d t.val).col, h.2⟩
      exact ⟨min za zb, by dsimp; rw [← hza, ← hzb, Int.cast_min]⟩
    · exact ⟨0, Int.cast_zero⟩
  choose zt hzt using hstepInt
  rw [mem_intPoints_iff]
  rintro ⟨i, j⟩
  refine ⟨∑ t : Fin (p + q - 1) with nwCell s d i.pos j.pos t = (i, j), zt t, ?_⟩
  change _ = nwMatrix s d i j
  rw [nwMatrix_apply]
  simp only [Int.cast_sum, hzt]

end Papers.arxiv_2602_15151
