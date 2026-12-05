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

public import Papers.arxiv_2608_08296.AggregateBisect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Aggregate Sparsification Isolated-Pool Invariant, Classification, and Child Counts

This module defines the level-`j` isolated-pool invariant `IsoPoolInv` and implements the
classification and child-offset computation passes of a bisection level in
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L273–306):

1. `IsoPoolInv`: tracks the flat append-only pool `isoPool[0..isoPoolEnd)` and per-slot descriptor
   tables `(isoStart, isoLen)` indexed by `(q, ℓ) ∈ [0, 2^t) × [0, t]`.
2. `aggLevelClassifyProg`: runs `aggFlagPrefixProg` four times for `(side, isAct) ∈ {0,1}²`.
3. `aggLevelCountsProg`: computes per-child active and newly-isolated counts `childActLen`,
   `childIsoLen`, their exclusive prefix sums `nextActOff`, `newIsoOff`, and allocates
   `nextActData`.

## Main definitions

- `IsoPoolInv`: isolated-vertex pool and slot-table invariant at recursion level `j ≤ t`.
- `aggLevelClassifyProg`: 4-bucket classification & exclusive prefix-sum pass.
- `aggLevelCountsProg`: child bucket-size and prefix-offset computation pass.

## Main results

- `prefixSum_mono`, `prefixSum_surj_range`: monotonicity and discrete intermediate-value
  surjectivity for `{0, 1}` prefix sums.
- `eval_aggLevelClassifyProg`: exact 4-bucket flag and prefix-sum specification.
- `eval_aggLevelCountsProg`: exact child counts, offsets, and total conservation `nextNAct +
  newIsoTotal = N_act`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Isolated-Vertex Pool Invariant (`IsoPoolInv`) and `{0, 1}` Prefix-Sum Helpers -/

/-- Level-`j` isolated-vertex pool invariant for `Theorem~\ref{cor:aggregate-sparsification}`
(`main.tex` L291–295). Newly isolated vertices at level `ℓ ≤ j` in part `p_ℓ < 2 ^ ℓ` are appended
to `isoPool[0..isoPoolEnd)` and recorded at slot `(p_ℓ * 2 ^ (t - ℓ)) * (t + 1) + ℓ` in
`(isoStart, isoLen)`. -/
structure IsoPoolInv {n : ℕ} (mem : Mem)
    (leftDel rightDel isoPool isoStart isoLen : ArrId)
    (t j isoPoolEnd : ℕ) (partOf : Fin n → Fin (2 ^ j)) : Prop where
  /-- Current recursion depth does not exceed `t`. -/
  j_le : j ≤ t
  /-- Pool size never exceeds `n`. -/
  end_le : isoPoolEnd ≤ n
  /-- Every entry in `isoPool[0..isoPoolEnd)` is a valid vertex index `< n`. -/
  pool_lt : ∀ idx < isoPoolEnd, mem isoPool idx < n
  /-- Entries of `isoPool[0..isoPoolEnd)` are pairwise distinct. -/
  pool_nodup : ∀ i₁ < isoPoolEnd, ∀ i₂ < isoPoolEnd,
    mem isoPool i₁ = mem isoPool i₂ → i₁ = i₂
  /-- Every entry in `isoPool[0..isoPoolEnd)` is currently isolated (`leftDel = rightDel`). -/
  pool_iso : ∀ idx < isoPoolEnd,
    mem leftDel (mem isoPool idx) = mem rightDel (mem isoPool idx)
  /-- Every slot `[isoStart[s], isoStart[s] + isoLen[s])` lies inside `[0, isoPoolEnd)`. -/
  slot_bounds : ∀ q < 2 ^ t, ∀ ℓ ≤ t,
    mem isoStart (q * (t + 1) + ℓ) + mem isoLen (q * (t + 1) + ℓ) ≤ isoPoolEnd
  /-- Slots for future levels `ℓ > j` are empty. -/
  slot_zero_of_gt : ∀ q < 2 ^ t, ∀ ℓ ≤ t, j < ℓ →
    mem isoLen (q * (t + 1) + ℓ) = 0
  /-- Nonempty slots lie at leftmost leaves of level-`j` parts (`q % 2^(t - j) = 0`). -/
  slot_aligned : ∀ q < 2 ^ t, ∀ ℓ ≤ t, 0 < mem isoLen (q * (t + 1) + ℓ) →
    q % 2 ^ (t - j) = 0
  /-- Distinct `(q, ℓ)` slots occupy disjoint index intervals in `isoPool`. -/
  slot_disj : ∀ q₁ < 2 ^ t, ∀ ℓ₁ ≤ t, ∀ q₂ < 2 ^ t, ∀ ℓ₂ ≤ t,
    (q₁ ≠ q₂ ∨ ℓ₁ ≠ ℓ₂) → ∀ idx,
    mem isoStart (q₁ * (t + 1) + ℓ₁) ≤ idx →
    idx < mem isoStart (q₁ * (t + 1) + ℓ₁) + mem isoLen (q₁ * (t + 1) + ℓ₁) →
    mem isoStart (q₂ * (t + 1) + ℓ₂) ≤ idx →
    idx < mem isoStart (q₂ * (t + 1) + ℓ₂) + mem isoLen (q₂ * (t + 1) + ℓ₂) → False
  /-- Isolated vertices of part `p` are exactly the union of slots at leaf `p * 2^(t - j)`. -/
  slot_mem : ∀ (p : Fin (2 ^ j)) (v : Fin n),
    (∃ ℓ ≤ t, ∃ r < mem isoLen ((p.1 * 2 ^ (t - j)) * (t + 1) + ℓ),
      mem isoPool (mem isoStart ((p.1 * 2 ^ (t - j)) * (t + 1) + ℓ) + r) = v.1) ↔
      (partOf v = p ∧ mem leftDel v.1 = mem rightDel v.1)

/-- Monotonicity of prefix sums of `ℕ`-valued functions. -/
theorem prefixSum_mono {f : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.range a, f i ≤ ∑ i ∈ Finset.range b, f i :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Strict increase of prefix sums at an index where `f a = 1`. -/
theorem prefixSum_lt_of_one {f : ℕ → ℕ} {a b : ℕ} (h : a < b) (hf : f a = 1) :
    ∑ i ∈ Finset.range a, f i < ∑ i ∈ Finset.range b, f i := by
  have h1 : ∑ i ∈ Finset.range (a + 1), f i = (∑ i ∈ Finset.range a, f i) + 1 := by
    rw [Finset.sum_range_succ, hf]
  have h2 := prefixSum_mono (f := f) (show a + 1 ≤ b by omega)
  omega

/-- Discrete intermediate-value surjectivity for exclusive prefix sums of `{0, 1}` sequences. -/
theorem prefixSum_surj_range {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) {lo hi r : ℕ} (hlo : lo ≤ hi)
    (hr : r < (∑ i ∈ Finset.range hi, f i) - ∑ i ∈ Finset.range lo, f i) :
    ∃ idx, lo ≤ idx ∧ idx < hi ∧ f idx = 1 ∧
      (∑ i ∈ Finset.range idx, f i) - ∑ i ∈ Finset.range lo, f i = r := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst this; simp at hr
  | succ k ih =>
    by_cases hEq : lo = k + 1
    · subst hEq; simp at hr
    · have hlo' : lo ≤ k := by omega
      have hMono := prefixSum_mono (f := f) hlo'
      rw [Finset.sum_range_succ] at hr
      have hfk := hf k
      by_cases hLt : r < (∑ i ∈ Finset.range k, f i) - ∑ i ∈ Finset.range lo, f i
      · rcases ih hlo' hLt with ⟨idx, h1, h2, h3, h4⟩
        exact ⟨idx, h1, by omega, h3, h4⟩
      · exact ⟨k, hlo', by omega, by omega, by omega⟩

/-- Telescoping sum of differences along a nondecreasing sequence `a 0 ≤ a 1 ≤ ... ≤ a P`. -/
theorem sum_telescoping_sub {a : ℕ → ℕ} {P : ℕ} (hMono : ∀ p < P, a p ≤ a (p + 1)) :
    ∑ p ∈ Finset.range P, (a (p + 1) - a p) = a P - a 0 := by
  induction P with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun p hp ↦ hMono p (by omega))]
    have h0k : a 0 ≤ a k := by
      clear ih
      induction k with
      | zero => exact le_refl _
      | succ j ihj => exact le_trans (ihj (fun p hp ↦ hMono p (by omega))) (hMono j (by omega))
    have hks := hMono k (by omega)
    omega

/-- Splitting a sum over `range (2 * P)` into pairs `(2 * p, 2 * p + 1)`. -/
theorem sum_range_two_mul (g : ℕ → ℕ) (P : ℕ) :
    ∑ c ∈ Finset.range (2 * P), g c = ∑ p ∈ Finset.range P, (g (2 * p) + g (2 * p + 1)) := by
  induction P with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-! ### Four-Bucket Classification Pass (`aggLevelClassifyProg`) -/

/-- Classifies all `N_act = actOff[P]` active vertices into four `{0, 1}` flag arrays and their
exclusive prefix sums:
- `(arr 14, arr 15)`: `side = 0, active`
- `(arr 16, arr 17)`: `side = 1, active`
- `(arr 18, arr 19)`: `side = 0, newly isolated`
- `(arr 20, arr 21)`: `side = 1, newly isolated`
Sets `env 8 := N_act`. -/
def aggLevelClassifyProg : PRAMProg :=
  .seq (.setReg 8 (.load 7 (.reg 2))) <|
  .seq (.call [.reg 8] [0, 2, 3, 6] [14] [14, 15] (aggFlagPrefixProg 0 1)) <|
  .seq (.call [.reg 8] [0, 2, 3, 6] [14] [16, 17] (aggFlagPrefixProg 1 1)) <|
  .seq (.call [.reg 8] [0, 2, 3, 6] [14] [18, 19] (aggFlagPrefixProg 0 0)) <|
  .call [.reg 8] [0, 2, 3, 6] [14] [20, 21] (aggFlagPrefixProg 1 0)

/-- Exact specification of `aggLevelClassifyProg` on a CREW PRAM. -/
theorem eval_aggLevelClassifyProg {w n P N_act : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (he2 : s.env 2 = P) (hN : s.mem (s.arrEnv 7) P = N_act)
    (hBound : 8 * (n + N_act + P + 2) < 2 ^ w)
    (hFresh : ∀ reg ∈ [0, 2, 3, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hActLt : ∀ idx < N_act, s.mem (s.arrEnv 0) idx < n)
    (hDelFit : ∀ idx < N_act,
      s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) < 2 ^ w ∧
      s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) < 2 ^ w)
    (hSide01 : ∀ idx < N_act, s.mem (s.arrEnv 6) (s.mem (s.arrEnv 0) idx) ≤ 1) :
    let f : ℕ → ℕ → ℕ → ℕ := fun ws wa idx ↦
      if s.mem (s.arrEnv 6) (s.mem (s.arrEnv 0) idx) = ws ∧
         (if s.mem (s.arrEnv 2) (s.mem (s.arrEnv 0) idx) <
             s.mem (s.arrEnv 3) (s.mem (s.arrEnv 0) idx) then 1 else 0) = wa
      then 1 else 0
    ∃ s' W D R T,
      Eval .crew w aggLevelClassifyProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 8 = N_act ∧
      (∀ r, r ≠ 8 → r ≠ 14 → s'.env r = s.env r) ∧
      (∀ r, r < 14 ∨ 21 < r → s'.arrEnv r = s.arrEnv r) ∧
      (∀ r, 14 ≤ r → r ≤ 21 →
        AllocUnder s.scope s.nextArr (s'.arrEnv r) ∧
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ idx < N_act,
        s'.mem (s'.arrEnv 14) idx = f 0 1 idx ∧
        s'.mem (s'.arrEnv 16) idx = f 1 1 idx ∧
        s'.mem (s'.arrEnv 18) idx = f 0 0 idx ∧
        s'.mem (s'.arrEnv 20) idx = f 1 0 idx) ∧
      (∀ i ≤ N_act,
        s'.mem (s'.arrEnv 15) i = ∑ idx ∈ Finset.range i, f 0 1 idx ∧
        s'.mem (s'.arrEnv 17) i = ∑ idx ∈ Finset.range i, f 1 1 idx ∧
        s'.mem (s'.arrEnv 19) i = ∑ idx ∈ Finset.range i, f 0 0 idx ∧
        s'.mem (s'.arrEnv 21) i = ∑ idx ∈ Finset.range i, f 1 0 idx) ∧
      W ≤ 1700 * (N_act + 1) ∧ D ≤ 900 * (Nat.clog 2 N_act + 1) := by
  intro f
  let s1 : PRAMState := s.setReg 8 N_act
  have hE1 : Eval .crew w (.setReg 8 (.load 7 (.reg 2))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he2]; omega)) (by simp [he2, hN]; omega))
      (by simp [he2, hN]) (by funext p; rfl)
  -- Helper to execute one `aggFlagPrefixProg ws wa` call from any intermediate state `st`
  have hStep : ∀ (st : PRAMState) (ws wa dstF dstP : ℕ),
      ws ≤ 1 → wa ≤ 1 → dstF ≠ dstP →
      st.scope = s.scope → s.nextArr ≤ st.nextArr →
      st.env 8 = N_act →
      st.arrEnv 0 = s.arrEnv 0 → st.arrEnv 2 = s.arrEnv 2 →
      st.arrEnv 3 = s.arrEnv 3 → st.arrEnv 6 = s.arrEnv 6 →
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) →
      ∃ st' Wc Dc Rc Tc,
        Eval .crew w (.call [.reg 8] [0, 2, 3, 6] [14] [dstF, dstP] (aggFlagPrefixProg ws wa))
          st st' Wc Dc Rc Tc ∧
        st'.scope = s.scope ∧ st.nextArr < st'.nextArr ∧
        (∀ r, r ≠ 14 → st'.env r = st.env r) ∧
        (∀ r, r ≠ dstF → r ≠ dstP → st'.arrEnv r = st.arrEnv r) ∧
        AllocUnder s.scope s.nextArr (st'.arrEnv dstF) ∧
        AllocUnder s.scope s.nextArr (st'.arrEnv dstP) ∧
        ¬ AllocUnder st'.scope st'.nextArr (st'.arrEnv dstF) ∧
        ¬ AllocUnder st'.scope st'.nextArr (st'.arrEnv dstP) ∧
        (∀ aid j, ¬ AllocUnder st.scope st.nextArr aid → st'.mem aid j = st.mem aid j) ∧
        (∀ idx < N_act, st'.mem (st'.arrEnv dstF) idx = f ws wa idx) ∧
        (∀ i ≤ N_act, st'.mem (st'.arrEnv dstP) i = ∑ idx ∈ Finset.range i, f ws wa idx) ∧
        Wc ≤ 410 * (N_act + 1) ∧ Dc ≤ 210 * (Nat.clog 2 N_act + 1) := by
    intro st ws wa dstF dstP hws hwa hne hSc hNx hE8 ha0 ha2 ha3 ha6 hPres
    have hM0 : ∀ j, st.mem (s.arrEnv 0) j = s.mem (s.arrEnv 0) j :=
      fun j ↦ hPres _ j (hFresh 0 (by decide))
    have hM2 : ∀ j, st.mem (s.arrEnv 2) j = s.mem (s.arrEnv 2) j :=
      fun j ↦ hPres _ j (hFresh 2 (by decide))
    have hM3 : ∀ j, st.mem (s.arrEnv 3) j = s.mem (s.arrEnv 3) j :=
      fun j ↦ hPres _ j (hFresh 3 (by decide))
    have hM6 : ∀ j, st.mem (s.arrEnv 6) j = s.mem (s.arrEnv 6) j :=
      fun j ↦ hPres _ j (hFresh 6 (by decide))
    let sc : PRAMState :=
      { mem := st.mem
        env := fun i ↦ ([WExpr.reg 8].map (WExpr.eval w st.mem st.arrEnv st.env)).getD i 0
        arrEnv := fun i ↦ st.arrEnv ([0, 2, 3, 6].getD i 0)
        scope := st.nextArr :: st.scope
        nextArr := 0 }
    have hsc0 : sc.env 0 = N_act := hE8
    have hsca0 : sc.arrEnv 0 = s.arrEnv 0 := ha0
    have hsca1 : sc.arrEnv 1 = s.arrEnv 2 := ha2
    have hsca2 : sc.arrEnv 2 = s.arrEnv 3 := ha3
    have hsca3 : sc.arrEnv 3 = s.arrEnv 6 := ha6
    rcases eval_aggFlagPrefixProg (w := w) (n := n) (N_act := N_act) (wantSide := ws)
        (wantAct := wa) (s := sc) hw hws hwa (by omega) hsc0
        (fun idx hi ↦ by
          rw [hsca0]; change st.mem (s.arrEnv 0) idx < n; rw [hM0]; exact hActLt idx hi)
        (fun idx hi ↦ by
          rw [hsca0, hsca1, hsca2]
          change st.mem (s.arrEnv 2) (st.mem (s.arrEnv 0) idx) < _ ∧
            st.mem (s.arrEnv 3) (st.mem (s.arrEnv 0) idx) < _
          rw [hM0, hM2, hM3]; exact hDelFit idx hi)
        (fun idx hi ↦ by
          rw [hsca0, hsca3]; change st.mem (s.arrEnv 6) (st.mem (s.arrEnv 0) idx) ≤ 1
          rw [hM0, hM6]; exact hSide01 idx hi) with
      ⟨sb, Wb, Db, Rb, Tb, hEb, _, _, hA0, hA1, _, _, _, _, hFlg, hPre, hTb, hWb, hDb⟩
    have hFltEq : ∀ idx < N_act,
        (if sc.mem (sc.arrEnv 3) (sc.mem (sc.arrEnv 0) idx) = ws ∧
            (if sc.mem (sc.arrEnv 1) (sc.mem (sc.arrEnv 0) idx) <
                sc.mem (sc.arrEnv 2) (sc.mem (sc.arrEnv 0) idx) then 1 else 0) = wa
          then 1 else 0) = f ws wa idx := fun idx _ ↦ by
      rw [hsca0, hsca1, hsca2, hsca3]
      change (if st.mem (s.arrEnv 6) (st.mem (s.arrEnv 0) idx) = ws ∧
          (if st.mem (s.arrEnv 2) (st.mem (s.arrEnv 0) idx) <
              st.mem (s.arrEnv 3) (st.mem (s.arrEnv 0) idx) then 1 else 0) = wa
        then 1 else 0) = f ws wa idx
      rw [hM0, hM2, hM3, hM6]
    have hCall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 8])
      (arrArgs := [0, 2, 3, 6]) (retRegs := [14]) (retArrs := [dstF, dstP])
      (body := aggFlagPrefixProg ws wa) (s := st)
      (fun e he ↦ by
        simp only [List.mem_singleton] at he; subst he
        exact WExpr.fits_reg (by rw [hE8]; omega)) hEb
    set st' : PRAMState :=
      { st with
        mem := sb.mem
        env := writeRegs st.env [14] ((List.range 1).map sb.env)
        arrEnv := writeRegs st.arrEnv [dstF, dstP] ((List.range 2).map sb.arrEnv)
        nextArr := st.nextArr + 1 }
    have hstF : st'.arrEnv dstF = sb.arrEnv 0 := by
      simp [st', List.range_succ, Function.update_of_ne hne]
    have hstP : st'.arrEnv dstP = sb.arrEnv 1 := by
      simp [st', List.range_succ]
    refine ⟨st', _, _, _, _, hCall, hSc, by change st.nextArr < st.nextArr + 1; omega,
      fun r hr ↦ by simp [st', List.range_succ, Function.update_of_ne hr],
      fun r h1 h2 ↦ by
        simp [st', List.range_succ, Function.update_of_ne h1, Function.update_of_ne h2],
      by
        rw [hstF]; exact AllocUnder.mono hNx (AllocUnder.of_child (by simpa [sc, hSc] using hA0)),
      by
        rw [hstP]; exact AllocUnder.mono hNx (AllocUnder.of_child (by simpa [sc, hSc] using hA1)),
      by
        rw [hstF]; change ¬ AllocUnder st.scope (st.nextArr + 1) (sb.arrEnv 0)
        exact not_allocUnder_succ_of_child hA0,
      by
        rw [hstP]; change ¬ AllocUnder st.scope (st.nextArr + 1) (sb.arrEnv 1)
        exact not_allocUnder_succ_of_child hA1,
      fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb fun hT ↦
        hAu (AllocUnder.of_child (hTb (aid, j) hT)),
      fun idx hi ↦ by rw [hstF]; exact (hFlg idx hi).trans (hFltEq idx hi),
      fun i hi ↦ by
        rw [hstP]
        exact (hPre i hi).trans (Finset.sum_congr rfl fun idx hidx ↦
          hFltEq idx (lt_of_lt_of_le (Finset.mem_range.mp hidx) hi)),
      by simp; omega,
      by
        simp
        omega⟩
  -- Execute the 4 calls in sequence
  rcases hStep s1 0 1 14 15 (by omega) (by omega) (by omega) rfl (le_refl _)
      (by simp [s1]) rfl rfl rfl rfl (fun _ _ _ ↦ rfl) with
    ⟨s2, W2, D2, R2, T2, hE2, hs2Sc, hs2Nx, hs2Env, hs2Arr, hA14, hA15, hNA14, hNA15,
      hs2Pres, hF14, hP15, hW2, hD2⟩
  have hs2P0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ hs2Pres aid j hAu
  rcases hStep s2 1 1 16 17 (by omega) (by omega) (by omega) hs2Sc (le_of_lt hs2Nx)
      (by rw [hs2Env 8 (by omega)]; simp [s1])
      (hs2Arr 0 (by omega) (by omega)) (hs2Arr 2 (by omega) (by omega))
      (hs2Arr 3 (by omega) (by omega)) (hs2Arr 6 (by omega) (by omega)) hs2P0 with
    ⟨s3, W3, D3, R3, T3, hE3, hs3Sc, hs3Nx, hs3Env, hs3Arr, hA16, hA17, hNA16, hNA17,
      hs3Pres, hF16, hP17, hW3, hD3⟩
  have hs3P0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs3Pres aid j (fun hA ↦ hAu (AllocUnder.mono (le_of_lt hs2Nx) (hs2Sc ▸ hA)))).trans
        (hs2P0 aid j hAu)
  rcases hStep s3 0 0 18 19 (by omega) (by omega) (by omega) hs3Sc (le_of_lt (lt_trans hs2Nx hs3Nx))
      (by rw [hs3Env 8 (by omega), hs2Env 8 (by omega)]; simp [s1])
      ((hs3Arr 0 (by omega) (by omega)).trans (hs2Arr 0 (by omega) (by omega)))
      ((hs3Arr 2 (by omega) (by omega)).trans (hs2Arr 2 (by omega) (by omega)))
      ((hs3Arr 3 (by omega) (by omega)).trans (hs2Arr 3 (by omega) (by omega)))
      ((hs3Arr 6 (by omega) (by omega)).trans (hs2Arr 6 (by omega) (by omega))) hs3P0 with
    ⟨s4, W4, D4, R4, T4, hE4, hs4Sc, hs4Nx, hs4Env, hs4Arr, hA18, hA19, hNA18, hNA19,
      hs4Pres, hF18, hP19, hW4, hD4⟩
  have hs4P0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs4Pres aid j (fun hA ↦ hAu (AllocUnder.mono (le_of_lt (lt_trans hs2Nx hs3Nx))
        (hs3Sc ▸ hA)))).trans (hs3P0 aid j hAu)
  rcases hStep s4 1 0 20 21 (by omega) (by omega) (by omega) hs4Sc
      (le_of_lt (lt_trans (lt_trans hs2Nx hs3Nx) hs4Nx))
      (by
        rw [hs4Env 8 (by omega), hs3Env 8 (by omega), hs2Env 8 (by omega)]
        simp [s1])
      ((hs4Arr 0 (by omega) (by omega)).trans ((hs3Arr 0 (by omega) (by omega)).trans
        (hs2Arr 0 (by omega) (by omega))))
      ((hs4Arr 2 (by omega) (by omega)).trans ((hs3Arr 2 (by omega) (by omega)).trans
        (hs2Arr 2 (by omega) (by omega))))
      ((hs4Arr 3 (by omega) (by omega)).trans ((hs3Arr 3 (by omega) (by omega)).trans
        (hs2Arr 3 (by omega) (by omega))))
      ((hs4Arr 6 (by omega) (by omega)).trans ((hs3Arr 6 (by omega) (by omega)).trans
        (hs2Arr 6 (by omega) (by omega)))) hs4P0 with
    ⟨s5, W5, D5, R5, T5, hE5, hs5Sc, hs5Nx, hs5Env, hs5Arr, hA20, hA21, hNA20, hNA21,
      hs5Pres, hF20, hP21, hW5, hD5⟩
  have hs5P0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs5Pres aid j (fun hA ↦ hAu (AllocUnder.mono
        (le_of_lt (lt_trans (lt_trans hs2Nx hs3Nx) hs4Nx)) (hs4Sc ▸ hA)))).trans (hs4P0 aid j hAu)
  have hLiftNA : ∀ {stA stB : PRAMState} {a : ArrId},
      stA.scope = s.scope → stB.scope = s.scope → stA.nextArr ≤ stB.nextArr →
      ¬ AllocUnder stA.scope stA.nextArr a → ¬ AllocUnder stB.scope stB.nextArr a :=
    fun hA hB hle hNA hAu ↦ hNA (hA.symm ▸ AllocUnder.mono hle (hB ▸ hAu))
  have hs5_a14 : s5.arrEnv 14 = s2.arrEnv 14 :=
    (hs5Arr 14 (by omega) (by omega)).trans
      ((hs4Arr 14 (by omega) (by omega)).trans (hs3Arr 14 (by omega) (by omega)))
  have hs5_a15 : s5.arrEnv 15 = s2.arrEnv 15 :=
    (hs5Arr 15 (by omega) (by omega)).trans
      ((hs4Arr 15 (by omega) (by omega)).trans (hs3Arr 15 (by omega) (by omega)))
  have hs5_a16 : s5.arrEnv 16 = s3.arrEnv 16 :=
    (hs5Arr 16 (by omega) (by omega)).trans (hs4Arr 16 (by omega) (by omega))
  have hs5_a17 : s5.arrEnv 17 = s3.arrEnv 17 :=
    (hs5Arr 17 (by omega) (by omega)).trans (hs4Arr 17 (by omega) (by omega))
  have hs5_a18 : s5.arrEnv 18 = s4.arrEnv 18 := hs5Arr 18 (by omega) (by omega)
  have hs5_a19 : s5.arrEnv 19 = s4.arrEnv 19 := hs5Arr 19 (by omega) (by omega)
  have hP2to5 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s5.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres aid j (hLiftNA hs2Sc hs4Sc (le_of_lt (lt_trans hs3Nx hs4Nx)) hNA)).trans
        ((hs4Pres aid j (hLiftNA hs2Sc hs3Sc (le_of_lt hs3Nx) hNA)).trans (hs3Pres aid j hNA))
  have hP3to5 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s5.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres aid j (hLiftNA hs3Sc hs4Sc (le_of_lt hs4Nx) hNA)).trans (hs4Pres aid j hNA)
  refine ⟨s5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    hs5Sc, lt_trans (lt_trans (lt_trans hs2Nx hs3Nx) hs4Nx) hs5Nx,
    by
      rw [hs5Env 8 (by omega), hs4Env 8 (by omega), hs3Env 8 (by omega), hs2Env 8 (by omega)]
      simp [s1],
    fun r h8 h14 ↦ by
      rw [hs5Env r h14, hs4Env r h14, hs3Env r h14, hs2Env r h14]
      simp [s1, Function.update_of_ne h8],
    fun r hr ↦ by
      rw [hs5Arr r (by omega) (by omega), hs4Arr r (by omega) (by omega),
        hs3Arr r (by omega) (by omega), hs2Arr r (by omega) (by omega)]; rfl,
    fun r hr1 hr2 ↦ by
      have hle25 : s2.nextArr ≤ s5.nextArr := le_of_lt (lt_trans (lt_trans hs3Nx hs4Nx) hs5Nx)
      have hle35 : s3.nextArr ≤ s5.nextArr := le_of_lt (lt_trans hs4Nx hs5Nx)
      have hle45 : s4.nextArr ≤ s5.nextArr := le_of_lt hs5Nx
      rcases (show r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hs5_a14 ▸ hA14, hs5_a14 ▸ hLiftNA hs2Sc hs5Sc hle25 hNA14⟩
      · exact ⟨hs5_a15 ▸ hA15, hs5_a15 ▸ hLiftNA hs2Sc hs5Sc hle25 hNA15⟩
      · exact ⟨hs5_a16 ▸ hA16, hs5_a16 ▸ hLiftNA hs3Sc hs5Sc hle35 hNA16⟩
      · exact ⟨hs5_a17 ▸ hA17, hs5_a17 ▸ hLiftNA hs3Sc hs5Sc hle35 hNA17⟩
      · exact ⟨hs5_a18 ▸ hA18, hs5_a18 ▸ hLiftNA hs4Sc hs5Sc hle45 hNA18⟩
      · exact ⟨hs5_a19 ▸ hA19, hs5_a19 ▸ hLiftNA hs4Sc hs5Sc hle45 hNA19⟩
      · exact ⟨hA20, hNA20⟩
      · exact ⟨hA21, hNA21⟩,
    hs5P0,
    fun idx hi ↦
      ⟨by rw [hs5_a14, hP2to5 _ _ hNA14]; exact hF14 idx hi,
       by rw [hs5_a16, hP3to5 _ _ hNA16]; exact hF16 idx hi,
       by rw [hs5_a18, hs5Pres _ _ hNA18]; exact hF18 idx hi,
       hF20 idx hi⟩,
    fun i hi ↦
      ⟨by rw [hs5_a15, hP2to5 _ _ hNA15]; exact hP15 i hi,
       by rw [hs5_a17, hP3to5 _ _ hNA17]; exact hP17 i hi,
       by rw [hs5_a19, hs5Pres _ _ hNA19]; exact hP19 i hi,
       hP21 i hi⟩,
    by omega, by omega⟩

/-! ### Child Counts, Prefix Offsets, and `nextActData` Allocation (`aggLevelCountsProg`) -/

/-- Computes per-child active counts (`arr 22 = childActLen`) and newly-isolated counts
(`arr 23 = childIsoLen`) for all `2 * P` children, runs `prefixSumProg` to obtain
`(env 10 = nextNAct, arr 24 = nextActOff)` and `(env 11 = newIsoTotal, arr 25 = newIsoOff)`, and
allocates `arr 26 = nextActData` of length `nextNAct`. Sets `env 9 := 2 * P`. -/
def aggLevelCountsProg : PRAMProg :=
  .seq (.setReg 9 (.mul (.const 2) (.reg 2))) <|
  .seq (.allocFill 22 15 (.reg 9)
    (.ite (.mod (.reg 15) (.const 2))
      (.sub (.load 17 (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load 17 (.load 7 (.div (.reg 15) (.const 2)))))
      (.sub (.load 15 (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load 15 (.load 7 (.div (.reg 15) (.const 2))))))) <|
  .seq (.allocFill 23 15 (.reg 9)
    (.ite (.mod (.reg 15) (.const 2))
      (.sub (.load 21 (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load 21 (.load 7 (.div (.reg 15) (.const 2)))))
      (.sub (.load 19 (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load 19 (.load 7 (.div (.reg 15) (.const 2))))))) <|
  .seq (.call [.reg 9] [22] [10] [24] prefixSumProg) <|
  .seq (.call [.reg 9] [23] [11] [25] prefixSumProg) <|
  .allocFill 26 15 (.reg 10) (.const 0)

/-- Exact specification of `aggLevelCountsProg` on a CREW PRAM. -/
theorem eval_aggLevelCountsProg {w n P N_act : ℕ} {s : PRAMState}
    {f01 f11 f00 f10 : ℕ → ℕ}
    (hw : 4 ≤ w) (he2 : s.env 2 = P)
    (hBound : 16 * (n + N_act + 2 * P + 2) < 2 ^ w)
    (hFresh : ∀ reg ∈ [7, 15, 17, 19, 21], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hOff0 : s.mem (s.arrEnv 7) 0 = 0)
    (hOffMono : ∀ p < P, s.mem (s.arrEnv 7) p ≤ s.mem (s.arrEnv 7) (p + 1))
    (hOffEnd : s.mem (s.arrEnv 7) P = N_act)
    (hPart1 : ∀ idx < N_act, f01 idx + f11 idx + f00 idx + f10 idx = 1)
    (hPre : ∀ i ≤ N_act,
      s.mem (s.arrEnv 15) i = ∑ idx ∈ Finset.range i, f01 idx ∧
      s.mem (s.arrEnv 17) i = ∑ idx ∈ Finset.range i, f11 idx ∧
      s.mem (s.arrEnv 19) i = ∑ idx ∈ Finset.range i, f00 idx ∧
      s.mem (s.arrEnv 21) i = ∑ idx ∈ Finset.range i, f10 idx) :
    let actLen : ℕ → ℕ := fun c ↦
      let lo := s.mem (s.arrEnv 7) (c / 2)
      let hi := s.mem (s.arrEnv 7) (c / 2 + 1)
      if c % 2 = 0 then (∑ idx ∈ Finset.range hi, f01 idx) - ∑ idx ∈ Finset.range lo, f01 idx
      else (∑ idx ∈ Finset.range hi, f11 idx) - ∑ idx ∈ Finset.range lo, f11 idx
    let isoLenFn : ℕ → ℕ := fun c ↦
      let lo := s.mem (s.arrEnv 7) (c / 2)
      let hi := s.mem (s.arrEnv 7) (c / 2 + 1)
      if c % 2 = 0 then (∑ idx ∈ Finset.range hi, f00 idx) - ∑ idx ∈ Finset.range lo, f00 idx
      else (∑ idx ∈ Finset.range hi, f10 idx) - ∑ idx ∈ Finset.range lo, f10 idx
    ∃ s' W D R T,
      Eval .crew w aggLevelCountsProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 9 = 2 * P ∧
      s'.env 10 = ∑ c ∈ Finset.range (2 * P), actLen c ∧
      s'.env 11 = ∑ c ∈ Finset.range (2 * P), isoLenFn c ∧
      s'.env 10 + s'.env 11 = N_act ∧
      (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 11 → s'.env r = s.env r) ∧
      (∀ r, r < 22 ∨ 26 < r → s'.arrEnv r = s.arrEnv r) ∧
      (∀ r, 22 ≤ r → r ≤ 26 →
        AllocUnder s.scope s.nextArr (s'.arrEnv r) ∧
        ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ a, 22 ≤ a → a ≤ 26 → ∀ b, 22 ≤ b → b ≤ 26 → a ≠ b → s'.arrEnv a ≠ s'.arrEnv b) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ c < 2 * P, s'.mem (s'.arrEnv 22) c = actLen c ∧ s'.mem (s'.arrEnv 23) c = isoLenFn c) ∧
      (∀ c ≤ 2 * P,
        s'.mem (s'.arrEnv 24) c = ∑ i ∈ Finset.range c, actLen i ∧
        s'.mem (s'.arrEnv 25) c = ∑ i ∈ Finset.range c, isoLenFn i) ∧
      W ≤ 1000 * (2 * P + N_act + 1) ∧ D ≤ 400 * (Nat.clog 2 (2 * P) + 1) := by
  intro actLen isoLenFn
  -- Monotonicity of `actOff` up to `P`
  have hOffLe : ∀ p ≤ P, s.mem (s.arrEnv 7) p ≤ N_act := by
    intro p hp
    have hM : ∀ q ≤ P, p ≤ q → s.mem (s.arrEnv 7) p ≤ s.mem (s.arrEnv 7) q := by
      intro q hq hpq
      induction q with
      | zero =>
        have hp0 : p = 0 := by omega
        rw [hp0]
      | succ k ih =>
        by_cases hEq : p = k + 1
        · subst hEq; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (hOffMono k (by omega))
    exact hOffEnd ▸ hM P (le_refl P) hp
  -- Prefix-sum upper bounds (`≤ N_act`)
  have hSumLeN : ∀ (g : ℕ → ℕ), (∀ idx < N_act, g idx ≤ 1) → ∀ i ≤ N_act,
      ∑ idx ∈ Finset.range i, g idx ≤ N_act := fun g hg i hi ↦ by
    calc ∑ idx ∈ Finset.range i, g idx
        ≤ ∑ _idx ∈ Finset.range i, 1 := Finset.sum_le_sum fun idx hidx ↦
          hg idx (lt_of_lt_of_le (Finset.mem_range.mp hidx) hi)
      _ = i := by simp
      _ ≤ N_act := hi
  -- Conservation: `∑ actLen + ∑ isoLenFn = N_act`
  have hTotCons : (∑ c ∈ Finset.range (2 * P), actLen c) +
      (∑ c ∈ Finset.range (2 * P), isoLenFn c) = N_act := by
    rw [sum_range_two_mul actLen P, sum_range_two_mul isoLenFn P,
      ← Finset.sum_add_distrib]
    have hStepEq : ∀ p ∈ Finset.range P,
        (actLen (2 * p) + actLen (2 * p + 1)) + (isoLenFn (2 * p) + isoLenFn (2 * p + 1)) =
        s.mem (s.arrEnv 7) (p + 1) - s.mem (s.arrEnv 7) p := by
      intro p hp
      have hpP := Finset.mem_range.mp hp
      set lo := s.mem (s.arrEnv 7) p
      set hi := s.mem (s.arrEnv 7) (p + 1)
      have hloHi : lo ≤ hi := hOffMono p hpP
      have hhiN : hi ≤ N_act := hOffLe (p + 1) (by omega)
      have hloN : lo ≤ N_act := le_trans hloHi hhiN
      have hDiv0 : (2 * p) / 2 = p := by omega
      have hDiv1 : (2 * p + 1) / 2 = p := by omega
      have hMod0 : (2 * p) % 2 = 0 := by omega
      have hMod1 : (2 * p + 1) % 2 = 1 := by omega
      have hSum4 : ∀ m ≤ N_act,
          (∑ idx ∈ Finset.range m, f01 idx) + (∑ idx ∈ Finset.range m, f11 idx) +
          (∑ idx ∈ Finset.range m, f00 idx) + (∑ idx ∈ Finset.range m, f10 idx) = m := by
        intro m hm
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ idx ∈ Finset.range m, (f01 idx + f11 idx + f00 idx + f10 idx)
            = ∑ _idx ∈ Finset.range m, 1 := Finset.sum_congr rfl fun idx hidx ↦
              hPart1 idx (lt_of_lt_of_le (Finset.mem_range.mp hidx) hm)
          _ = m := by simp
      have hLo4 := hSum4 lo hloN
      have hHi4 := hSum4 hi hhiN
      have hm1 := prefixSum_mono (f := f01) hloHi
      have hm2 := prefixSum_mono (f := f11) hloHi
      have hm3 := prefixSum_mono (f := f00) hloHi
      have hm4 := prefixSum_mono (f := f10) hloHi
      dsimp only [actLen, isoLenFn]
      rw [hDiv0, hDiv1, hMod0, hMod1]
      simp only [ite_true, Nat.one_ne_zero, ite_false]
      change ((∑ idx ∈ Finset.range hi, f01 idx) - ∑ idx ∈ Finset.range lo, f01 idx) +
        ((∑ idx ∈ Finset.range hi, f11 idx) - ∑ idx ∈ Finset.range lo, f11 idx) +
        (((∑ idx ∈ Finset.range hi, f00 idx) - ∑ idx ∈ Finset.range lo, f00 idx) +
         ((∑ idx ∈ Finset.range hi, f10 idx) - ∑ idx ∈ Finset.range lo, f10 idx)) = hi - lo
      omega
    rw [Finset.sum_congr rfl hStepEq, sum_telescoping_sub hOffMono, hOff0, hOffEnd]
    omega
  -- Step 1: `setReg 9 := 2 * P`
  let s1 : PRAMState := s.setReg 9 (2 * P)
  have hE1 : Eval .crew w (.setReg 9 (.mul (.const 2) (.reg 2))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega)) (WExpr.fits_reg (by rw [he2]; omega))
        (by simp [he2]; omega))
      (by simp [he2]) (by funext p; rfl)
  -- Helper for evaluating the `allocFill` expression on two prefix arrays `(rA, rB)`
  let mkExpr : ℕ → ℕ → WExpr := fun rA rB ↦
    .ite (.mod (.reg 15) (.const 2))
      (.sub (.load rB (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load rB (.load 7 (.div (.reg 15) (.const 2)))))
      (.sub (.load rA (.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))))
        (.load rA (.load 7 (.div (.reg 15) (.const 2)))))
  have hMkCost : ∀ rA rB, (mkExpr rA rB).cost = 30 := fun _ _ ↦ rfl
  have hMkSpec : ∀ (st : PRAMState) (rA rB : ℕ) (gA gB : ℕ → ℕ),
      (∀ idx < N_act, gA idx ≤ 1) → (∀ idx < N_act, gB idx ≤ 1) →
      st.arrEnv 7 = s.arrEnv 7 →
      (∀ j, st.mem (s.arrEnv 7) j = s.mem (s.arrEnv 7) j) →
      (∀ i ≤ N_act, st.mem (st.arrEnv rA) i = ∑ idx ∈ Finset.range i, gA idx ∧
        st.mem (st.arrEnv rB) i = ∑ idx ∈ Finset.range i, gB idx) →
      ∀ c < 2 * P,
        (mkExpr rA rB).Fits w st.mem st.arrEnv (Function.update st.env 15 c) ∧
        (mkExpr rA rB).eval w st.mem st.arrEnv (Function.update st.env 15 c) =
          let lo := s.mem (s.arrEnv 7) (c / 2)
          let hi := s.mem (s.arrEnv 7) (c / 2 + 1)
          if c % 2 = 0 then (∑ idx ∈ Finset.range hi, gA idx) - ∑ idx ∈ Finset.range lo, gA idx
          else (∑ idx ∈ Finset.range hi, gB idx) - ∑ idx ∈ Finset.range lo, gB idx := by
    intro st rA rB gA gB hgA hgB ha7 hm7 hP c hc
    have hp : c / 2 < P := by omega
    have hloN : s.mem (s.arrEnv 7) (c / 2) ≤ N_act := hOffLe (c / 2) (by omega)
    have hhiN : s.mem (s.arrEnv 7) (c / 2 + 1) ≤ N_act := hOffLe (c / 2 + 1) (by omega)
    have hDivF : (WExpr.div (.reg 15) (.const 2)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_div (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (c := 2) (by omega))
        (by simp)
    have hDivEv : (WExpr.div (.reg 15) (.const 2)).eval w st.mem st.arrEnv
        (Function.update st.env 15 c) = c / 2 := by simp
    have hAddF : (WExpr.add (.div (.reg 15) (.const 2)) (.const 1)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_add hDivF (WExpr.fits_const (c := 1) (by omega))
        (by rw [hDivEv]; simp; omega)
    have hAddEv : (WExpr.add (.div (.reg 15) (.const 2)) (.const 1)).eval w st.mem st.arrEnv
        (Function.update st.env 15 c) = c / 2 + 1 := by
      simp
    have hLoF : (WExpr.load 7 (.div (.reg 15) (.const 2))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_load hDivF (by rw [hDivEv, ha7, hm7]; omega)
    have hHiF : (WExpr.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_load hAddF (by rw [hAddEv, ha7, hm7]; omega)
    have hLoEv : (WExpr.load 7 (.div (.reg 15) (.const 2))).eval w st.mem st.arrEnv
        (Function.update st.env 15 c) = s.mem (s.arrEnv 7) (c / 2) := by
      change st.mem (st.arrEnv 7) ((WExpr.div (.reg 15) (.const 2)).eval _ _ _ _) = _
      rw [hDivEv, ha7, hm7]
    have hHiEv : (WExpr.load 7 (.add (.div (.reg 15) (.const 2)) (.const 1))).eval w st.mem
        st.arrEnv (Function.update st.env 15 c) = s.mem (s.arrEnv 7) (c / 2 + 1) := by
      change st.mem (st.arrEnv 7) ((WExpr.add _ _).eval _ _ _ _) = _
      rw [hAddEv, ha7, hm7]
    have hModF : (WExpr.mod (.reg 15) (.const 2)).Fits w st.mem st.arrEnv
        (Function.update st.env 15 c) :=
      WExpr.fits_mod (WExpr.fits_reg (by simp; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp)
    have hLA_lo := WExpr.fits_load (a := rA) hLoF
      (by rw [hLoEv, (hP _ hloN).1]; have := hSumLeN gA hgA _ hloN; omega)
    have hLA_hi := WExpr.fits_load (a := rA) hHiF
      (by rw [hHiEv, (hP _ hhiN).1]; have := hSumLeN gA hgA _ hhiN; omega)
    have hLB_lo := WExpr.fits_load (a := rB) hLoF
      (by rw [hLoEv, (hP _ hloN).2]; have := hSumLeN gB hgB _ hloN; omega)
    have hLB_hi := WExpr.fits_load (a := rB) hHiF
      (by rw [hHiEv, (hP _ hhiN).2]; have := hSumLeN gB hgB _ hhiN; omega)
    refine ⟨WExpr.fits_ite hModF (fun _ ↦ WExpr.fits_sub hLB_hi hLB_lo)
      (fun _ ↦ WExpr.fits_sub hLA_hi hLA_lo), ?_⟩
    simp only [mkExpr, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WExpr.eval_ite, WordBinOp.eval_mod, WordBinOp.eval_sub, Function.update_self, hAddEv,
        hDivEv, ha7, hm7, (hP _ hhiN).1, (hP _ hloN).1, (hP _ hhiN).2, (hP _ hloN).2]
    by_cases hm : c % 2 = 0 <;> simp [hm]
  -- Step 2: `allocFill 22` (`childActLen`)
  let a22 : ArrId := s.nextArr :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 22) (var := 15)
      (lenExpr := .reg 9) (initExpr := mkExpr 15 17) (s := s1)
      (WExpr.fits_reg (by simp [s1]; omega))
      (fun c hc ↦ by
        have hc' : c < 2 * P := by simpa [s1] using hc
        exact ⟨by omega, (hMkSpec s1 15 17 f01 f11
          (fun idx hi ↦ by have := hPart1 idx hi; omega)
          (fun idx hi ↦ by have := hPart1 idx hi; omega)
          rfl (fun _ ↦ rfl) (fun i hi ↦ ⟨(hPre i hi).1, (hPre i hi).2.1⟩) c hc').1⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 22 a22, nextArr := s1.nextArr + 1 }
  have hs2_m22 : ∀ c < 2 * P, mem2 a22 c = actLen c := fun c hc ↦
    (hw2 c (by simpa [s1] using hc)).trans
      (hMkSpec s1 15 17 f01 f11
        (fun idx hi ↦ by have := hPart1 idx hi; omega)
        (fun idx hi ↦ by have := hPart1 idx hi; omega)
        rfl (fun _ ↦ rfl) (fun i hi ↦ ⟨(hPre i hi).1, (hPre i hi).2.1⟩) c hc).2
  have hs2_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → mem2 aid j = s.mem aid j :=
    fun aid j hAu ↦
      ho2 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))
  -- Step 3: `allocFill 23` (`childIsoLen`)
  let a23 : ArrId := (s.nextArr + 1) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 23) (var := 15)
      (lenExpr := .reg 9) (initExpr := mkExpr 19 21) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1]; omega))
      (fun c hc ↦ by
        have hc' : c < 2 * P := by simpa [s2, s1] using hc
        exact ⟨by omega, (hMkSpec s2 19 21 f00 f10
          (fun idx hi ↦ by have := hPart1 idx hi; omega)
          (fun idx hi ↦ by have := hPart1 idx hi; omega)
          (by simp [s2, s1])
          (fun j ↦ hs2_pres _ j (hFresh 7 (by decide)))
          (fun i hi ↦ by
            simp only [s2, Function.update_of_ne (by decide : (19 : ℕ) ≠ 22),
              Function.update_of_ne (by decide : (21 : ℕ) ≠ 22)]
            exact ⟨(hs2_pres _ _ (hFresh 19 (by decide))).trans (hPre i hi).2.2.1,
              (hs2_pres _ _ (hFresh 21 (by decide))).trans (hPre i hi).2.2.2⟩) c hc').1⟩) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 23 a23, nextArr := s2.nextArr + 1 }
  have hs3_m23 : ∀ c < 2 * P, mem3 a23 c = isoLenFn c := fun c hc ↦
    (hw3 c (by simpa [s2, s1] using hc)).trans
      (hMkSpec s2 19 21 f00 f10
        (fun idx hi ↦ by have := hPart1 idx hi; omega)
        (fun idx hi ↦ by have := hPart1 idx hi; omega)
        (by simp [s2, s1])
        (fun j ↦ hs2_pres _ j (hFresh 7 (by decide)))
        (fun i hi ↦ by
          simp only [s2, Function.update_of_ne (by decide : (19 : ℕ) ≠ 22),
            Function.update_of_ne (by decide : (21 : ℕ) ≠ 22)]
          exact ⟨(hs2_pres _ _ (hFresh 19 (by decide))).trans (hPre i hi).2.2.1,
            (hs2_pres _ _ (hFresh 21 (by decide))).trans (hPre i hi).2.2.2⟩) c hc).2
  have h22Ne23 : a22 ≠ a23 := fun h ↦ by
    have := congrArg List.head? h; simp [a22, a23] at this
  have hs3_m22 : ∀ c < 2 * P, mem3 a22 c = actLen c := fun c hc ↦
    (ho3 a22 c (Or.inl h22Ne23)).trans (hs2_m22 c hc)
  have hs3_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → mem3 aid j = s.mem aid j :=
    fun aid j hAu ↦
      (ho3 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
        (hs2_pres aid j hAu)
  -- Step 4: `prefixSumProg` on `arr 22` → `(env 10, arr 24)`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 9].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([22].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = 2 * P := by simp [sc4, s3, s2, s1]
  have hsc4_a0 : sc4.arrEnv 0 = a22 := by simp [sc4, s3, s2]
  have hSumAct : ∀ c ≤ 2 * P,
      ∑ i ∈ Finset.range c, sc4.mem (sc4.arrEnv 0) i = ∑ i ∈ Finset.range c, actLen i :=
    fun c hc ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [hsc4_a0]; exact hs3_m22 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hc)
  rcases eval_prefixSumProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (by rw [hsc4_0, hSumAct _ (le_refl _)]; omega) with
    ⟨sb4, W4, D4, R4, T4, hEb4, _, _, hsb4A0, hTb4, _, hTot4, hPre4, hW4, hD4⟩
  rw [hsc4_0] at hTot4 hPre4 hW4 hD4
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 9]) (arrArgs := [22])
    (retRegs := [10]) (retArrs := [24]) (body := prefixSumProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s3, s2, s1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [10] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [24] ((List.range 1).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4_pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb4 fun hT ↦
      hAu (AllocUnder.of_child (hTb4 aid j hT))
  have hA22Not3 : ¬ AllocUnder s3.scope s3.nextArr a22 := by
    change ¬ AllocUnder s.scope (s.nextArr + 2) (s.nextArr :: s.scope)
    exact not_allocUnder_cons_of_lt (by omega)
  have hA23Not3 : ¬ AllocUnder s3.scope s3.nextArr a23 := by
    change ¬ AllocUnder s.scope (s.nextArr + 2) ((s.nextArr + 1) :: s.scope)
    exact not_allocUnder_cons_of_lt (by omega)
  -- Step 5: `prefixSumProg` on `arr 23` → `(env 11, arr 25)`
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun i ↦ ([WExpr.reg 9].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD i 0
      arrEnv := fun i ↦ s4.arrEnv ([23].getD i 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hsc5_0 : sc5.env 0 = 2 * P := by
    simp [sc5, s4, s3, s2, s1]
  have hsc5_a0 : sc5.arrEnv 0 = a23 := by simp [sc5, s4, s3]
  have hSumIso : ∀ c ≤ 2 * P,
      ∑ i ∈ Finset.range c, sc5.mem (sc5.arrEnv 0) i = ∑ i ∈ Finset.range c, isoLenFn i :=
    fun c hc ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [hsc5_a0]
      exact (hs4_pres3 a23 i hA23Not3).trans
        (hs3_m23 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hc))
  rcases eval_prefixSumProg (w := w) (s := sc5) hw (by rw [hsc5_0]; omega)
      (by rw [hsc5_0, hSumIso _ (le_refl _)]; omega) with
    ⟨sb5, W5, D5, R5, T5, hEb5, _, _, hsb5A0, hTb5, _, hTot5, hPre5, hW5, hD5⟩
  rw [hsc5_0] at hTot5 hPre5 hW5 hD5
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 9]) (arrArgs := [23])
    (retRegs := [11]) (retArrs := [25]) (body := prefixSumProg) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s4, s3, s2, s1]; omega)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [11] ((List.range 1).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [25] ((List.range 1).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5_pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb5 fun hT ↦
      hAu (AllocUnder.of_child (hTb5 aid j hT))
  -- Step 6: `allocFill 26` (`nextActData`) of length `env 10 = nextNAct`
  let a26 : ArrId := (s.nextArr + 4) :: s.scope
  have hs5_e10 : s5.env 10 = ∑ c ∈ Finset.range (2 * P), actLen c := by
    simp only [s5, s4, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_of_ne (by decide : (10 : ℕ) ≠ 11), Function.update_self,
        hTot4, hSumAct _ (le_refl _)]
  have hs5_e11 : s5.env 11 = ∑ c ∈ Finset.range (2 * P), isoLenFn c := by
    simp only [s5, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self, hTot5, hSumIso _ (le_refl _)]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 26) (var := 15)
      (lenExpr := .reg 10) (initExpr := .const 0) (s := s5)
      (WExpr.fits_reg (by rw [hs5_e10]; omega))
      (fun i hi ↦ by
        have hi' : i < ∑ c ∈ Finset.range (2 * P), actLen c := by
          simpa [hs5_e10] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨mem6, hE6, _, ho6⟩
  let s6 : PRAMState :=
    { s5 with mem := mem6, arrEnv := Function.update s5.arrEnv 26 a26, nextArr := s5.nextArr + 1 }
  -- Exact allocation separation of `arr 22, 23, 24, 25, 26`
  have ha22_eq : s6.arrEnv 22 = a22 := by simp [s6, s5, s4, s3, s2]
  have ha23_eq : s6.arrEnv 23 = a23 := by simp [s6, s5, s4, s3]
  have ha24_eq : s6.arrEnv 24 = sb4.arrEnv 0 := by simp [s6, s5, s4]
  have ha25_eq : s6.arrEnv 25 = sb5.arrEnv 0 := by simp [s6, s5]
  have ha26_eq : s6.arrEnv 26 = a26 := by simp [s6]
  have hSep : ∀ k₁ k₂ : ℕ, k₁ < k₂ → ∀ x y : ArrId,
      AllocUnder s.scope k₁ x → ¬ AllocUnder s.scope (k₁ + 1) x →
      AllocUnder s.scope k₂ y → x ≠ y := fun k₁ k₂ hlt x y _ hnx hy hEq ↦
    hnx (hEq ▸ AllocUnder.mono (by omega) hy)
  have hB22 : AllocUnder s.scope s.nextArr a22 ∧ ¬ AllocUnder s.scope (s.nextArr + 1) a22 :=
    ⟨AllocUnder.self s.scope s.nextArr, not_allocUnder_cons_of_lt (by omega)⟩
  have hB23 : AllocUnder s.scope (s.nextArr + 1) a23 ∧ ¬ AllocUnder s.scope (s.nextArr + 2) a23 :=
    ⟨AllocUnder.self s.scope (s.nextArr + 1), not_allocUnder_cons_of_lt (by omega)⟩
  have hB24 : AllocUnder s.scope (s.nextArr + 2) (sb4.arrEnv 0) ∧
      ¬ AllocUnder s.scope (s.nextArr + 3) (sb4.arrEnv 0) :=
    ⟨AllocUnder.of_child hsb4A0, not_allocUnder_succ_of_child hsb4A0⟩
  have hB25 : AllocUnder s.scope (s.nextArr + 3) (sb5.arrEnv 0) ∧
      ¬ AllocUnder s.scope (s.nextArr + 4) (sb5.arrEnv 0) :=
    ⟨AllocUnder.of_child hsb5A0, not_allocUnder_succ_of_child hsb5A0⟩
  have hB26 : AllocUnder s.scope (s.nextArr + 4) a26 ∧ ¬ AllocUnder s.scope (s.nextArr + 5) a26 :=
    ⟨AllocUnder.self s.scope (s.nextArr + 4), not_allocUnder_cons_of_lt (by omega)⟩
  have hNA4 : ∀ a, ¬ AllocUnder s.scope (s.nextArr + 4) a → a ≠ a26 := fun a hNA ↦
    AllocUnder.ne_of_not hNA hB26.1
  have hMem6_4 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 4) aid → mem6 aid j = s5.mem aid j :=
    fun aid j hNA ↦ ho6 aid j (Or.inl (hNA4 aid hNA))
  have hs3Nx : s3.nextArr = s.nextArr + 2 := rfl
  have hs4Nx : s4.nextArr = s.nextArr + 3 := rfl
  have hs6Nx : s6.nextArr = s.nextArr + 5 := rfl
  have hPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → mem6 aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hMem6_4 aid j (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans
        ((hs5_pres4 aid j (fun hA ↦ hNA (AllocUnder.mono (by rw [hs4Nx]; omega) hA))).trans
          ((hs4_pres3 aid j (fun hA ↦ hNA (AllocUnder.mono (by rw [hs3Nx]; omega) hA))).trans
            (hs3_pres aid j hNA)))
  have hCost2 := hMkCost 15 17
  have hCost3 := hMkCost 19 21
  have hL2 : (WExpr.reg 9).eval w s1.mem s1.arrEnv s1.env = 2 * P := by
    simp [s1]
  have hL3 : (WExpr.reg 9).eval w s2.mem s2.arrEnv s2.env = 2 * P := by
    simp [s2, s1]
  have hL6 : (WExpr.reg 10).eval w s5.mem s5.arrEnv s5.env = ∑ c ∈ Finset.range (2 * P), actLen c :=
    hs5_e10
  refine ⟨s6, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hCall4 (Eval.seq hCall5 hE6)))),
    rfl, by rw [hs6Nx]; omega,
    by simp [s6, s5, s4, s3, s2, s1],
    hs5_e10, hs5_e11, by rw [hs5_e10, hs5_e11]; exact hTotCons,
    fun r h9 h10 h11 ↦ by
      simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne h11, Function.update_of_ne h10,
          Function.update_of_ne h9],
    fun r hr ↦ by
      simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (show r ≠ 26 by omega),
          Function.update_of_ne (show r ≠ 25 by omega),
          Function.update_of_ne (show r ≠ 24 by omega),
          Function.update_of_ne (show r ≠ 23 by omega),
          Function.update_of_ne (show r ≠ 22 by omega)],
    fun r hr1 hr2 ↦ by
      rcases (show r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 by omega)
        with rfl | rfl | rfl | rfl | rfl
      · rw [ha22_eq, hs6Nx]
        exact ⟨hB22.1, fun hA ↦ hB22.2 (AllocUnder.mono (by omega) hA)⟩
      · rw [ha23_eq, hs6Nx]
        exact ⟨AllocUnder.mono (by omega) hB23.1, fun hA ↦ hB23.2 (AllocUnder.mono (by omega) hA)⟩
      · rw [ha24_eq, hs6Nx]
        exact ⟨AllocUnder.mono (by omega) hB24.1, fun hA ↦ hB24.2 (AllocUnder.mono (by omega) hA)⟩
      · rw [ha25_eq, hs6Nx]
        exact ⟨AllocUnder.mono (by omega) hB25.1, fun hA ↦ hB25.2 (AllocUnder.mono (by omega) hA)⟩
      · rw [ha26_eq, hs6Nx]
        exact ⟨AllocUnder.mono (by omega) hB26.1, hB26.2⟩,
    fun a ha1 ha2 b hb1 hb2 hab ↦ by
      let idxOf : ℕ → ℕ := fun r ↦ s.nextArr + (r - 22)
      have hSlot : ∀ r, 22 ≤ r → r ≤ 26 →
          AllocUnder s.scope (idxOf r) (s6.arrEnv r) ∧
          ¬ AllocUnder s.scope (idxOf r + 1) (s6.arrEnv r) := fun r h1 h2 ↦ by
        rcases (show r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 by omega)
          with rfl | rfl | rfl | rfl | rfl
        · simpa [idxOf, ha22_eq] using hB22
        · simpa [idxOf, ha23_eq] using hB23
        · simpa [idxOf, ha24_eq] using hB24
        · simpa [idxOf, ha25_eq] using hB25
        · simpa [idxOf, ha26_eq] using hB26
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hSep (idxOf a) (idxOf b) (by dsimp [idxOf]; omega) _ _
          (hSlot a ha1 ha2).1 (hSlot a ha1 ha2).2 (hSlot b hb1 hb2).1
      · exact (hSep (idxOf b) (idxOf a) (by dsimp [idxOf]; omega) _ _
          (hSlot b hb1 hb2).1 (hSlot b hb1 hb2).2 (hSlot a ha1 ha2).1).symm,
    hPres0,
    fun c hc ↦
      ⟨by
        rw [ha22_eq]
        have hNA4' : ¬ AllocUnder s.scope (s.nextArr + 4) a22 :=
          fun hA ↦ hB22.2 (AllocUnder.mono (by omega) hA)
        have hNA3' : ¬ AllocUnder s4.scope s4.nextArr a22 := by
          rw [hs4Nx]; exact fun hA ↦ hB22.2 (AllocUnder.mono (by omega) hA)
        exact (hMem6_4 a22 c hNA4').trans
          ((hs5_pres4 a22 c hNA3').trans ((hs4_pres3 a22 c hA22Not3).trans (hs3_m22 c hc))),
       by
        rw [ha23_eq]
        have hNA4' : ¬ AllocUnder s.scope (s.nextArr + 4) a23 :=
          fun hA ↦ hB23.2 (AllocUnder.mono (by omega) hA)
        have hNA3' : ¬ AllocUnder s4.scope s4.nextArr a23 := by
          rw [hs4Nx]; exact fun hA ↦ hB23.2 (AllocUnder.mono (by omega) hA)
        exact (hMem6_4 a23 c hNA4').trans
          ((hs5_pres4 a23 c hNA3').trans ((hs4_pres3 a23 c hA23Not3).trans (hs3_m23 c hc)))⟩,
    fun c hc ↦
      ⟨by
        rw [ha24_eq]
        have hNA4' : ¬ AllocUnder s.scope (s.nextArr + 4) (sb4.arrEnv 0) :=
          fun hA ↦ hB24.2 (AllocUnder.mono (by omega) hA)
        exact (hMem6_4 _ c hNA4').trans
          ((hs5_pres4 _ c hB24.2).trans ((hPre4 c hc).trans (hSumAct c hc))),
       by
        rw [ha25_eq]
        exact (hMem6_4 _ c hB25.2).trans ((hPre5 c hc).trans (hSumIso c hc))⟩,
    by
      rw [hL2, hL3, hL6, hCost2, hCost3]
      simp; omega,
    by
      rw [hCost2, hCost3]
      simp; omega⟩

end Papers.arxiv_2608_08296
