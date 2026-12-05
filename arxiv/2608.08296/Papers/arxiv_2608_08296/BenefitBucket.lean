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

public import Papers.arxiv_2608_08296.BenefitTables
public import Papers.arxiv_2608_08296.SmallRangeSort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_08296.ColeLayout

/-!
# MSB Bucketing for Han's Linear-Work XOR Benefit Solver

This module implements Phase 2 (`hanBucketProg`) of Han's (1995) linear-work XOR bit-pair
benefit solver: computing `(u + 1) ^^^ (v + 1)` and its MSB key for all `m` constraints,
stable-sorting them with `smallRangeSort0Prog`, and computing exact bucket intervals
`[bStart[r], bEnd[r])` in `O(n + m)` work and `O(log (n + 2) + log (m + 2))` depth on a CREW PRAM.

## Main definitions

- `hanBucketProg`: CREW PRAM program bucketing XOR constraints by `Nat.log 2 diff`.

## Main results

- `eval_hanBucketProg`: exact bucket range characterization and sum-over-bucket identity.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Phase 2: Bucketing XOR constraints by `Nat.log 2 diff` via `smallRangeSort0Prog` -/

/-- Subphase 2a: allocates `diffArr` (`arr 6`), `keyArr` (`arr 7`), `idxArr` (`arr 8`), and
calls `smallRangeSort0Prog` for `sortedIdx` (9), `sortedKeys` (10), and `perm` (11). -/
private def hanBucketKeysProg : PRAMProg :=
  .seq (.allocFill 6 15 (.reg 1)
    (.lxor (.add (.load 0 (.reg 15)) (.const 1)) (.add (.load 1 (.reg 15)) (.const 1)))) <|
  .seq (.allocFill 7 15 (.reg 1)
    (.ite (.load 6 (.reg 15)) (msb2ChunkExpr (.load 6 (.reg 15))) (.reg 2))) <|
  .seq (.allocFill 8 15 (.reg 1) (.reg 15))
       (.call [.reg 1, .add (.reg 2) (.const 1)] [8, 7] [] [9, 10, 11] smallRangeSort0Prog)

/-- Guard for the first index of a bucket `< d` in `sortedKeys` (`arr 10`). -/
private def hanBucketStartGuard : WExpr :=
  .ite (.lt (.load 10 (.reg 10)) (.reg 2))
    (.ite (.reg 10)
      (.unop .isZero (.eq (.load 10 (.sub (.reg 10) (.const 1))) (.load 10 (.reg 10))))
      (.const 1))
    (.const 0)

/-- Guard for the last index of a bucket `< d` in `sortedKeys` (`arr 10`). -/
private def hanBucketEndGuard : WExpr :=
  .ite (.lt (.load 10 (.reg 10)) (.reg 2))
    (.ite (.lt (.add (.reg 10) (.const 1)) (.reg 1))
      (.unop .isZero (.eq (.load 10 (.add (.reg 10) (.const 1))) (.load 10 (.reg 10))))
      (.const 1))
    (.const 0)

/-- Subphase 2b: allocates zero-initialized `bStart` (`arr 12`) and `bEnd` (`arr 13`) of length `d`
and populates bucket intervals `[bStart[r], bEnd[r])` via two CREW `parWrite`s. -/
private def hanBucketBoundsProg : PRAMProg :=
  .seq (.allocFill 12 15 (.reg 2) (.const 0)) <|
  .seq (.allocFill 13 15 (.reg 2) (.const 0)) <|
  .seq (.parWrite 10 (.reg 1) hanBucketStartGuard 12 (.load 10 (.reg 10)) (.reg 10))
       (.parWrite 10 (.reg 1) hanBucketEndGuard 13 (.load 10 (.reg 10)) (.add (.reg 10) (.const 1)))

/-- CREW PRAM program bucketing `m` XOR constraints by MSB `r ∈ [0, d)` (constant constraints
placed in bucket `d`), outputting `diffArr` (`arr 6`), `sortedIdx` (`arr 9`), `bStart` (`arr 12`),
and `bEnd` (`arr 13`). -/
def hanBucketProg : PRAMProg :=
  .seq hanBucketKeysProg hanBucketBoundsProg

/-- Pure combinatorial lemma: summing a function over a filtered list equals summing over the
matching indices in `Finset.range l.length`. -/
theorem sum_map_filter_eq_sum_range_filter {α : Type*} (l : List α) (P : α → Bool) (f : α → ℕ) :
    ((l.filter P).map f).sum =
      ∑ e ∈ (Finset.range l.length).filter (fun e ↦ ∃ h : e < l.length, P (l[e]'h) = true),
        if h : e < l.length then f (l[e]'h) else 0 := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.length_cons]
    have hShift : ∑ e ∈ (Finset.range (rest.length + 1)).filter
          (fun e ↦ ∃ h : e < rest.length + 1, P ((x :: rest)[e]'h) = true),
          (if h : e < rest.length + 1 then f ((x :: rest)[e]'h) else 0) =
        (if P x = true then f x else 0) +
        ∑ e ∈ (Finset.range rest.length).filter
          (fun e ↦ ∃ h : e < rest.length, P (rest[e]'h) = true),
          (if h : e < rest.length then f (rest[e]'h) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, exists_true_left, List.getElem_cons_zero, dite_true,
        add_lt_add_iff_right, List.getElem_cons_succ, add_comm]
    rw [hShift, ← ih]
    cases hP : P x <;> simp

/-- Pure combinatorial lemma: if `perm` is a monotone bijection (`IsStableSortPerm m keyFn perm`)
and `[lo, hi)` is the exact interval of positions where `keyFn (perm p) = r`, then summing `g`
over `q ∈ [0, hi - lo)` at `perm (lo + q)` equals summing `g` over `{e < m | keyFn e = r}`. -/
theorem sum_bucket_slice_eq_filter {m r lo hi : ℕ} {keyFn perm : ℕ → ℕ}
    (hPerm : IsStableSortPerm m keyFn perm) (hHi : hi ≤ m) (hLo : lo ≤ hi)
    (hRange : ∀ p < m, keyFn (perm p) = r ↔ lo ≤ p ∧ p < hi) (g : ℕ → ℕ) :
    ∑ q ∈ Finset.range (hi - lo), g (perm (lo + q)) =
      ∑ e ∈ (Finset.range m).filter (fun e ↦ keyFn e = r), g e := by
  rcases hPerm.exists_perm with ⟨σ, hσ⟩
  refine Finset.sum_bij (fun q _ ↦ perm (lo + q)) ?_ ?_ ?_ ?_
  · intro q hq
    have hq' : q < hi - lo := Finset.mem_range.mp hq
    have hp : lo + q < m := by omega
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hPerm.1 _ hp, (hRange _ hp).mpr ⟨by omega, by omega⟩⟩
  · intro q₁ hq₁ q₂ hq₂ hEq
    have h1 : q₁ < hi - lo := Finset.mem_range.mp hq₁
    have h2 : q₂ < hi - lo := Finset.mem_range.mp hq₂
    have hFin : σ ⟨lo + q₁, by omega⟩ = σ ⟨lo + q₂, by omega⟩ :=
      Fin.ext (by rw [hσ, hσ]; exact hEq)
    have hEqP : (⟨lo + q₁, by omega⟩ : Fin m) = ⟨lo + q₂, by omega⟩ := σ.injective hFin
    have hVal : lo + q₁ = lo + q₂ := congrArg Fin.val hEqP
    omega
  · intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    rcases σ.surjective ⟨e, he.1⟩ with ⟨p, hp⟩
    have hpe : perm p.1 = e := by rw [← hσ p, hp]
    have hIn : lo ≤ p.1 ∧ p.1 < hi := (hRange p.1 p.isLt).mp (hpe ▸ he.2)
    refine ⟨p.1 - lo, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show lo + (p.1 - lo) = p.1 by omega, hpe]
  · intro _ _; rfl

/-- Disjoint bucket intervals inside `[0, m)` have lengths summing to at most `m`. -/
theorem sum_disjoint_bucket_lens {m d : ℕ} {bStart bEnd keyAt : ℕ → ℕ}
    (hRange : ∀ r < d, bStart r ≤ bEnd r ∧ bEnd r ≤ m ∧
      ∀ p < m, keyAt p = r ↔ bStart r ≤ p ∧ p < bEnd r) :
    ∑ r ∈ Finset.range d, (bEnd r - bStart r) ≤ m := by
  have hCard : ∀ r ∈ Finset.range d,
      bEnd r - bStart r = ((Finset.range m).filter (fun p ↦ keyAt p = r)).card := fun r hr ↦ by
    have hrd := Finset.mem_range.mp hr
    rcases hRange r hrd with ⟨hLo, hHi, hIff⟩
    have hSet : (Finset.range m).filter (fun p ↦ keyAt p = r) = Finset.Ico (bStart r) (bEnd r) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro ⟨hp, hk⟩; exact (hIff p hp).mp hk
      · intro ⟨h1, h2⟩; exact ⟨by omega, (hIff p (by omega)).mpr ⟨h1, h2⟩⟩
    rw [hSet, Nat.card_Ico]
  rw [Finset.sum_congr rfl hCard, ← Finset.card_biUnion]
  · calc ((Finset.range d).biUnion (fun r ↦ (Finset.range m).filter (fun p ↦ keyAt p = r))).card
        ≤ (Finset.range m).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
          Finset.filter_subset _ _)
      _ = m := Finset.card_range m
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rw [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)

private theorem eval_hanBucketKeysProg {w n m : ℕ} {cs : List (XorConstraint n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (hLen : cs.length = m)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (he2 : s.env 2 = Nat.clog 2 (n + 1))
    (he4 : s.env 4 = (Nat.clog 2 (n + 1) + 1) / 2)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (hFresh5 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 5))
    (hAlloc5 : AllocUnder sc baseNext (s.arrEnv 5))
    (hUV : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 0) e = (cs[e]'(hLen ▸ he)).u.1 ∧
      s.mem (s.arrEnv 1) e = (cs[e]'(hLen ▸ he)).v.1)
    (hMsb : ∀ t, 0 < t → t < 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) →
      s.mem (s.arrEnv 5) t = Nat.log 2 t) :
    ∃ s' W D R T perm,
      Eval .crew w hanBucketKeysProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n ∧ s'.env 1 = m ∧ s'.env 2 = Nat.clog 2 (n + 1) ∧
      s'.env 4 = (Nat.clog 2 (n + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) ∧
      (∀ r ≤ 5, s'.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [6, 9, 10], AllocUnder sc baseNext (s'.arrEnv r)) ∧
      (∀ r ∈ [6, 9, 10], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (e : ℕ) (he : e < m), s'.mem (s'.arrEnv 6) e = xorDiff (cs[e]'(hLen ▸ he))) ∧
      IsStableSortPerm m
        (fun e ↦ if he : e < m then
          if (cs[e]'(hLen ▸ he)).u = (cs[e]'(hLen ▸ he)).v then Nat.clog 2 (n + 1)
          else Nat.log 2 (xorDiff (cs[e]'(hLen ▸ he)))
        else Nat.clog 2 (n + 1)) perm ∧
      (∀ p < m, s'.mem (s'.arrEnv 9) p = perm p ∧
        s'.mem (s'.arrEnv 10) p =
          if hp : perm p < m then
            if (cs[perm p]'(hLen ▸ hp)).u = (cs[perm p]'(hLen ▸ hp)).v then Nat.clog 2 (n + 1)
            else Nat.log 2 (xorDiff (cs[perm p]'(hLen ▸ hp)))
          else Nat.clog 2 (n + 1)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → (p.1 = s.arrEnv 0 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 1 ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 620 * (n + m + 2) ∧
      D ≤ 1000 * (Nat.clog 2 (n + 1) + Nat.clog 2 m + 1) := by
  set d := Nat.clog 2 (n + 1)
  set b := (d + 1) / 2
  set B := 2 ^ b
  change s.env 2 = d at he2
  change s.env 4 = b at he4
  change s.env 5 = B at he5
  set keyFn : ℕ → ℕ := fun e ↦ if he : e < m then
    if (cs[e]'(hLen ▸ he)).u = (cs[e]'(hLen ▸ he)).v then d
    else Nat.log 2 (xorDiff (cs[e]'(hLen ▸ he))) else d
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLt : d < 2 ^ d := Nat.lt_pow_self (by omega : 1 < 2)
  have hD2b : 2 ^ d ≤ 2 ^ (2 * b) := two_pow_le_of_le (by omega)
  have hBLe : B ≤ 2 * (n + 1) := by
    have h1 : B ≤ 2 ^ d := by
      by_cases hd0 : d = 0
      · simp [B, b, hd0]
      · exact two_pow_le_of_le (by omega)
    omega
  have hAllocS : ∀ k, AllocUnder sc baseNext ((s.nextArr + k) :: s.scope) := fun k ↦ by
    rw [← hsc]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + k))
  -- Step 1: diffArr (arr 6)
  let diffArr : ArrId := s.nextArr :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 1)
      (initExpr := .lxor (.add (.load 0 (.reg 15)) (.const 1))
        (.add (.load 1 (.reg 15)) (.const 1))) (s := s)
      (WExpr.fits_reg (by rw [he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [he1] using he
        have huLt := (cs[e]'(hLen ▸ hem)).u.isLt
        have hvLt := (cs[e]'(hLen ▸ hem)).v.isLt
        refine ⟨by omega, WExpr.fits_lxor
          (WExpr.fits_add
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self]; rw [(hUV e hem).1]; omega))
            (WExpr.fits_const (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                Function.update_self]; rw [(hUV e hem).1]; omega))
          (WExpr.fits_add
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self]; rw [(hUV e hem).2]; omega))
            (WExpr.fits_const (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                Function.update_self]; rw [(hUV e hem).2]; omega))⟩) with
    ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 6 diffArr, nextArr := s.nextArr + 1 }
  have hs1_diff : ∀ (e : ℕ) (he : e < m), s1.mem diffArr e = xorDiff (cs[e]'(hLen ▸ he)) :=
    fun e he ↦ by
      have hw := hw1 e (by simpa [he1] using he)
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_lxor, WordBinOp.eval_add, Function.update_self] at hw
      change mem1 diffArr e = _
      rw [hw, (hUV e he).1, (hUV e he).2]; rfl
  have hs1_5 : ∀ t, s1.mem (s.arrEnv 5) t = s.mem (s.arrEnv 5) t := fun t ↦
    ho1 _ _ (Or.inl (AllocUnder.ne_of_not hFresh5 (AllocUnder.self s.scope _)))
  -- Step 2: keyArr (arr 7)
  let keyArr : ArrId := (s.nextArr + 1) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 15)
      (lenExpr := .reg 1)
      (initExpr := .ite (.load 6 (.reg 15)) (msb2ChunkExpr (.load 6 (.reg 15))) (.reg 2))
      (s := s1) (WExpr.fits_reg (by simp [s1, he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [s1, he1] using he
        have hDlt : xorDiff (cs[e]'(hLen ▸ hem)) < 2 ^ d := xorDiff_lt_two_pow _
        have hLoadFit : (WExpr.load 6 (.reg 15)).Fits w s1.mem s1.arrEnv
            (Function.update s1.env 15 e) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, s1, Function.update_self]
              change s1.mem diffArr e < 2 ^ w; rw [hs1_diff e hem]; omega)
        refine ⟨by omega, WExpr.fits_ite hLoadFit (fun hne ↦ ?_) (fun _ ↦
          WExpr.fits_reg (by simp [s1, he2]; omega))⟩
        have hPos : 0 < (WExpr.load 6 (.reg 15)).eval w s1.mem s1.arrEnv
            (Function.update s1.env 15 e) := by omega
        have hLt2b : (WExpr.load 6 (.reg 15)).eval w s1.mem s1.arrEnv
            (Function.update s1.env 15 e) < 2 ^ (2 * b) := by
          simp only [WExpr.eval_reg, WExpr.eval_load, s1, Function.update_self]
          change s1.mem diffArr e < 2 ^ (2 * b); rw [hs1_diff e hem]; omega
        exact msb2ChunkExpr_fits (b := b) (by simp [s1, he4]) (by simp [s1, he5, B])
          (by omega) (by omega)
          (fun t ht0 htB ↦ by
            simp only [s1, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
            change s1.mem (s.arrEnv 5) t = _; rw [hs1_5]; exact hMsb t ht0 htB)
          hLoadFit hPos hLt2b) with ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 7 keyArr, nextArr := s1.nextArr + 1 }
  have hs2_key : ∀ (e : ℕ) (he : e < m), s2.mem keyArr e = keyFn e := fun e he ↦ by
    have hw := hw2 e (by simpa [s1, he1] using he)
    have hArr2 : s1.nextArr :: s1.scope = keyArr := rfl
    rw [hArr2] at hw
    change mem2 keyArr e = _
    rw [hw]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_ite, s1, Function.update_self,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), he2, keyFn, he, dite_true]
    have hDlt : xorDiff (cs[e]'(hLen ▸ he)) < 2 ^ d := xorDiff_lt_two_pow _
    by_cases huv : (cs[e]'(hLen ▸ he)).u = (cs[e]'(hLen ▸ he)).v
    · have h0 : s1.mem diffArr e = 0 := by
        rw [hs1_diff e he]; exact (xorDiff_eq_zero_iff _).mpr huv
      simp only [huv, ite_true]
      change (if s1.mem diffArr e ≠ 0 then _ else d) = d
      simp [h0]
    · have hne : s1.mem diffArr e ≠ 0 := by
        rw [hs1_diff e he]; exact mt (xorDiff_eq_zero_iff _).mp huv
      simp only [huv, ite_false]
      change (if s1.mem diffArr e ≠ 0 then _ else d) = _
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hne hn)]
      have hEval := msb2ChunkExpr_eval (w := w) (b := b) (mem := s1.mem) (arrEnv := s1.arrEnv)
        (env := Function.update s1.env 15 e) (z := .load 6 (.reg 15))
        (by simp [s1, he4]) (by simp [s1, he5, B])
        (fun t ht0 htB ↦ by
          simp only [s1, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
          change s1.mem (s.arrEnv 5) t = _; rw [hs1_5]; exact hMsb t ht0 htB)
        (by
          simp only [WExpr.eval_reg, WExpr.eval_load, s1, Function.update_self]
          change 0 < s1.mem diffArr e; omega)
        (by
          simp only [WExpr.eval_reg, WExpr.eval_load, s1, Function.update_self]
          change s1.mem diffArr e < 2 ^ (2 * b); rw [hs1_diff e he]; omega)
      rw [hEval]
      simp only [WExpr.eval_reg, WExpr.eval_load, s1, Function.update_self]
      change Nat.log 2 (s1.mem diffArr e) = _
      rw [hs1_diff e he]
  -- Step 3: idxArr (arr 8)
  let idxArr : ArrId := (s.nextArr + 2) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 8) (var := 15)
      (lenExpr := .reg 1) (initExpr := .reg 15) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1, he1]; omega))
      (fun e he ↦ by
        have hem : e < m := by simpa [s2, s1, he1] using he
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 8 idxArr, nextArr := s2.nextArr + 1 }
  have hNeDK : diffArr ≠ keyArr := fun h ↦ by
    have := congrArg List.head? h; simp [diffArr, keyArr] at this
  have hNeDI : diffArr ≠ idxArr := fun h ↦ by
    have := congrArg List.head? h; simp [diffArr, idxArr] at this
  have hNeKI : keyArr ≠ idxArr := fun h ↦ by
    have := congrArg List.head? h; simp [keyArr, idxArr] at this
  have hs3_idx : ∀ e < m, s3.mem idxArr e = e := fun e he ↦ by
    have hw := hw3 e (by simpa [s2, s1, he1] using he)
    have hArr3 : s2.nextArr :: s2.scope = idxArr := rfl
    rw [hArr3] at hw; simpa using hw
  have hs3_key : ∀ e < m, s3.mem keyArr e = keyFn e := fun e he ↦ by
    change mem3 keyArr e = _
    rw [ho3 _ _ (Or.inl hNeKI)]
    exact hs2_key e he
  have hs3_diff : ∀ (e : ℕ) (he : e < m), s3.mem diffArr e = xorDiff (cs[e]'(hLen ▸ he)) :=
    fun e he ↦ by
      change mem3 diffArr e = _
      rw [ho3 _ _ (Or.inl hNeDI)]
      change mem2 diffArr e = _
      rw [ho2 _ _ (Or.inl hNeDK)]
      exact hs1_diff e he
  have hs3_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      change mem3 aid j = _
      rw [ho3 _ _ (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.mono (Nat.le_add_right _ 2)
        (AllocUnder.self s.scope (s.nextArr + 2)))))]
      change mem2 aid j = _
      rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.mono (Nat.le_add_right _ 1)
        (AllocUnder.self s.scope (s.nextArr + 1)))))]
      exact ho1 _ _ (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))
  -- Step 4: call smallRangeSort0Prog on (m, d + 1, idxArr, keyArr)
  let args : List WExpr := [.reg 1, .add (.reg 2) (.const 1)]
  let c0 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ (args.map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([8, 7].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hc0_e : c0.env 0 = m ∧ c0.env 1 = d + 1 := by
    refine ⟨?_, ?_⟩ <;> simp [c0, args, s3, s2, s1, he1, he2]
  have hc0_a : c0.arrEnv 0 = idxArr ∧ c0.arrEnv 1 = keyArr := by
    refine ⟨?_, ?_⟩ <;> simp [c0, s3, s2]
  rcases eval_smallRangeSort0Prog (w := w) (s := c0) hw (by omega)
      (by rw [hc0_e.1, hc0_e.2]; omega)
      (fun hA ↦ not_allocUnder_cons_of_lt (by change s.nextArr + 2 < s.nextArr + 1 + 1 + 1; omega)
        (AllocUnder.of_child (hc0_a.1 ▸ hA)))
      (fun hA ↦ not_allocUnder_cons_of_lt (by change s.nextArr + 1 < s.nextArr + 1 + 1 + 1; omega)
        (AllocUnder.of_child (hc0_a.2 ▸ hA)))
      (fun e he ↦ by
        rw [hc0_e.1] at he; rw [hc0_a.1]; change s3.mem idxArr e < 2 ^ w
        rw [hs3_idx e he]; omega)
      (fun e he ↦ by
        rw [hc0_e.1] at he; rw [hc0_e.2, hc0_a.2]; change s3.mem keyArr e < d + 1
        rw [hs3_key e he]; simp only [keyFn, he, dite_true]
        split_ifs with huv
        · omega
        · have hPos : 0 < xorDiff (cs[e]'(hLen ▸ he)) :=
            Nat.pos_of_ne_zero (mt (xorDiff_eq_zero_iff _).mp huv)
          have := natLog2_lt_of_lt_pow hPos (xorDiff_lt_two_pow (cs[e]'(hLen ▸ he)))
          omega) with
    ⟨c1, WS, DS, RS, TS, hES, _, _, hSA0, hSA1, _, hTS, hRS, hPermS, hOutI, hOutK, hWS, hDS⟩
  rw [hc0_e.1] at hPermS hOutI hOutK hWS hDS
  rw [hc0_e.2] at hWS hDS
  let s4 : PRAMState :=
    { mem := c1.mem
      env := writeRegs s3.env [] ((List.range 0).map c1.env)
      arrEnv := writeRegs s3.arrEnv [9, 10, 11] ((List.range 3).map c1.arrEnv)
      scope := s3.scope
      nextArr := s3.nextArr + 1 }
  have hCall4 : Eval .crew w (.call args [8, 7] [] [9, 10, 11] smallRangeSort0Prog)
      s3 s4 (1 + (args.map WExpr.cost).sum + WS)
      (1 + (args.map WExpr.cost).foldr max 0 + DS)
      (fun p ↦ (∃ e ∈ args, e.Reads w s3.mem s3.arrEnv s3.env p) ∨ RS p) TS :=
    Eval.call (fun e he ↦ by
      simp only [args, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by simp [s3, s2, s1, he1]; omega)
      · exact WExpr.fits_add (WExpr.fits_reg (by simp [s3, s2, s1, he2]; omega))
          (WExpr.fits_const (by omega))
          (by simp [s3, s2, s1, he2]; omega)) hES
  have hLiftS : ∀ aid, AllocUnder c0.scope c0.nextArr aid → AllocUnder sc baseNext aid :=
    fun aid hA ↦ AllocUnder.mono (by change baseNext ≤ s.nextArr + 1 + 1 + 1; omega)
      (hsc ▸ AllocUnder.of_child hA)
  have hSpres : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hAu ↦
      Eval.mem_eq_of_not_writes hES fun ht ↦ hAu (AllocUnder.of_child (hTS aid j ht))
  have hs4_nx : s4.nextArr = s.nextArr + 4 := rfl
  have hs4_a : s4.arrEnv 6 = diffArr ∧ s4.arrEnv 9 = c1.arrEnv 0 ∧ s4.arrEnv 10 = c1.arrEnv 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s4, List.range_succ, s3, s2, s1]
  have hKeyEq : ∀ e < m, c0.mem (c0.arrEnv 1) e = keyFn e := fun e he ↦ by
    rw [hc0_a.2]; exact hs3_key e he
  have hPerm : IsStableSortPerm m keyFn (fun p ↦ c1.mem (c1.arrEnv 2) p) := by
    refine ⟨hPermS.1, hPermS.2.1, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
    · dsimp only
      rw [← hKeyEq _ (hPermS.1 p₁ (lt_trans hlt hp₂)), ← hKeyEq _ (hPermS.1 p₂ hp₂)]
      exact hPermS.2.2.1 p₁ p₂ hlt hp₂
    · apply hPermS.2.2.2 p₁ p₂ hlt hp₂
      dsimp only at hkeq ⊢
      rwa [hKeyEq _ (hPermS.1 p₁ (lt_trans hlt hp₂)), hKeyEq _ (hPermS.1 p₂ hp₂)]
  refine ⟨s4, _, _, _, _, fun p ↦ c1.mem (c1.arrEnv 2) p,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hCall4)),
    hsc, by rw [hs4_nx]; omega,
    he0, he1, he2, he4, he5,
    fun r hr ↦ by
      simp [s4, List.range_succ, s3, s2, s1, show r ≠ 11 by omega, show r ≠ 10 by omega,
          show r ≠ 9 by omega, show r ≠ 8 by omega, show r ≠ 7 by omega, show r ≠ 6 by omega],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs4_a.1]; exact hAllocS 0
      · rw [hs4_a.2.1]; exact hLiftS _ hSA0
      · rw [hs4_a.2.2]; exact hLiftS _ hSA1,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs4_a.1, hs4_nx]; exact not_allocUnder_cons_of_lt (by omega)
      · rw [hs4_a.2.1]; exact not_allocUnder_succ_of_child hSA0
      · rw [hs4_a.2.2]; exact not_allocUnder_succ_of_child hSA1,
    fun aid j hAu ↦ by
      have hN3 : ¬ AllocUnder s3.scope s3.nextArr aid := fun hA ↦
        hAu (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1 + 1; omega) hA)
      exact (hSpres aid j hN3).trans (hs3_pres aid j hAu),
    fun e he ↦ by
      rw [hs4_a.1]
      rw [hSpres diffArr e (not_allocUnder_cons_of_lt
        (by change s.nextArr < s.nextArr + 1 + 1 + 1; omega))]
      exact hs3_diff e he,
    hPerm,
    fun p hp ↦ by
      rw [hs4_a.2.1, hs4_a.2.2]
      change c1.mem (c1.arrEnv 0) p = _ ∧ c1.mem (c1.arrEnv 1) p = _
      rw [hOutI p hp, hOutK p hp, hc0_a.1, hc0_a.2]
      have hlt := hPermS.1 p hp
      exact ⟨hs3_idx _ hlt, hs3_key _ hlt⟩,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · have ha : p.1 = diffArr := h1.1; rw [ha]; exact hAllocS 0
    · have ha : p.1 = keyArr := h2.1; rw [ha]; exact hAllocS 1
    · have ha : p.1 = idxArr := h3.1; rw [ha]; exact hAllocS 2
    · exact hLiftS p.1 (hTS p.1 p.2 h4)
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · rcases h1 with hr | ⟨e, he, hr⟩
      · exact False.elim hr
      · have hem : e < m := by simpa [he1] using he
        simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.eval_reg, Function.update_self, false_or, or_false] at hr
        rcases hr with hr | hr
        · left; cases hr; exact ⟨rfl, hem⟩
        · right; left; cases hr; exact ⟨rfl, hem⟩
    · rcases h2 with hr | ⟨e, _, hr⟩
      · exact False.elim hr
      · simp only [WExpr.reads_ite, WExpr.reads_load, WExpr.reads_reg, false_or] at hr
        right; right
        rcases hr with h | h
        · cases h; exact hAllocS 0
        · split_ifs at h
          rcases msb2ChunkExpr_reads_imp h with h | h
          · simp only [WExpr.reads_load, WExpr.reads_reg, false_or] at h
            cases h; exact hAllocS 0
          · simp only [s1, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)] at h
            rw [h]; exact hAlloc5
    · rcases h3 with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
    · rcases h4 with ⟨e, he, hr⟩ | hr
      · simp only [args, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
      · rcases hRS p.1 p.2 hr with ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
        · right; right; rw [ha, hc0_a.1]; exact hAllocS 2
        · right; right; rw [ha, hc0_a.2]; exact hAllocS 1
        · right; right; exact hLiftS p.1 hAu
  · have hL1 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = m := he1
    have hL2 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = m := he1
    have hL3 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = m := he1
    have hC0 : (WExpr.reg 1).cost = 1 := rfl
    have hCargs : (args.map WExpr.cost).sum ≤ 6 := by decide
    have hC1 : (WExpr.lxor (.add (.load 0 (.reg 15)) (.const 1))
        (.add (.load 1 (.reg 15)) (.const 1))).cost ≤ 12 := by decide
    have hC2 : (WExpr.ite (.load 6 (.reg 15)) (msb2ChunkExpr (.load 6 (.reg 15)))
        (.reg 2)).cost ≤ 25 := by decide
    have hC3 : (WExpr.reg 15).cost ≤ 2 := by decide
    rw [hL1, hL2, hL3, hC0]
    have hdLeN : d ≤ n := by
      have hLin : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (hLin n)
    have h1 : max 1 m * ((WExpr.lxor (.add (.load 0 (.reg 15)) (.const 1))
        (.add (.load 1 (.reg 15)) (.const 1))).cost + 1) ≤ (m + 1) * 13 :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : max 1 m * ((WExpr.ite (.load 6 (.reg 15)) (msb2ChunkExpr (.load 6 (.reg 15)))
        (.reg 2)).cost + 1) ≤ (m + 1) * 26 :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : max 1 m * ((WExpr.reg 15).cost + 1) ≤ (m + 1) * 3 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hC0 : (WExpr.reg 1).cost = 1 := rfl
    have hCargs : (args.map WExpr.cost).foldr max 0 ≤ 5 := by decide
    have hC1 : (WExpr.lxor (.add (.load 0 (.reg 15)) (.const 1))
        (.add (.load 1 (.reg 15)) (.const 1))).cost ≤ 12 := by decide
    have hC2 : (WExpr.ite (.load 6 (.reg 15)) (msb2ChunkExpr (.load 6 (.reg 15)))
        (.reg 2)).cost ≤ 25 := by decide
    have hC3 : (WExpr.reg 15).cost ≤ 2 := by decide
    rw [hC0]
    omega

private theorem eval_hanBucketBoundsProg {w m d : ℕ} {keyAt : ℕ → ℕ}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 4 * (d + m + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he1 : s.env 1 = m) (he2 : s.env 2 = d)
    (hAlloc10 : AllocUnder sc baseNext (s.arrEnv 10))
    (hFresh10 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 10))
    (hKeys : ∀ p < m, s.mem (s.arrEnv 10) p = keyAt p ∧ keyAt p ≤ d)
    (hMono : ∀ p₁ p₂, p₁ < p₂ → p₂ < m → keyAt p₁ ≤ keyAt p₂) :
    ∃ s' W D R T,
      Eval .crew w hanBucketBoundsProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      (∀ r ≤ 11, s'.arrEnv r = s.arrEnv r) ∧
      (∀ r, s'.env r = s.env r) ∧
      AllocUnder sc baseNext (s'.arrEnv 12) ∧
      AllocUnder sc baseNext (s'.arrEnv 13) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 12) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 13) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ r < d, s'.mem (s'.arrEnv 12) r ≤ s'.mem (s'.arrEnv 13) r ∧
        s'.mem (s'.arrEnv 13) r ≤ m ∧
        ∀ p < m, keyAt p = r ↔
          s'.mem (s'.arrEnv 12) r ≤ p ∧ p < s'.mem (s'.arrEnv 13) r) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → AllocUnder sc baseNext p.1) ∧
      W ≤ 80 * (d + m + 2) ∧
      D ≤ 60 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  set keysArr := s.arrEnv 10
  let startArr : ArrId := s.nextArr :: s.scope
  let endArr : ArrId := (s.nextArr + 1) :: s.scope
  have hAlloc0 : AllocUnder sc baseNext startArr := by
    rw [← hsc]; exact AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr)
  have hAlloc1 : AllocUnder sc baseNext endArr := by
    rw [← hsc]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
  have hNe01 : startArr ≠ endArr := fun h ↦ by
    have := congrArg List.head? h; simp [startArr, endArr] at this
  -- Step 1 & 2: allocFill bStart (12) and bEnd (13) with 0
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 12) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s)
      (WExpr.fits_reg (by rw [he2]; omega))
      (fun r hr ↦ by
        have hrd : r < d := by simpa [he2] using hr
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 12 startArr, nextArr := s.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 13) (var := 15)
      (lenExpr := .reg 2) (initExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by simp [s1, he2]; omega))
      (fun r hr ↦ by
        have hrd : r < d := by simpa [s1, he2] using hr
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with
      mem := mem2, arrEnv := Function.update s1.arrEnv 13 endArr, nextArr := s1.nextArr + 1 }
  have hs2_keys : ∀ p < m, s2.mem keysArr p = keyAt p := fun p hp ↦ by
    change mem2 keysArr p = _
    rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hFresh10 (AllocUnder.mono (Nat.le_add_right _ 1)
      (AllocUnder.self s.scope (s.nextArr + 1)))))]
    change mem1 keysArr p = _
    rw [ho1 _ _ (Or.inl (AllocUnder.ne_of_not hFresh10 (AllocUnder.self s.scope s.nextArr)))]
    exact (hKeys p hp).1
  have hs2_start0 : ∀ r < d, s2.mem startArr r = 0 := fun r hr ↦ by
    change mem2 startArr r = _
    rw [ho2 _ _ (Or.inl hNe01)]
    simpa using hw1 r (by simpa [he2] using hr)
  have hs2_end0 : ∀ r < d, s2.mem endArr r = 0 := fun r hr ↦ by
    have hArr2 : s1.nextArr :: s1.scope = endArr := rfl
    have hw := hw2 r (by simpa [s1, he2] using hr)
    rw [hArr2] at hw; simpa using hw
  have hs2_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      change mem2 aid j = _
      rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.mono (Nat.le_add_right _ 1)
        (AllocUnder.self s.scope (s.nextArr + 1)))))]
      exact ho1 _ _ (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))
  have hs2_a10 : s2.arrEnv 10 = keysArr := by simp [s2, s1, keysArr]
  have hs2_a12 : s2.arrEnv 12 = startArr := by simp [s2, s1]
  have hs2_e1 : s2.env 1 = m := he1
  have hs2_e2 : s2.env 2 = d := he2
  -- Evaluate start guard helper
  have hStartGuard : ∀ p < m,
      hanBucketStartGuard.Fits w s2.mem s2.arrEnv (Function.update s2.env 10 p) ∧
      (hanBucketStartGuard.eval w s2.mem s2.arrEnv (Function.update s2.env 10 p) ≠ 0 ↔
        keyAt p < d ∧ (p = 0 ∨ keyAt (p - 1) ≠ keyAt p)) := fun p hp ↦ by
    have hKp : s2.mem keysArr p = keyAt p := hs2_keys p hp
    have hKlt : keyAt p < 2 ^ w := by have := (hKeys p hp).2; omega
    have hLoadP : (WExpr.load 10 (.reg 10)).Fits w s2.mem s2.arrEnv (Function.update s2.env 10 p) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by simp only [WExpr.eval_reg, Function.update_self, hs2_a10]; rw [hKp]; exact hKlt)
    have hCondFit := WExpr.fits_lt (w := w) (by omega) hLoadP
      (WExpr.fits_reg (by
        rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), hs2_e2]; omega))
    constructor
    · refine WExpr.fits_ite hCondFit (fun _ ↦ ?_) (fun _ ↦ WExpr.fits_const (by omega))
      refine WExpr.fits_ite (WExpr.fits_reg (by simp; omega)) (fun hp0 ↦ ?_)
        (fun _ ↦ WExpr.fits_const (by omega))
      have hpPos : 0 < p := by
        have : p ≠ 0 := by simpa using hp0
        omega
      have hKp1 : s2.mem keysArr (p - 1) = keyAt (p - 1) := hs2_keys (p - 1) (by omega)
      have hK1lt : keyAt (p - 1) < 2 ^ w := by have := (hKeys (p - 1) (by omega)).2; omega
      exact WExpr.fits_unop (by omega) (WExpr.fits_eq (by omega)
        (WExpr.fits_load
          (WExpr.fits_sub (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_sub,
                Function.update_self, hs2_a10]
            rw [hKp1]; exact hK1lt))
        hLoadP)
    · simp only [hanBucketStartGuard, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
        WExpr.eval_unop, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_eq,
        WordBinOp.eval_sub, WordUnOp.eval_isZero, Function.update_self,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), hs2_a10, hKp, hs2_e2]
      by_cases hkd : keyAt p < d
      · simp only [hkd, ite_true]
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hKp1 : s2.mem keysArr (p - 1) = keyAt (p - 1) := hs2_keys (p - 1) (by omega)
          simp only [hp0, hKp1, false_or]
          by_cases hEq : keyAt (p - 1) = keyAt p <;> simp [hp0, hEq]
      · simp [hkd]
  -- Step 3: parWrite bStart (arr 12)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 12)
      (countExpr := .reg 1) (condExpr := hanBucketStartGuard)
      (idxExpr := .load 10 (.reg 10)) (valExpr := .reg 10) (s := s2)
      (WExpr.fits_reg (by rw [hs2_e1]; omega))
      (fun p hp ↦ by
        have hpm : p < m := by simpa [hs2_e1] using hp
        exact ⟨by omega, (hStartGuard p hpm).1, fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self, hs2_a10]
              rw [hs2_keys p hpm]; have := (hKeys p hpm).2; omega),
            WExpr.fits_reg (by simp; omega)⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ hact₁ hact₂ hIdx ↦ by
        by_contra hne
        have h1m : p₁ < m := by simpa [hs2_e1] using hp₁
        have h2m : p₂ < m := by simpa [hs2_e1] using hp₂
        have hg₁ := (hStartGuard p₁ h1m).2.mp hact₁
        have hg₂ := (hStartGuard p₂ h2m).2.mp hact₂
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a10, hs2_keys p₁ h1m,
            hs2_keys p₂ h2m] at hIdx
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hLe1 : keyAt p₁ ≤ keyAt (p₂ - 1) := by
            by_cases hEq : p₁ = p₂ - 1
            · rw [hEq]
            · exact hMono p₁ (p₂ - 1) (by omega) (by omega)
          have hLe2 : keyAt (p₂ - 1) ≤ keyAt p₂ := hMono (p₂ - 1) p₂ (by omega) h2m
          rcases hg₂.2 with hp20 | hne2
          · omega
          · exact hne2 (by omega)
        · have hLe1 : keyAt p₂ ≤ keyAt (p₁ - 1) := by
            by_cases hEq : p₂ = p₁ - 1
            · rw [hEq]
            · exact hMono p₂ (p₁ - 1) (by omega) (by omega)
          have hLe2 : keyAt (p₁ - 1) ≤ keyAt p₁ := hMono (p₁ - 1) p₁ (by omega) h1m
          rcases hg₁.2 with hp10 | hne1
          · omega
          · exact hne1 (by omega)) with ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  have hs3_a10 : s3.arrEnv 10 = keysArr := hs2_a10
  have hs3_a13 : s3.arrEnv 13 = endArr := by simp [s3, s2]
  have hs3_e1 : s3.env 1 = m := he1
  have hs3_e2 : s3.env 2 = d := he2
  have hs3_keys : ∀ p < m, s3.mem keysArr p = keyAt p := fun p hp ↦ by
    change mem3 keysArr p = _
    rw [ho3 _ _ (Or.inl (AllocUnder.ne_of_not hFresh10 (by
      rw [hs2_a12]; exact AllocUnder.self s.scope s.nextArr)))]
    exact hs2_keys p hp
  have hs3_end0 : ∀ r < d, s3.mem endArr r = 0 := fun r hr ↦ by
    change mem3 endArr r = _
    rw [ho3 _ _ (Or.inl (by rw [hs2_a12]; exact hNe01.symm))]
    exact hs2_end0 r hr
  -- Evaluate end guard helper
  have hEndGuard : ∀ p < m,
      hanBucketEndGuard.Fits w s3.mem s3.arrEnv (Function.update s3.env 10 p) ∧
      (hanBucketEndGuard.eval w s3.mem s3.arrEnv (Function.update s3.env 10 p) ≠ 0 ↔
        keyAt p < d ∧ (p + 1 = m ∨ keyAt (p + 1) ≠ keyAt p)) := fun p hp ↦ by
    have hKp : s3.mem keysArr p = keyAt p := hs3_keys p hp
    have hKlt : keyAt p < 2 ^ w := by have := (hKeys p hp).2; omega
    have hLoadP : (WExpr.load 10 (.reg 10)).Fits w s3.mem s3.arrEnv (Function.update s3.env 10 p) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by simp only [WExpr.eval_reg, Function.update_self, hs3_a10]; rw [hKp]; exact hKlt)
    have hCondFit := WExpr.fits_lt (w := w) (by omega) hLoadP
      (WExpr.fits_reg (by
        rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), hs3_e2]; omega))
    constructor
    · refine WExpr.fits_ite hCondFit (fun _ ↦ ?_) (fun _ ↦ WExpr.fits_const (by omega))
      have hAddFit : (WExpr.add (.reg 10) (.const 1)).Fits w s3.mem s3.arrEnv
          (Function.update s3.env 10 p) :=
        WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega))
          (by simp; omega)
      refine WExpr.fits_ite
        (WExpr.fits_lt (w := w) (by omega) hAddFit
          (WExpr.fits_reg (by
            rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 10), hs3_e1]; omega)))
        (fun hltM ↦ ?_) (fun _ ↦ WExpr.fits_const (by omega))
      have hp1m : p + 1 < m := by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (1 : ℕ) ≠ 10), hs3_e1] at hltM
        split_ifs at hltM with h
        · exact h
        · exact absurd rfl hltM
      have hKp1 : s3.mem keysArr (p + 1) = keyAt (p + 1) := hs3_keys (p + 1) hp1m
      have hK1lt : keyAt (p + 1) < 2 ^ w := by have := (hKeys (p + 1) hp1m).2; omega
      exact WExpr.fits_unop (by omega) (WExpr.fits_eq (by omega)
        (WExpr.fits_load hAddFit (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, hs3_a10]
          rw [hKp1]; exact hK1lt))
        hLoadP)
    · simp only [hanBucketEndGuard, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
        WExpr.eval_unop, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_eq,
        WordBinOp.eval_add, WordUnOp.eval_isZero, Function.update_self,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 10),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 10), hs3_a10, hKp, hs3_e1, hs3_e2]
      by_cases hkd : keyAt p < d
      · simp only [hkd, ite_true]
        by_cases hpm : p + 1 < m
        · have hKp1 : s3.mem keysArr (p + 1) = keyAt (p + 1) := hs3_keys (p + 1) hpm
          simp only [hpm, ite_true, hKp1, show ¬ p + 1 = m by omega, false_or]
          by_cases hEq : keyAt (p + 1) = keyAt p <;> simp [hEq]
        · have hEqM : p + 1 = m := by omega
          simp [hEqM]
      · simp [hkd]
  -- Step 4: parWrite bEnd (arr 13)
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 10) (arrReg := 13)
      (countExpr := .reg 1) (condExpr := hanBucketEndGuard)
      (idxExpr := .load 10 (.reg 10)) (valExpr := .add (.reg 10) (.const 1)) (s := s3)
      (WExpr.fits_reg (by rw [hs3_e1]; omega))
      (fun p hp ↦ by
        have hpm : p < m := by simpa [hs3_e1] using hp
        exact ⟨by omega, (hEndGuard p hpm).1, fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, Function.update_self, hs3_a10]
              rw [hs3_keys p hpm]; have := (hKeys p hpm).2; omega),
            WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega))
              (by simp; omega)⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ hact₁ hact₂ hIdx ↦ by
        by_contra hne
        have h1m : p₁ < m := by simpa [hs3_e1] using hp₁
        have h2m : p₂ < m := by simpa [hs3_e1] using hp₂
        have hg₁ := (hEndGuard p₁ h1m).2.mp hact₁
        have hg₂ := (hEndGuard p₂ h2m).2.mp hact₂
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3_a10, hs3_keys p₁ h1m,
            hs3_keys p₂ h2m] at hIdx
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hLe1 : keyAt p₁ ≤ keyAt (p₁ + 1) := hMono p₁ (p₁ + 1) (by omega) (by omega)
          have hLe2 : keyAt (p₁ + 1) ≤ keyAt p₂ := by
            by_cases hEq : p₁ + 1 = p₂
            · rw [hEq]
            · exact hMono (p₁ + 1) p₂ (by omega) h2m
          rcases hg₁.2 with hp1m | hne1
          · omega
          · exact hne1 (by omega)
        · have hLe1 : keyAt p₂ ≤ keyAt (p₂ + 1) := hMono p₂ (p₂ + 1) (by omega) (by omega)
          have hLe2 : keyAt (p₂ + 1) ≤ keyAt p₁ := by
            by_cases hEq : p₂ + 1 = p₁
            · rw [hEq]
            · exact hMono (p₂ + 1) p₁ (by omega) h1m
          rcases hg₂.2 with hp2m | hne2
          · omega
          · exact hne2 (by omega)) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState := { s3 with mem := mem4 }
  have hs4_a12 : s4.arrEnv 12 = startArr := by simp [s4, s3, s2, s1]
  have hs4_a13 : s4.arrEnv 13 = endArr := by simp [s4, s3, s2]
  have hs4_nx : s4.nextArr = s.nextArr + 2 := rfl
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    hsc, by rw [hs4_nx]; omega,
    fun r hr ↦ by simp [s4, s3, s2, s1, show r ≠ 13 by omega, show r ≠ 12 by omega],
    fun _ ↦ rfl,
    hs4_a12 ▸ hAlloc0, hs4_a13 ▸ hAlloc1,
    by rw [hs4_a12, hs4_nx]; exact not_allocUnder_cons_of_lt (by omega),
    by rw [hs4_a13, hs4_nx]; exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hAu ↦ by
      have hNeS : aid ≠ startArr := AllocUnder.ne_of_not hAu (AllocUnder.self s.scope _)
      have hNeE : aid ≠ endArr := AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope _))
      change mem4 aid j = _
      rw [ho4 _ _ (Or.inl (by simpa [s3, s2] using hNeE))]
      change mem3 aid j = _
      rw [ho3 _ _ (Or.inl (by simpa [s2, s1] using hNeS))]
      exact hs2_pres aid j hAu,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd
    rw [hs4_a12, hs4_a13]
    have hStartPres : s4.mem startArr r = s3.mem startArr r :=
      ho4 _ _ (Or.inl (by simpa [s3, s2] using hNe01))
    by_cases hex : ∃ p < m, keyAt p = r
    · -- Find smallest and largest p with keyAt p = r
      let S := (Finset.range m).filter (fun p ↦ keyAt p = r)
      have hSne : S.Nonempty := by
        rcases hex with ⟨p, hp, hkp⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hkp⟩⟩
      set pMin := S.min' hSne
      set pMax := S.max' hSne
      have hMinMem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hMaxMem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hpMinM : pMin < m := Finset.mem_range.mp hMinMem.1
      have hpMaxM : pMax < m := Finset.mem_range.mp hMaxMem.1
      have hKeyMin : keyAt pMin = r := hMinMem.2
      have hKeyMax : keyAt pMax = r := hMaxMem.2
      have hStartEq : s4.mem startArr r = pMin := by
        rw [hStartPres]
        have hAct : hanBucketStartGuard.eval w s2.mem s2.arrEnv
            (Function.update s2.env 10 pMin) ≠ 0 := by
          refine (hStartGuard pMin hpMinM).2.mpr ⟨by omega, ?_⟩
          by_cases h0 : pMin = 0
          · exact Or.inl h0
          · right; intro hEq
            have hIn : pMin - 1 ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq.trans hKeyMin⟩
            have := Finset.min'_le S (pMin - 1) hIn
            omega
        have hw := hw3 pMin (by simpa [hs2_e1] using hpMinM) hAct
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a12, hs2_a10,
            hs2_keys pMin hpMinM, hKeyMin] at hw
        exact hw
      have hEndEq : s4.mem endArr r = pMax + 1 := by
        have hAct : hanBucketEndGuard.eval w s3.mem s3.arrEnv
            (Function.update s3.env 10 pMax) ≠ 0 := by
          refine (hEndGuard pMax hpMaxM).2.mpr ⟨by omega, ?_⟩
          by_cases hM : pMax + 1 = m
          · exact Or.inl hM
          · right; intro hEq
            have hIn : pMax + 1 ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq.trans hKeyMax⟩
            have := Finset.le_max' S (pMax + 1) hIn
            omega
        have hw := hw4 pMax (by simpa [hs3_e1] using hpMaxM) hAct
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
            WordBinOp.eval_add, Function.update_self, hs3_a13, hs3_a10, hs3_keys pMax hpMaxM,
            hKeyMax] at hw
        exact hw
      have hMinLeMax : pMin ≤ pMax := Finset.min'_le S pMax (Finset.max'_mem S hSne)
      rw [hStartEq, hEndEq]
      refine ⟨by omega, by omega, fun p hp ↦ ?_⟩
      constructor
      · intro hkp
        have hIn : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hkp⟩
        exact ⟨Finset.min'_le S p hIn, Nat.lt_succ_of_le (Finset.le_max' S p hIn)⟩
      · intro ⟨h1, h2⟩
        have hLe1 : keyAt pMin ≤ keyAt p := by
          by_cases hEq : pMin = p
          · rw [hEq]
          · exact hMono pMin p (by omega) hp
        have hLe2 : keyAt p ≤ keyAt pMax := by
          by_cases hEq : p = pMax
          · rw [hEq]
          · exact hMono p pMax (by omega) hpMaxM
        omega
    · -- Empty bucket: neither parWrite targets r, so bStart[r] = 0 and bEnd[r] = 0
      have hStartEq : s4.mem startArr r = 0 := by
        rw [hStartPres]
        change mem3 startArr r = 0
        rw [ho3 _ _ (Or.inr fun p hp _ hIdx ↦ by
          have hpm : p < m := by simpa [s2, s1, he1] using hp
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs2_a10,
              hs2_keys p hpm] at hIdx
          exact hex ⟨p, hpm, hIdx⟩)]
        exact hs2_start0 r hrd
      have hEndEq : s4.mem endArr r = 0 := by
        change mem4 endArr r = 0
        rw [ho4 _ _ (Or.inr fun p hp _ hIdx ↦ by
          have hpm : p < m := by simpa [hs3_e1] using hp
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3_a10,
              hs3_keys p hpm] at hIdx
          exact hex ⟨p, hpm, hIdx⟩)]
        exact hs3_end0 r hrd
      rw [hStartEq, hEndEq]
      refine ⟨le_refl 0, Nat.zero_le m, fun p hp ↦ ?_⟩
      constructor
      · intro hkp; exact False.elim (hex ⟨p, hp, hkp⟩)
      · intro ⟨_, h0⟩; omega
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · have ha : p.1 = startArr := h1.1; rw [ha]; exact hAlloc0
    · have ha : p.1 = endArr := h2.1; rw [ha]; exact hAlloc1
    · have ha : p.1 = s2.arrEnv 12 := h3.1; rw [ha]; simpa [s2, s1] using hAlloc0
    · have ha : p.1 = s3.arrEnv 13 := h4.1; rw [ha]; simpa [s3, s2] using hAlloc1
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · rcases h1 with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
    · rcases h2 with hr | ⟨_, _, hr⟩ <;> exact False.elim hr
    · rcases h3 with hr | ⟨_, _, hrc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · simp only [hanBucketStartGuard, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
          WExpr.reads_unop, WExpr.reads_binop, WExpr.reads_ite, false_or, or_false] at hrc
        rcases hrc with h | h
        · rw [congrArg Prod.fst h, hs2_a10]; exact hAlloc10
        · split_ifs at h
          rcases h with h | h
          · rw [congrArg Prod.fst h, hs2_a10]; exact hAlloc10
          · rw [congrArg Prod.fst h, hs2_a10]; exact hAlloc10
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hri
        rw [congrArg Prod.fst hri, hs2_a10]; exact hAlloc10
      · exact False.elim hrv
    · rcases h4 with hr | ⟨_, _, hrc | ⟨_, hri | hrv⟩⟩
      · exact False.elim hr
      · simp only [hanBucketEndGuard, WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load,
          WExpr.reads_unop, WExpr.reads_binop, WExpr.reads_ite, false_or, or_false] at hrc
        rcases hrc with h | h
        · rw [congrArg Prod.fst h, hs3_a10]; exact hAlloc10
        · split_ifs at h
          rcases h with h | h
          · rw [congrArg Prod.fst h, hs3_a10]; exact hAlloc10
          · rw [congrArg Prod.fst h, hs3_a10]; exact hAlloc10
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hri
        rw [congrArg Prod.fst hri, hs3_a10]; exact hAlloc10
      · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hrv)
  · have hL1 : (WExpr.reg 2).eval w s.mem s.arrEnv s.env = d := he2
    have hL2 : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = d := he2
    have hL3 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = m := he1
    have hL4 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = m := he1
    have hCG1 : hanBucketStartGuard.cost ≤ 18 := by decide
    have hCG2 : hanBucketEndGuard.cost ≤ 22 := by decide
    have hCLoad : (WExpr.load 10 (.reg 10)).cost = 2 := rfl
    have hCAdd : (WExpr.add (.reg 10) (.const 1)).cost = 3 := rfl
    have hCR1 : (WExpr.reg 1).cost = 1 := rfl
    have hCR2 : (WExpr.reg 2).cost = 1 := rfl
    have hCR10 : (WExpr.reg 10).cost = 1 := rfl
    have hCC0 : (WExpr.const 0).cost = 1 := rfl
    rw [hL1, hL2, hL3, hL4, hCLoad, hCAdd, hCR1, hCR2, hCR10, hCC0]
    have hW3 : max 1 m * (1 + hanBucketStartGuard.cost + 2 + 1) ≤ (m + 1) * 23 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hW4 : max 1 m * (1 + hanBucketEndGuard.cost + 2 + 3) ≤ (m + 1) * 29 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hCG1 : hanBucketStartGuard.cost ≤ 18 := by decide
    have hCG2 : hanBucketEndGuard.cost ≤ 22 := by decide
    have hCLoad : (WExpr.load 10 (.reg 10)).cost = 2 := rfl
    have hCAdd : (WExpr.add (.reg 10) (.const 1)).cost = 3 := rfl
    have hCR1 : (WExpr.reg 1).cost = 1 := rfl
    have hCR2 : (WExpr.reg 2).cost = 1 := rfl
    have hCR10 : (WExpr.reg 10).cost = 1 := rfl
    have hCC0 : (WExpr.const 0).cost = 1 := rfl
    rw [hCLoad, hCAdd, hCR1, hCR2, hCR10, hCC0]
    omega

/-- Full specification of `hanBucketProg`: buckets all `m` XOR constraints by MSB in `O(n + m)`
work and `O(log (n + 2) + log (m + 2))` depth on a CREW PRAM, with exact bucket-sum preservation. -/
theorem eval_hanBucketProg {w n m : ℕ} {cs : List (XorConstraint n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (hLen : cs.length = m)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (he2 : s.env 2 = Nat.clog 2 (n + 1))
    (he4 : s.env 4 = (Nat.clog 2 (n + 1) + 1) / 2)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (hFresh5 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 5))
    (hAlloc5 : AllocUnder sc baseNext (s.arrEnv 5))
    (hUV : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 0) e = (cs[e]'(hLen ▸ he)).u.1 ∧
      s.mem (s.arrEnv 1) e = (cs[e]'(hLen ▸ he)).v.1)
    (hMsb : ∀ t, 0 < t → t < 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) →
      s.mem (s.arrEnv 5) t = Nat.log 2 t) :
    ∃ s' W D R T,
      Eval .crew w hanBucketProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n ∧ s'.env 1 = m ∧ s'.env 2 = Nat.clog 2 (n + 1) ∧
      s'.env 4 = (Nat.clog 2 (n + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) ∧
      (∀ r ≤ 5, s'.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [6, 9, 12, 13], AllocUnder sc baseNext (s'.arrEnv r)) ∧
      (∀ r ∈ [6, 9, 12, 13], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (e : ℕ) (he : e < m), s'.mem (s'.arrEnv 6) e = xorDiff (cs[e]'(hLen ▸ he))) ∧
      (∀ p < m, s'.mem (s'.arrEnv 9) p < m) ∧
      (∀ r < Nat.clog 2 (n + 1),
        s'.mem (s'.arrEnv 12) r ≤ s'.mem (s'.arrEnv 13) r ∧
        s'.mem (s'.arrEnv 13) r ≤ m ∧
        ∀ (f : XorConstraint n → ℕ),
          ∑ q ∈ Finset.range (s'.mem (s'.arrEnv 13) r - s'.mem (s'.arrEnv 12) r),
            (if h : s'.mem (s'.arrEnv 9) (s'.mem (s'.arrEnv 12) r + q) < m then
              f (cs[s'.mem (s'.arrEnv 9) (s'.mem (s'.arrEnv 12) r + q)]'(hLen ▸ h))
            else 0) =
          ((xorBucket cs r).map f).sum) ∧
      (∑ r ∈ Finset.range (Nat.clog 2 (n + 1)),
        (s'.mem (s'.arrEnv 13) r - s'.mem (s'.arrEnv 12) r)) ≤ m ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → (p.1 = s.arrEnv 0 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 1 ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 750 * (n + m + 2) ∧
      D ≤ 1100 * (Nat.clog 2 (n + 1) + Nat.clog 2 m + 1) := by
  set d := Nat.clog 2 (n + 1)
  set keyFn : ℕ → ℕ := fun e ↦ if he : e < m then
    if (cs[e]'(hLen ▸ he)).u = (cs[e]'(hLen ▸ he)).v then d
    else Nat.log 2 (xorDiff (cs[e]'(hLen ▸ he))) else d
  have hdLeN : d ≤ n + 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
  rcases eval_hanBucketKeysProg hw hBound hsc hnx hLen he0 he1 he2 he4 he5
      hFresh5 hAlloc5 hUV hMsb with
    ⟨s1, W1, D1, R1, T1, perm, hE1, hs1Sc, hs1Nx, hs1_0, hs1_1, hs1_2, hs1_4, hs1_5,
      hs1_a5, hs1_alloc, hs1_fresh, hs1_pres, hs1_diff, hPerm, hs1_out, hT1, hR1, hW1, hD1⟩
  rcases eval_hanBucketBoundsProg (w := w) (m := m) (d := d) (keyAt := fun p ↦ keyFn (perm p))
      (s := s1) (sc := sc) (baseNext := baseNext) hw (by omega) hs1Sc (by omega) hs1_1 hs1_2
      (hs1_alloc 10 (by decide)) (hs1_fresh 10 (by decide))
      (fun p hp ↦ by
        refine ⟨(hs1_out p hp).2, ?_⟩
        have hpm := hPerm.1 p hp
        simp only [keyFn, hpm, dite_true]
        split_ifs with huv
        · exact le_refl d
        · have hPos : 0 < xorDiff (cs[perm p]'(hLen ▸ hpm)) :=
            Nat.pos_of_ne_zero (mt (xorDiff_eq_zero_iff _).mp huv)
          exact Nat.le_of_lt (natLog2_lt_of_lt_pow hPos (xorDiff_lt_two_pow _)))
      hPerm.2.2.1 with
    ⟨s2, W2, D2, R2, T2, hE2, hs2Sc, hs2Nx, hs2_a11, hs2_e, hs2_A12, hs2_A13,
      hs2_F12, hs2_F13, hs2_pres, hs2_rng, hT2, hR2, hW2, hD2⟩
  have hLiftPres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs2_pres aid j fun hA ↦ hAu (AllocUnder.mono (by omega) (hsc ▸ hs1Sc ▸ hA))).trans
        (hs1_pres aid j hAu)
  refine ⟨s2, _, _, _, _, Eval.seq hE1 hE2, hs2Sc, by omega,
    by rw [hs2_e, hs1_0], by rw [hs2_e, hs1_1], by rw [hs2_e, hs1_2],
    by rw [hs2_e, hs1_4], by rw [hs2_e, hs1_5],
    fun r hr ↦ by rw [hs2_a11 r (by omega), hs1_a5 r hr],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hs2_a11 6 (by omega)]; exact hs1_alloc 6 (by decide)
      · rw [hs2_a11 9 (by omega)]; exact hs1_alloc 9 (by decide)
      · exact hs2_A12
      · exact hs2_A13,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hs2_a11 6 (by omega)]
        exact fun hA ↦ hs1_fresh 6 (by decide)
          (AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hA))
      · rw [hs2_a11 9 (by omega)]
        exact fun hA ↦ hs1_fresh 9 (by decide)
          (AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hA))
      · exact hs2_F12
      · exact hs2_F13,
    hLiftPres,
    fun e he ↦ by
      rw [hs2_a11 6 (by omega), hs2_pres _ _ (hs1_fresh 6 (by decide))]
      exact hs1_diff e he,
    fun p hp ↦ by
      rw [hs2_a11 9 (by omega), hs2_pres _ _ (hs1_fresh 9 (by decide)), (hs1_out p hp).1]
      exact hPerm.1 p hp,
    ?_,
    sum_disjoint_bucket_lens hs2_rng,
    fun p hp ↦ by
      rcases hp with h1 | h2
      · exact hT1 p h1
      · exact hT2 p h2,
    fun p hp ↦ by
      rcases hp with h1 | h2
      · exact hR1 p h1
      · exact Or.inr (Or.inr (hR2 p h2)),
    by omega, by omega⟩
  intro r hrd
  rcases hs2_rng r hrd with ⟨hLo, hHi, hIff⟩
  refine ⟨hLo, hHi, fun f ↦ ?_⟩
  let g : ℕ → ℕ := fun e ↦ if h : e < m then f (cs[e]'(hLen ▸ h)) else 0
  have hCon : ∑ q ∈ Finset.range (s2.mem (s2.arrEnv 13) r - s2.mem (s2.arrEnv 12) r),
      (if h : s2.mem (s2.arrEnv 9) (s2.mem (s2.arrEnv 12) r + q) < m then
        f (cs[s2.mem (s2.arrEnv 9) (s2.mem (s2.arrEnv 12) r + q)]'(hLen ▸ h))
      else 0) =
      ∑ q ∈ Finset.range (s2.mem (s2.arrEnv 13) r - s2.mem (s2.arrEnv 12) r),
        g (perm (s2.mem (s2.arrEnv 12) r + q)) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := Finset.mem_range.mp hq
    have hp : s2.mem (s2.arrEnv 12) r + q < m := by omega
    have hEq9 : s2.mem (s2.arrEnv 9) (s2.mem (s2.arrEnv 12) r + q) =
        perm (s2.mem (s2.arrEnv 12) r + q) := by
      rw [hs2_a11 9 (by omega), hs2_pres _ _ (hs1_fresh 9 (by decide))]
      exact (hs1_out _ hp).1
    simp only [g, hEq9]
  rw [hCon, sum_bucket_slice_eq_filter hPerm hHi hLo hIff g, sum_map_xorBucket]
  have hFiltEq : (Finset.range m).filter (fun e ↦ keyFn e = r) =
      (Finset.range cs.length).filter (fun e ↦
        ∃ h : e < cs.length, (cs[e]'h).u ≠ (cs[e]'h).v ∧
          Nat.log 2 (xorDiff (cs[e]'h)) = r) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hem, hk⟩
      have hec : e < cs.length := hLen.symm ▸ hem
      refine ⟨hec, hec, ?_⟩
      simp only [keyFn, hem, dite_true] at hk
      split_ifs at hk with huv
      · omega
      · exact ⟨huv, hk⟩
    · intro ⟨hec, _, hne, hlog⟩
      have hem : e < m := hLen ▸ hec
      refine ⟨hem, ?_⟩
      simp only [keyFn, hem, dite_true, hne, ite_false]
      exact hlog
  rw [hFiltEq]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hem : e < cs.length := Finset.mem_range.mp (Finset.mem_filter.mp he).1
  simp only [g, hLen ▸ hem, hem, dite_true]

end Papers.arxiv_2608_08296
