module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2601_12200.Defs
public import Papers.arxiv_2601_12200.OccTable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# O(k n log n) Constrained Maximal Common Subsequence Algorithm

This module implements and verifies a self-contained `O(k N log N)` constrained maximal common
subsequence subroutine (`mkcsM`, and its two-string specialization `mcsM`) inside
`Cslib.Algorithms.Lean.TimeM ℕ`, serving as the verified computational backbone for the `MCS`
(Sakai 2018) and `MkCS` (Hirota–Sakai 2023) subroutines invoked in Sections 3 and 4 of
`arXiv:2601.12200`.

## Main definitions

- `mkcsM`: constrained maximal common subsequence of `k` strings `S : Fin k → List α` extending a
  common subsequence `C` in `O(k N log N)` time.
- `mcsM`: two-string specialization `MCS(S₁, S₂, C)` in `O(N log N)` time.

## Main results

- `mkcsM_correct`: `(mkcsM hk S C).ret` is a maximal common subsequence of `S` containing `C`.
- `mkcsM_time_le`: `(mkcsM hk S C).time` is bounded by
  `16 * k * (totalLen S + 1) * (Nat.clog 2 (totalLen S + 1) + 1)`.
- `mcsM_correct`, `mcsM_time_le`: correctness and `O((|S₁| + |S₂|) log (|S₁| + |S₂|))` bound for
  two strings.
-/

public section

namespace Papers.arxiv_2601_12200

open scoped List
open Cslib.Algorithms.Lean (TimeM)

section ConstrainedMCSAlgo

variable {α : Type} [LinearOrder α]

/-- Rightmost starting position of `W` in `S`: `W <+ S.drop r` and no larger `r' > r` works. -/
def IsRightmostStart (S W : List α) (r : ℕ) : Prop :=
  r ≤ S.length ∧ W <+ S.drop r ∧ ∀ r', r < r' → r' ≤ S.length → ¬ (W <+ S.drop r')

/-- Leftmost ending prefix length of `P` in `S`: `P <+ S.take l` and no smaller `l' < l` works. -/
def IsLeftmostEnd (S P : List α) (l : ℕ) : Prop :=
  l ≤ S.length ∧ P <+ S.take l ∧ ∀ l', l' < l → ¬ (P <+ S.take l')

omit [LinearOrder α] in
private theorem isRightmostStart_nil (S : List α) : IsRightmostStart S [] S.length :=
  ⟨le_rfl, List.nil_sublist _, fun _ h1 h2 _ ↦ by omega⟩

omit [LinearOrder α] in
private theorem isLeftmostEnd_nil (S : List α) : IsLeftmostEnd S [] 0 :=
  ⟨Nat.zero_le _, List.nil_sublist _, fun _ h _ ↦ by omega⟩

omit [LinearOrder α] in
private theorem isRightmostStart_cons {S W : List α} {a : α} {r q : ℕ}
    (hr : IsRightmostStart S W r) (hqb : q < r) (hqS : q < S.length) (hSq : S[q] = a)
    (hmax : ∀ x, q < x → x < r → (hx : x < S.length) → S[x] ≠ a) :
    IsRightmostStart S (a :: W) q := by
  refine ⟨le_of_lt hqS, ?_, ?_⟩
  · have hdrop : S.drop q = a :: S.drop (q + 1) := by
      rw [← hSq]; exact (List.cons_getElem_drop_succ (h := hqS)).symm
    rw [hdrop]
    have hsuff : S.drop r <+ S.drop (q + 1) := by
      have : S.drop r = (S.drop (q + 1)).drop (r - (q + 1)) := by
        rw [List.drop_drop, Nat.add_sub_cancel' hqb]
      rw [this]
      exact List.drop_sublist _ _
    exact List.Sublist.cons_cons a (hr.2.1.trans hsuff)
  · intro r' hr'1 hr'2 hsub
    have hsplit : ∀ L : List α, a :: W <+ L →
        ∃ (k : ℕ) (hk : k < L.length), L[k] = a ∧ W <+ L.drop (k + 1) := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons x L ih =>
        cases hL with
        | cons _ h' =>
          rcases ih h' with ⟨k, hk, hLk, hW⟩
          exact ⟨k + 1, Nat.succ_lt_succ hk, hLk, hW⟩
        | cons_cons _ h' =>
          exact ⟨0, Nat.zero_lt_succ _, rfl, h'⟩
    rcases hsplit (S.drop r') hsub with ⟨k, hk, hget, hW⟩
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hget
    rw [List.drop_drop] at hW
    have hkr_le : r' + k + 1 ≤ r := by
      by_contra hgt
      exact hr.2.2 (r' + k + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using hW)
    exact hmax (r' + k) (by omega) (by omega) (by omega) hget

omit [LinearOrder α] in
private theorem isLeftmostEnd_append_singleton {S P : List α} {a : α} {l q : ℕ}
    (hl : IsLeftmostEnd S P l) (hlq : l ≤ q) (hqS : q < S.length) (hSq : S[q] = a)
    (hmin : ∀ x, l ≤ x → x < q → (hx : x < S.length) → S[x] ≠ a) :
    IsLeftmostEnd S (P ++ [a]) (q + 1) := by
  refine ⟨hqS, ?_, ?_⟩
  · have hsplit : S.take (q + 1) = S.take l ++ slice S l (q + 1) := by
      rw [← slice_zero, ← slice_zero, slice_append_slice S (Nat.zero_le l) (by omega)]
    rw [hsplit]
    apply List.Sublist.append hl.2.1
    rw [slice_succ_right S hlq hqS, hSq]
    exact List.sublist_append_right _ _
  · intro l' hl' hsub
    rcases append_sublist_split hsub with ⟨U, V, hUV, hPU, haV⟩
    have hUlen : l ≤ U.length := by
      by_contra hlt
      have htake : S.take U.length = U := by
        have := congrArg (List.take U.length) hUV
        rw [List.take_take, Nat.min_eq_left (by
          have := congrArg List.length hUV
          rw [List.length_take_of_le (by omega), List.length_append] at this
          omega), List.take_left] at this
        exact this
      exact hl.2.2 U.length (by omega) (htake.symm ▸ hPU)
    have ha_mem : a ∈ V := List.singleton_sublist.mp haV
    rw [List.mem_iff_getElem] at ha_mem
    rcases ha_mem with ⟨k, hk, hVk⟩
    have hlenUV : U.length + V.length = l' := by
      have := congrArg List.length hUV
      rw [List.length_take_of_le (by omega), List.length_append] at this
      exact this.symm
    have hidx : U.length + k < l' := by omega
    have hget : S[U.length + k]'(by omega) = a := by
      have h1 : (S.take l')[U.length + k]'(by rw [List.length_take_of_le (by omega)]; exact hidx) =
          (U ++ V)[U.length + k]'(by rw [List.length_append]; omega) := by
        congr 1
      rw [List.getElem_take] at h1
      rw [List.getElem_append_right (by omega : U.length ≤ U.length + k)] at h1
      simp only [Nat.add_sub_cancel_left] at h1
      exact h1.trans hVk
    exact hmin (U.length + k) (by omega) (by omega) (by omega) hget

/-- Build the initial rightmost-position stack `(R₀, Q₀)` for the constraint `C`. -/
def initStackM {k : ℕ} (tbl : Fin k → Array (α ×ₗ ℕ)) (lens : Fin k → ℕ) :
    List α → TimeM ℕ ((Fin k → ℕ) × List (α × (Fin k → ℕ)))
  | [] => pure (lens, [])
  | c :: rest => do
    let (R, Q) ← initStackM tbl lens rest
    let qOpt ← finMapM (fun j ↦ tablePrevM (tbl j) c (R j))
    let q := fun j ↦ (qOpt j).getD 0
    return (q, (c, R) :: Q)

/-- Characters stored in a stack `Q`. -/
def stackChars {k : ℕ} (Q : List (α × (Fin k → ℕ))) : List α :=
  Q.map Prod.fst

/-- Stack invariant: `R` is the rightmost start of `stackChars Q` in every `S j`, and each
frame `(q, R_old)` satisfies `R_old` is the rightmost start of the tail and `S[R j] = q`. -/
def StackInv {k : ℕ} (S : Fin k → List α) :
    (Fin k → ℕ) → List (α × (Fin k → ℕ)) → Prop
  | R, [] => ∀ j, R j = (S j).length
  | R, (q, R_old) :: Q' =>
    StackInv S R_old Q' ∧
    (∀ j, R j < R_old j ∧ ∃ hR : R j < (S j).length, (S j)[R j] = q ∧
      ∀ x, R j < x → x < R_old j → (hx : x < (S j).length) → (S j)[x] ≠ q)

omit [LinearOrder α] in
private theorem StackInv.isRightmostStart {k : ℕ} {S : Fin k → List α}
    {R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} (h : StackInv S R Q) (j : Fin k) :
    IsRightmostStart (S j) (stackChars Q) (R j) := by
  induction Q generalizing R with
  | nil =>
    rw [h j]
    exact isRightmostStart_nil (S j)
  | cons hd tl ih =>
    rcases hd with ⟨q, R_old⟩
    rcases h with ⟨hinv, hstep⟩
    rcases hstep j with ⟨hRlt, hRS, hSq, hmax⟩
    exact isRightmostStart_cons (ih hinv) hRlt hRS hSq hmax

private theorem initStackM_spec {k : ℕ} {S : Fin k → List α} {tbl : Fin k → Array (α ×ₗ ℕ)}
    (ht : ∀ j, IsOccTableFor (S j) (tbl j)) (C : List α) (hC : IsCommonSubseqFamily S C) :
    let res := (initStackM tbl (fun j ↦ (S j).length) C).ret
    stackChars res.2 = C ∧ StackInv S res.1 res.2 := by
  induction C with
  | nil =>
    simp [initStackM, stackChars, StackInv]
  | cons c rest ih =>
    have hrest : IsCommonSubseqFamily S rest :=
      fun j ↦ (List.sublist_cons_self c rest).trans (hC j)
    rcases ih hrest with ⟨hchars, hinv⟩
    set prev := (initStackM tbl (fun j ↦ (S j).length) rest).ret
    have hq_some : ∀ j, ∃ q, (tablePrevM (tbl j) c (prev.1 j)).ret = some q := by
      intro j
      cases h : (tablePrevM (tbl j) c (prev.1 j)).ret with
      | some q => exact ⟨q, rfl⟩
      | none =>
        exfalso
        have hnone := (tablePrevM_eq_none_iff (ht j) c (prev.1 j)).mp h
        have hrm := hinv.isRightmostStart j
        rw [hchars] at hrm
        have hsub : c :: rest <+ S j := hC j
        have hsplit : ∀ L : List α, c :: rest <+ L →
            ∃ (x : ℕ) (hx : x < L.length), L[x] = c ∧ rest <+ L.drop (x + 1) := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons a L ihL =>
            cases hL with
            | cons _ h' =>
              rcases ihL h' with ⟨x, hx, hLx, hR⟩
              exact ⟨x + 1, Nat.succ_lt_succ hx, hLx, hR⟩
            | cons_cons _ h' =>
              exact ⟨0, Nat.zero_lt_succ _, rfl, h'⟩
        rcases hsplit (S j) hsub with ⟨x, hx, hSx, hdrop⟩
        have hxlt : x < prev.1 j := by
          by_contra hge
          exact hrm.2.2 (x + 1) (by omega) hx hdrop
        exact hnone x hxlt hx hSx
    unfold initStackM
    simp only [TimeM.ret_bind, TimeM.ret_pure, stackChars, List.map_cons]
    refine ⟨by simpa [stackChars] using congrArg (c :: ·) hchars, hinv, fun j ↦ ?_⟩
    rcases hq_some j with ⟨q, hq⟩
    have hval : ((finMapM (fun i ↦ tablePrevM (tbl i) c (prev.1 i))).ret j).getD 0 = q := by
      rw [finMapM_ret, hq]; rfl
    dsimp only
    rw [hval]
    exact (tablePrevM_eq_some_iff (ht j) c (prev.1 j) q).mp hq

private theorem initStackM_time_le {k : ℕ} {S : Fin k → List α} {tbl : Fin k → Array (α ×ₗ ℕ)}
    (ht : ∀ j, IsOccTableFor (S j) (tbl j)) (C : List α) :
    (initStackM tbl (fun j ↦ (S j).length) C).time ≤
      C.length * (k * (Nat.clog 2 (totalLen S + 1) + 1)) := by
  induction C with
  | nil => simp [initStackM]
  | cons c rest ih =>
    unfold initStackM
    simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero, finMapM_time, List.length_cons]
    have hsum : ∑ j : Fin k, (tablePrevM (tbl j) c
        ((initStackM tbl (fun j ↦ (S j).length) rest).ret.1 j)).time ≤
        k * (Nat.clog 2 (totalLen S + 1) + 1) := by
      calc ∑ j : Fin k, (tablePrevM (tbl j) c _).time
          ≤ ∑ j : Fin k, (Nat.clog 2 ((S j).length + 1) + 1) :=
            Finset.sum_le_sum (fun j _ ↦ tablePrevM_time_le (ht j) c _)
        _ ≤ ∑ _j : Fin k, (Nat.clog 2 (totalLen S + 1) + 1) :=
            Finset.sum_le_sum (fun j _ ↦ Nat.add_le_add_right
              (Nat.clog_monotone 2 (Nat.add_le_add_right (length_le_totalLen S j) 1)) 1)
        _ = k * (Nat.clog 2 (totalLen S + 1) + 1) := by
            simp [Finset.sum_const]
    have hmul : (rest.length + 1) * (k * (Nat.clog 2 (totalLen S + 1) + 1)) =
        rest.length * (k * (Nat.clog 2 (totalLen S + 1) + 1)) +
        k * (Nat.clog 2 (totalLen S + 1) + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Check whether every `j : Fin k` has `qOpt j = some q` with `L j ≤ q`. -/
def allInGapAux {k : ℕ} (L : Fin k → ℕ) (qOpt : Fin k → Option ℕ) :
    (i : ℕ) → (hi : i ≤ k) → Bool
  | 0, _ => true
  | i + 1, hi =>
    match qOpt ⟨i, hi⟩ with
    | some q => decide (L ⟨i, hi⟩ ≤ q) && allInGapAux L qOpt i (by omega)
    | none => false

private theorem allInGapAux_eq_true_iff {k : ℕ} (L : Fin k → ℕ) (qOpt : Fin k → Option ℕ)
    (i : ℕ) (hi : i ≤ k) :
    allInGapAux L qOpt i hi = true ↔
      ∀ j : Fin k, j.val < i → ∃ q, qOpt j = some q ∧ L j ≤ q := by
  induction i with
  | zero => simp [allInGapAux]
  | succ i ih =>
    unfold allInGapAux
    cases hq : qOpt ⟨i, hi⟩ with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_forall]
      refine ⟨⟨i, hi⟩, Nat.lt_succ_self i, ?_⟩
      rintro ⟨q, hsome, _⟩
      rw [hq] at hsome
      cases hsome
    | some q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨hle, hrest⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact hrest j hlt
        · have hj' : j = ⟨i, hi⟩ := Fin.ext heq
          subst hj'
          exact ⟨q, hq, hle⟩
      · intro hall
        refine ⟨?_, fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩
        rcases hall ⟨i, hi⟩ (Nat.lt_succ_self i) with ⟨q', hq', hle⟩
        rw [hq] at hq'
        cases hq'
        exact hle

/-- Fuel-bounded main loop of the `O(k N log N)` constrained `MkCS` algorithm. -/
def mkcsLoopM {k : ℕ} (hk : 0 < k) (arr : Fin k → Array α) (tbl : Fin k → Array (α ×ₗ ℕ)) :
    ℕ → List α → (Fin k → ℕ) → (Fin k → ℕ) → List (α × (Fin k → ℕ)) → (Fin k → ℕ) →
    TimeM ℕ (List α)
  | 0, P_rev, _, _, _, _ => do
    TimeM.tick P_rev.length
    return P_rev.reverse
  | fuel + 1, P_rev, L, R, Q, B => do
    let j₀ ← argminFinM hk (fun j ↦ R j - B j)
    if hgap : R j₀ ≤ B j₀ then
      match Q with
      | [] => do
        TimeM.tick P_rev.length
        return P_rev.reverse
      | (q, R_old) :: Q' => do
        let nextOpt ← finMapM (fun j ↦ tableNextM (tbl j) q (L j))
        let L_new := fun j ↦ (nextOpt j).getD (R j) + 1
        mkcsLoopM hk arr tbl fuel (q :: P_rev) L_new R_old Q' L_new
    else
      if hlt : B j₀ < (arr j₀).size then do
        let a := (arr j₀)[B j₀]
        let qOpt ← finMapM (fun j ↦ tablePrevM (tbl j) a (R j))
        TimeM.tick k
        if allInGapAux L qOpt k le_rfl then
          let R_new := fun j ↦ (qOpt j).getD 0
          mkcsLoopM hk arr tbl fuel P_rev L R_new ((a, R) :: Q) B
        else
          let B_new := Function.update B j₀ (B j₀ + 1)
          mkcsLoopM hk arr tbl fuel P_rev L R Q B_new
      else do
        TimeM.tick P_rev.length
        return P_rev.reverse

/-- Loop invariant for `mkcsLoopM`, including the ghost snapshot `B0` from the last push/pop. -/
private structure LoopInv {k : ℕ} (S : Fin k → List α) (C : List α)
    (P_rev : List α) (L R : Fin k → ℕ) (Q : List (α × (Fin k → ℕ))) (B : Fin k → ℕ) : Prop where
  /-- Current combined string `P ++ Q` extends the constraint `C`. -/
  contains_C : C <+ P_rev.reverse ++ stackChars Q
  /-- `L j` is the leftmost prefix end of `P_rev.reverse` in `S j`. -/
  leftmost_L : ∀ j, IsLeftmostEnd (S j) P_rev.reverse (L j)
  /-- Stack `Q` and `R` track exact rightmost suffix starts. -/
  stack_inv : StackInv S R Q
  /-- Order bounds `L j ≤ B j ≤ R j`. -/
  bounds : ∀ j, L j ≤ B j ∧ B j ≤ R j
  /-- Scanned prefix `[L j, B j)` contains no character common to all `[L i, R i)`. -/
  scanned_empty : ∀ (j : Fin k) (x : ℕ) (hx : x < (S j).length),
    L j ≤ x → x < B j → ∃ i : Fin k, ∀ y, L i ≤ y → y < R i →
      (hy : y < (S i).length) → (S i)[y] ≠ (S j)[x]
  /-- No character can be inserted strictly before the end of `P_rev.reverse`. -/
  prefix_uninsertable : ∀ (P₁ P₂ : List α) (a : α),
    P_rev.reverse = P₁ ++ P₂ → P₂ ≠ [] →
    ¬ IsCommonSubseqFamily S (P₁ ++ [a] ++ P₂ ++ stackChars Q)
  /-- Ghost snapshot `B0` verifying amortized pop progress `∑ L_new ≥ ∑ B + 1`. -/
  ghost_B0 : ∃ B0 : Fin k → ℕ,
    (∀ j, L j ≤ B0 j ∧ B0 j ≤ B j) ∧
    (∀ q R_old Q', Q = (q, R_old) :: Q' →
      ∀ j x, L j ≤ x → x < B0 j → (hx : x < (S j).length) → (S j)[x] ≠ q) ∧
    ((∀ j, B j = B0 j) ∨
      ∃ j₁ : Fin k, (∀ j, j ≠ j₁ → B j = B0 j) ∧ (∀ j, R j₁ - B0 j₁ ≤ R j - B0 j))

omit [LinearOrder α] in
private theorem LoopInv.common_PQ {k : ℕ} {S : Fin k → List α} {C : List α}
    {P_rev : List α} {L R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} {B : Fin k → ℕ}
    (h : LoopInv S C P_rev L R Q B) :
    IsCommonSubseqFamily S (P_rev.reverse ++ stackChars Q) := by
  intro j
  have hL := (h.leftmost_L j).2.1
  have hR := (h.stack_inv.isRightmostStart j).2.1
  have hLR : L j ≤ R j := le_trans (h.bounds j).1 (h.bounds j).2
  have hsplit : S j = (S j).take (L j) ++ slice (S j) (L j) (R j) ++ (S j).drop (R j) := by
    have h1 : (S j).take (R j) = (S j).take (L j) ++ slice (S j) (L j) (R j) := by
      rw [← slice_zero, ← slice_zero, slice_append_slice (S j) (Nat.zero_le _) hLR]
    rw [← h1, List.take_append_drop]
  rw [hsplit, List.append_assoc]
  exact hL.append (hR.trans (List.sublist_append_right _ _))

omit [LinearOrder α] in
private theorem LoopInv.length_PQ_le {k : ℕ} (hk : 0 < k) {S : Fin k → List α} {C : List α}
    {P_rev : List α} {L R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} {B : Fin k → ℕ}
    (h : LoopInv S C P_rev L R Q B) :
    P_rev.length + Q.length ≤ totalLen S := by
  have hsub := h.common_PQ ⟨0, hk⟩
  have hlen := hsub.length_le
  simp only [List.length_append, List.length_reverse, stackChars, List.length_map] at hlen
  exact le_trans hlen (length_le_totalLen S ⟨0, hk⟩)

omit [LinearOrder α] in
private theorem LoopInv.sum_B_le {k : ℕ} {S : Fin k → List α} {C : List α}
    {P_rev : List α} {L R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} {B : Fin k → ℕ}
    (h : LoopInv S C P_rev L R Q B) :
    ∑ j : Fin k, B j ≤ totalLen S := by
  rw [totalLen_eq_sum]
  exact Finset.sum_le_sum (fun j _ ↦ le_trans (h.bounds j).2 (h.stack_inv.isRightmostStart j).1)

omit [LinearOrder α] in
private theorem no_common_in_gap_of_eq {k : ℕ} {S : Fin k → List α} {C : List α}
    {P_rev : List α} {L R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} {B : Fin k → ℕ}
    (h : LoopInv S C P_rev L R Q B) {j₀ : Fin k} (hgap : R j₀ ≤ B j₀) (a : α) :
    ∃ i : Fin k, ∀ y, L i ≤ y → y < R i → (hy : y < (S i).length) → (S i)[y] ≠ a := by
  by_cases ha : ∃ x, L j₀ ≤ x ∧ x < R j₀ ∧ ∃ hx : x < (S j₀).length, (S j₀)[x] = a
  · rcases ha with ⟨x, hLx, hxR, hx, rfl⟩
    exact h.scanned_empty j₀ x hx hLx (lt_of_lt_of_le hxR hgap)
  · refine ⟨j₀, fun y hLy hyR hy hSy ↦ ha ⟨y, hLy, hyR, hy, hSy⟩⟩

omit [LinearOrder α] in
private theorem not_insert_at_boundary {k : ℕ} {S : Fin k → List α} {C : List α}
    {P_rev : List α} {L R : Fin k → ℕ} {Q : List (α × (Fin k → ℕ))} {B : Fin k → ℕ}
    (h : LoopInv S C P_rev L R Q B) {j₀ : Fin k} (hgap : R j₀ ≤ B j₀) (a : α) :
    ¬ IsCommonSubseqFamily S (P_rev.reverse ++ [a] ++ stackChars Q) := by
  intro hcomm
  rcases no_common_in_gap_of_eq h hgap a with ⟨i, hi⟩
  have hsub : P_rev.reverse ++ ([a] ++ stackChars Q) <+ S i := by
    simpa [List.append_assoc] using hcomm i
  rcases append_sublist_split hsub with ⟨U, V, hUV, hPU, haQV⟩
  have hUlen : L i ≤ U.length := by
    by_contra hlt
    have htake : (S i).take U.length = U := by
      have := congrArg (List.take U.length) hUV
      rw [List.take_left] at this
      exact this
    exact (h.leftmost_L i).2.2 U.length (by omega) (htake.symm ▸ hPU)
  have hsplit : ∀ M : List α, a :: stackChars Q <+ M →
      ∃ (t : ℕ) (ht : t < M.length), M[t] = a ∧ stackChars Q <+ M.drop (t + 1) := by
    intro M hM
    induction M with
    | nil => cases hM
    | cons x M ihM =>
      cases hM with
      | cons _ h' =>
        rcases ihM h' with ⟨t, ht, hMt, hQ⟩
        exact ⟨t + 1, Nat.succ_lt_succ ht, hMt, hQ⟩
      | cons_cons _ h' =>
        exact ⟨0, Nat.zero_lt_succ _, rfl, h'⟩
  rcases hsplit V (by simpa using haQV) with ⟨t, ht, hVt, hQdrop⟩
  have hlenS : (S i).length = U.length + V.length := by rw [hUV, List.length_append]
  have hy_lt : U.length + t < (S i).length := by omega
  have hSy : (S i)[U.length + t] = a := by
    have h1 : (S i)[U.length + t] = (U ++ V)[U.length + t]'(by rw [List.length_append]; omega) := by
      congr 1
    rw [List.getElem_append_right (by omega : U.length ≤ U.length + t)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    exact h1.trans hVt
  have hdrop : (S i).drop (U.length + t + 1) = V.drop (t + 1) := by
    rw [hUV, List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  have hy_ltR : U.length + t < R i := by
    by_contra hge
    exact (h.stack_inv.isRightmostStart i).2.2 (U.length + t + 1) (by omega)
      (by omega) (hdrop.symm ▸ hQdrop)
  exact hi (U.length + t) (by omega) hy_ltR hy_lt hSy

private theorem mkcsLoopM_spec {k : ℕ} (hk : 0 < k) {S : Fin k → List α}
    {arr : Fin k → Array α} {tbl : Fin k → Array (α ×ₗ ℕ)} {C : List α}
    (harr : ∀ j, arr j = (S j).toArray) (ht : ∀ j, IsOccTableFor (S j) (tbl j)) :
    ∀ (fuel : ℕ) (P_rev : List α) (L R : Fin k → ℕ)
      (Q : List (α × (Fin k → ℕ))) (B : Fin k → ℕ),
      LoopInv S C P_rev L R Q B →
      (totalLen S - ∑ j : Fin k, B j) + (totalLen S - (P_rev.length + Q.length)) < fuel →
      let res := mkcsLoopM hk arr tbl fuel P_rev L R Q B
      IsMaximalCommonSubseqFamily S res.ret ∧ C <+ res.ret ∧
        res.time ≤
          ((totalLen S - ∑ j : Fin k, B j) + (totalLen S - (P_rev.length + Q.length)) + 1) *
            (k * (Nat.clog 2 (totalLen S + 1) + 3)) + totalLen S := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro P_rev L R Q B hinv hfuel
    set Φ := (totalLen S - ∑ j : Fin k, B j) + (totalLen S - (P_rev.length + Q.length))
    set stepCost := k * (Nat.clog 2 (totalLen S + 1) + 3)
    have hstep_log : ∀ j : Fin k, Nat.clog 2 ((S j).length + 1) ≤ Nat.clog 2 (totalLen S + 1) :=
      fun j ↦ Nat.clog_monotone 2 (Nat.add_le_add_right (length_le_totalLen S j) 1)
    unfold mkcsLoopM
    simp only [TimeM.ret_bind, TimeM.time_bind]
    set j₀ := (argminFinM hk (fun j ↦ R j - B j)).ret
    have hj₀_min : ∀ j, R j₀ - B j₀ ≤ R j - B j := argminFinM_le hk (fun j ↦ R j - B j)
    have hj₀_time : (argminFinM hk (fun j ↦ R j - B j)).time = k := argminFinM_time hk _
    by_cases hgap : R j₀ ≤ B j₀
    · simp only [hgap, ↓reduceDIte]
      cases Q with
      | nil =>
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
          TimeM.time_pure, Nat.add_zero]
        have hP_len : P_rev.length ≤ totalLen S := by
          have := hinv.length_PQ_le hk
          simpa using this
        refine ⟨⟨?_, fun Y hY hPY ↦ ?_⟩, ?_, ?_⟩
        · simpa [stackChars] using hinv.common_PQ
        · by_contra hne
          rcases exists_single_insert_sublist hPY (Ne.symm hne) with ⟨y, P₁, P₂, hPeq, hins⟩
          have hcomm_ins : IsCommonSubseqFamily S (P₁ ++ [y] ++ P₂) :=
            fun j ↦ hins.trans (hY j)
          by_cases hP2 : P₂ = []
          · subst hP2
            rw [List.append_nil] at hPeq hcomm_ins
            rw [← hPeq] at hcomm_ins
            exact not_insert_at_boundary hinv hgap y (by simpa [stackChars] using hcomm_ins)
          · exact hinv.prefix_uninsertable P₁ P₂ y hPeq hP2
              (by simpa [stackChars] using hcomm_ins)
        · simpa [stackChars] using hinv.contains_C
        · rw [hj₀_time]
          have h1 : k ≤ stepCost := Nat.le_mul_of_pos_right k (by omega)
          have h2 : stepCost ≤ (Φ + 1) * stepCost := Nat.le_mul_of_pos_left _ (Nat.succ_pos Φ)
          omega
      | cons hd Q' =>
        rcases hd with ⟨q, R_old⟩
        simp only [TimeM.ret_bind, TimeM.time_bind]
        set nextOpt := (finMapM (fun j ↦ tableNextM (tbl j) q (L j))).ret
        set L_new := fun j ↦ (nextOpt j).getD (R j) + 1
        have hnext_some : ∀ j, ∃ x, (tableNextM (tbl j) q (L j)).ret = some x ∧
            L j ≤ x ∧ x ≤ R j ∧ ∃ hx : x < (S j).length, (S j)[x] = q ∧
            ∀ y, L j ≤ y → y < x → (hy : y < (S j).length) → (S j)[y] ≠ q := by
          intro j
          rcases hinv.stack_inv.2 j with ⟨_, hRS, hSq, _⟩
          have hLR : L j ≤ R j := le_trans (hinv.bounds j).1 (hinv.bounds j).2
          cases h : (tableNextM (tbl j) q (L j)).ret with
          | none =>
            exact absurd hSq ((tableNextM_eq_none_iff (ht j) q (L j)).mp h (R j) hLR hRS)
          | some x =>
            rcases (tableNextM_eq_some_iff (ht j) q (L j) x).mp h with ⟨hLx, hxS, hSx, hmin⟩
            have hxR : x ≤ R j := by
              by_contra hgt
              exact hmin (R j) hLR (by omega) hRS hSq
            exact ⟨x, rfl, hLx, hxR, hxS, hSx, hmin⟩
        have hL_new_eq : ∀ j, ∃ x, L_new j = x + 1 ∧ L j ≤ x ∧ x ≤ R j ∧
            ∃ hx : x < (S j).length, (S j)[x] = q ∧
            ∀ y, L j ≤ y → y < x → (hy : y < (S j).length) → (S j)[y] ≠ q := by
          intro j
          rcases hnext_some j with ⟨x, hx, rest⟩
          refine ⟨x, ?_, rest⟩
          simp only [L_new, nextOpt, finMapM_ret, hx, Option.getD_some]
        have hinv_new : LoopInv S C (q :: P_rev) L_new R_old Q' L_new := by
          refine ⟨?_, ?_, hinv.stack_inv.1, ?_, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, stackChars, List.append_assoc] using hinv.contains_C
          · intro j
            rcases hL_new_eq j with ⟨x, hLx_eq, hLx, _, hxS, hSx, hmin⟩
            rw [List.reverse_cons, hLx_eq]
            exact isLeftmostEnd_append_singleton (hinv.leftmost_L j) hLx hxS hSx hmin
          · intro j
            rcases hL_new_eq j with ⟨x, hLx_eq, _, hxR, _, _, _⟩
            have hRlt := (hinv.stack_inv.2 j).1
            exact ⟨le_rfl, by omega⟩
          · intro j x _ h1 h2; omega
          · intro P₁ P₂ a hPeq hP2 hcomm
            rw [List.reverse_cons] at hPeq
            rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hP2) with
              ⟨last, revT, hrev⟩
            have hP2_eq : P₂ = revT.reverse ++ [last] := by
              have := congrArg List.reverse hrev
              simpa using this
            rw [hP2_eq, ← List.append_assoc] at hPeq
            have hpair := List.append_inj_right' hPeq rfl
            have hlast : q = last := by simpa using hpair
            have hpref : P_rev.reverse = P₁ ++ revT.reverse := List.append_inj_left' hPeq rfl
            subst hlast
            by_cases hrevT : revT.reverse = []
            · rw [hrevT, List.append_nil] at hpref
              rw [hP2_eq, hrevT, List.nil_append, ← hpref] at hcomm
              exact not_insert_at_boundary hinv hgap a
                (by simpa [stackChars, List.append_assoc] using hcomm)
            · rw [hP2_eq] at hcomm
              exact hinv.prefix_uninsertable P₁ revT.reverse a hpref hrevT
                (by simpa [stackChars, List.append_assoc] using hcomm)
          · exact ⟨L_new, fun j ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ _ _ h1 h2 _ ↦ by omega,
              Or.inl (fun _ ↦ rfl)⟩
        have hsum_inc : ∑ j : Fin k, B j + 1 ≤ ∑ j : Fin k, L_new j := by
          rcases no_common_in_gap_of_eq hinv hgap q with ⟨j_dag, hj_dag⟩
          have hLdag : L_new j_dag = R j_dag + 1 := by
            rcases hL_new_eq j_dag with ⟨x, hLx_eq, hLx, hxR, hxS, hSx, _⟩
            have hxeq : x = R j_dag := by
              by_contra hne
              exact hj_dag x hLx (by omega) hxS hSx
            omega
          rcases hinv.ghost_B0 with ⟨B0, hB0_b, hB0_q, hB0_case⟩
          have hL_ge_B0 : ∀ j, B0 j ≤ L_new j := by
            intro j
            rcases hL_new_eq j with ⟨x, hLx_eq, hLx, _, hxS, hSx, _⟩
            have hxge : B0 j ≤ x := by
              by_contra hlt
              exact hB0_q q R_old Q' rfl j x hLx (by omega) hxS hSx
            omega
          rcases hB0_case with hall_eq | ⟨j₁, hj₁_other, hj₁_min⟩
          · have h1 : ∀ j, B j ≤ L_new j := fun j ↦ (hall_eq j) ▸ hL_ge_B0 j
            have h2 : B j_dag + 1 ≤ L_new j_dag := by
              have := (hinv.bounds j_dag).2
              omega
            have hsplit1 : ∑ j : Fin k, B j = B j_dag + ∑ j ∈ Finset.univ.erase j_dag, B j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ j_dag)).symm
            have hsplit2 : ∑ j : Fin k, L_new j =
                L_new j_dag + ∑ j ∈ Finset.univ.erase j_dag, L_new j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ j_dag)).symm
            have hrest : ∑ j ∈ Finset.univ.erase j_dag, B j ≤
                ∑ j ∈ Finset.univ.erase j_dag, L_new j :=
              Finset.sum_le_sum (fun j _ ↦ h1 j)
            omega
          · by_cases hsame : j_dag = j₁
            · subst hsame
              have h1 : ∀ j ∈ Finset.univ.erase j_dag, B j ≤ L_new j := by
                intro j hj
                rw [hj₁_other j (Finset.ne_of_mem_erase hj)]
                exact hL_ge_B0 j
              have h2 : B j_dag + 1 ≤ L_new j_dag := by
                have := (hinv.bounds j_dag).2
                omega
              have hsplit1 : ∑ j : Fin k, B j = B j_dag + ∑ j ∈ Finset.univ.erase j_dag, B j :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ j_dag)).symm
              have hsplit2 : ∑ j : Fin k, L_new j =
                  L_new j_dag + ∑ j ∈ Finset.univ.erase j_dag, L_new j :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ j_dag)).symm
              have hrest : ∑ j ∈ Finset.univ.erase j_dag, B j ≤
                  ∑ j ∈ Finset.univ.erase j_dag, L_new j :=
                Finset.sum_le_sum h1
              omega
            · have hpair : B j_dag + B j₁ + 1 ≤ L_new j_dag + L_new j₁ := by
                have hBdag : B j_dag = B0 j_dag := hj₁_other j_dag hsame
                have hmin_dag : R j₁ - B0 j₁ ≤ R j_dag - B0 j_dag := hj₁_min j_dag
                have h1 := (hinv.bounds j₁).2
                have h2 := (hB0_b j₁).2
                have h3 := (hB0_b j_dag).2
                have h4 := (hinv.bounds j_dag).2
                have h5 := hL_ge_B0 j₁
                omega
              have hmem1 : j₁ ∈ Finset.univ.erase j_dag :=
                Finset.mem_erase.mpr ⟨Ne.symm hsame, Finset.mem_univ _⟩
              have hsplit1 : ∑ j : Fin k, B j =
                  B j_dag + (B j₁ + ∑ j ∈ (Finset.univ.erase j_dag).erase j₁, B j) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_dag),
                  ← Finset.add_sum_erase _ _ hmem1]
              have hsplit2 : ∑ j : Fin k, L_new j =
                  L_new j_dag +
                    (L_new j₁ + ∑ j ∈ (Finset.univ.erase j_dag).erase j₁, L_new j) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_dag),
                  ← Finset.add_sum_erase _ _ hmem1]
              have hrest : ∑ j ∈ (Finset.univ.erase j_dag).erase j₁, B j ≤
                  ∑ j ∈ (Finset.univ.erase j_dag).erase j₁, L_new j := by
                apply Finset.sum_le_sum
                intro j hj
                rw [hj₁_other j (Finset.ne_of_mem_erase hj)]
                exact hL_ge_B0 j
              omega
        have hsumB_le := hinv.sum_B_le
        have hsumL_le := hinv_new.sum_B_le
        have hΦ_dec : (totalLen S - ∑ j : Fin k, L_new j) +
            (totalLen S - ((q :: P_rev).length + Q'.length)) + 1 ≤ Φ := by
          simp only [Φ, List.length_cons]
          omega
        rcases ih (q :: P_rev) L_new R_old Q' L_new hinv_new (by omega) with
          ⟨hmax, hCsub, htime⟩
        refine ⟨hmax, hCsub, ?_⟩
        have hfin_time : (finMapM (fun j ↦ tableNextM (tbl j) q (L j))).time ≤
            k * (Nat.clog 2 (totalLen S + 1) + 1) := by
          rw [finMapM_time]
          calc ∑ j : Fin k, (tableNextM (tbl j) q (L j)).time
              ≤ ∑ j : Fin k, (Nat.clog 2 ((S j).length + 1) + 1) :=
                Finset.sum_le_sum (fun j _ ↦ tableNextM_time_le (ht j) q (L j))
            _ ≤ ∑ _j : Fin k, (Nat.clog 2 (totalLen S + 1) + 1) :=
                Finset.sum_le_sum (fun j _ ↦ Nat.add_le_add_right (hstep_log j) 1)
            _ = k * (Nat.clog 2 (totalLen S + 1) + 1) := by
                simp [Finset.sum_const]
        have hstep_le : k + k * (Nat.clog 2 (totalLen S + 1) + 1) ≤ stepCost := by
          dsimp only [stepCost]
          have : k * (Nat.clog 2 (totalLen S + 1) + 3) =
              k * (Nat.clog 2 (totalLen S + 1) + 1) + 2 * k := by
            rw [show Nat.clog 2 (totalLen S + 1) + 3 =
              (Nat.clog 2 (totalLen S + 1) + 1) + 2 by omega, Nat.mul_add, Nat.mul_comm k 2]
          omega
        have hmul_le : ((totalLen S - ∑ j : Fin k, L_new j) +
            (totalLen S - ((q :: P_rev).length + Q'.length)) + 1) * stepCost + stepCost ≤
            (Φ + 1) * stepCost := by
          rw [← Nat.add_one_mul]
          exact Nat.mul_le_mul_right stepCost (by omega)
        rw [hj₀_time]
        omega
    · have hBj0_lt_R : B j₀ < R j₀ := by omega
      have hBj0_lt_S : B j₀ < (S j₀).length :=
        lt_of_lt_of_le hBj0_lt_R (hinv.stack_inv.isRightmostStart j₀).1
      have hlt_arr : B j₀ < (arr j₀).size := by rw [harr j₀, List.size_toArray]; exact hBj0_lt_S
      simp only [hgap, hlt_arr, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set a := (arr j₀)[B j₀]
      have ha_eq : a = (S j₀)[B j₀] := by simp [a, harr j₀]
      set qOpt := (finMapM (fun j ↦ tablePrevM (tbl j) a (R j))).ret
      have hfin_time : (finMapM (fun j ↦ tablePrevM (tbl j) a (R j))).time ≤
          k * (Nat.clog 2 (totalLen S + 1) + 1) := by
        rw [finMapM_time]
        calc ∑ j : Fin k, (tablePrevM (tbl j) a (R j)).time
            ≤ ∑ j : Fin k, (Nat.clog 2 ((S j).length + 1) + 1) :=
              Finset.sum_le_sum (fun j _ ↦ tablePrevM_time_le (ht j) a (R j))
          _ ≤ ∑ _j : Fin k, (Nat.clog 2 (totalLen S + 1) + 1) :=
              Finset.sum_le_sum (fun j _ ↦ Nat.add_le_add_right (hstep_log j) 1)
          _ = k * (Nat.clog 2 (totalLen S + 1) + 1) := by
              simp [Finset.sum_const]
      have hstep_le : k + (k * (Nat.clog 2 (totalLen S + 1) + 1) + k) ≤ stepCost := by
        dsimp only [stepCost]
        have : k * (Nat.clog 2 (totalLen S + 1) + 3) =
            k * (Nat.clog 2 (totalLen S + 1) + 1) + 2 * k := by
          rw [show Nat.clog 2 (totalLen S + 1) + 3 =
            (Nat.clog 2 (totalLen S + 1) + 1) + 2 by omega, Nat.mul_add, Nat.mul_comm k 2]
        omega
      by_cases hall : allInGapAux L qOpt k le_rfl = true
      · simp only [hall, ↓reduceIte]
        set R_new := fun j ↦ (qOpt j).getD 0
        have hR_new_spec : ∀ j, R_new j < R j ∧ L j ≤ R_new j ∧
            ∃ hR : R_new j < (S j).length, (S j)[R_new j] = a ∧
              ∀ x, R_new j < x → x < R j → (hx : x < (S j).length) → (S j)[x] ≠ a := by
          intro j
          rcases (allInGapAux_eq_true_iff L qOpt k le_rfl).mp hall j j.isLt with ⟨q, hq, hLq⟩
          have hval : R_new j = q := by simp [R_new, hq]
          rw [hval]
          have htp : (tablePrevM (tbl j) a (R j)).ret = some q := by
            simpa [qOpt, finMapM_ret] using hq
          rcases (tablePrevM_eq_some_iff (ht j) a (R j) q).mp htp with ⟨hqR, hqS, hSq, hmax⟩
          exact ⟨hqR, hLq, hqS, hSq, hmax⟩
        have hB_le_Rnew : ∀ j, B j ≤ R_new j := by
          intro j
          by_contra hlt
          rcases hR_new_spec j with ⟨_, hLRn, hRnS, hSa, _⟩
          rcases hinv.scanned_empty j (R_new j) hRnS hLRn (by omega) with ⟨i, hi⟩
          rcases hR_new_spec i with ⟨hRnR_i, hLRn_i, hRnS_i, hSa_i, _⟩
          exact hi (R_new i) hLRn_i hRnR_i hRnS_i (hSa_i.trans hSa.symm)
        have hinv_new : LoopInv S C P_rev L R_new ((a, R) :: Q) B := by
          refine ⟨?_, hinv.leftmost_L, ⟨hinv.stack_inv, ?_⟩, ?_, ?_, ?_, ?_⟩
          · have h1 : P_rev.reverse ++ stackChars Q <+ P_rev.reverse ++ (a :: stackChars Q) :=
              List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self a _)
            simpa [stackChars] using hinv.contains_C.trans h1
          · intro j
            rcases hR_new_spec j with ⟨h1, _, h2⟩
            exact ⟨h1, h2⟩
          · intro j
            exact ⟨(hinv.bounds j).1, hB_le_Rnew j⟩
          · intro j x hx hLx hxB
            rcases hinv.scanned_empty j x hx hLx hxB with ⟨i, hi⟩
            exact ⟨i, fun y hLy hyRn hy ↦
              hi y hLy (lt_trans hyRn (hR_new_spec i).1) hy⟩
          · intro P₁ P₂ x hPeq hP2 hcomm
            apply hinv.prefix_uninsertable P₁ P₂ x hPeq hP2
            intro j
            have h1 : P₁ ++ [x] ++ P₂ ++ stackChars Q <+
                P₁ ++ [x] ++ P₂ ++ (a :: stackChars Q) :=
              List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self a _)
            exact h1.trans (by simpa [stackChars] using hcomm j)
          · refine ⟨B, fun j ↦ ⟨(hinv.bounds j).1, le_rfl⟩, ?_, Or.inl (fun _ ↦ rfl)⟩
            intro q' R_old' Q'' hQeq j x hLx hxB hx hSx
            injection hQeq with hhd _
            injection hhd with hqa _
            subst hqa
            rcases hinv.scanned_empty j x hx hLx hxB with ⟨i, hi⟩
            rcases hR_new_spec i with ⟨h1, h2, h3, h4, _⟩
            exact hi (R_new i) h2 h1 h3 (h4.trans hSx.symm)
        have hPQ_new_le := hinv_new.length_PQ_le hk
        simp only [List.length_cons] at hPQ_new_le
        have hΦ_dec : (totalLen S - ∑ j : Fin k, B j) +
            (totalLen S - (P_rev.length + ((a, R) :: Q).length)) + 1 ≤ Φ := by
          simp only [List.length_cons]
          omega
        rcases ih P_rev L R_new ((a, R) :: Q) B hinv_new (by omega) with ⟨hmax, hCsub, htime⟩
        refine ⟨hmax, hCsub, ?_⟩
        have hmul_le : ((totalLen S - ∑ j : Fin k, B j) +
            (totalLen S - (P_rev.length + ((a, R) :: Q).length)) + 1) * stepCost + stepCost ≤
            (Φ + 1) * stepCost := by
          rw [← Nat.add_one_mul]
          exact Nat.mul_le_mul_right stepCost (by omega)
        rw [hj₀_time]
        omega
      · have hfalse : allInGapAux L qOpt k le_rfl = false := Bool.eq_false_iff.mpr hall
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        set B_new := Function.update B j₀ (B j₀ + 1)
        have ha_not_all : ∃ i : Fin k, ∀ y, L i ≤ y → y < R i →
            (hy : y < (S i).length) → (S i)[y] ≠ a := by
          have hnot : ¬ (∀ j : Fin k, j.val < k → ∃ q, qOpt j = some q ∧ L j ≤ q) := by
            intro h
            exact hall ((allInGapAux_eq_true_iff L qOpt k le_rfl).mpr h)
          push Not at hnot
          rcases hnot with ⟨i, _, hi⟩
          refine ⟨i, fun y hLy hyR hy hSy ↦ ?_⟩
          cases hq : (tablePrevM (tbl i) a (R i)).ret with
          | none =>
            exact (tablePrevM_eq_none_iff (ht i) a (R i)).mp hq y hyR hy hSy
          | some q =>
            have hqopt : qOpt i = some q := by simp [qOpt, finMapM_ret, hq]
            have hqlt : q < L i := hi q hqopt
            rcases (tablePrevM_eq_some_iff (ht i) a (R i) q).mp hq with ⟨_, _, _, hmax⟩
            exact hmax y (by omega) hyR hy hSy
        have hinv_new : LoopInv S C P_rev L R Q B_new := by
          refine ⟨hinv.contains_C, hinv.leftmost_L, hinv.stack_inv, ?_, ?_,
            hinv.prefix_uninsertable, ?_⟩
          · intro j
            by_cases hj : j = j₀
            · subst hj
              simp only [B_new, Function.update_self]
              have := (hinv.bounds j₀).1
              omega
            · simp only [B_new, Function.update_of_ne hj]
              exact hinv.bounds j
          · intro j x hx hLx hxBn
            by_cases hj : j = j₀
            · subst hj
              simp only [B_new, Function.update_self] at hxBn
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hxBn) with hlt | rfl
              · exact hinv.scanned_empty j₀ x hx hLx hlt
              · rw [← ha_eq]; exact ha_not_all
            · simp only [B_new, Function.update_of_ne hj] at hxBn
              exact hinv.scanned_empty j x hx hLx hxBn
          · rcases hinv.ghost_B0 with ⟨B0, hB0_b, hB0_q, hB0_case⟩
            refine ⟨B0, fun j ↦ ?_, hB0_q, Or.inr ?_⟩
            · by_cases hj : j = j₀
              · subst hj; simp only [B_new, Function.update_self]; have := hB0_b j₀; omega
              · simp only [B_new, Function.update_of_ne hj]; exact hB0_b j
            · rcases hB0_case with hall_eq | ⟨j₁, hj₁_other, hj₁_min⟩
              · refine ⟨j₀, fun j hj ↦ ?_, fun j ↦ ?_⟩
                · simp only [B_new, Function.update_of_ne hj]; exact hall_eq j
                · rw [← hall_eq j₀, ← hall_eq j]; exact hj₀_min j
              · by_cases hsame : j₀ = j₁
                · subst hsame
                  refine ⟨j₀, fun j hj ↦ ?_, hj₁_min⟩
                  simp only [B_new, Function.update_of_ne hj]
                  exact hj₁_other j hj
                · by_cases hstrict : B0 j₁ < B j₁
                  · exfalso
                    have hmin_j0 := hj₀_min j₁
                    have hmin_j1 := hj₁_min j₀
                    have hBj0_eq : B j₀ = B0 j₀ := hj₁_other j₀ hsame
                    have h1 := (hinv.bounds j₁).2
                    have h2 := (hB0_b j₁).2
                    omega
                  · have hBj1_eq : B j₁ = B0 j₁ :=
                      le_antisymm (le_of_not_gt hstrict) (hB0_b j₁).2
                    have hall_eq' : ∀ j, B j = B0 j := fun j ↦
                      if hj : j = j₁ then hj ▸ hBj1_eq else hj₁_other j hj
                    refine ⟨j₀, fun j hj ↦ ?_, fun j ↦ ?_⟩
                    · simp only [B_new, Function.update_of_ne hj]; exact hall_eq' j
                    · rw [← hall_eq' j₀, ← hall_eq' j]; exact hj₀_min j
        have hsum_inc : ∑ j : Fin k, B_new j = ∑ j : Fin k, B j + 1 := by
          have h1 : ∑ j : Fin k, B_new j =
              B_new j₀ + ∑ j ∈ Finset.univ.erase j₀, B_new j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
          have h2 : ∑ j : Fin k, B j = B j₀ + ∑ j ∈ Finset.univ.erase j₀, B j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
          have hrest : ∑ j ∈ Finset.univ.erase j₀, B_new j =
              ∑ j ∈ Finset.univ.erase j₀, B j :=
            Finset.sum_congr rfl (fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
          rw [h1, h2, hrest]
          simp only [B_new, Function.update_self]
          omega
        have hsumBn_le := hinv_new.sum_B_le
        have hΦ_dec : (totalLen S - ∑ j : Fin k, B_new j) +
            (totalLen S - (P_rev.length + Q.length)) + 1 ≤ Φ := by omega
        rcases ih P_rev L R Q B_new hinv_new (by omega) with ⟨hmax, hCsub, htime⟩
        refine ⟨hmax, hCsub, ?_⟩
        have hmul_le : ((totalLen S - ∑ j : Fin k, B_new j) +
            (totalLen S - (P_rev.length + Q.length)) + 1) * stepCost + stepCost ≤
            (Φ + 1) * stepCost := by
          rw [← Nat.add_one_mul]
          exact Nat.mul_le_mul_right stepCost (by omega)
        rw [hj₀_time]
        omega

/-- Constrained maximal common subsequence algorithm `MkCS(S₁, ..., S_k; C)` running in
`O(k N log N)` time, where `N = totalLen S`. -/
def mkcsM {k : ℕ} (hk : 0 < k) (S : Fin k → List α) (C : List α) : TimeM ℕ (List α) := do
  let arr : Fin k → Array α := fun j ↦ (S j).toArray
  TimeM.tick (totalLen S)
  let tbl ← finMapM (fun j ↦ buildOccTableM (S j))
  let (R₀, Q₀) ← initStackM tbl (fun j ↦ (S j).length) C
  let L₀ : Fin k → ℕ := fun _ ↦ 0
  mkcsLoopM hk arr tbl (2 * totalLen S + 1) [] L₀ R₀ Q₀ L₀

/-- Correctness of `mkcsM`: whenever `C` is a common subsequence of `S`, `(mkcsM hk S C).ret` is
a maximal common subsequence of `S` containing `C`. -/
theorem mkcsM_correct {k : ℕ} (hk : 0 < k) (S : Fin k → List α) (C : List α)
    (hC : IsCommonSubseqFamily S C) :
    IsMaximalCommonSubseqFamily S (mkcsM hk S C).ret ∧ C <+ (mkcsM hk S C).ret := by
  unfold mkcsM
  simp only [TimeM.ret_bind]
  set tbl := (finMapM (fun j ↦ buildOccTableM (S j))).ret
  have ht : ∀ j, IsOccTableFor (S j) (tbl j) := by
    intro j
    rw [show tbl j = (buildOccTableM (S j)).ret from finMapM_ret _ j]
    exact buildOccTableM_spec (S j)
  rcases initStackM_spec ht C hC with ⟨hchars, hstack⟩
  set init := (initStackM tbl (fun j ↦ (S j).length) C).ret
  have hinv0 : LoopInv S C [] (fun _ ↦ 0) init.1 init.2 (fun _ ↦ 0) := by
    refine ⟨?_, fun j ↦ isLeftmostEnd_nil (S j), hstack,
      fun j ↦ ⟨le_rfl, Nat.zero_le _⟩, fun _ _ _ _ h2 ↦ absurd h2 (Nat.not_lt_zero _),
      fun _ _ _ hP hne _ ↦ ?_, ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, le_rfl⟩,
        fun _ _ _ _ _ _ _ h2 _ ↦ absurd h2 (Nat.not_lt_zero _), Or.inl (fun _ ↦ rfl)⟩⟩
    · simp [hchars]
    · simp only [List.reverse_nil, List.nil_eq, List.append_eq_nil_iff] at hP
      exact hne hP.2
  have hspec := mkcsLoopM_spec hk (fun _ ↦ rfl) ht (2 * totalLen S + 1)
    [] (fun _ ↦ 0) init.1 init.2 (fun _ ↦ 0) hinv0 (by omega)
  exact ⟨hspec.1, hspec.2.1⟩

/-- Running time of `mkcsM`: `O(k N log N)` where `N = totalLen S`. -/
theorem mkcsM_time_le {k : ℕ} (hk : 0 < k) (S : Fin k → List α) (C : List α)
    (hC : IsCommonSubseqFamily S C) :
    (mkcsM hk S C).time ≤
      16 * k * (totalLen S + 1) * (Nat.clog 2 (totalLen S + 1) + 1) := by
  unfold mkcsM
  simp only [TimeM.time_bind, TimeM.time_tick, finMapM_time]
  set tbl := (finMapM (fun j ↦ buildOccTableM (S j))).ret
  have ht : ∀ j, IsOccTableFor (S j) (tbl j) := by
    intro j
    rw [show tbl j = (buildOccTableM (S j)).ret from finMapM_ret _ j]
    exact buildOccTableM_spec (S j)
  rcases initStackM_spec ht C hC with ⟨hchars, hstack⟩
  set init := (initStackM tbl (fun j ↦ (S j).length) C).ret
  have hinv0 : LoopInv S C [] (fun _ ↦ 0) init.1 init.2 (fun _ ↦ 0) := by
    refine ⟨?_, fun j ↦ isLeftmostEnd_nil (S j), hstack,
      fun j ↦ ⟨le_rfl, Nat.zero_le _⟩, fun _ _ _ _ h2 ↦ absurd h2 (Nat.not_lt_zero _),
      fun _ _ _ hP hne _ ↦ ?_, ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, le_rfl⟩,
        fun _ _ _ _ _ _ _ h2 _ ↦ absurd h2 (Nat.not_lt_zero _), Or.inl (fun _ ↦ rfl)⟩⟩
    · simp [hchars]
    · simp only [List.reverse_nil, List.nil_eq, List.append_eq_nil_iff] at hP
      exact hne hP.2
  have hloop := (mkcsLoopM_spec hk (fun _ ↦ rfl) ht (2 * totalLen S + 1)
    [] (fun _ ↦ 0) init.1 init.2 (fun _ ↦ 0) hinv0 (by omega)).2.2
  set N := totalLen S
  set L := Nat.clog 2 (N + 1)
  have htbl_time : ∑ j : Fin k, (buildOccTableM (S j)).time ≤ N * (L + 2) := by
    calc ∑ j : Fin k, (buildOccTableM (S j)).time
        ≤ ∑ j : Fin k, ((S j).length * Nat.clog 2 (S j).length + 2 * (S j).length) :=
          Finset.sum_le_sum (fun j _ ↦ buildOccTableM_time_le (S j))
      _ ≤ ∑ j : Fin k, ((S j).length * L + 2 * (S j).length) := by
          apply Finset.sum_le_sum
          intro j _
          have hclog : Nat.clog 2 (S j).length ≤ L :=
            Nat.clog_monotone 2 (le_trans (length_le_totalLen S j) (Nat.le_succ N))
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hclog) _
      _ = ∑ j : Fin k, (S j).length * (L + 2) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = N * (L + 2) := by rw [← Finset.sum_mul]; rfl
  have hCk : C.length * k ≤ N := by
    have h1 : ∑ _j : Fin k, C.length ≤ ∑ j : Fin k, (S j).length :=
      Finset.sum_le_sum (fun j _ ↦ (hC j).length_le)
    rw [← totalLen_eq_sum S] at h1
    simpa [Finset.sum_const, Nat.mul_comm, N] using h1
  have hinit_time : (initStackM tbl (fun j ↦ (S j).length) C).time ≤ N * (L + 1) := by
    have h1 := initStackM_time_le ht C
    calc (initStackM tbl (fun j ↦ (S j).length) C).time
        ≤ C.length * (k * (L + 1)) := h1
      _ = (C.length * k) * (L + 1) := by rw [Nat.mul_assoc]
      _ ≤ N * (L + 1) := Nat.mul_le_mul_right _ hCk
  have hloop_le : (mkcsLoopM hk (fun j ↦ (S j).toArray) tbl (2 * N + 1)
      [] (fun _ ↦ 0) init.1 init.2 (fun _ ↦ 0)).time ≤
      (2 * N + 1) * (k * (L + 3)) + N := by
    refine le_trans hloop ?_
    have hΦ : (N - ∑ _j : Fin k, (0 : ℕ)) + (N - (0 + init.2.length)) + 1 ≤ 2 * N + 1 := by
      simp only [Finset.sum_const_zero, Nat.sub_zero]
      omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hΦ) N
  have hfinal : N + N * (L + 2) + N * (L + 1) + ((2 * N + 1) * (k * (L + 3)) + N) ≤
      16 * k * (N + 1) * (L + 1) := by
    have h1 : N + N * (L + 2) + N * (L + 1) + N = N * (2 * L + 5) := by ring
    have h2 : N * (2 * L + 5) ≤ 5 * k * (N + 1) * (L + 1) := by
      have hk1 : 1 ≤ k := hk
      have ha : N ≤ k * (N + 1) := by nlinarith
      have hb : 2 * L + 5 ≤ 5 * (L + 1) := by omega
      calc N * (2 * L + 5) ≤ (k * (N + 1)) * (5 * (L + 1)) := Nat.mul_le_mul ha hb
        _ = 5 * k * (N + 1) * (L + 1) := by ring
    have h3 : (2 * N + 1) * (k * (L + 3)) ≤ 6 * k * (N + 1) * (L + 1) := by
      have ha : 2 * N + 1 ≤ 2 * (N + 1) := by omega
      have hb : L + 3 ≤ 3 * (L + 1) := by omega
      calc (2 * N + 1) * (k * (L + 3))
          = k * ((2 * N + 1) * (L + 3)) := by ring
        _ ≤ k * ((2 * (N + 1)) * (3 * (L + 1))) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul ha hb)
        _ = 6 * k * (N + 1) * (L + 1) := by ring
    nlinarith
  exact le_trans (by omega) hfinal

/-- Two-string constrained maximal common subsequence `MCS(S₁, S₂, C)` (Sakai 2018),
obtained as the `k = 2` specialization of `mkcsM`. -/
@[expose] def mcsM (S₁ S₂ C : List α) : TimeM ℕ (List α) :=
  mkcsM (k := 2) (by decide) ![S₁, S₂] C

/-- Correctness of `mcsM`: whenever `C` is a common subsequence of `S₁` and `S₂`,
`(mcsM S₁ S₂ C).ret` is a maximal common subsequence of `S₁` and `S₂` containing `C`. -/
theorem mcsM_correct (S₁ S₂ C : List α) (hC : IsCommonSubseq S₁ S₂ C) :
    IsMaximalCommonSubseq S₁ S₂ (mcsM S₁ S₂ C).ret ∧ C <+ (mcsM S₁ S₂ C).ret := by
  have hfam : IsCommonSubseqFamily ![S₁, S₂] C := by
    intro j
    match j with
    | ⟨0, _⟩ => exact hC.1
    | ⟨1, _⟩ => exact hC.2
  have h := mkcsM_correct (k := 2) (by decide) ![S₁, S₂] C hfam
  rw [isMaximalCommonSubseqFamily_fin2_iff] at h
  exact h

/-- Running time of `mcsM`: `O((|S₁| + |S₂|) log (|S₁| + |S₂|))`. -/
theorem mcsM_time_le (S₁ S₂ C : List α) (hC : IsCommonSubseq S₁ S₂ C) :
    (mcsM S₁ S₂ C).time ≤
      32 * (S₁.length + S₂.length + 1) * (Nat.clog 2 (S₁.length + S₂.length + 1) + 1) := by
  have hfam : IsCommonSubseqFamily ![S₁, S₂] C := by
    intro j
    match j with
    | ⟨0, _⟩ => exact hC.1
    | ⟨1, _⟩ => exact hC.2
  have h := mkcsM_time_le (k := 2) (by decide) ![S₁, S₂] C hfam
  rw [totalLen_fin2] at h
  simpa [mcsM] using h

end ConstrainedMCSAlgo

end Papers.arxiv_2601_12200
