module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2608_10376.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-and-Gap Simple Chain Construction (`arXiv:2608.10376`)

Explicit unit-length simple-chain construction (`fig:pairs_gaps`, `arxivmain.tex:424-448, 467-470`)
with endpoint separation at least `0.2`, overlap and length lemmas for the pair-prefix, gap-suffix,
and tail-extension streams, and the verification that every `chainStream k c extLen` (`1 ≤ k`)
forms a duplicate-free unit-length simple chain stream with explicit sorted pair positions `posI`.

## Main declarations

- `pairI`, `pairJ`, `gapSingle`, `gapLeft`, `gapRight`, `tailExt`: explicit unit-length interval
  family for pairs, single/double gaps, and right-tail extensions.
- `pairPrefix`, `gapSeq`, `gapSuffix`, `tailSuffix`, `chainStream`, `posI`: arrival streams and
  `0`-indexed sorted positions of `I_m`.
- `chainStream_nodup`, `chainStream_simpleChain_exists`, `isUnitSimpleChainList_chainStream`:
  duplicate-freeness, explicit simple-chain ordering witness with `posI`, and
  `IsUnitSimpleChainList` certification.

## Source correspondence

- `arxivmain.tex:424-448, 467-470` (`fig:pairs_gaps`): `pairI`, `pairJ`, `gapSingle`, `gapLeft`,
  `gapRight`, `tailExt`, `pairPrefix`, `gapSuffix`, `tailSuffix`, `chainStream`, `posI`,
  `chainStream_simpleChain_exists`, `isUnitSimpleChainList_chainStream`.
-/

public section

namespace Papers.arxiv_2608_10376

noncomputable section Construction

/-! ### Pair-and-Gap Interval Family (`fig:pairs_gaps`) -/

/-- Left interval `I_m = [2.5m, 2.5m + 1]` of pair `m` (`0`-indexed). -/
def pairI (m : ℕ) : RealInterval := unitIntervalAt ((5 / 2 : ℝ) * m)

/-- Definitional equation for `pairI`. -/
theorem pairI_def (m : ℕ) : pairI m = unitIntervalAt ((5 / 2 : ℝ) * m) := (rfl)

/-- Start endpoint of `pairI m`. -/
@[simp]
theorem pairI_startPt (m : ℕ) : (pairI m).startPt = (5 / 2 : ℝ) * m := by
  rw [pairI_def, unitIntervalAt_startPt]

/-- Finish endpoint of `pairI m`. -/
@[simp]
theorem pairI_finishPt (m : ℕ) : (pairI m).finishPt = (5 / 2 : ℝ) * m + 1 := by
  rw [pairI_def, unitIntervalAt_finishPt]

/-- Right interval `J_m = [2.5m + 0.8, 2.5m + 1.8]` of pair `m` (`0`-indexed). -/
def pairJ (m : ℕ) : RealInterval := unitIntervalAt ((5 / 2 : ℝ) * m + 4 / 5)

/-- Definitional equation for `pairJ`. -/
theorem pairJ_def (m : ℕ) : pairJ m = unitIntervalAt ((5 / 2 : ℝ) * m + 4 / 5) := (rfl)

/-- Start endpoint of `pairJ m`. -/
@[simp]
theorem pairJ_startPt (m : ℕ) : (pairJ m).startPt = (5 / 2 : ℝ) * m + 4 / 5 := by
  rw [pairJ_def, unitIntervalAt_startPt]

/-- Finish endpoint of `pairJ m`. -/
@[simp]
theorem pairJ_finishPt (m : ℕ) : (pairJ m).finishPt = (5 / 2 : ℝ) * m + 4 / 5 + 1 := by
  rw [pairJ_def, unitIntervalAt_finishPt]

/-- Single gap interval `X_i = [2.5i + 1.6, 2.5i + 2.6]` for an `RA` or `AR` gap. -/
def gapSingle (i : ℕ) : RealInterval := unitIntervalAt ((5 / 2 : ℝ) * i + 8 / 5)

/-- Definitional equation for `gapSingle`. -/
theorem gapSingle_def (i : ℕ) : gapSingle i = unitIntervalAt ((5 / 2 : ℝ) * i + 8 / 5) := (rfl)

/-- Start endpoint of `gapSingle i`. -/
@[simp]
theorem gapSingle_startPt (i : ℕ) : (gapSingle i).startPt = (5 / 2 : ℝ) * i + 8 / 5 := by
  rw [gapSingle_def, unitIntervalAt_startPt]

/-- Finish endpoint of `gapSingle i`. -/
@[simp]
theorem gapSingle_finishPt (i : ℕ) :
    (gapSingle i).finishPt = (5 / 2 : ℝ) * i + 8 / 5 + 1 := by
  rw [gapSingle_def, unitIntervalAt_finishPt]

/-- Left interval `Y_i = [2.5i + 1.2, 2.5i + 2.2]` for a two-interval (`RR`/`AA`) gap. -/
def gapLeft (i : ℕ) : RealInterval := unitIntervalAt ((5 / 2 : ℝ) * i + 6 / 5)

/-- Definitional equation for `gapLeft`. -/
theorem gapLeft_def (i : ℕ) : gapLeft i = unitIntervalAt ((5 / 2 : ℝ) * i + 6 / 5) := (rfl)

/-- Start endpoint of `gapLeft i`. -/
@[simp]
theorem gapLeft_startPt (i : ℕ) : (gapLeft i).startPt = (5 / 2 : ℝ) * i + 6 / 5 := by
  rw [gapLeft_def, unitIntervalAt_startPt]

/-- Finish endpoint of `gapLeft i`. -/
@[simp]
theorem gapLeft_finishPt (i : ℕ) :
    (gapLeft i).finishPt = (5 / 2 : ℝ) * i + 6 / 5 + 1 := by
  rw [gapLeft_def, unitIntervalAt_finishPt]

/-- Right interval `Z_i = [2.5i + 2.0, 2.5i + 3.0]` for a two-interval (`RR`/`AA`) gap. -/
def gapRight (i : ℕ) : RealInterval := unitIntervalAt ((5 / 2 : ℝ) * i + 2)

/-- Definitional equation for `gapRight`. -/
theorem gapRight_def (i : ℕ) : gapRight i = unitIntervalAt ((5 / 2 : ℝ) * i + 2) := (rfl)

/-- Start endpoint of `gapRight i`. -/
@[simp]
theorem gapRight_startPt (i : ℕ) : (gapRight i).startPt = (5 / 2 : ℝ) * i + 2 := by
  rw [gapRight_def, unitIntervalAt_startPt]

/-- Finish endpoint of `gapRight i`. -/
@[simp]
theorem gapRight_finishPt (i : ℕ) :
    (gapRight i).finishPt = (5 / 2 : ℝ) * i + 2 + 1 := by
  rw [gapRight_def, unitIntervalAt_finishPt]

/-- Right-tail extension interval `r` (`0`-indexed) placed after `J_{k-1}`. -/
def tailExt (k r : ℕ) : RealInterval :=
  unitIntervalAt ((5 / 2 : ℝ) * ((k : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r)

/-- Definitional equation for `tailExt`. -/
theorem tailExt_def (k r : ℕ) :
    tailExt k r = unitIntervalAt ((5 / 2 : ℝ) * ((k : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r) :=
  (rfl)

/-- Start endpoint of `tailExt k r`. -/
@[simp]
theorem tailExt_startPt (k r : ℕ) :
    (tailExt k r).startPt = (5 / 2 : ℝ) * ((k : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r := by
  rw [tailExt_def, unitIntervalAt_startPt]

/-- Finish endpoint of `tailExt k r`. -/
@[simp]
theorem tailExt_finishPt (k r : ℕ) :
    (tailExt k r).finishPt = (5 / 2 : ℝ) * ((k : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r + 1 := by
  rw [tailExt_def, unitIntervalAt_finishPt]

/-- `pairI m` overlaps `pairJ m`. -/
theorem pairI_overlaps_pairJ (m : ℕ) : (pairI m).Overlaps (pairJ m) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-- `gapSingle i` overlaps `pairJ i`. -/
theorem gapSingle_overlaps_pairJ (i : ℕ) : (gapSingle i).Overlaps (pairJ i) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-- `gapSingle i` overlaps `pairI (i + 1)`. -/
theorem gapSingle_overlaps_pairI_succ (i : ℕ) : (gapSingle i).Overlaps (pairI (i + 1)) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-- `gapLeft i` overlaps `pairJ i`. -/
theorem gapLeft_overlaps_pairJ (i : ℕ) : (gapLeft i).Overlaps (pairJ i) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-- `gapRight i` overlaps `pairI (i + 1)`. -/
theorem gapRight_overlaps_pairI_succ (i : ℕ) : (gapRight i).Overlaps (pairI (i + 1)) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-- `gapLeft i` overlaps `gapRight i`. -/
theorem gapLeft_overlaps_gapRight (i : ℕ) : (gapLeft i).Overlaps (gapRight i) := by
  rw [RealInterval.overlaps_iff]; simp; constructor <;> linarith

/-! ### Arrival Stream Components -/

/-- Prefix stream `[I_0, J_0, I_1, J_1, ..., I_{k-1}, J_{k-1}]` of `k` disjoint pairs. -/
def pairPrefix (k : ℕ) : List RealInterval :=
  (List.ofFn fun m : Fin k ↦ [pairI m.val, pairJ m.val]).flatten

/-- Definitional equation for `pairPrefix`. -/
theorem pairPrefix_def (k : ℕ) :
    pairPrefix k = (List.ofFn fun m : Fin k ↦ [pairI m.val, pairJ m.val]).flatten := (rfl)

/-- Gap stream for `m` gaps (`true` gives `[Y_i, Z_i]`, `false` gives `[X_i]`). -/
def gapSeq (m : ℕ) (c : Fin m → Bool) : List RealInterval :=
  (List.ofFn fun i : Fin m ↦
    if c i then [gapLeft i.val, gapRight i.val] else [gapSingle i.val]).flatten

/-- Definitional equation for `gapSeq`. -/
theorem gapSeq_def (m : ℕ) (c : Fin m → Bool) :
    gapSeq m c =
      (List.ofFn fun i : Fin m ↦
        if c i then [gapLeft i.val, gapRight i.val] else [gapSingle i.val]).flatten := (rfl)

/-- Gap stream for `k - 1` gaps (`true` gives `[Y_i, Z_i]`, `false` gives `[X_i]`). -/
def gapSuffix (k : ℕ) (c : Fin (k - 1) → Bool) : List RealInterval := gapSeq (k - 1) c

/-- Definitional equation for `gapSuffix`. -/
theorem gapSuffix_def (k : ℕ) (c : Fin (k - 1) → Bool) :
    gapSuffix k c =
      (List.ofFn fun i : Fin (k - 1) ↦
        if c i then [gapLeft i.val, gapRight i.val] else [gapSingle i.val]).flatten := (rfl)

/-- `gapSuffix k c` equals `gapSeq (k - 1) c`. -/
theorem gapSuffix_eq_gapSeq (k : ℕ) (c : Fin (k - 1) → Bool) :
    gapSuffix k c = gapSeq (k - 1) c := (rfl)

/-- Tail extension stream of `extLen` intervals after `J_{k-1}`. -/
def tailSuffix (k extLen : ℕ) : List RealInterval :=
  List.ofFn fun r : Fin extLen ↦ tailExt k r.val

/-- Definitional equation for `tailSuffix`. -/
theorem tailSuffix_def (k extLen : ℕ) :
    tailSuffix k extLen = List.ofFn fun r : Fin extLen ↦ tailExt k r.val := (rfl)

/-- Full arrival stream `pairPrefix k ++ gapSuffix k c ++ tailSuffix k extLen`. -/
def chainStream (k : ℕ) (c : Fin (k - 1) → Bool) (extLen : ℕ) : List RealInterval :=
  pairPrefix k ++ gapSuffix k c ++ tailSuffix k extLen

/-- Definitional equation for `chainStream`. -/
theorem chainStream_def (k : ℕ) (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    chainStream k c extLen = pairPrefix k ++ gapSuffix k c ++ tailSuffix k extLen := (rfl)

private lemma getElem_eq_of_eq {α : Type*} {L : List α} {i : ℕ} (j : ℕ) (hij : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by
  subst hij; rfl

/-- Empty pair-prefix stream `pairPrefix 0 = []`. -/
theorem pairPrefix_zero : pairPrefix 0 = [] := by simp [pairPrefix_def]

/-- Inductive decomposition `pairPrefix (k + 1) = pairPrefix k ++ [pairI k, pairJ k]`. -/
theorem pairPrefix_succ (k : ℕ) :
    pairPrefix (k + 1) = pairPrefix k ++ [pairI k, pairJ k] := by
  simp only [pairPrefix_def, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, Fin.val_castSucc, Fin.val_last]

/-- Length `(pairPrefix k).length = 2 * k`. -/
theorem pairPrefix_length (k : ℕ) : (pairPrefix k).length = 2 * k := by
  induction k with
  | zero => simp [pairPrefix_zero]
  | succ k ih => rw [pairPrefix_succ, List.length_append, ih]; simp; omega

/-- Even-indexed entry `(pairPrefix k)[2 * m] = pairI m` for `m < k`. -/
theorem pairPrefix_getElem_even (k m : ℕ) (hm : m < k) :
    (pairPrefix k)[2 * m]'(by rw [pairPrefix_length]; omega) = pairI m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · simp only [pairPrefix_succ]
      rw [List.getElem_append_left (by rw [pairPrefix_length]; omega)]; exact ih hlt
    · have hlen : (pairPrefix m).length = 2 * m := pairPrefix_length m
      simp only [pairPrefix_succ]
      rw [List.getElem_append_right (by omega)]
      exact (getElem_eq_of_eq 0 (by omega) _ (by simp)).trans rfl

/-- Odd-indexed entry `(pairPrefix k)[2 * m + 1] = pairJ m` for `m < k`. -/
theorem pairPrefix_getElem_odd (k m : ℕ) (hm : m < k) :
    (pairPrefix k)[2 * m + 1]'(by rw [pairPrefix_length]; omega) = pairJ m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · simp only [pairPrefix_succ]
      rw [List.getElem_append_left (by rw [pairPrefix_length]; omega)]; exact ih hlt
    · have hlen : (pairPrefix m).length = 2 * m := pairPrefix_length m
      simp only [pairPrefix_succ]
      rw [List.getElem_append_right (by omega)]
      exact (getElem_eq_of_eq 1 (by omega) _ (by simp)).trans rfl

/-- Empty gap stream `gapSeq 0 c = []`. -/
theorem gapSeq_zero (c : Fin 0 → Bool) : gapSeq 0 c = [] := by simp [gapSeq]

/-- Inductive decomposition of `gapSeq (m + 1) c`. -/
theorem gapSeq_succ (m : ℕ) (c : Fin (m + 1) → Bool) :
    gapSeq (m + 1) c = gapSeq m (fun i ↦ c i.castSucc) ++
      if c (Fin.last m) then [gapLeft m, gapRight m] else [gapSingle m] := by
  simp only [gapSeq, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, Fin.val_castSucc, Fin.val_last]

private lemma count_true_succ {n : ℕ} (c : Fin (n + 1) → Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ c i = true).card =
      (Finset.univ.filter fun i : Fin n ↦ c i.castSucc = true).card +
        (if c (Fin.last n) then 1 else 0) := by
  simp only [Finset.card_filter]; rw [Fin.sum_univ_castSucc]

/-- Length `(gapSeq m c).length = m + #{i | c i = true}`. -/
theorem gapSeq_length (m : ℕ) (c : Fin m → Bool) :
    (gapSeq m c).length = m + (Finset.univ.filter fun i : Fin m ↦ c i = true).card := by
  induction m with
  | zero => simp [gapSeq_zero]
  | succ m ih =>
    rw [gapSeq_succ, List.length_append, ih (fun i ↦ c i.castSucc), count_true_succ]
    split_ifs <;> simp <;> omega

/-- Length `(tailSuffix k extLen).length = extLen`. -/
theorem tailSuffix_length (k extLen : ℕ) : (tailSuffix k extLen).length = extLen := by
  simp [tailSuffix_def]

/-- Empty tail stream `tailSuffix k 0 = []`. -/
theorem tailSuffix_zero (k : ℕ) : tailSuffix k 0 = [] := by simp [tailSuffix_def]

/-! ### Sorted Chain Verification and `posI` -/

private def pgBlock (i : ℕ) (b : Bool) : List ℝ :=
  if b then [(5 / 2 : ℝ) * i, (5 / 2 : ℝ) * i + 4 / 5,
      (5 / 2 : ℝ) * i + 6 / 5, (5 / 2 : ℝ) * i + 2]
  else [(5 / 2 : ℝ) * i, (5 / 2 : ℝ) * i + 4 / 5, (5 / 2 : ℝ) * i + 8 / 5]

private lemma pgBlock_length (i : ℕ) (b : Bool) : (pgBlock i b).length = if b then 4 else 3 := by
  cases b <;> simp [pgBlock]

private lemma pgBlock_getElem0 (i : ℕ) (b : Bool) (h : 0 < (pgBlock i b).length) :
    (pgBlock i b)[0]'h = (5 / 2 : ℝ) * i := by cases b <;> rfl

private lemma pgBlock_getElem1 (i : ℕ) (b : Bool) (h : 1 < (pgBlock i b).length) :
    (pgBlock i b)[1]'h = (5 / 2 : ℝ) * i + 4 / 5 := by cases b <;> rfl

private lemma pgBlock_bounds (i : ℕ) (b : Bool) :
    (pgBlock i b)[(pgBlock i b).length - 1]'(by rw [pgBlock_length]; split_ifs <;> omega) ≤
      (5 / 2 : ℝ) * i + 2 ∧
    (5 / 2 : ℝ) * i + 8 / 5 ≤
      (pgBlock i b)[(pgBlock i b).length - 1]'(by rw [pgBlock_length]; split_ifs <;> omega) ∧
    (pgBlock i b)[(pgBlock i b).length - 2]'(by rw [pgBlock_length]; split_ifs <;> omega) ≤
      (5 / 2 : ℝ) * i + 6 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> cases b <;> simp [pgBlock] <;> linarith

private lemma pgBlock_map_unit (i : ℕ) (b : Bool) :
    (pgBlock i b).map unitIntervalAt =
      [pairI i, pairJ i] ++ if b then [gapLeft i, gapRight i] else [gapSingle i] := by
  cases b <;> simp [pgBlock, pairI_def, pairJ_def, gapLeft_def, gapRight_def, gapSingle_def]

private def pairGapPts (n : ℕ) (c : Fin n → Bool) : List ℝ :=
  (List.ofFn fun i : Fin n ↦ pgBlock i.val (c i)).flatten

private lemma pairGapPts_zero (c : Fin 0 → Bool) : pairGapPts 0 c = [] := by simp [pairGapPts]

private lemma pairGapPts_succ (n : ℕ) (c : Fin (n + 1) → Bool) :
    pairGapPts (n + 1) c =
      pairGapPts n (fun i ↦ c i.castSucc) ++ pgBlock n (c (Fin.last n)) := by
  simp only [pairGapPts, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, Fin.val_castSucc, Fin.val_last]

private def sortedChainPts (k : ℕ) (c : Fin (k - 1) → Bool) (extLen : ℕ) : List ℝ :=
  pairGapPts (k - 1) c ++
    [(5 / 2 : ℝ) * ((k : ℝ) - 1), (5 / 2 : ℝ) * ((k : ℝ) - 1) + 4 / 5] ++
    List.ofFn fun r : Fin extLen ↦
      (5 / 2 : ℝ) * ((k : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r.val

private lemma pairGapPts_map_perm (n : ℕ) (c : Fin n → Bool) :
    (pairPrefix n ++ gapSeq n c).Perm ((pairGapPts n c).map unitIntervalAt) := by
  induction n with
  | zero => simp [pairPrefix_zero, gapSeq_zero, pairGapPts_zero]
  | succ n ih =>
    rw [pairPrefix_succ, gapSeq_succ, pairGapPts_succ, List.map_append, pgBlock_map_unit]
    have hperm1 : ((pairPrefix n ++ [pairI n, pairJ n]) ++
        (gapSeq n (fun i ↦ c i.castSucc) ++
          if c (Fin.last n) then [gapLeft n, gapRight n] else [gapSingle n])).Perm
        ((pairPrefix n ++ gapSeq n (fun i ↦ c i.castSucc)) ++
          ([pairI n, pairJ n] ++
            if c (Fin.last n) then [gapLeft n, gapRight n] else [gapSingle n])) := by
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    exact hperm1.trans (List.Perm.append (ih (fun i ↦ c i.castSucc)) (List.Perm.refl _))

private lemma chainStream_perm_sortedChain (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    (chainStream k c extLen).Perm ((sortedChainPts k c extLen).map unitIntervalAt) := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [chainStream_def, sortedChainPts, Nat.succ_sub_one, gapSuffix]
    have hpref : (pairPrefix (n + 1) ++ gapSeq n c).Perm
        ((pairGapPts n c).map unitIntervalAt ++
          [unitIntervalAt ((5 / 2 : ℝ) * ((n + 1 : ℕ) - 1)),
           unitIntervalAt ((5 / 2 : ℝ) * ((n + 1 : ℕ) - 1) + 4 / 5)]) := by
      rw [pairPrefix_succ]
      have h1 : ((pairPrefix n ++ [pairI n, pairJ n]) ++ gapSeq n c).Perm
          ((pairPrefix n ++ gapSeq n c) ++ [pairI n, pairJ n]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact h1.trans (List.Perm.append (pairGapPts_map_perm n c)
        (by simp [pairI_def, pairJ_def]))
    have htail : (List.ofFn fun r : Fin extLen ↦
        (5 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r.val).map unitIntervalAt =
        tailSuffix (n + 1) extLen := by
      rw [List.map_ofFn, tailSuffix_def]; rfl
    rw [List.map_append, List.map_append, htail]
    exact List.Perm.append hpref (List.Perm.refl _)

private def IsStepChain (L : List ℝ) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < L.length), L[i] < L[i + 1] ∧ L[i + 1] < L[i] + 1) ∧
  (∀ (i : ℕ) (hi : i + 2 < L.length), L[i] + 1 < L[i + 2])

private lemma isStepChain_to_isSimpleChain {L : List ℝ} (hL : IsStepChain L) :
    IsSimpleChain (fun i : Fin L.length ↦ L[i]) := by
  rcases hL with ⟨hstep, hskip⟩
  have hmono : StrictMono (fun i : Fin L.length ↦ L[i]) := by
    have hdiff : ∀ d (i : ℕ) (hi : i + d + 1 < L.length),
        L[i]'(by omega) < L[i + d + 1] := by
      intro d; induction d with
      | zero => intro i hi; exact (hstep i hi).1
      | succ d ih => intro i hi; exact lt_trans (ih i (by omega)) (hstep (i + d + 1) hi).1
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
    have h := hdiff d i.val (by omega)
    have heq : i.val + d + 1 = j.val := by omega
    simp only [Fin.getElem_fin, ← heq]; exact h
  refine ⟨hmono, fun i hi ↦ (hstep i hi).2, fun i j hij ↦ ?_⟩
  have h1 := hskip i.val (by omega)
  have h2 : L[i.val + 2]'(by omega) ≤ L[j.val] :=
    hmono.monotone (a := ⟨i.val + 2, by omega⟩) (b := ⟨j.val, j.isLt⟩) (Fin.le_def.mpr hij)
  simp only [Fin.getElem_fin]; linarith

private lemma isStepChain_append {A B : List ℝ} (hA : IsStepChain A) (hB : IsStepChain B)
    (hstep : ∀ (hAne : 0 < A.length) (hBne : 0 < B.length),
      A[A.length - 1] < B[0] ∧ B[0] < A[A.length - 1] + (1 : ℝ))
    (hskip1 : ∀ (hA2 : 2 ≤ A.length) (hBne : 0 < B.length), A[A.length - 2] + (1 : ℝ) < B[0])
    (hskip2 : ∀ (hAne : 0 < A.length) (hB2 : 2 ≤ B.length), A[A.length - 1] + (1 : ℝ) < B[1]) :
    IsStepChain (A ++ B) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [List.length_append] at hi
    rcases lt_trichotomy (i + 1) A.length with h1 | h1 | h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hA.1 i h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      rw [show A[i]'(by omega) = A[A.length - 1]'(by omega) by congr 1; omega,
          show B[i + 1 - A.length]'(by omega) = B[0]'(by omega) by congr 1; omega]
      exact hstep (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [show B[i + 1 - A.length]'(by omega) = B[(i - A.length) + 1]'(by omega) by
        congr 1; omega]
      exact hB.1 (i - A.length) (by omega)
  · rw [List.length_append] at hi
    rcases lt_or_ge (i + 2) A.length with h1 | h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hA.2 i h1
    · rcases lt_or_ge i A.length with h2 | h2
      · rw [List.getElem_append_left h2, List.getElem_append_right h1]
        rcases Nat.eq_or_lt_of_le h1 with h2eq | h2gt
        · rw [show A[i]'h2 = A[A.length - 2]'(by omega) by congr 1; omega,
              show B[i + 2 - A.length]'(by omega) = B[0]'(by omega) by congr 1; omega]
          linarith [hskip1 (by omega) (by omega)]
        · rw [show A[i]'h2 = A[A.length - 1]'(by omega) by congr 1; omega,
              show B[i + 2 - A.length]'(by omega) = B[1]'(by omega) by congr 1; omega]
          linarith [hskip2 (by omega) (by omega)]
      · rw [List.getElem_append_right h2, List.getElem_append_right (by omega)]
        rw [show B[i + 2 - A.length]'(by omega) = B[(i - A.length) + 2]'(by omega) by
          congr 1; omega]
        exact hB.2 (i - A.length) (by omega)

private lemma isStepChain_pgBlock (i : ℕ) (b : Bool) : IsStepChain (pgBlock i b) := by
  cases b <;> refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    simp only [pgBlock, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hj
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      · simp only [pgBlock, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero,
          List.getElem_cons_succ]; constructor <;> linarith
  · have : j = 0 := by omega
    subst this; simp only [pgBlock, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero,
      List.getElem_cons_succ]; linarith
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      · simp only [pgBlock, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ]
        constructor <;> linarith
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      · simp only [pgBlock, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ]; linarith

private lemma pairGapPts_length (n : ℕ) (c : Fin n → Bool) :
    (pairGapPts n c).length = 3 * n + (Finset.univ.filter fun i : Fin n ↦ c i = true).card := by
  induction n with
  | zero => simp [pairGapPts_zero]
  | succ n ih =>
    rw [pairGapPts_succ, List.length_append, ih (fun i ↦ c i.castSucc), count_true_succ,
      pgBlock_length]
    cases c (Fin.last n) <;> simp <;> omega

private lemma pos_of_pairGapPts_len_pos {n : ℕ} {c : Fin n → Bool}
    (h : 0 < (pairGapPts n c).length) : 0 < n := by
  by_contra h0; have : n = 0 := by omega
  subst this; simp [pairGapPts_zero] at h

private lemma pairGapPts_props (n : ℕ) (c : Fin n → Bool) :
    IsStepChain (pairGapPts n c) ∧
      ∀ hn : 0 < n,
        (pairGapPts n c)[(pairGapPts n c).length - 1]'(by
          rw [pairGapPts_length]; omega) ≤ (5 / 2 : ℝ) * (n - 1) + 2 ∧
        (5 / 2 : ℝ) * (n - 1) + 8 / 5 ≤
          (pairGapPts n c)[(pairGapPts n c).length - 1]'(by
            rw [pairGapPts_length]; omega) ∧
        (pairGapPts n c)[(pairGapPts n c).length - 2]'(by
          rw [pairGapPts_length]; omega) ≤ (5 / 2 : ℝ) * (n - 1) + 6 / 5 := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ h ↦ by simp [pairGapPts_zero] at h,
      fun _ h ↦ by simp [pairGapPts_zero] at h⟩, fun h ↦ by omega⟩
  | succ n ih =>
    have hc := ih (fun i ↦ c i.castSucc)
    have hB_len : 3 ≤ (pgBlock n (c (Fin.last n))).length := by
      rw [pgBlock_length]; split_ifs <;> omega
    have hStep : IsStepChain (pairGapPts (n + 1) c) := by
      rw [pairGapPts_succ]
      refine isStepChain_append hc.1 (isStepChain_pgBlock n (c (Fin.last n))) ?_ ?_ ?_
      · intro hAne hBne
        obtain ⟨h1, h2, _⟩ := hc.2 (pos_of_pairGapPts_len_pos hAne)
        rw [pgBlock_getElem0 n (c (Fin.last n)) hBne]; constructor <;> linarith
      · intro hA2 hBne
        obtain ⟨_, _, h3⟩ := hc.2 (pos_of_pairGapPts_len_pos (Nat.lt_of_lt_of_le (by decide) hA2))
        rw [pgBlock_getElem0 n (c (Fin.last n)) hBne]; linarith
      · intro hAne hB2
        obtain ⟨h1, _, _⟩ := hc.2 (pos_of_pairGapPts_len_pos hAne)
        rw [pgBlock_getElem1 n (c (Fin.last n)) hB2]; linarith
    refine ⟨hStep, fun _ ↦ ?_⟩
    have hlast_eq : (pairGapPts (n + 1) c)[(pairGapPts (n + 1) c).length - 1]'(by
        rw [pairGapPts_length]; omega) =
        (pgBlock n (c (Fin.last n)))[(pgBlock n (c (Fin.last n))).length - 1]'(by omega) := by
      simp only [pairGapPts_succ]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact getElem_eq_of_eq ((pgBlock n (c (Fin.last n))).length - 1)
        (by rw [List.length_append]; omega) _ (by omega)
    have hpen_eq : (pairGapPts (n + 1) c)[(pairGapPts (n + 1) c).length - 2]'(by
        rw [pairGapPts_length]; omega) =
        (pgBlock n (c (Fin.last n)))[(pgBlock n (c (Fin.last n))).length - 2]'(by omega) := by
      simp only [pairGapPts_succ]
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      exact getElem_eq_of_eq ((pgBlock n (c (Fin.last n))).length - 2)
        (by rw [List.length_append]; omega) _ (by omega)
    have hsub : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    obtain ⟨hb1, hb2, hb3⟩ := pgBlock_bounds n (c (Fin.last n))
    rw [hlast_eq, hpen_eq, hsub]; exact ⟨hb1, hb2, hb3⟩

private lemma isStepChain_sortedChainPts (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    IsStepChain (sortedChainPts k c extLen) := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [sortedChainPts, Nat.succ_sub_one, List.append_assoc]
    have hpg := pairGapPts_props n c
    have htail : IsStepChain ([(5 / 2 : ℝ) * ((n + 1 : ℕ) - 1),
        (5 / 2 : ℝ) * ((n + 1 : ℕ) - 1) + 4 / 5] ++
        List.ofFn fun r : Fin extLen ↦
          (5 / 2 : ℝ) * ((n + 1 : ℕ) - 1) + 8 / 5 + (4 / 5 : ℝ) * r.val) := by
      refine isStepChain_append ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
      · simp only [List.length_cons, List.length_nil] at hi
        have : i = 0 := by omega
        subst this
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]; constructor <;> linarith
      · simp only [List.length_cons, List.length_nil] at hi; omega
      · simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn, Nat.cast_add, Nat.cast_one]; constructor <;> linarith
      · simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn, Nat.cast_add, Nat.cast_ofNat]; linarith
      · rw [List.getElem_ofFn]; simp; constructor <;> linarith
      · rw [List.getElem_ofFn]; simp; linarith
      · rw [List.getElem_ofFn]; simp; linarith
    refine isStepChain_append hpg.1 htail ?_ ?_ ?_
    · intro hAne _
      obtain ⟨hlast_le, hlast_ge, _⟩ := hpg.2 (pos_of_pairGapPts_len_pos hAne)
      simp only [List.cons_append, List.getElem_cons_zero, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]; constructor <;> linarith
    · intro hA2 _
      obtain ⟨_, _, hpen_le⟩ :=
        hpg.2 (pos_of_pairGapPts_len_pos (Nat.lt_of_lt_of_le (by decide) hA2))
      simp only [List.cons_append, List.getElem_cons_zero, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]; linarith
    · intro hAne _
      obtain ⟨hlast_le, _, _⟩ := hpg.2 (pos_of_pairGapPts_len_pos hAne)
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; linarith

/-- Sorted `0`-indexed position of `I_m` in `chainStream k c extLen`. -/
def posI (k : ℕ) (c : Fin (k - 1) → Bool) (m : ℕ) : ℕ :=
  3 * m + (Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < m ∧ c i = true).card

/-- Definitional equation for `posI`. -/
theorem posI_def (k : ℕ) (c : Fin (k - 1) → Bool) (m : ℕ) :
    posI k c m =
      3 * m + (Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < m ∧ c i = true).card := (rfl)

private lemma filter_lt_succ {n m : ℕ} (hm : m ≤ n) (c : Fin (n + 1) → Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m ∧ c i = true).card =
      (Finset.univ.filter fun i : Fin n ↦ i.val < m ∧ c i.castSucc = true).card := by
  simp only [Finset.card_filter]; rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last n).val < m ∧ c (Fin.last n) = true) := by simp; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlast h)), add_zero]; rfl

private lemma filter_lt_self {n : ℕ} (c : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ c i = true).card =
      (Finset.univ.filter fun i : Fin n ↦ c i = true).card := by
  congr 1; ext i; simp

private lemma pairGapPts_getElem_posI (n : ℕ) (c : Fin n → Bool) (m : ℕ) (hm : m < n) :
    ∃ hp : 3 * m + (Finset.univ.filter fun i : Fin n ↦ i.val < m ∧ c i = true).card + 1 <
        (pairGapPts n c).length,
      (pairGapPts n c)[3 * m +
          (Finset.univ.filter fun i : Fin n ↦ i.val < m ∧ c i = true).card]'(by omega) =
        (5 / 2 : ℝ) * m ∧
      (pairGapPts n c)[3 * m +
          (Finset.univ.filter fun i : Fin n ↦ i.val < m ∧ c i = true).card + 1]'hp =
        (5 / 2 : ℝ) * m + 4 / 5 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · obtain ⟨hp, h1, h2⟩ := ih (fun i ↦ c i.castSucc) hlt
      have hflt := filter_lt_succ (by omega : m ≤ n) c
      have hp' : 3 * m +
          (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m ∧ c i = true).card + 1 <
          (pairGapPts (n + 1) c).length := by
        rw [hflt, pairGapPts_succ, List.length_append]; omega
      refine ⟨hp', ?_, ?_⟩
      · simp only [hflt, pairGapPts_succ]; rw [List.getElem_append_left (by omega)]; exact h1
      · simp only [hflt, pairGapPts_succ]; rw [List.getElem_append_left (by omega)]; exact h2
    · have hflt : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < m ∧ c i = true).card =
          (Finset.univ.filter fun i : Fin m ↦ c i.castSucc = true).card := by
        rw [filter_lt_succ (le_refl m) c, filter_lt_self]
      have hlen : 3 * m + (Finset.univ.filter fun i : Fin m ↦ c i.castSucc = true).card =
          (pairGapPts m (fun i ↦ c i.castSucc)).length :=
        (pairGapPts_length m (fun i ↦ c i.castSucc)).symm
      have hblen : 2 ≤ (pgBlock m (c (Fin.last m))).length := by
        rw [pgBlock_length]; split_ifs <;> omega
      have hp' : 3 * m +
          (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < m ∧ c i = true).card + 1 <
          (pairGapPts (m + 1) c).length := by
        rw [hflt, hlen, pairGapPts_succ, List.length_append]; omega
      refine ⟨hp', ?_, ?_⟩
      · simp only [hflt, pairGapPts_succ]
        rw [List.getElem_append_right (by omega)]
        exact (getElem_eq_of_eq 0 (by omega) _ (by omega)).trans (pgBlock_getElem0 m _ _)
      · simp only [hflt, pairGapPts_succ]
        rw [List.getElem_append_right (by omega)]
        exact (getElem_eq_of_eq 1 (by omega) _ (by omega)).trans (pgBlock_getElem1 m _ _)

private lemma sortedChainPts_getElem_posI (k : ℕ) (hk : 1 ≤ k) (c : Fin (k - 1) → Bool)
    (extLen : ℕ) (m : Fin k) :
    ∃ hp : posI k c m.val + 1 < (sortedChainPts k c extLen).length,
      (sortedChainPts k c extLen)[posI k c m.val]'(by omega) = (5 / 2 : ℝ) * m.val ∧
      (sortedChainPts k c extLen)[posI k c m.val + 1]'hp = (5 / 2 : ℝ) * m.val + 4 / 5 := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [posI_def, sortedChainPts, Nat.succ_sub_one, List.append_assoc]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.isLt) with hlt | heq
    · obtain ⟨hp, h1, h2⟩ := pairGapPts_getElem_posI n c m.val hlt
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact h1
      · rw [List.getElem_append_left hp]; exact h2
    · have hflt : (Finset.univ.filter fun i : Fin n ↦ i.val < m.val ∧ c i = true).card =
          (Finset.univ.filter fun i : Fin n ↦ c i = true).card := by rw [heq, filter_lt_self]
      have hlen : 3 * m.val + (Finset.univ.filter fun i : Fin n ↦ c i = true).card =
          (pairGapPts n c).length := by rw [heq, pairGapPts_length]
      refine ⟨by rw [hflt, hlen, List.length_append]; simp, ?_, ?_⟩
      · simp only [hflt]
        rw [List.getElem_append_right (by rw [hlen])]
        exact (getElem_eq_of_eq 0 (by rw [hlen]; omega) _ (by simp)).trans (by simp [heq])
      · simp only [hflt]
        rw [List.getElem_append_right (by rw [hlen]; omega)]
        exact (getElem_eq_of_eq 1 (by rw [hlen]; omega) _ (by simp)).trans (by simp [heq])

/-- Every `chainStream k c extLen` (`1 ≤ k`) is duplicate-free. -/
theorem chainStream_nodup (k : ℕ) (hk : 1 ≤ k) (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    (chainStream k c extLen).Nodup := by
  have hperm := chainStream_perm_sortedChain k hk c extLen
  have hsc := isStepChain_to_isSimpleChain (isStepChain_sortedChainPts k hk c extLen)
  have hnodup_pts := List.nodup_iff_injective_getElem.mpr hsc.strictMono.injective
  have hinj_u : Function.Injective unitIntervalAt := fun a b h ↦ by
    have := congrArg RealInterval.startPt h; simpa [unitIntervalAt_startPt] using this
  exact hperm.nodup_iff.mpr (hnodup_pts.map hinj_u)

/-- Explicit simple-chain realization and sorted-position permutation witness for
`chainStream k c extLen` (`1 ≤ k`). -/
theorem chainStream_simpleChain_exists (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    ∃ (l : Fin (chainStream k c extLen).length → ℝ)
      (σ : Equiv.Perm (Fin (chainStream k c extLen).length)),
      IsSimpleChain l ∧
      (∀ t : Fin (chainStream k c extLen).length,
        (chainStream k c extLen)[t] = unitIntervalAt (l (σ t))) ∧
      (∀ m : Fin k, ∃ (hm1 : 2 * m.val < (chainStream k c extLen).length)
        (hm2 : 2 * m.val + 1 < (chainStream k c extLen).length),
        (σ ⟨2 * m.val, hm1⟩).val = posI k c m.val ∧
        (σ ⟨2 * m.val + 1, hm2⟩).val = posI k c m.val + 1) := by
  let xs := chainStream k c extLen
  let pts := sortedChainPts k c extLen
  let sc := pts.map unitIntervalAt
  have hperm : xs.Perm sc := chainStream_perm_sortedChain k hk c extLen
  have hlen : xs.length = pts.length := by simpa [sc] using hperm.length_eq
  have hsc : IsSimpleChain (fun i : Fin pts.length ↦ pts[i]) :=
    isStepChain_to_isSimpleChain (isStepChain_sortedChainPts k hk c extLen)
  have hnodup_pts : pts.Nodup := List.nodup_iff_injective_getElem.mpr hsc.strictMono.injective
  have hinj_unit : Function.Injective unitIntervalAt := fun a b hab ↦ by
    have := congrArg RealInterval.startPt hab; simpa [unitIntervalAt_startPt] using this
  have hnodup_sc : sc.Nodup := hnodup_pts.map hinj_unit
  have hnodup_xs : xs.Nodup := hperm.nodup_iff.mpr hnodup_sc
  have hmem_sc : ∀ t : Fin xs.length, ∃ p : Fin sc.length, sc[p] = xs[t] := fun t ↦
    let ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp (List.getElem_mem t.isLt))
    ⟨⟨p, hp⟩, hpeq⟩
  let τFun : Fin xs.length → Fin xs.length := fun t ↦
    ⟨(Classical.choose (hmem_sc t)).val, by
      have := (Classical.choose (hmem_sc t)).isLt; simpa [sc, hlen] using this⟩
  have hget_τ : ∀ t : Fin xs.length,
      sc[(τFun t).val]'(by simpa [sc, hlen] using (τFun t).isLt) = xs[t] :=
    fun t ↦ Classical.choose_spec (hmem_sc t)
  have hinj_τ : Function.Injective τFun := fun t₁ t₂ ht ↦ by
    have hsc_eq : xs[t₁] = xs[t₂] := by
      rw [← hget_τ t₁, ← hget_τ t₂]; congr 1; exact congrArg Fin.val ht
    exact (List.nodup_iff_injective_getElem.mp hnodup_xs) hsc_eq
  let σ : Equiv.Perm (Fin xs.length) :=
    Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hinj_τ)
  let l : Fin xs.length → ℝ := fun p ↦ pts[p.val]'(by omega)
  refine ⟨l, σ, ?_, ?_, ?_⟩
  · refine ⟨fun i j hij ↦ hsc.strictMono (a := ⟨i.val, by rw [← hlen]; exact i.isLt⟩)
        (b := ⟨j.val, by rw [← hlen]; exact j.isLt⟩) (Fin.lt_def.mpr (Fin.lt_def.mp hij)),
      fun i hi ↦ hsc.adj_overlap i (by rw [← hlen]; exact hi),
      fun i j hij ↦ hsc.nonadj_disjoint ⟨i.val, by rw [← hlen]; exact i.isLt⟩
        ⟨j.val, by rw [← hlen]; exact j.isLt⟩ hij⟩
  · intro t
    have h1 : xs[t] = sc[(τFun t).val]'(by simpa [sc, hlen] using (τFun t).isLt) :=
      (hget_τ t).symm
    exact h1.trans (by simp [sc, l, σ, τFun])
  · intro m
    have hm1 : 2 * m.val < xs.length := by
      simp only [xs, chainStream_def, List.length_append, pairPrefix_length]; omega
    have hm2 : 2 * m.val + 1 < xs.length := by
      simp only [xs, chainStream_def, List.length_append, pairPrefix_length]; omega
    obtain ⟨hp, hpos1, hpos2⟩ := sortedChainPts_getElem_posI k hk c extLen m
    refine ⟨hm1, hm2, ?_, ?_⟩
    · have hxs1 : xs[2 * m.val]'hm1 = pairI m.val := by
        simp only [xs, chainStream_def]
        rw [List.getElem_append_left
              (by simp only [List.length_append, pairPrefix_length]; omega),
            List.getElem_append_left (by rw [pairPrefix_length]; omega)]
        exact pairPrefix_getElem_even k m.val m.isLt
      have hsc1 : sc[posI k c m.val]'(by simp [sc, pts]; omega) = pairI m.val := by
        simp [sc, pts, pairI_def, ← hpos1]
      have huniq : sc[(σ ⟨2 * m.val, hm1⟩).val]'(by simpa [sc, hlen] using
          (σ ⟨2 * m.val, hm1⟩).isLt) = sc[posI k c m.val]'(by simp [sc, pts]; omega) :=
        (hget_τ ⟨2 * m.val, hm1⟩).trans (hxs1.trans hsc1.symm)
      exact hnodup_sc.getElem_inj_iff.mp huniq
    · have hxs2 : xs[2 * m.val + 1]'hm2 = pairJ m.val := by
        simp only [xs, chainStream_def]
        rw [List.getElem_append_left
              (by simp only [List.length_append, pairPrefix_length]; omega),
            List.getElem_append_left (by rw [pairPrefix_length]; omega)]
        exact pairPrefix_getElem_odd k m.val m.isLt
      have hsc2 : sc[posI k c m.val + 1]'(by simp [sc, pts]; omega) = pairJ m.val := by
        simp [sc, pts, pairJ_def, ← hpos2]
      have huniq : sc[(σ ⟨2 * m.val + 1, hm2⟩).val]'(by simpa [sc, hlen] using
          (σ ⟨2 * m.val + 1, hm2⟩).isLt) = sc[posI k c m.val + 1]'(by simp [sc, pts]; omega) :=
        (hget_τ ⟨2 * m.val + 1, hm2⟩).trans (hxs2.trans hsc2.symm)
      exact hnodup_sc.getElem_inj_iff.mp huniq

/-- Every `chainStream k c extLen` (`1 ≤ k`) is a valid unit-length simple chain stream. -/
theorem isUnitSimpleChainList_chainStream (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (k - 1) → Bool) (extLen : ℕ) :
    IsUnitSimpleChainList (chainStream k c extLen) := by
  rw [isUnitSimpleChainList_def]
  obtain ⟨l, σ, hl, hxs, _⟩ := chainStream_simpleChain_exists k hk c extLen
  exact ⟨l, σ, hl, hxs⟩

end Construction

end Papers.arxiv_2608_10376
