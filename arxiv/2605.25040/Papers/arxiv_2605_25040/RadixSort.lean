module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy S. Shlyk, "CAFS: A Cache-Aware
   Frequency Sort for Low-Cardinality Integer Data on x86-64", arXiv:2605.25040v1,
   https://arxiv.org/abs/2605.25040v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 8-Pass LSD Byte Radix Sort for `(UInt64 × ℕ)` Pairs (arXiv:2605.25040, §4.5)

This module formalizes the 8-pass least-significant-digit (LSD) byte radix tail used in
Algorithm 4 (`\label{alg:reconstruct}`, `main.tex:398, 415, 428`) of Vasiliy S. Shlyk,
"CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`).

## Main definitions

* `Papers.arxiv_2605_25040.byteOf`: extracts the `pass`-th byte (in `{0, ..., 255}`) of a
  64-bit unsigned integer key.
* `Papers.arxiv_2605_25040.countingPass`: stable 256-bucket byte counting-sort pass.
* `Papers.arxiv_2605_25040.radixSortPairs`: 8-pass LSD byte radix sort on `(UInt64 × ℕ)` pairs.
* `Papers.arxiv_2605_25040.radixSortPairsM`: `TimeM ℕ`-instrumented 8-pass LSD byte radix sort.

## Main results

* `Papers.arxiv_2605_25040.countingPass_perm`: each byte pass permutes the input list.
* `Papers.arxiv_2605_25040.countingPass_getElem_position`: exact bridge proving each pair lands
  at `Cslib.Algorithms.CountingSort.position` during a byte counting pass.
* `Papers.arxiv_2605_25040.radixSortPairs_perm`: 8-pass LSD byte radix sort is a permutation.
* `Papers.arxiv_2605_25040.radixSortPairs_sorted`: 8-pass LSD byte radix sort orders pairs by
  non-decreasing `UInt64` key.
* `Papers.arxiv_2605_25040.radixSortPairsM_time`: exact step count `8 * (pairs.length + 256)`,
  establishing the $O(8 K)$ tail bound (`\label{eq:Tmainradix}`).
-/

public section

namespace Papers.arxiv_2605_25040

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Algorithms.Lean.TimeM

/-- Extract byte `pass` (`0 ≤ pass < 8`) of a 64-bit unsigned key (`main.tex:398, 415`). -/
def byteOf (pass : ℕ) (k : UInt64) : ℕ :=
  (k.toNat >>> (8 * pass)) % 256

/-- Every extracted byte lies strictly below `256`. -/
theorem byteOf_lt (pass : ℕ) (k : UInt64) : byteOf pass k < 256 :=
  Nat.mod_lt _ (by norm_num)

/-- Lower `8 * pass` bits of a 64-bit unsigned key. -/
def lowMod (pass : ℕ) (k : UInt64) : ℕ :=
  k.toNat % 2 ^ (8 * pass)

/-- Inductive byte-decomposition identity:
`k mod 2^(8*(p+1)) = byteOf p k * 2^(8*p) + (k mod 2^(8*p))`. -/
theorem lowMod_succ (pass : ℕ) (k : UInt64) :
    lowMod (pass + 1) k = byteOf pass k * 2 ^ (8 * pass) + lowMod pass k := by
  unfold lowMod byteOf
  rw [Nat.shiftRight_eq_div_pow]
  set B := 2 ^ (8 * pass)
  have hB : 0 < B := by positivity
  have hpow : 2 ^ (8 * (pass + 1)) = 256 * B := by
    have : 8 * (pass + 1) = 8 * pass + 8 := by omega
    rw [this, pow_add]
    norm_num [B]
    ring
  rw [hpow]
  have hdiv : k.toNat = (256 * B) * ((k.toNat / B) / 256) +
      ((k.toNat / B) % 256 * B + k.toNat % B) := by
    have h1 := Nat.div_add_mod k.toNat B
    have h2 := Nat.div_add_mod (k.toNat / B) 256
    nlinarith
  have hlt : (k.toNat / B) % 256 * B + k.toNat % B < 256 * B := by
    have hmod1 : (k.toNat / B) % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have hmod2 : k.toNat % B < B := Nat.mod_lt _ hB
    nlinarith
  calc
    k.toNat % (256 * B) =
        ((256 * B) * ((k.toNat / B) / 256) +
          ((k.toNat / B) % 256 * B + k.toNat % B)) % (256 * B) := by rw [← hdiv]
    _ = ((k.toNat / B) % 256 * B + k.toNat % B) % (256 * B) := by
      rw [Nat.mul_add_mod]
    _ = (k.toNat / B) % 256 * B + k.toNat % B := Nat.mod_eq_of_lt hlt

/-- After 8 byte passes, `lowMod 8 k` equals the full 64-bit integer value `k.toNat`. -/
theorem lowMod_eight (k : UInt64) : lowMod 8 k = k.toNat := by
  unfold lowMod
  exact Nat.mod_eq_of_lt k.toBitVec.isLt

/-- Single stable 256-bucket counting pass on byte `pass` for `(UInt64 × ℕ)` pairs. -/
def countingPass (pass : ℕ) (pairs : List (UInt64 × ℕ)) : List (UInt64 × ℕ) :=
  (List.range 256).flatMap fun b => pairs.filter fun p => decide (byteOf pass p.1 = b)

private theorem sum_map_ite_eq_range {R c : ℕ} {a : ℕ} (ha : a < R) :
    ((List.range R).map fun b => if a = b then c else 0).sum = c := by
  induction R with
  | zero => omega
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hlt : a < R
    · have hne : a ≠ R := by omega
      simp only [ih hlt, hne, ↓reduceIte, Nat.add_zero]
    · have heq : a = R := by omega
      subst heq
      have hzero : ((List.range a).map fun b => if a = b then c else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨b, hb, rfl⟩
        have hne : a ≠ b := by omega
        simp [hne]
      simp [hzero]

/-- Each byte counting pass permutes the pair list. -/
theorem countingPass_perm (pass : ℕ) (pairs : List (UInt64 × ℕ)) :
    (countingPass pass pairs).Perm pairs := by
  rw [List.perm_iff_count]
  intro p
  unfold countingPass
  rw [List.count_flatMap]
  have hterm : ((List.range 256).map fun b =>
      (pairs.filter fun q => decide (byteOf pass q.1 = b)).count p) =
      (List.range 256).map fun b => if byteOf pass p.1 = b then pairs.count p else 0 := by
    refine List.map_congr_left fun b _ => ?_
    by_cases h : byteOf pass p.1 = b
    · simp only [h, ↓reduceIte]
      exact List.count_filter (by simp [h])
    · simp only [h, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hmem
      exact h (of_decide_eq_true (List.mem_filter.mp hmem).2)
  change ((List.range 256).map fun b =>
    (pairs.filter fun q => decide (byteOf pass q.1 = b)).count p).sum = pairs.count p
  rw [hterm]
  exact sum_map_ite_eq_range (byteOf_lt pass p.1)

/-- Each byte counting pass preserves the list length. -/
theorem countingPass_length (pass : ℕ) (pairs : List (UInt64 × ℕ)) :
    (countingPass pass pairs).length = pairs.length :=
  (countingPass_perm pass pairs).length_eq

/-- Stability induction step: if `pairs` is sorted by the lower `pass` bytes (`lowMod pass`),
then `countingPass pass pairs` is sorted by the lower `pass + 1` bytes (`lowMod (pass + 1)`). -/
theorem countingPass_preserves_lowMod (pass : ℕ) {pairs : List (UInt64 × ℕ)}
    (hsorted : pairs.Pairwise fun a b => lowMod pass a.1 ≤ lowMod pass b.1) :
    (countingPass pass pairs).Pairwise fun a b =>
      lowMod (pass + 1) a.1 ≤ lowMod (pass + 1) b.1 := by
  unfold countingPass
  rw [List.pairwise_flatMap]
  constructor
  · intro b _
    have hsub : (pairs.filter fun p => decide (byteOf pass p.1 = b)).Pairwise
        fun x y => lowMod pass x.1 ≤ lowMod pass y.1 :=
      hsorted.sublist (List.filter_sublist)
    have hmem : ∀ x ∈ pairs.filter (fun p => decide (byteOf pass p.1 = b)),
        byteOf pass x.1 = b := by
      intro x hx
      simpa using (List.mem_filter.mp hx).2
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy hle => ?_) hsub
    rw [lowMod_succ, lowMod_succ, hmem x hx, hmem y hy]
    exact Nat.add_le_add_left hle _
  · refine List.Pairwise.imp_of_mem (fun {b₁ b₂} _ _ hlt => ?_) List.pairwise_lt_range
    intro x hx y hy
    have hbx : byteOf pass x.1 = b₁ := by simpa using (List.mem_filter.mp hx).2
    have hby : byteOf pass y.1 = b₂ := by simpa using (List.mem_filter.mp hy).2
    rw [lowMod_succ, lowMod_succ, hbx, hby]
    have hmod_lt : lowMod pass x.1 < 2 ^ (8 * pass) := Nat.mod_lt _ (by positivity)
    have hb_le : b₁ + 1 ≤ b₂ := Nat.succ_le_of_lt hlt
    nlinarith

private theorem length_filter_eq_nat_count (pairs : List (UInt64 × ℕ)) (p : (UInt64 × ℕ) → Prop)
    [DecidablePred p] :
    (pairs.filter fun q => decide (p q)).length =
      Nat.count (fun k => ∃ hk : k < pairs.length, p (pairs[k]'hk)) pairs.length := by
  rw [Nat.count_eq_card_filter_range]
  have h1 : (pairs.filter fun q => decide (p q)).length =
      ((List.range pairs.length).filter fun k =>
        if hk : k < pairs.length then decide (p (pairs[k]'hk)) else false).length := by
    have hmap : pairs = (List.range pairs.length).pmap (fun k hk => pairs[k]'hk)
        (fun _ hk => List.mem_range.mp hk) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    conv_lhs => rw [hmap]
    clear hmap
    have hgen : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < pairs.length),
        ((l.pmap (fun k hk => pairs[k]'hk) hl).filter fun q => decide (p q)).length =
          (l.filter fun k =>
            if hk : k < pairs.length then decide (p (pairs[k]'hk)) else false).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < pairs.length := hl a (by simp)
        have has : ∀ k ∈ as, k < pairs.length := fun k hk => hl k (by simp [hk])
        simp only [List.pmap, List.filter_cons, ha, ↓reduceDIte]
        by_cases hpa : p (pairs[a]'ha)
        · simp [hpa, ih has]
        · simp [hpa, ih has]
    exact hgen (List.range pairs.length) (fun _ hk => List.mem_range.mp hk)
  rw [h1]
  have hnodup : ((List.range pairs.length).filter fun k =>
      if hk : k < pairs.length then decide (p (pairs[k]'hk)) else false).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hk, hdec⟩
    simp only [hk, ↓reduceDIte] at hdec
    exact ⟨hk, hk, of_decide_eq_true hdec⟩
  · rintro ⟨hk, _, hp⟩
    exact ⟨hk, by simp only [hk, ↓reduceDIte]; exact decide_eq_true hp⟩

private theorem length_flatMap_range_filter (pass : ℕ) (pairs : List (UInt64 × ℕ)) (b : ℕ)
    (hb : b ≤ 256) :
    (((List.range b).flatMap fun c => pairs.filter fun p => decide (byteOf pass p.1 = c)).length) =
      Nat.count (fun k => (if hk : k < pairs.length then byteOf pass (pairs[k]'hk).1 else 0) < b)
        pairs.length := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (by omega)]
    rw [Cslib.Algorithms.CountingSort.count_lt_succ]
    congr 1
    rw [length_filter_eq_nat_count]
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, _, hbyte⟩
      exact ⟨hk, by simp only [hk, ↓reduceDIte]; exact hbyte⟩
    · rintro ⟨hk, hbyte⟩
      simp only [hk, ↓reduceDIte] at hbyte
      exact ⟨hk, hk, hbyte⟩

private theorem filter_getElem_count {α : Type*} (l : List α) (p : α → Bool) {i : ℕ}
    (hi : i < l.length) (hp : p (l[i]'hi) = true) :
    ∃ hlt : Nat.count (fun k => ∃ hk : k < l.length, p (l[k]'hk) = true) i < (l.filter p).length,
      (l.filter p)[Nat.count (fun k => ∃ hk : k < l.length, p (l[k]'hk) = true) i]'hlt =
        l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rcases i with _ | i'
    · simp only [List.getElem_cons_zero] at hp
      simp only [List.filter_cons, hp, ite_true, Nat.count_zero]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    · have hi' : i' < as.length := Nat.lt_of_succ_lt_succ hi
      have hp' : p (as[i']'hi') = true := by simpa using hp
      obtain ⟨hlt, hget⟩ := ih hi' hp'
      have hcnt : Nat.count (fun k => ∃ hk : k < (a :: as).length, p ((a :: as)[k]'hk) = true)
            (i' + 1) =
          (if p a = true then 1 else 0) +
            Nat.count (fun k => ∃ hk : k < as.length, p (as[k]'hk) = true) i' := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        have hsplit : (Finset.range (i' + 1)).filter
            (fun k => ∃ hk : k < (a :: as).length, p ((a :: as)[k]'hk) = true) =
            ((Finset.range 1).filter (fun _ => p a = true)) ∪
              (((Finset.range i').filter
                (fun k => ∃ hk : k < as.length, p (as[k]'hk) = true)).image Nat.succ) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          rcases k with _ | k'
          · simp
          · constructor
            · rintro ⟨hk, _, hpk⟩
              right
              exact ⟨k', ⟨by omega, by omega, by simpa using hpk⟩, rfl⟩
            · rintro (⟨h0, _⟩ | ⟨m, ⟨hm, _, hpm⟩, heq⟩)
              · omega
              · injection heq with hm_eq
                subst hm_eq
                exact ⟨by omega, by simp; omega, by simpa using hpm⟩
        have hdisj : Disjoint ((Finset.range 1).filter (fun _ => p a = true))
            (((Finset.range i').filter
              (fun k => ∃ hk : k < as.length, p (as[k]'hk) = true)).image Nat.succ) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          simp only [Finset.mem_image] at hy
          rcases hy with ⟨m, _, rfl⟩
          omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Nat.succ_injective]
        congr 1
        by_cases hpa : p a = true <;> simp [hpa]
      simp only [List.filter_cons]
      by_cases hpa : p a = true
      · simp only [hpa, ↓reduceIte] at hcnt ⊢
        refine ⟨by rw [hcnt, List.length_cons]; omega, ?_⟩
        have hstep : (a :: as.filter p)[Nat.count
            (fun k => ∃ hk : k < (a :: as).length, p ((a :: as)[k]'hk) = true) (i' + 1)]'(by
              rw [hcnt, List.length_cons]; omega) =
            (a :: as.filter p)[Nat.count
              (fun k => ∃ hk : k < as.length, p (as[k]'hk) = true) i' + 1]'(by
                rw [List.length_cons]; omega) := by
          congr 1
          omega
        exact hstep.trans (by simpa using hget)
      · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpaf, Bool.false_eq_true, ↓reduceIte, zero_add] at hcnt ⊢
        refine ⟨by rw [hcnt]; exact hlt, ?_⟩
        have hstep : (as.filter p)[Nat.count
            (fun k => ∃ hk : k < (a :: as).length, p ((a :: as)[k]'hk) = true) (i' + 1)]'(by
              rw [hcnt]; exact hlt) =
            (as.filter p)[Nat.count
              (fun k => ∃ hk : k < as.length, p (as[k]'hk) = true) i']'hlt := by
          congr 1
        exact hstep.trans (by simpa using hget)

/-- Exact bridge to `CslibFrontier.Algorithms.Sorting.Counting`: in `countingPass pass pairs`,
every original entry `pairs[i]` lands at the exact stable scatter index
`Cslib.Algorithms.CountingSort.position key pairs.length i`. -/
theorem countingPass_getElem_position (pass : ℕ) (pairs : List (UInt64 × ℕ)) {i : ℕ}
    (hi : i < pairs.length) :
    let key : ℕ → ℕ := fun k => if hk : k < pairs.length then byteOf pass (pairs[k]'hk).1 else 0
    let pos := Cslib.Algorithms.CountingSort.position key pairs.length i
    (countingPass pass pairs)[pos]'(by
      rw [countingPass_length]
      exact Cslib.Algorithms.CountingSort.position_lt key hi) = pairs[i]'hi := by
  intro key pos
  set b := byteOf pass (pairs[i]'hi).1
  have hb : b < 256 := byteOf_lt pass (pairs[i]'hi).1
  have hrange : List.range 256 =
      List.range b ++ [b] ++ (List.range (256 - (b + 1))).map (· + (b + 1)) := by
    refine List.ext_getElem ?_ fun j h1 h2 => ?_
    · simp; omega
    · simp only [List.getElem_range]
      by_cases hj1 : j < b
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_range]
      · by_cases hj2 : j = b
        · subst hj2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
  set pre := (List.range b).flatMap fun c => pairs.filter fun p => decide (byteOf pass p.1 = c)
  set mid := pairs.filter fun p => decide (byteOf pass p.1 = b)
  set suf := ((List.range (256 - (b + 1))).map (· + (b + 1))).flatMap fun c =>
    pairs.filter fun p => decide (byteOf pass p.1 = c)
  have hcp : countingPass pass pairs = pre ++ mid ++ suf := by
    unfold countingPass
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpre_len : pre.length = Nat.count (fun k => key k < key i) pairs.length := by
    have hki : key i = b := by simp [key, hi, b]
    rw [hki]
    exact length_flatMap_range_filter pass pairs b (by omega)
  have hmid_idx : Nat.count (fun k => key k = key i) i =
      Nat.count (fun k => ∃ hk : k < pairs.length, decide (byteOf pass (pairs[k]'hk).1 = b) = true)
        i := by
    have hki : key i = b := by simp [key, hi, b]
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkeq⟩
      have hklen : k < pairs.length := lt_trans hk hi
      rw [hki] at hkeq
      simp only [key, hklen, ↓reduceDIte] at hkeq
      exact ⟨hk, hklen, decide_eq_true hkeq⟩
    · rintro ⟨hk, hklen, hdec⟩
      rw [hki]
      simp only [key, hklen, ↓reduceDIte]
      exact ⟨hk, of_decide_eq_true hdec⟩
  obtain ⟨hmid_lt, hmid_get⟩ := filter_getElem_count pairs
    (fun p => decide (byteOf pass p.1 = b)) hi (by simp [b])
  have hpos_eq : pos = pre.length +
      Nat.count (fun k => ∃ hk : k < pairs.length,
        decide (byteOf pass (pairs[k]'hk).1 = b) = true) i := by
    change Cslib.Algorithms.CountingSort.position key pairs.length i = _
    unfold Cslib.Algorithms.CountingSort.position
    rw [hpre_len, hmid_idx]
  have hlen_pre_mid : pos < (pre ++ mid).length := by
    rw [List.length_append, hpos_eq]
    exact Nat.add_lt_add_left hmid_lt _
  have hget : (pre ++ mid ++ suf)[pos]'(by
      rw [← hcp, countingPass_length]
      exact Cslib.Algorithms.CountingSort.position_lt key hi) = pairs[i]'hi := by
    rw [List.getElem_append_left hlen_pre_mid]
    rw [List.getElem_append_right (by omega)]
    have hsub : pos - pre.length =
        Nat.count (fun k => ∃ hk : k < pairs.length,
          decide (byteOf pass (pairs[k]'hk).1 = b) = true) i := by omega
    simpa [hsub] using hmid_get
  simpa [hcp] using hget

/-- Helper applying `k` consecutive LSD byte passes `0, 1, ..., k - 1`. -/
def radixSortAux : ℕ → List (UInt64 × ℕ) → List (UInt64 × ℕ)
  | 0, pairs => pairs
  | k + 1, pairs => countingPass k (radixSortAux k pairs)

/-- 8-pass LSD byte radix sort on `(UInt64 × ℕ)` pairs (`\label{alg:reconstruct}`,
`main.tex:398, 415`). -/
def radixSortPairs (pairs : List (UInt64 × ℕ)) : List (UInt64 × ℕ) :=
  radixSortAux 8 pairs

private theorem radixSortAux_perm (k : ℕ) (pairs : List (UInt64 × ℕ)) :
    (radixSortAux k pairs).Perm pairs := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (countingPass_perm k _).trans ih

private theorem radixSortAux_sorted_lowMod (k : ℕ) (pairs : List (UInt64 × ℕ)) :
    (radixSortAux k pairs).Pairwise fun a b => lowMod k a.1 ≤ lowMod k b.1 := by
  induction k with
  | zero =>
    unfold radixSortAux lowMod
    simp only [Nat.mul_zero, pow_zero, Nat.mod_one, le_refl]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
  | succ k ih =>
    exact countingPass_preserves_lowMod k ih

/-- 8-pass LSD byte radix sort permutes its input pair list. -/
theorem radixSortPairs_perm (pairs : List (UInt64 × ℕ)) :
    (radixSortPairs pairs).Perm pairs :=
  radixSortAux_perm 8 pairs

/-- 8-pass LSD byte radix sort orders `(UInt64 × ℕ)` pairs in non-decreasing key order. -/
theorem radixSortPairs_sorted (pairs : List (UInt64 × ℕ)) :
    (radixSortPairs pairs).Pairwise fun a b => a.1 ≤ b.1 := by
  have h := radixSortAux_sorted_lowMod 8 pairs
  refine List.Pairwise.imp (fun {a b} hab => ?_) h
  rw [lowMod_eight, lowMod_eight] at hab
  exact UInt64.le_iff_toNat_le.mpr hab

/-- `TimeM ℕ`-instrumented single byte counting pass charging `pairs.length + 256` steps
(histogram scan + 256-entry prefix sum + scatter). -/
def countingPassM (pass : ℕ) (pairs : List (UInt64 × ℕ)) : TimeM ℕ (List (UInt64 × ℕ)) := do
  tick (pairs.length + 256)
  return countingPass pass pairs

/-- `TimeM ℕ`-instrumented helper running `k` consecutive byte passes. -/
def radixSortAuxM : ℕ → List (UInt64 × ℕ) → TimeM ℕ (List (UInt64 × ℕ))
  | 0, pairs => return pairs
  | k + 1, pairs => do
    let prev ← radixSortAuxM k pairs
    countingPassM k prev

/-- `TimeM ℕ`-instrumented 8-pass LSD byte radix sort (`\label{eq:Tmainradix}`, `main.tex:428`). -/
def radixSortPairsM (pairs : List (UInt64 × ℕ)) : TimeM ℕ (List (UInt64 × ℕ)) :=
  radixSortAuxM 8 pairs

private theorem ret_radixSortAuxM (k : ℕ) (pairs : List (UInt64 × ℕ)) :
    ⟪radixSortAuxM k pairs⟫ = radixSortAux k pairs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [radixSortAuxM, countingPassM, radixSortAux, ih]

private theorem time_radixSortAuxM (k : ℕ) (pairs : List (UInt64 × ℕ)) :
    (radixSortAuxM k pairs).time = k * (pairs.length + 256) := by
  induction k with
  | zero => simp [radixSortAuxM]
  | succ k ih =>
    simp only [radixSortAuxM, time_bind, ih, ret_radixSortAuxM]
    simp only [countingPassM, time_bind, time_tick, time_pure, add_zero]
    rw [(radixSortAux_perm k pairs).length_eq]
    ring

/-- The instrumented 8-pass LSD byte radix sort returns the exact same output as
`radixSortPairs`. -/
theorem ret_radixSortPairsM (pairs : List (UInt64 × ℕ)) :
    ⟪radixSortPairsM pairs⟫ = radixSortPairs pairs :=
  ret_radixSortAuxM 8 pairs

/-- Exact step count of 8-pass LSD byte radix sort: `8 * (K' + 256)` (`\label{eq:Tmainradix}`). -/
theorem radixSortPairsM_time (pairs : List (UInt64 × ℕ)) :
    (radixSortPairsM pairs).time = 8 * (pairs.length + 256) :=
  time_radixSortAuxM 8 pairs

end Papers.arxiv_2605_25040
