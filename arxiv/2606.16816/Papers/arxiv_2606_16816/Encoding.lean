module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2606_16816.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Flat Word Encoding of Fair-Division Verification Instances

This module defines the canonical flat word-list encoding `encodeInstance` of a
`VerificationInstance` for the Word RAM model (`CslibFrontier.Computability.WordRAM`), together
with random-access lookup lemmas and logarithmic word-size fit certificates.

## Main definitions

* `bundleElems`, `bundleChunk`, `bundlesEnc`: length-prefixed flat encoding of the `n` disjoint
  bundles `(A_0, ..., A_{n-1})` in `n + m` words.
* `prefRowEnc`, `prefsEnc`: flat encoding of the `n × m` ordered weak-preference matrix with
  adjacent strict-break flags in `2 * (n * m)` words.
* `encodeInstance`: full instance encoding `[n, m] ++ bundlesEnc I ++ prefsEnc I` of length
  `2 + n + m + 2 * (n * m)`.
* `maxWorkWord`: upper bound `4 * I.inputSize + 10` on all intermediate Word RAM values.

## Main results

* `encodeInstance_length`, `encodeInstance_get_bundleLen`, `encodeInstance_get_bundleElem`,
  `encodeInstance_get_prefGood`, `encodeInstance_get_prefBrk`: exact length and element lookups.
* `inputFits_of_logWidth4`, `inputFits_nonempty`: input-fit certificates at logarithmic word sizes.
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.WordRAM
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Canonical flat word encoding -/

/-- Sorted list of goods in agent `i`'s bundle. -/
def bundleElems (I : VerificationInstance) (i : Fin I.n) : List (Fin I.m) :=
  (I.alloc.bundle i).sort (· ≤ ·)

/-- Encoded bundle chunk for agent `i`: its cardinality followed by its sorted good indices. -/
def bundleChunk (I : VerificationInstance) (i : Fin I.n) : List ℕ :=
  (I.alloc.bundle i).card :: (bundleElems I i).map Fin.val

/-- Concatenation of the first `t` bundle chunks. -/
def bundlesPrefix (I : VerificationInstance) (t : ℕ) : List ℕ :=
  ((List.finRange I.n).take t).flatMap (bundleChunk I)

/-- Encoded allocation `(A_0, ..., A_{n-1})` as `n` length-prefixed lists (`n + m` words). -/
def bundlesEnc (I : VerificationInstance) : List ℕ :=
  (List.finRange I.n).flatMap (bundleChunk I)

/-- Encoded preference row for agent `i`: pairs `(g_{i,k}, strictBreak_{i,k})` (`2 * m` words). -/
def prefRowEnc (I : VerificationInstance) (i : Fin I.n) : List ℕ :=
  (List.finRange I.m).flatMap fun k ↦
    [((I.prefs i).order k).val, if (I.prefs i).isStrictBreak k then 1 else 0]

/-- Encoded `n × m` ordered weak-preference matrix (`2 * (n * m)` words). -/
def prefsEnc (I : VerificationInstance) : List ℕ :=
  (List.finRange I.n).flatMap (prefRowEnc I)

/-- Canonical flat word-list encoding of a `VerificationInstance`: `[n, m] ++ bundles ++ prefs`,
having total length `2 + n + m + 2 * (n * m)`. -/
def encodeInstance (I : VerificationInstance) : List ℕ :=
  [I.n, I.m] ++ bundlesEnc I ++ prefsEnc I

/-- Offset within `bundlesEnc I` where agent `t`'s bundle chunk starts. -/
def bundleOffset (I : VerificationInstance) (t : ℕ) : ℕ :=
  (bundlesPrefix I t).length

theorem bundleElems_length (I : VerificationInstance) (i : Fin I.n) :
    (bundleElems I i).length = (I.alloc.bundle i).card :=
  Finset.length_sort _

theorem mem_bundleElems_iff (I : VerificationInstance) (i : Fin I.n) (g : Fin I.m) :
    g ∈ bundleElems I i ↔ g ∈ I.alloc.bundle i :=
  Finset.mem_sort _

theorem bundleElems_nodup (I : VerificationInstance) (i : Fin I.n) :
    (bundleElems I i).Nodup :=
  Finset.sort_nodup _ _

private theorem bundleChunk_length (I : VerificationInstance) (i : Fin I.n) :
    (bundleChunk I i).length = 1 + (I.alloc.bundle i).card := by
  simp only [bundleChunk, List.length_cons, List.length_map, bundleElems_length]
  omega

theorem bundleOffset_zero (I : VerificationInstance) : bundleOffset I 0 = 0 := by
  simp [bundleOffset, bundlesPrefix]

private theorem bundlesPrefix_succ (I : VerificationInstance) {t : ℕ} (ht : t < I.n) :
    bundlesPrefix I (t + 1) = bundlesPrefix I t ++ bundleChunk I ⟨t, ht⟩ := by
  unfold bundlesPrefix
  have hlen : t < (List.finRange I.n).length := by simp [ht]
  rw [List.take_succ_eq_append_getElem hlen, List.flatMap_append, List.flatMap_singleton]
  simp

theorem bundleOffset_succ (I : VerificationInstance) {t : ℕ} (ht : t < I.n) :
    bundleOffset I (t + 1) = bundleOffset I t + 1 + (I.alloc.bundle ⟨t, ht⟩).card := by
  unfold bundleOffset
  rw [bundlesPrefix_succ I ht, List.length_append, bundleChunk_length]
  omega

private theorem sum_card_bundles (I : VerificationInstance) :
    ∑ i : Fin I.n, (I.alloc.bundle i).card = I.m := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin I.n)) : Set (Fin I.n))
      I.alloc.bundle := fun _ _ _ _ hij ↦ I.alloc.pairwiseDisjoint hij
  rw [← Finset.card_biUnion hdisj]
  have hall : (Finset.univ : Finset (Fin I.n)).biUnion I.alloc.bundle = Finset.univ :=
    I.alloc.isComplete_iff_allocatedGoods_eq_univ.1 I.complete
  rw [hall, Finset.card_univ, Fintype.card_fin]

private theorem bundlesEnc_length (I : VerificationInstance) :
    (bundlesEnc I).length = I.n + I.m := by
  unfold bundlesEnc
  rw [List.length_flatMap]
  have hmap : ((List.finRange I.n).map fun i ↦ (bundleChunk I i).length).sum =
      ∑ i : Fin I.n, (1 + (I.alloc.bundle i).card) := by
    have hsum := Fin.sum_univ_def (fun i : Fin I.n ↦ 1 + (I.alloc.bundle i).card)
    rw [hsum]
    congr 1
    exact List.map_congr_left fun i _ ↦ bundleChunk_length I i
  rw [hmap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, sum_card_bundles I]

theorem bundleOffset_all (I : VerificationInstance) :
    bundleOffset I I.n = I.n + I.m := by
  unfold bundleOffset bundlesPrefix
  have htake : (List.finRange I.n).take I.n = List.finRange I.n := by simp
  rw [htake]
  exact bundlesEnc_length I

theorem bundleOffset_le (I : VerificationInstance) {t : ℕ} (ht : t ≤ I.n) :
    bundleOffset I t ≤ I.n + I.m := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ I.n → bundleOffset I a ≤ bundleOffset I b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hih := ih (by omega)
      rw [bundleOffset_succ I (by omega)]
      omega
  exact (hmono ht le_rfl).trans_eq (bundleOffset_all I)

private theorem prefRowEnc_length (I : VerificationInstance) (i : Fin I.n) :
    (prefRowEnc I i).length = 2 * I.m := by
  unfold prefRowEnc
  rw [List.length_flatMap]
  have hmap : ((List.finRange I.m).map fun k ↦
      ([((I.prefs i).order k).val, if (I.prefs i).isStrictBreak k then 1 else 0]).length) =
      List.replicate I.m 2 := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by simp
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

private theorem prefsEnc_length (I : VerificationInstance) :
    (prefsEnc I).length = 2 * (I.n * I.m) := by
  unfold prefsEnc
  rw [List.length_flatMap]
  have hmap : ((List.finRange I.n).map fun i ↦ (prefRowEnc I i).length) =
      List.replicate I.n (2 * I.m) := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by simp [prefRowEnc_length]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

theorem encodeInstance_length (I : VerificationInstance) :
    (encodeInstance I).length = 2 + I.n + I.m + 2 * (I.n * I.m) := by
  unfold encodeInstance
  rw [List.length_append, List.length_append, bundlesEnc_length, prefsEnc_length]
  simp only [List.length_cons, List.length_nil]
  omega

theorem encodeInstance_head_n (I : VerificationInstance) :
    (encodeInstance I)[0]'(by rw [encodeInstance_length]; omega) = I.n := by
  simp [encodeInstance]

theorem encodeInstance_head_m (I : VerificationInstance) :
    (encodeInstance I)[1]'(by rw [encodeInstance_length]; omega) = I.m := by
  simp [encodeInstance]

private theorem bundlesEnc_eq_append (I : VerificationInstance) {t : ℕ} (ht : t < I.n) :
    bundlesEnc I =
      bundlesPrefix I t ++ bundleChunk I ⟨t, ht⟩ ++
        ((List.finRange I.n).drop (t + 1)).flatMap (bundleChunk I) := by
  unfold bundlesEnc bundlesPrefix
  have hsplit : List.finRange I.n =
      (List.finRange I.n).take (t + 1) ++ (List.finRange I.n).drop (t + 1) :=
    (List.take_append_drop (t + 1) (List.finRange I.n)).symm
  have htake : (List.finRange I.n).take (t + 1) =
      (List.finRange I.n).take t ++ [⟨t, ht⟩] := by
    have hlen : t < (List.finRange I.n).length := by simp [ht]
    rw [List.take_succ_eq_append_getElem hlen]
    simp
  conv_lhs => rw [hsplit, htake, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]

theorem encodeInstance_get_bundleLen (I : VerificationInstance) (i : Fin I.n) :
    (encodeInstance I)[2 + bundleOffset I i.val]'(by
      rw [encodeInstance_length]
      have h1 := bundleOffset_succ I i.isLt
      have h2 := bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_eq_add_one] at h2
      omega) = (I.alloc.bundle i).card := by
  let L₁ := [I.n, I.m] ++ bundlesPrefix I i.val
  let L₂ := bundleChunk I i ++
    (((List.finRange I.n).drop (i.val + 1)).flatMap (bundleChunk I) ++ prefsEnc I)
  have hdecomp : encodeInstance I = L₁ ++ L₂ := by
    unfold encodeInstance L₁ L₂
    rw [bundlesEnc_eq_append I i.isLt]
    simp only [List.append_assoc]
  have hlen : L₁.length = 2 + bundleOffset I i.val := by
    simp only [L₁, List.length_append, List.length_cons, List.length_nil, bundleOffset]
  have hbound : 2 + bundleOffset I i.val < (encodeInstance I).length := by
    rw [encodeInstance_length]
    have h1 := bundleOffset_succ I i.isLt
    have h2 := bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_eq_add_one] at h2
    omega
  have hget : (encodeInstance I)[2 + bundleOffset I i.val]'hbound =
      (L₁ ++ L₂)[L₁.length + 0]'(by rw [← hdecomp, hlen, add_zero]; exact hbound) := by
    congr 1
    omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : L₁.length + 0 - L₁.length = 0 := by omega
  simp only [hsub, L₂, bundleChunk, List.cons_append, List.getElem_cons_zero]

theorem encodeInstance_get_bundleElem (I : VerificationInstance) (i : Fin I.n)
    {r : ℕ} (hr : r < (I.alloc.bundle i).card) :
    (encodeInstance I)[2 + bundleOffset I i.val + 1 + r]'(by
      rw [encodeInstance_length]
      have h1 := bundleOffset_succ I i.isLt
      simp only [Fin.eta] at h1
      have h2 := bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_eq_add_one] at h2
      omega) = ((bundleElems I i)[r]'(by rw [bundleElems_length]; exact hr)).val := by
  let L₁ := [I.n, I.m] ++ bundlesPrefix I i.val
  let L₂ := bundleChunk I i ++
    (((List.finRange I.n).drop (i.val + 1)).flatMap (bundleChunk I) ++ prefsEnc I)
  have hdecomp : encodeInstance I = L₁ ++ L₂ := by
    unfold encodeInstance L₁ L₂
    rw [bundlesEnc_eq_append I i.isLt]
    simp only [List.append_assoc]
  have hlen : L₁.length = 2 + bundleOffset I i.val := by
    simp only [L₁, List.length_append, List.length_cons, List.length_nil, bundleOffset]
  have hbound : 2 + bundleOffset I i.val + 1 + r < (encodeInstance I).length := by
    rw [encodeInstance_length]
    have h1 := bundleOffset_succ I i.isLt
    simp only [Fin.eta] at h1
    have h2 := bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_eq_add_one] at h2
    omega
  have hget : (encodeInstance I)[2 + bundleOffset I i.val + 1 + r]'hbound =
      (L₁ ++ L₂)[L₁.length + (r + 1)]'(by rw [← hdecomp, hlen]; omega) := by
    congr 1
    omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : L₁.length + (r + 1) - L₁.length = r + 1 := by omega
  simp only [hsub, L₂]
  rw [List.getElem_append_left (by rw [bundleChunk_length]; omega)]
  simp [bundleChunk]

private theorem prefRowEnc_split (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    prefRowEnc I i =
      (((List.finRange I.m).take k.val).flatMap fun j ↦
        [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0]) ++
      ([((I.prefs i).order k).val, if (I.prefs i).isStrictBreak k then 1 else 0] ++
      (((List.finRange I.m).drop (k.val + 1)).flatMap fun j ↦
        [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0])) := by
  unfold prefRowEnc
  have hsplit : List.finRange I.m =
      (List.finRange I.m).take k.val ++ [k] ++ (List.finRange I.m).drop (k.val + 1) := by
    have h1 := (List.take_append_drop (k.val + 1) (List.finRange I.m)).symm
    have h2 : (List.finRange I.m).take (k.val + 1) = (List.finRange I.m).take k.val ++ [k] := by
      have hlen : k.val < (List.finRange I.m).length := by simp [k.isLt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rwa [h2] at h1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem prefRowEnc_take_length (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    (((List.finRange I.m).take k.val).flatMap fun j ↦
      [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0]).length =
      2 * k.val := by
  rw [List.length_flatMap]
  have hmap : (((List.finRange I.m).take k.val).map fun j ↦
      ([((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0]).length) =
      List.replicate k.val 2 := by
    refine List.ext_getElem (by simp [Nat.le_of_lt k.isLt]) fun j hj₁ hj₂ ↦ by simp
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

private theorem prefRowEnc_get_good (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    (prefRowEnc I i)[2 * k.val]'(by rw [prefRowEnc_length]; omega) =
      ((I.prefs i).order k).val := by
  let P := ((List.finRange I.m).take k.val).flatMap fun j ↦
    [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0]
  let Q := [((I.prefs i).order k).val, if (I.prefs i).isStrictBreak k then 1 else 0] ++
    (((List.finRange I.m).drop (k.val + 1)).flatMap fun j ↦
      [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0])
  have hlen : P.length = 2 * k.val := prefRowEnc_take_length I i k
  have hget : (prefRowEnc I i)[2 * k.val]'(by rw [prefRowEnc_length]; omega) =
      (P ++ Q)[P.length + 0]'(by
        rw [← prefRowEnc_split I i k, hlen, add_zero, prefRowEnc_length]; omega) := by
    congr 1
    · exact prefRowEnc_split I i k
    · omega
  rw [hget, List.getElem_append_right (by omega)]
  simp [Q]

private theorem prefRowEnc_get_brk (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    (prefRowEnc I i)[2 * k.val + 1]'(by rw [prefRowEnc_length]; omega) =
      if (I.prefs i).isStrictBreak k then 1 else 0 := by
  let P := ((List.finRange I.m).take k.val).flatMap fun j ↦
    [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0]
  let Q := [((I.prefs i).order k).val, if (I.prefs i).isStrictBreak k then 1 else 0] ++
    (((List.finRange I.m).drop (k.val + 1)).flatMap fun j ↦
      [((I.prefs i).order j).val, if (I.prefs i).isStrictBreak j then 1 else 0])
  have hlen : P.length = 2 * k.val := prefRowEnc_take_length I i k
  have hget : (prefRowEnc I i)[2 * k.val + 1]'(by rw [prefRowEnc_length]; omega) =
      (P ++ Q)[P.length + 1]'(by
        rw [← prefRowEnc_split I i k, hlen, prefRowEnc_length]; omega) := by
    congr 1
    · exact prefRowEnc_split I i k
    · omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : P.length + 1 - P.length = 1 := by omega
  simp [hsub, Q]

private theorem prefsEnc_get (I : VerificationInstance) (i : Fin I.n) {r : ℕ} (hr : r < 2 * I.m) :
    (prefsEnc I)[2 * (i.val * I.m) + r]'(by
      rw [prefsEnc_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith) = (prefRowEnc I i)[r]'(by rw [prefRowEnc_length]; exact hr) := by
  let P := ((List.finRange I.n).take i.val).flatMap (prefRowEnc I)
  let Q := prefRowEnc I i ++ ((List.finRange I.n).drop (i.val + 1)).flatMap (prefRowEnc I)
  have hsplit : prefsEnc I = P ++ Q := by
    unfold prefsEnc P Q
    have hfr : List.finRange I.n =
        (List.finRange I.n).take i.val ++ [i] ++ (List.finRange I.n).drop (i.val + 1) := by
      have h1 := (List.take_append_drop (i.val + 1) (List.finRange I.n)).symm
      have h2 : (List.finRange I.n).take (i.val + 1) = (List.finRange I.n).take i.val ++ [i] := by
        have hlen : i.val < (List.finRange I.n).length := by simp [i.isLt]
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      rwa [h2] at h1
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have hlen : P.length = 2 * (i.val * I.m) := by
    unfold P
    rw [List.length_flatMap]
    have hmap : (((List.finRange I.n).take i.val).map fun j ↦ (prefRowEnc I j).length) =
        List.replicate i.val (2 * I.m) := by
      refine List.ext_getElem (by simp [Nat.le_of_lt i.isLt]) fun j hj₁ hj₂ ↦ by
        simp [prefRowEnc_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    ring
  have hget : (prefsEnc I)[2 * (i.val * I.m) + r]'(by
      rw [prefsEnc_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith) = (P ++ Q)[P.length + r]'(by
      rw [← hsplit, hlen, prefsEnc_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith) := by
    congr 1
    omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : P.length + r - P.length = r := by omega
  simp only [hsub, Q]
  rw [List.getElem_append_left (by rw [prefRowEnc_length]; exact hr)]

theorem encodeInstance_get_prefGood (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    (encodeInstance I)[2 + I.n + I.m + 2 * (i.val * I.m + k.val)]'(by
      rw [encodeInstance_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) = ((I.prefs i).order k).val := by
  let P := [I.n, I.m] ++ bundlesEnc I
  have hlen : P.length = 2 + I.n + I.m := by
    simp only [P, List.length_append, bundlesEnc_length, List.length_cons, List.length_nil]
    omega
  have hget : (encodeInstance I)[2 + I.n + I.m + 2 * (i.val * I.m + k.val)]'(by
      rw [encodeInstance_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) = (P ++ prefsEnc I)[P.length + (2 * (i.val * I.m) + 2 * k.val)]'(by
      change _ < (encodeInstance I).length
      rw [encodeInstance_length, hlen]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) := by
    congr 1
    omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : P.length + (2 * (i.val * I.m) + 2 * k.val) - P.length =
      2 * (i.val * I.m) + 2 * k.val := by omega
  simp only [hsub]
  rw [prefsEnc_get I i (by omega), prefRowEnc_get_good]

theorem encodeInstance_get_prefBrk (I : VerificationInstance) (i : Fin I.n) (k : Fin I.m) :
    (encodeInstance I)[2 + I.n + I.m + 2 * (i.val * I.m + k.val) + 1]'(by
      rw [encodeInstance_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) = if (I.prefs i).isStrictBreak k then 1 else 0 := by
  let P := [I.n, I.m] ++ bundlesEnc I
  have hlen : P.length = 2 + I.n + I.m := by
    simp only [P, List.length_append, bundlesEnc_length, List.length_cons, List.length_nil]
    omega
  have hget : (encodeInstance I)[2 + I.n + I.m + 2 * (i.val * I.m + k.val) + 1]'(by
      rw [encodeInstance_length]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) = (P ++ prefsEnc I)[P.length + (2 * (i.val * I.m) + (2 * k.val + 1))]'(by
      change _ < (encodeInstance I).length
      rw [encodeInstance_length, hlen]
      have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
      nlinarith [k.isLt]) := by
    congr 1
    omega
  rw [hget, List.getElem_append_right (by omega)]
  have hsub : P.length + (2 * (i.val * I.m) + (2 * k.val + 1)) - P.length =
      2 * (i.val * I.m) + (2 * k.val + 1) := by omega
  simp only [hsub]
  rw [prefsEnc_get I i (by omega), prefRowEnc_get_brk]

theorem encodeInstance_word_le (I : VerificationInstance) {v : ℕ}
    (hv : v ∈ encodeInstance I) : v ≤ max I.n (max I.m 1) := by
  unfold encodeInstance at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl) | hbun) | hpref
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · unfold bundlesEnc at hbun
    rw [List.mem_flatMap] at hbun
    obtain ⟨i, _, hi⟩ := hbun
    unfold bundleChunk at hi
    rw [List.mem_cons] at hi
    rcases hi with rfl | hg
    · have hcard : (I.alloc.bundle i).card ≤ I.m :=
        (Finset.card_le_univ _).trans (by simp)
      exact hcard.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [List.mem_map] at hg
      obtain ⟨g, _, rfl⟩ := hg
      exact g.isLt.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · unfold prefsEnc at hpref
    rw [List.mem_flatMap] at hpref
    obtain ⟨i, _, hi⟩ := hpref
    unfold prefRowEnc at hi
    rw [List.mem_flatMap] at hi
    obtain ⟨k, _, hk⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ((I.prefs i).order k).isLt.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · split_ifs
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact Nat.zero_le _

/-! ### Word-size fit bounds -/

/-- Upper bound on every intermediate word value computed during execution on `I`. -/
def maxWorkWord (I : VerificationInstance) : ℕ :=
  4 * I.inputSize + 10

theorem maxWorkWord_eq (I : VerificationInstance) :
    maxWorkWord I = 4 * (I.n * I.m + I.n + I.m) + 10 := by
  unfold maxWorkWord
  rw [VerificationInstance.inputSize_eq]

theorem fits_maxWorkWord_of_logWidth4 {I : VerificationInstance} {w : ℕ}
    (hw : logWidth 4 I.inputSize ≤ w) : Fits w (maxWorkWord I) := by
  refine Fits.mono ?_ hw
  set s := I.inputSize
  set P := 2 ^ (Nat.log 2 s + 1)
  have hs : s < P := Nat.lt_pow_succ_log_self Nat.one_lt_two s
  have hP2 : 2 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hpow : 2 ^ logWidth 4 s = P * P * P * P := by
    rw [logWidth, show 4 * (Nat.log 2 s + 1) =
      ((Nat.log 2 s + 1) + (Nat.log 2 s + 1)) + ((Nat.log 2 s + 1) + (Nat.log 2 s + 1)) by omega]
    simp only [pow_add, P]
    ring
  rw [fits_iff, hpow, maxWorkWord]
  change 4 * s + 10 < P * P * P * P
  have hP2_sq : 4 ≤ P * P := by nlinarith
  have hP3 : 8 ≤ P * P * P := by nlinarith
  have hP4 : 8 * P ≤ P * P * P * P := by nlinarith
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · rw [hs0]; nlinarith
  · nlinarith

theorem fits_maxWorkWord_of_nonempty {I : NonemptyInstance} {w : ℕ}
    (hw : logWidth 5 (I.n * I.m) ≤ w) : Fits w (maxWorkWord I.toVerificationInstance) := by
  refine Fits.mono ?_ hw
  set N := I.n * I.m
  set P := 2 ^ (Nat.log 2 N + 1)
  have hN : N < P := Nat.lt_pow_succ_log_self Nat.one_lt_two N
  have hP2 : 2 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hn_le : I.n ≤ N := Nat.le_mul_of_pos_right I.n I.hm
  have hm_le : I.m ≤ N := Nat.le_mul_of_pos_left I.m I.hn
  have hsize : I.toVerificationInstance.inputSize ≤ 3 * N := by
    rw [VerificationInstance.inputSize_eq]
    omega
  have hpow : 2 ^ logWidth 5 N = P * P * P * P * P := by
    rw [logWidth, show 5 * (Nat.log 2 N + 1) =
      (((Nat.log 2 N + 1) + (Nat.log 2 N + 1)) + (Nat.log 2 N + 1)) +
        ((Nat.log 2 N + 1) + (Nat.log 2 N + 1)) by omega]
    simp only [pow_add, P]
    ring
  rw [fits_iff, hpow, maxWorkWord]
  have hP2_sq : 4 ≤ P * P := by nlinarith
  have hP4 : 16 ≤ P * P * P * P := by nlinarith
  have hP5 : 16 * P ≤ P * P * P * P * P := by nlinarith
  nlinarith

/-- Every encoded instance fits in `logWidth 4 I.inputSize` bits. -/
theorem inputFits_of_logWidth4 (I : VerificationInstance) {w : ℕ}
    (hw : logWidth 4 I.inputSize ≤ w) : InputFits w (encodeInstance I) := by
  have hmax : Fits w (maxWorkWord I) := fits_maxWorkWord_of_logWidth4 hw
  refine ⟨hmax.of_le ?_, fun v hv ↦ hmax.of_le ?_⟩
  · rw [encodeInstance_length, maxWorkWord_eq]
    omega
  · have hle := encodeInstance_word_le I hv
    rw [maxWorkWord_eq]
    omega

/-- Every nonempty encoded instance fits in `logWidth 5 (I.n * I.m)` bits. -/
theorem inputFits_nonempty (I : NonemptyInstance) {w : ℕ}
    (hw : logWidth 5 (I.n * I.m) ≤ w) : InputFits w (encodeInstance I.toVerificationInstance) := by
  have hmax : Fits w (maxWorkWord I.toVerificationInstance) := fits_maxWorkWord_of_nonempty hw
  refine ⟨hmax.of_le ?_, fun v hv ↦ hmax.of_le ?_⟩
  · rw [encodeInstance_length, maxWorkWord_eq]
    omega
  · have hle := encodeInstance_word_le I.toVerificationInstance hv
    rw [maxWorkWord_eq]
    omega

end Papers.arxiv_2606_16816

end
