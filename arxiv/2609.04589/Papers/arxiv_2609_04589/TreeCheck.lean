module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04589.Defs

/-!
# Balanced-Tree String Decoding and Packed Kernel Verifier

Balanced binary tree string/digit decoding (`StringTree`, `DigitTree`) and base-1024 packed `Nat`
half-shift autocorrelation verification for quaternary Legendre pairs up to length `511`.

Because `String.toList` and flat list shift loops on strings of length `80..158` exceed the
default kernel recursion/heartbeat limits, splitting digit strings into short `StringTree` leaves
and verifying only shifts `1 ≤ k ≤ ℓ / 2` via Hermitian symmetry (`Function.periodicAutocorr_neg`)
and a packed 4-counter yields `by rfl` kernel proofs bridging directly to
`Papers.arxiv_2609_04589.seqOfDigits`.

## Main declarations

* `Papers.arxiv_2609_04589.DigitTree`, `Papers.arxiv_2609_04589.StringTree`
* `Papers.arxiv_2609_04589.digitsOfString_toString`
* `Papers.arxiv_2609_04589.checkShiftsRange`, `Papers.arxiv_2609_04589.checkShiftsRange_add`
* `Papers.arxiv_2609_04589.isQuaternaryLegendrePair_of_stringTree`
* `Papers.arxiv_2609_04589.sum_seqOfDigits_of_stringTree`
* `Papers.arxiv_2609_04589.evenIndexSum_seqOfDigits_of_stringTree`
* `Papers.arxiv_2609_04589.seqOfDigits_real_of_stringTree`

## Source correspondence

* `main.tex`:
  - Half-shift autocorrelation symmetry for `1 ≤ k ≤ ℓ / 2` and exact Gaussian-integer
    verification over balanced chunked digit strings.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2609_04589

/-- Binary tree of `List ℕ` digit chunks for shallow kernel reduction. -/
inductive DigitTree
  | leaf (ds : List ℕ)
  | node (l r : DigitTree)

/-- Flatten a `DigitTree` to a `List ℕ`. -/
def DigitTree.toList : DigitTree → List ℕ
  | .leaf ds => ds
  | .node l r => l.toList ++ r.toList

/-- Total number of digits stored in a `DigitTree`. -/
def DigitTree.length : DigitTree → ℕ
  | .leaf ds => ds.length
  | .node l r => l.length + r.length

/-- Check that every digit in a `DigitTree` is `< 4`. -/
def DigitTree.allLt4 : DigitTree → Bool
  | .leaf ds => ds.all (· < 4)
  | .node l r => l.allLt4 && r.allLt4

/-- Check that every digit in a `DigitTree` is `'0'` or `'2'` (real `±1` values). -/
def DigitTree.allReal : DigitTree → Bool
  | .leaf ds => ds.all (fun d ↦ d == 0 || d == 2)
  | .node l r => l.allReal && r.allReal

/-- Accumulate the Gaussian-integer sum `(re, im)` of a `DigitTree`. -/
def DigitTree.sumReIm : DigitTree → ℤ × ℤ
  | .leaf ds => sumDigitsList ds
  | .node l r =>
    let a := l.sumReIm
    let b := r.sumReIm
    (a.1 + b.1, a.2 + b.2)

/-- Combine alternating `(oddLen, evenSum, oddSum)` summaries across concatenated chunks. -/
def combineAlt (a b : Bool × (ℤ × ℤ) × (ℤ × ℤ)) : Bool × (ℤ × ℤ) × (ℤ × ℤ) :=
  if a.1 then
    (!b.1, (a.2.1.1 + b.2.2.1, a.2.1.2 + b.2.2.2), (a.2.2.1 + b.2.1.1, a.2.2.2 + b.2.1.2))
  else
    (b.1, (a.2.1.1 + b.2.1.1, a.2.1.2 + b.2.1.2), (a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2))

/-- Compute `(oddLen, evenIndexSum, oddIndexSum)` on a flat digit list. -/
def altSumDigits : List ℕ → Bool × (ℤ × ℤ) × (ℤ × ℤ)
  | [] => (false, (0, 0), (0, 0))
  | d :: ds =>
    let r := altSumDigits ds
    let z := quatOfDigitNat d
    (!r.1, (z.re + r.2.2.1, z.im + r.2.2.2), r.2.1)

/-- Compute `(oddLen, evenIndexSum, oddIndexSum)` over a `DigitTree`. -/
def DigitTree.altSum : DigitTree → Bool × (ℤ × ℤ) × (ℤ × ℤ)
  | .leaf ds => altSumDigits ds
  | .node l r => combineAlt l.altSum r.altSum

/-- Binary tree of short `String` digit chunks. -/
inductive StringTree
  | leaf (s : String)
  | node (l r : StringTree)

/-- Concatenate the chunks of a `StringTree` into a single `String`. -/
def StringTree.toString : StringTree → String
  | .leaf s => s
  | .node l r => l.toString ++ r.toString

/-- Decode each leaf of a `StringTree` into a `DigitTree`. -/
def StringTree.toDigitTree : StringTree → DigitTree
  | .leaf s => .leaf (digitsOfString s)
  | .node l r => .node l.toDigitTree r.toDigitTree

/-- Pack a single fourth-root difference `i ^ d₁ * star (i ^ d₂)` into a 4-lane base-1024
counter in `ℕ`. -/
def diffPack (d₁ d₂ : ℕ) : ℕ :=
  match (d₁ + 4 - d₂) % 4 with
  | 0 => 1
  | 1 => 1024
  | 2 => 1048576
  | _ => 1073741824

/-- Accumulate packed 4-lane base-1024 counts across two digit lists up to the shorter length. -/
def zipDiffPack : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => diffPack x y + zipDiffPack xs ys

/-- Check `PAF(A, k) + PAF(B, k) = -2` at shift `k` (`0 < k < ℓ`, `2 * ℓ < 1024`) using the
packed 4-lane counter and `List.drop`. -/
def checkShiftPair (k ℓ : ℕ) (da db : List ℕ) : Bool :=
  let acc :=
    zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
      zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db
  let c0 := acc % 1024
  let c1 := (acc / 1024) % 1024
  let c2 := (acc / 1048576) % 1024
  let c3 := acc / 1073741824
  (c0 + 2 == c2) && (c1 == c3)

/-- Check `checkShiftPair k ℓ da db` for `rem` consecutive shifts starting at `k`. -/
def checkShiftsRange : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, k, ℓ, da, db =>
    checkShiftPair k ℓ da db && checkShiftsRange rem (k + 1) ℓ da db

/-- Combine two verified `checkShiftsRange` subintervals `[k, k + r₁)` and `[k + r₁, k + r₁ + r₂)`
into `[k, k + r₁ + r₂)`. -/
theorem checkShiftsRange_add (r₁ r₂ : ℕ) :
    ∀ k ℓ da db,
      checkShiftsRange r₁ k ℓ da db = true →
      checkShiftsRange r₂ (k + r₁) ℓ da db = true →
      checkShiftsRange (r₁ + r₂) k ℓ da db = true := by
  induction r₁ with
  | zero =>
    intro k ℓ da db _ h₂
    simpa using h₂
  | succ r₁ ih =>
    intro k ℓ da db h₁ h₂
    simp only [checkShiftsRange, Bool.and_eq_true] at h₁
    have hadd : r₁ + 1 + r₂ = (r₁ + r₂) + 1 := by omega
    rw [hadd, checkShiftsRange, Bool.and_eq_true]
    refine ⟨h₁.1, ih (k + 1) ℓ da db h₁.2 ?_⟩
    have hk : k + 1 + r₁ = k + (r₁ + 1) := by omega
    rwa [hk]

/-- `digitsOfString` commutes with `StringTree.toString` via `StringTree.toDigitTree.toList`. -/
theorem digitsOfString_toString (st : StringTree) :
    digitsOfString st.toString = st.toDigitTree.toList := by
  induction st with
  | leaf s => rfl
  | node l r ihl ihr =>
    simp only [StringTree.toString, StringTree.toDigitTree, DigitTree.toList,
      digitsOfString_append] at ihl ihr ⊢
    rw [ihl, ihr]

private lemma digitTree_length_toList (t : DigitTree) : t.toList.length = t.length := by
  induction t with
  | leaf ds => rfl
  | node l r ihl ihr => simp [DigitTree.toList, DigitTree.length, List.length_append, ihl, ihr]

private lemma digitTree_allLt4_iff (t : DigitTree) :
    t.allLt4 = true ↔ ∀ d ∈ t.toList, d < 4 := by
  induction t with
  | leaf ds => simp [DigitTree.allLt4, DigitTree.toList, List.all_eq_true]
  | node l r ihl ihr =>
    simp only [DigitTree.allLt4, DigitTree.toList, Bool.and_eq_true, List.mem_append]
    rw [ihl, ihr]
    exact ⟨fun ⟨hl, hr⟩ d hd ↦ hd.elim (hl d) (hr d),
      fun h ↦ ⟨fun d hd ↦ h d (Or.inl hd), fun d hd ↦ h d (Or.inr hd)⟩⟩

private lemma digitTree_allReal_iff (t : DigitTree) :
    t.allReal = true ↔ ∀ d ∈ t.toList, d = 0 ∨ d = 2 := by
  induction t with
  | leaf ds => simp [DigitTree.allReal, DigitTree.toList, List.all_eq_true]
  | node l r ihl ihr =>
    simp only [DigitTree.allReal, DigitTree.toList, Bool.and_eq_true, List.mem_append]
    rw [ihl, ihr]
    exact ⟨fun ⟨hl, hr⟩ d hd ↦ hd.elim (hl d) (hr d),
      fun h ↦ ⟨fun d hd ↦ h d (Or.inl hd), fun d hd ↦ h d (Or.inr hd)⟩⟩

private lemma sumDigitsList_append (l₁ l₂ : List ℕ) :
    sumDigitsList (l₁ ++ l₂) =
      ((sumDigitsList l₁).1 + (sumDigitsList l₂).1,
        (sumDigitsList l₁).2 + (sumDigitsList l₂).2) := by
  induction l₁ with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, sumDigitsList_cons, ih, Prod.mk.injEq]
    omega

private lemma digitTree_sumReIm_eq (t : DigitTree) :
    t.sumReIm = sumDigitsList t.toList := by
  induction t with
  | leaf ds => rfl
  | node l r ihl ihr =>
    simp only [DigitTree.sumReIm, DigitTree.toList, sumDigitsList_append, ihl, ihr]

private lemma altSumDigits_append (l₁ l₂ : List ℕ) :
    altSumDigits (l₁ ++ l₂) = combineAlt (altSumDigits l₁) (altSumDigits l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, altSumDigits, combineAlt, Bool.false_eq_true, ↓reduceIte,
      zero_add, Prod.mk.eta]
  | cons d ds ih =>
    simp only [List.cons_append, altSumDigits, ih]
    rcases altSumDigits ds with ⟨p, e, o⟩
    rcases altSumDigits l₂ with ⟨q, e', o'⟩
    cases p <;> simp [combineAlt] <;> omega

private lemma evenSublist_cons (x : ℕ) (l : List ℕ) :
    evenSublist (x :: l) = x :: evenSublist (l.drop 1) := by
  cases l <;> rfl

private lemma altSumDigits_eq_spec (l : List ℕ) :
    (altSumDigits l).1 = (l.length % 2 == 1) ∧
      (altSumDigits l).2.1 = sumDigitsList (evenSublist l) ∧
      (altSumDigits l).2.2 = sumDigitsList (evenSublist (l.drop 1)) := by
  match l with
  | [] => simp [altSumDigits]
  | [d] => simp [altSumDigits]
  | d₁ :: d₂ :: ds =>
    have ih := altSumDigits_eq_spec ds
    have hmod : (ds.length + 1 + 1) % 2 = ds.length % 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [altSumDigits, Bool.not_not, hmod, ih.1]
    · simp [altSumDigits, ih.2.1]
    · simp only [altSumDigits, List.drop_one, List.tail_cons, evenSublist_cons,
        sumDigitsList_cons, ih.2.2]

private lemma digitTree_altSum_eq (t : DigitTree) :
    t.altSum = altSumDigits t.toList := by
  induction t with
  | leaf ds => rfl
  | node l r ihl ihr =>
    simp only [DigitTree.altSum, DigitTree.toList, altSumDigits_append, ihl, ihr]

private lemma diffPack_eq_counts (d₁ d₂ : ℕ) (h₁ : d₁ < 4) (h₂ : d₂ < 4) :
    ∃ c0 c1 c2 c3 : ℕ,
      c0 + c1 + c2 + c3 = 1 ∧
        diffPack d₁ d₂ = c0 + 1024 * c1 + 1048576 * c2 + 1073741824 * c3 ∧
        diffMulPair d₁ d₂ = ((c0 : ℤ) - c2, (c1 : ℤ) - c3) := by
  interval_cases d₁ <;> interval_cases d₂ <;> first
    | exact ⟨1, 0, 0, 0, rfl, rfl, rfl⟩
    | exact ⟨0, 1, 0, 0, rfl, rfl, rfl⟩
    | exact ⟨0, 0, 1, 0, rfl, rfl, rfl⟩
    | exact ⟨0, 0, 0, 1, rfl, rfl, rfl⟩

private lemma zipDiffPack_spec :
    ∀ (l₁ l₂ : List ℕ),
      (∀ d ∈ l₁, d < 4) → (∀ d ∈ l₂, d < 4) →
      ∃ c0 c1 c2 c3 : ℕ,
        c0 + c1 + c2 + c3 = min l₁.length l₂.length ∧
          zipDiffPack l₁ l₂ = c0 + 1024 * c1 + 1048576 * c2 + 1073741824 * c3 ∧
          zipDiffSum l₁ l₂ = ((c0 : ℤ) - c2, (c1 : ℤ) - c3)
  | [], _, _, _ => ⟨0, 0, 0, 0, by simp, rfl, rfl⟩
  | _ :: _, [], _, _ => ⟨0, 0, 0, 0, by simp, rfl, rfl⟩
  | x :: xs, y :: ys, h₁, h₂ => by
    have hx : x < 4 := h₁ x (by simp)
    have hy : y < 4 := h₂ y (by simp)
    have hxs : ∀ d ∈ xs, d < 4 := fun d hd ↦ h₁ d (by simp [hd])
    have hys : ∀ d ∈ ys, d < 4 := fun d hd ↦ h₂ d (by simp [hd])
    obtain ⟨a0, a1, a2, a3, hsum_a, hpack_a, hdiff_a⟩ := diffPack_eq_counts x y hx hy
    obtain ⟨b0, b1, b2, b3, hsum_b, hpack_b, hdiff_b⟩ := zipDiffPack_spec xs ys hxs hys
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_min_add_right]; omega
    · simp only [zipDiffPack, hpack_a, hpack_b]; ring
    · simp only [zipDiffSum_cons_cons, hdiff_a, hdiff_b, Prod.mk.injEq]
      push_cast; exact ⟨by ring, by ring⟩

private lemma getD_eq_getElem_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma diffMulPair_eq' {d₁ d₂ : ℕ} (h₁ : d₁ < 4) (h₂ : d₂ < 4) :
    diffMulPair d₁ d₂ =
      ((quatOfDigitNat d₁ * star (quatOfDigitNat d₂)).re,
        (quatOfDigitNat d₁ * star (quatOfDigitNat d₂)).im) := by
  interval_cases d₁ <;> interval_cases d₂ <;> decide

private lemma zipDiffSum_eq_sum_range_min :
    ∀ (a b : List ℕ),
      (∀ d ∈ a, d < 4) → (∀ d ∈ b, d < 4) →
      zipDiffSum a b =
        (∑ i ∈ Finset.range (min a.length b.length),
            (quatOfDigitNat (a.getD i 0) * star (quatOfDigitNat (b.getD i 0))).re,
          ∑ i ∈ Finset.range (min a.length b.length),
            (quatOfDigitNat (a.getD i 0) * star (quatOfDigitNat (b.getD i 0))).im)
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | x :: xs, y :: ys, hda, hdb => by
    have hx : x < 4 := hda x (by simp)
    have hy : y < 4 := hdb y (by simp)
    have hdxs : ∀ d ∈ xs, d < 4 := fun d hd ↦ hda d (by simp [hd])
    have hdys : ∀ d ∈ ys, d < 4 := fun d hd ↦ hdb d (by simp [hd])
    rw [zipDiffSum_cons_cons, zipDiffSum_eq_sum_range_min xs ys hdxs hdys, diffMulPair_eq' hx hy,
      List.length_cons, List.length_cons, Nat.add_min_add_right,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]
    exact ⟨add_comm _ _, add_comm _ _⟩

private lemma sum_zipDiffSum_drop_eq_paf {ℓ k : ℕ} [NeZero ℓ] (hk1 : 1 ≤ k) (hk2 : k < ℓ)
    {l : List ℕ} (hlen : l.length = ℓ) (hall : ∀ d ∈ l, d < 4) :
    ((zipDiffSum l (l.drop k)).1 + (zipDiffSum (l.drop (ℓ - k)) l).1,
      (zipDiffSum l (l.drop k)).2 + (zipDiffSum (l.drop (ℓ - k)) l).2) =
      ((Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
          (k : ZMod ℓ)).re,
        (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
          (k : ZMod ℓ)).im) := by
  have drop_mem : ∀ {m : ℕ} {l' : List ℕ}, (∀ d ∈ l', d < 4) → ∀ d ∈ l'.drop m, d < 4 :=
    fun hl' d hd ↦ hl' d (List.mem_of_mem_drop hd)
  have hlen1 : (l.drop k).length = ℓ - k := by simp [hlen]
  have hlen2 : (l.drop (ℓ - k)).length = k := by simp [hlen]; omega
  have hmin1 : min l.length (l.drop k).length = ℓ - k := by rw [hlen, hlen1]; omega
  have hmin2 : min (l.drop (ℓ - k)).length l.length = k := by rw [hlen, hlen2]; omega
  have hz1 := zipDiffSum_eq_sum_range_min l (l.drop k) hall (drop_mem hall)
  have hz2 := zipDiffSum_eq_sum_range_min (l.drop (ℓ - k)) l (drop_mem hall) hall
  rw [hmin1] at hz1
  rw [hmin2] at hz2
  have hterm1 : ∀ i ∈ Finset.range (ℓ - k),
      quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat ((l.drop k).getD i 0)) =
        quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat (l.getD ((i + k) % ℓ) 0)) := by
    intro i hi
    have hilt : i < ℓ - k := Finset.mem_range.mp hi
    have hlt_drop : i < (l.drop k).length := by rw [hlen1]; exact hilt
    have hlt_ik : i + k < l.length := by rw [hlen]; omega
    have hki : k + i = i + k := add_comm k i
    rw [getD_eq_getElem_lt hlt_drop, List.getElem_drop, Nat.mod_eq_of_lt (by omega),
      getD_eq_getElem_lt hlt_ik]
    simp only [hki]
  have hterm2 : ∀ t ∈ Finset.range k,
      quatOfDigitNat ((l.drop (ℓ - k)).getD t 0) * star (quatOfDigitNat (l.getD t 0)) =
        quatOfDigitNat (l.getD (ℓ - k + t) 0) *
          star (quatOfDigitNat (l.getD ((ℓ - k + t + k) % ℓ) 0)) := by
    intro t ht
    have htlt : t < k := Finset.mem_range.mp ht
    have hlt_drop : t < (l.drop (ℓ - k)).length := by rw [hlen2]; exact htlt
    have hlt_lkt : ℓ - k + t < l.length := by rw [hlen]; omega
    have hmod : (ℓ - k + t + k) % ℓ = t := by
      rw [show ℓ - k + t + k = ℓ + t from by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, getD_eq_getElem_lt hlt_drop, List.getElem_drop, getD_eq_getElem_lt hlt_lkt]
  have hpaf :
      (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
          (k : ZMod ℓ)) =
        ∑ i ∈ Finset.range ℓ,
          quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat (l.getD ((i + k) % ℓ) 0)) := by
    rw [Function.periodicAutocorr_apply]
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun x _ y _ h ↦ by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h])
      (fun i hi ↦ ⟨(i : ZMod ℓ), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
      fun x _ ↦ by simp [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hsplit_sum :
      (∑ i ∈ Finset.range ℓ,
          quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat (l.getD ((i + k) % ℓ) 0))) =
        (∑ i ∈ Finset.range (ℓ - k),
            quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat (l.getD ((i + k) % ℓ) 0))) +
          ∑ t ∈ Finset.range k,
            quatOfDigitNat (l.getD (ℓ - k + t) 0) *
              star (quatOfDigitNat (l.getD ((ℓ - k + t + k) % ℓ) 0)) := by
    have hsum_len : (ℓ - k) + k = ℓ := by omega
    conv_lhs => arg 1; rw [← hsum_len]
    rw [Finset.sum_range_add]
  have hz1_re := congrArg Prod.fst hz1
  have hz1_im := congrArg Prod.snd hz1
  have hz2_re := congrArg Prod.fst hz2
  have hz2_im := congrArg Prod.snd hz2
  have hpaf_re : (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
      (k : ZMod ℓ)).re =
      (∑ i ∈ Finset.range (ℓ - k),
        (quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat ((l.drop k).getD i 0))).re) +
      (∑ t ∈ Finset.range k,
        (quatOfDigitNat ((l.drop (ℓ - k)).getD t 0) * star (quatOfDigitNat (l.getD t 0))).re) := by
    rw [hpaf, hsplit_sum, Zsqrtd.re_add]
    let reHom : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩
    change reHom _ + reHom _ = _
    rw [map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ congrArg Zsqrtd.re (hterm1 i hi).symm
    · exact Finset.sum_congr rfl fun t ht ↦ congrArg Zsqrtd.re (hterm2 t ht).symm
  have hpaf_im : (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
      (k : ZMod ℓ)).im =
      (∑ i ∈ Finset.range (ℓ - k),
        (quatOfDigitNat (l.getD i 0) * star (quatOfDigitNat ((l.drop k).getD i 0))).im) +
      (∑ t ∈ Finset.range k,
        (quatOfDigitNat ((l.drop (ℓ - k)).getD t 0) * star (quatOfDigitNat (l.getD t 0))).im) := by
    rw [hpaf, hsplit_sum, Zsqrtd.im_add]
    let imHom : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩
    change imHom _ + imHom _ = _
    rw [map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ congrArg Zsqrtd.im (hterm1 i hi).symm
    · exact Finset.sum_congr rfl fun t ht ↦ congrArg Zsqrtd.im (hterm2 t ht).symm
  rw [hz1_re, hz2_re, hz1_im, hz2_im, hpaf_re, hpaf_im]

private lemma unpack_four_lanes_gen {B C0 C1 C2 C3 : ℕ}
    (h0 : C0 < B) (h1 : C1 < B) (h2 : C2 < B) :
    (C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3) % B = C0 ∧
      ((C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3) / B) % B = C1 ∧
      ((C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3) / B ^ 2) % B = C2 ∧
      (C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3) / B ^ 3 = C3 := by
  have hB : 0 < B := Nat.zero_lt_of_lt h0
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have hlt1 : C0 + B * C1 < B ^ 2 := by nlinarith
  have hlt2 : C0 + B * C1 + B ^ 2 * C2 < B ^ 3 := by nlinarith
  have heq0 : C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3 =
      C0 + B * (C1 + B * (C2 + B * C3)) := by ring
  have heq2 : C0 + B * C1 + B ^ 2 * C2 + B ^ 3 * C3 =
      (C0 + B * C1) + B ^ 2 * (C2 + B * C3) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [heq0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [heq2, Nat.add_mul_div_left _ _ hB2, Nat.div_eq_of_lt hlt1, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [Nat.add_mul_div_left _ _ hB3, Nat.div_eq_of_lt hlt2, zero_add]

private lemma checkShiftPair_sound {k ℓ : ℕ} [NeZero ℓ] (hk1 : 1 ≤ k) (hk2 : k < ℓ)
    (hbound : 2 * ℓ < 1024) {da db : List ℕ}
    (hlenA : da.length = ℓ) (hlenB : db.length = ℓ)
    (hallA : ∀ d ∈ da, d < 4) (hallB : ∀ d ∈ db, d < 4)
    (hchk : checkShiftPair k ℓ da db = true) :
    Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (da.getD j.val 0)) (k : ZMod ℓ) +
      Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (db.getD j.val 0))
        (k : ZMod ℓ) = -2 := by
  have hallA_drop : ∀ {m : ℕ}, ∀ d ∈ da.drop m, d < 4 :=
    fun d hd ↦ hallA d (List.mem_of_mem_drop hd)
  have hallB_drop : ∀ {m : ℕ}, ∀ d ∈ db.drop m, d < 4 :=
    fun d hd ↦ hallB d (List.mem_of_mem_drop hd)
  obtain ⟨a0, a1, a2, a3, ha_sum, ha_pack, ha_diff⟩ :=
    zipDiffPack_spec da (da.drop k) hallA hallA_drop
  obtain ⟨b0, b1, b2, b3, hb_sum, hb_pack, hb_diff⟩ :=
    zipDiffPack_spec (da.drop (ℓ - k)) da hallA_drop hallA
  obtain ⟨c0, c1, c2, c3, hc_sum, hc_pack, hc_diff⟩ :=
    zipDiffPack_spec db (db.drop k) hallB hallB_drop
  obtain ⟨d0, d1, d2, d3, hd_sum, hd_pack, hd_diff⟩ :=
    zipDiffPack_spec (db.drop (ℓ - k)) db hallB_drop hallB
  have hm1 : min da.length (da.drop k).length = ℓ - k := by simp [hlenA]
  have hm2 : min (da.drop (ℓ - k)).length da.length = k := by simp [hlenA]; omega
  have hm3 : min db.length (db.drop k).length = ℓ - k := by simp [hlenB]
  have hm4 : min (db.drop (ℓ - k)).length db.length = k := by simp [hlenB]; omega
  have hCsum : a0 + b0 + c0 + d0 + (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) +
      (a3 + b3 + c3 + d3) = 2 * ℓ := by
    rw [hm1] at ha_sum; rw [hm2] at hb_sum; rw [hm3] at hc_sum; rw [hm4] at hd_sum
    linarith [Nat.sub_add_cancel (le_of_lt hk2)]
  have hC0 : a0 + b0 + c0 + d0 < 1024 := by linarith
  have hC1 : a1 + b1 + c1 + d1 < 1024 := by linarith
  have hC2 : a2 + b2 + c2 + d2 < 1024 := by linarith
  have hacc :
      zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
          zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db =
        (a0 + b0 + c0 + d0) + 1024 * (a1 + b1 + c1 + d1) +
          1024 ^ 2 * (a2 + b2 + c2 + d2) + 1024 ^ 3 * (a3 + b3 + c3 + d3) := by
    rw [ha_pack, hb_pack, hc_pack, hd_pack]
    norm_num only
    ring
  obtain ⟨he0, he1, he2, he3⟩ :=
    unpack_four_lanes_gen (B := 1024) (C3 := a3 + b3 + c3 + d3) hC0 hC1 hC2
  have h1024_2 : (1024 : ℕ) ^ 2 = 1048576 := by norm_num
  have h1024_3 : (1024 : ℕ) ^ 3 = 1073741824 := by norm_num
  rw [h1024_2, h1024_3] at he0 he1 he2 he3
  simp only [checkShiftPair, Bool.and_eq_true, beq_iff_eq] at hchk
  have hchk02 :
      (zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
        zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db) % 1024 + 2 =
      ((zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
        zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db) / 1048576) % 1024 :=
    hchk.1
  have hchk13 :
      ((zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
        zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db) / 1024) % 1024 =
      (zipDiffPack da (da.drop k) + zipDiffPack (da.drop (ℓ - k)) da +
        zipDiffPack db (db.drop k) + zipDiffPack (db.drop (ℓ - k)) db) / 1073741824 :=
    hchk.2
  rw [hacc, h1024_2, h1024_3, he0, he2] at hchk02
  rw [hacc, h1024_2, h1024_3, he1, he3] at hchk13
  have hpafA := sum_zipDiffSum_drop_eq_paf hk1 hk2 hlenA hallA
  have hpafB := sum_zipDiffSum_drop_eq_paf hk1 hk2 hlenB hallB
  have hreA := congrArg Prod.fst hpafA
  have himA := congrArg Prod.snd hpafA
  have hreB := congrArg Prod.fst hpafB
  have himB := congrArg Prod.snd hpafB
  have ha1 := congrArg Prod.fst ha_diff
  have ha2 := congrArg Prod.snd ha_diff
  have hb1 := congrArg Prod.fst hb_diff
  have hb2 := congrArg Prod.snd hb_diff
  have hc1 := congrArg Prod.fst hc_diff
  have hc2 := congrArg Prod.snd hc_diff
  have hd1 := congrArg Prod.fst hd_diff
  have hd2 := congrArg Prod.snd hd_diff
  have hchk02Z : ((a0 + b0 + c0 + d0 : ℕ) : ℤ) + 2 = ((a2 + b2 + c2 + d2 : ℕ) : ℤ) := by
    exact_mod_cast hchk02
  have hchk13Z : ((a1 + b1 + c1 + d1 : ℕ) : ℤ) = ((a3 + b3 + c3 + d3 : ℕ) : ℤ) := by
    exact_mod_cast hchk13
  push_cast at hchk02Z hchk13Z
  dsimp only at hreA himA hreB himB ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2
  ext
  · rw [Zsqrtd.re_add, ← hreA, ← hreB, ha1, hb1, hc1, hd1,
      show (-2 : GaussianInt).re = (-2 : ℤ) from rfl]
    linarith
  · rw [Zsqrtd.im_add, ← himA, ← himB, ha2, hb2, hc2, hd2,
      show (-2 : GaussianInt).im = (0 : ℤ) from rfl]
    linarith

private lemma checkShiftsRange_sound (rem : ℕ) :
    ∀ (k ℓ : ℕ) [NeZero ℓ],
      1 ≤ k → k + rem ≤ ℓ → 2 * ℓ < 1024 →
      ∀ {da db : List ℕ},
        da.length = ℓ → db.length = ℓ →
        (∀ d ∈ da, d < 4) → (∀ d ∈ db, d < 4) →
        checkShiftsRange rem k ℓ da db = true →
        ∀ m : ℕ, k ≤ m → m < k + rem →
          Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (da.getD j.val 0))
              (m : ZMod ℓ) +
            Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (db.getD j.val 0))
              (m : ZMod ℓ) = -2 := by
  induction rem with
  | zero =>
    intro k ℓ _ _ _ _ da db _ _ _ _ _ m hm1 hm2
    omega
  | succ rem ih =>
    intro k ℓ _ hk1 hkle hbound da db hlenA hlenB hallA hallB hchk m hm1 hm2
    simp only [checkShiftsRange, Bool.and_eq_true] at hchk
    by_cases hmk : m = k
    · subst hmk
      exact checkShiftPair_sound hk1 (by omega) hbound hlenA hlenB hallA hallB hchk.1
    · exact ih (k + 1) ℓ (by omega) (by omega) hbound hlenA hlenB hallA hallB hchk.2 m
        (by omega) (by omega)

private lemma paf_add_neg_eq_neg_two {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    {k : ZMod ℓ} (h : Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2) :
    Function.periodicAutocorr A (-k) + Function.periodicAutocorr B (-k) = -2 := by
  rw [Function.periodicAutocorr_neg, Function.periodicAutocorr_neg, ← star_add, h]
  decide

private lemma quatOfDigitNat_mem_unitary' {d : ℕ} (hd : d < 4) :
    quatOfDigitNat d ∈ unitary GaussianInt := by
  interval_cases d <;> rw [GaussianInt.mem_unitary_iff] <;> decide

/-- Soundness of `checkShiftsRange (ℓ / 2) 1 ℓ` on `StringTree` inputs (`2 ≤ ℓ`, `2 * ℓ < 1024`)
for establishing `ZMod.IsQuaternaryLegendrePair (seqOfDigits ℓ stA.toString)
(seqOfDigits ℓ stB.toString)`. -/
theorem isQuaternaryLegendrePair_of_stringTree {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (hbound : 2 * ℓ < 1024) (stA stB : StringTree)
    (hlenA : stA.toDigitTree.length = ℓ) (hlenB : stB.toDigitTree.length = ℓ)
    (hallA : stA.toDigitTree.allLt4 = true) (hallB : stB.toDigitTree.allLt4 = true)
    (hshifts : checkShiftsRange (ℓ / 2) 1 ℓ
      stA.toDigitTree.toList stB.toDigitTree.toList = true) :
    ZMod.IsQuaternaryLegendrePair (seqOfDigits ℓ stA.toString) (seqOfDigits ℓ stB.toString) := by
  have hda_len : (digitsOfString stA.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlenA]
  have hdb_len : (digitsOfString stB.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlenB]
  have hda_lt : ∀ d ∈ stA.toDigitTree.toList, d < 4 := (digitTree_allLt4_iff _).mp hallA
  have hdb_lt : ∀ d ∈ stB.toDigitTree.toList, d < 4 := (digitTree_allLt4_iff _).mp hallB
  have hda_idx : ∀ i < ℓ, (digitsOfString stA.toString).getD i 0 < 4 := fun i hi ↦ by
    rw [digitsOfString_toString,
      getD_eq_getElem_lt (by rw [digitTree_length_toList, hlenA]; exact hi)]
    exact hda_lt _ (List.getElem_mem _)
  have hdb_idx : ∀ i < ℓ, (digitsOfString stB.toString).getD i 0 < 4 := fun i hi ↦ by
    rw [digitsOfString_toString,
      getD_eq_getElem_lt (by rw [digitTree_length_toList, hlenB]; exact hi)]
    exact hdb_lt _ (List.getElem_mem _)
  rw [ZMod.isQuaternaryLegendrePair_iff]
  refine ⟨fun j ↦ quatOfDigitNat_mem_unitary' (hda_idx j.val j.val_lt),
    fun j ↦ quatOfDigitNat_mem_unitary' (hdb_idx j.val j.val_lt), fun k hk ↦ ?_⟩
  have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero fun hv ↦ hk ((ZMod.val_eq_zero k).mp hv)
  have hklt : k.val < ℓ := k.val_lt
  have hhalf := checkShiftsRange_sound (ℓ / 2) 1 ℓ (by omega) (by omega) hbound
    (digitTree_length_toList _ |>.trans hlenA)
    (digitTree_length_toList _ |>.trans hlenB)
    hda_lt hdb_lt hshifts
  simp_rw [seqOfDigits_def, digitsOfString_toString]
  by_cases hkle : k.val ≤ ℓ / 2
  · have hres := hhalf k.val hkpos (by omega)
    simpa only [ZMod.natCast_zmod_val] using hres
  · have hneg_val : (-k).val = ℓ - k.val := by simp [ZMod.neg_val, hk]
    have hneg_ge : 1 ≤ (-k).val := by rw [hneg_val]; omega
    have hneg_lt : (-k).val < 1 + ℓ / 2 := by rw [hneg_val]; omega
    have hres := hhalf (-k).val hneg_ge hneg_lt
    have hneg_cast : (((-k).val : ℕ) : ZMod ℓ) = -k := ZMod.natCast_zmod_val (-k)
    rw [hneg_cast] at hres
    simpa only [neg_neg] using paf_add_neg_eq_neg_two hres

/-- Exact Gaussian-integer total sum of `seqOfDigits ℓ st.toString` via `st.toDigitTree.sumReIm`. -/
theorem sum_seqOfDigits_of_stringTree {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) :
    (∑ j : ZMod ℓ, seqOfDigits ℓ st.toString j) =
      ⟨st.toDigitTree.sumReIm.1, st.toDigitTree.sumReIm.2⟩ := by
  have hlen' : (digitsOfString st.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlen]
  rw [sum_seqOfDigits_eq hlen', digitsOfString_toString, digitTree_sumReIm_eq]

/-- Exact Gaussian-integer even-index sum `ZMod.evenIndexSum m (seqOfDigits (2 * m) st.toString)`
via `st.toDigitTree.altSum`. -/
theorem evenIndexSum_seqOfDigits_of_stringTree {m : ℕ} (st : StringTree)
    (hlen : st.toDigitTree.length = 2 * m) :
    ZMod.evenIndexSum m (seqOfDigits (2 * m) st.toString) =
      ⟨st.toDigitTree.altSum.2.1.1, st.toDigitTree.altSum.2.1.2⟩ := by
  have hlen' : (digitsOfString st.toString).length = 2 * m := by
    rw [digitsOfString_toString, digitTree_length_toList, hlen]
  rw [evenIndexSum_seqOfDigits_eq hlen', digitsOfString_toString, digitTree_altSum_eq,
    (altSumDigits_eq_spec _).2.1]

/-- Realness (`1` or `-1`) of `seqOfDigits ℓ st.toString` via `st.toDigitTree.allReal`. -/
theorem seqOfDigits_real_of_stringTree {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) (hreal : st.toDigitTree.allReal = true) (j : ZMod ℓ) :
    seqOfDigits ℓ st.toString j = 1 ∨ seqOfDigits ℓ st.toString j = -1 := by
  have hlen' : (digitsOfString st.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlen]
  have hreal' : checkRealDigits st.toString = true := by
    simp only [checkRealDigits_def, digitsOfString_toString, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq]
    exact fun d hd ↦ (digitTree_allReal_iff st.toDigitTree).mp hreal d hd
  exact seqOfDigits_real_of_checkRealDigits hlen' hreal' j

/-- Reflection-invariance (`Function.Even`) of both inverse Gray rows of
`seqOfDigits ℓ st.toString` from `checkEvenDigitsList st.toDigitTree.toList = true`. -/
theorem even_grayRows_of_stringTree {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) (hall : st.toDigitTree.allLt4 = true)
    (hrev : checkEvenDigitsList st.toDigitTree.toList = true) :
    Function.Even (ZMod.grayRowPos (seqOfDigits ℓ st.toString)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ st.toString)) := by
  have hlen' : (digitsOfString st.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlen]
  have hall' : ∀ i < ℓ, (digitsOfString st.toString).getD i 0 < 4 := fun i hi ↦ by
    rw [digitsOfString_toString,
      getD_eq_getElem_lt (by rw [digitTree_length_toList, hlen]; exact hi)]
    exact (digitTree_allLt4_iff _).mp hall _ (List.getElem_mem _)
  rw [← digitsOfString_toString] at hrev
  exact even_grayRows_of_checkEvenDigits hlen' hall' hrev

/-- Non-reflection-invariance (`¬ (Function.Even grayRowPos ∧ Function.Even grayRowNeg)`) of
`seqOfDigits ℓ st.toString` from `checkEvenDigitsList st.toDigitTree.toList = false`. -/
theorem not_even_grayRows_of_stringTree {ℓ : ℕ} [NeZero ℓ] (st : StringTree)
    (hlen : st.toDigitTree.length = ℓ) (hall : st.toDigitTree.allLt4 = true)
    (hrev : checkEvenDigitsList st.toDigitTree.toList = false) :
    ¬ (Function.Even (ZMod.grayRowPos (seqOfDigits ℓ st.toString)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ st.toString))) := by
  have hlen' : (digitsOfString st.toString).length = ℓ := by
    rw [digitsOfString_toString, digitTree_length_toList, hlen]
  have hall' : ∀ i < ℓ, (digitsOfString st.toString).getD i 0 < 4 := fun i hi ↦ by
    rw [digitsOfString_toString,
      getD_eq_getElem_lt (by rw [digitTree_length_toList, hlen]; exact hi)]
    exact (digitTree_allLt4_iff _).mp hall _ (List.getElem_mem _)
  rw [← digitsOfString_toString] at hrev
  exact not_even_grayRows_of_checkEvenDigits_eq_false hlen' hall' hrev

end Papers.arxiv_2609_04589
