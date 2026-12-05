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

public import PaperLib.Combinatorics.LegendrePair.Quaternary

/-!
# Digit Decoding and Verified Kernel Arithmetic for Quaternary Legendre Pairs

Core digit-string decoding definitions and verified `List`-based cyclic autocorrelation, sum,
even-index sum, and reflection-symmetry decision procedures on `ZMod ℓ → GaussianInt` for
Nikita Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80*
(`arXiv:2609.04589`).

## Main declarations

* `Papers.arxiv_2609_04589.digitOfChar`, `Papers.arxiv_2609_04589.decodeQuatDigit`,
  `Papers.arxiv_2609_04589.seqOfDigits`
* `Papers.arxiv_2609_04589.isQuaternaryLegendrePair_of_checkQLPChars`,
  `Papers.arxiv_2609_04589.checkQLPChars_bounds`
* `Papers.arxiv_2609_04589.sum_seqOfDigits_eq`
* `Papers.arxiv_2609_04589.evenIndexSum_seqOfDigits_eq`
* `Papers.arxiv_2609_04589.even_grayRows_of_checkEvenDigits`
* `Papers.arxiv_2609_04589.not_even_grayRows_of_checkEvenDigits_eq_false`
* `Papers.arxiv_2609_04589.checkRealDigits`,
  `Papers.arxiv_2609_04589.seqOfDigits_real_of_checkRealDigits`

## Source correspondence

* `main.tex`:
  - Digit encoding `0, 1, 2, 3 ↦ 1, i, -1, -i`: `digitOfChar`, `decodeQuatDigit`, `seqOfDigits`.
  - Exact Gaussian-integer verification of `\eqref{eq:qlp}` and `\eqref{eq:normalization}`:
    `isQuaternaryLegendrePair_of_checkQLPChars`, `sum_seqOfDigits_eq`,
    `evenIndexSum_seqOfDigits_eq`.
  - Literal reflection invariance (`x_j = x_{-j}`) of Gray rows:
    `even_grayRows_of_checkEvenDigits`, `not_even_grayRows_of_checkEvenDigits_eq_false`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2609_04589

/-- Map ASCII digit characters `'0'`, `'1'`, `'2'`, `'3'` to `0, 1, 2, 3` (and `4` otherwise). -/
def digitOfChar (c : Char) : ℕ :=
  match c with
  | '0' => 0
  | '1' => 1
  | '2' => 2
  | '3' => 3
  | _ => 4

/-- Decode a base-4 digit `d ∈ {0, 1, 2, 3}` as a fourth root of unity `i ^ d` in `GaussianInt`. -/
def quatOfDigitNat (d : ℕ) : GaussianInt :=
  match d with
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | 3 => ⟨0, -1⟩
  | _ => 1

/-- Decode an ASCII digit character `'0'`, `'1'`, `'2'`, `'3'` as `1, i, -1, -i` in
`GaussianInt`. -/
def decodeQuatDigit (c : Char) : GaussianInt :=
  quatOfDigitNat (digitOfChar c)

/-- Convert a digit string `s` into a `List ℕ` of base-4 digits. -/
def digitsOfString (s : String) : List ℕ :=
  s.toList.map digitOfChar

theorem digitsOfString_def (s : String) :
    digitsOfString s = s.toList.map digitOfChar := rfl

theorem digitsOfString_append (s₁ s₂ : String) :
    digitsOfString (s₁ ++ s₂) = digitsOfString s₁ ++ digitsOfString s₂ := by
  simp only [digitsOfString, String.toList_append, List.map_append]

/-- Decode a digit string `s` into a sequence `ZMod ℓ → GaussianInt` indexed by `j.val`. -/
def seqOfDigits (ℓ : ℕ) (s : String) (j : ZMod ℓ) : GaussianInt :=
  quatOfDigitNat ((digitsOfString s).getD j.val 0)

theorem seqOfDigits_def (ℓ : ℕ) (s : String) :
    seqOfDigits ℓ s = fun j ↦ quatOfDigitNat ((digitsOfString s).getD j.val 0) := rfl

@[simp, grind =]
theorem seqOfDigits_apply (ℓ : ℕ) (s : String) (j : ZMod ℓ) :
    seqOfDigits ℓ s j = quatOfDigitNat ((digitsOfString s).getD j.val 0) := rfl

/-- Single left cyclic shift of a list. -/
def rotateOnce : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs ++ [x]

/-- Real and imaginary parts of `i ^ d₁ * star (i ^ d₂)` for `d₁, d₂ ∈ {0, 1, 2, 3}`. -/
def diffMulPair (d₁ d₂ : ℕ) : ℤ × ℤ :=
  match (d₁ + 4 - d₂) % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- Accumulate the Hermitian inner product of two digit lists of equal length in `ℤ × ℤ`. -/
def zipDiffSum : List ℕ → List ℕ → ℤ × ℤ
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | x :: xs, y :: ys =>
    let p := diffMulPair x y
    let q := zipDiffSum xs ys
    (p.1 + q.1, p.2 + q.2)

@[simp]
theorem zipDiffSum_nil_left (l : List ℕ) : zipDiffSum [] l = (0, 0) := rfl

@[simp]
theorem zipDiffSum_nil_right (l : List ℕ) : zipDiffSum l [] = (0, 0) := by
  cases l <;> rfl

@[simp]
theorem zipDiffSum_cons_cons (x y : ℕ) (xs ys : List ℕ) :
    zipDiffSum (x :: xs) (y :: ys) =
      ((diffMulPair x y).1 + (zipDiffSum xs ys).1,
        (diffMulPair x y).2 + (zipDiffSum xs ys).2) := rfl

/-- Check `PAF(A, k) + PAF(B, k) = -2` across `rem` consecutive nonzero shifts starting at
`rotA`, `rotB`. -/
def checkShiftsLoop : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, da, rotA, db, rotB =>
    let rotA' := rotateOnce rotA
    let rotB' := rotateOnce rotB
    let pA := zipDiffSum da rotA'
    let pB := zipDiffSum db rotB'
    (pA.1 + pB.1 == -2) && (pA.2 + pB.2 == 0) &&
      checkShiftsLoop rem da rotA' db rotB'

/-- Executable Boolean verifier checking that two digit strings `sA, sB` form a quaternary
Legendre pair of length `ℓ`. -/
def checkQLPChars (ℓ : ℕ) (sA sB : String) : Bool :=
  let da := digitsOfString sA
  let db := digitsOfString sB
  (0 < ℓ) && (da.length == ℓ) && (db.length == ℓ) &&
    da.all (· < 4) && db.all (· < 4) &&
    checkShiftsLoop (ℓ - 1) da da db db

/-- Accumulate the Gaussian-integer sum of a list of base-4 digits as a pair `(re, im) : ℤ × ℤ`. -/
def sumDigitsList : List ℕ → ℤ × ℤ
  | [] => (0, 0)
  | d :: ds =>
    let z := quatOfDigitNat d
    let q := sumDigitsList ds
    (z.re + q.1, z.im + q.2)

@[simp]
theorem sumDigitsList_nil : sumDigitsList [] = (0, 0) := rfl

@[simp]
theorem sumDigitsList_cons (d : ℕ) (ds : List ℕ) :
    sumDigitsList (d :: ds) =
      ((quatOfDigitNat d).re + (sumDigitsList ds).1,
        (quatOfDigitNat d).im + (sumDigitsList ds).2) := rfl

/-- Extract the even-indexed entries `[d₀, d₂, d₄, ...]` of a list. -/
def evenSublist : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenSublist xs

@[simp]
theorem evenSublist_nil : evenSublist [] = [] := rfl

@[simp]
theorem evenSublist_singleton (x : ℕ) : evenSublist [x] = [x] := rfl

@[simp]
theorem evenSublist_cons_cons (x y : ℕ) (xs : List ℕ) :
    evenSublist (x :: y :: xs) = x :: evenSublist xs := rfl

/-- Executable Boolean check that a digit list of length `ℓ` is symmetric under `j ↦ -j mod ℓ`. -/
def checkEvenDigitsList : List ℕ → Bool
  | [] => true
  | _ :: xs => xs == xs.reverse

private def reHom : GaussianInt →+ ℤ :=
  ⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩

private def imHom : GaussianInt →+ ℤ :=
  ⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩

private lemma getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma quatOfDigitNat_mem_unitary {d : ℕ} (hd : d < 4) :
    quatOfDigitNat d ∈ unitary GaussianInt := by
  interval_cases d <;> rw [GaussianInt.mem_unitary_iff] <;> decide

private lemma diffMulPair_eq {d₁ d₂ : ℕ} (h₁ : d₁ < 4) (h₂ : d₂ < 4) :
    diffMulPair d₁ d₂ =
      ((quatOfDigitNat d₁ * star (quatOfDigitNat d₂)).re,
        (quatOfDigitNat d₁ * star (quatOfDigitNat d₂)).im) := by
  interval_cases d₁ <;> interval_cases d₂ <;> decide

private lemma rotateOnce_length (l : List ℕ) : (rotateOnce l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs => simp [rotateOnce]

private lemma rotateOnce_iterate_length (k : ℕ) (l : List ℕ) :
    (rotateOnce^[k] l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, rotateOnce_length]

private lemma getD_rotateOnce {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    (rotateOnce l).getD j 0 = l.getD ((j + 1) % l.length) 0 := by
  cases l with
  | nil => simp at hj
  | cons x xs =>
    simp only [rotateOnce, List.length_cons] at hj ⊢
    by_cases hjlt : j < xs.length
    · have hmod : (j + 1) % (xs.length + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt,
        ← List.getD_eq_getElem?_getD]
    · have hjeq : j = xs.length := by omega
      subst hjeq
      have hmod : (xs.length + 1) % (xs.length + 1) = 0 := Nat.mod_self _
      rw [hmod, List.getD_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_refl _)]
      simp

private lemma getD_rotateOnce_iterate (k : ℕ) {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    (rotateOnce^[k] l).getD j 0 = l.getD ((j + k) % l.length) 0 := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    have hlen : (rotateOnce^[k] l).length = l.length := rotateOnce_iterate_length k l
    have hlt : j < (rotateOnce^[k] l).length := hlen.symm ▸ hj
    have hmodlt : (j + 1) % (rotateOnce^[k] l).length < l.length := by
      rw [hlen]; exact Nat.mod_lt _ (by omega)
    rw [Function.iterate_succ_apply', getD_rotateOnce hlt, ih hmodlt, hlen,
      Nat.mod_add_mod, ← Nat.add_assoc, Nat.add_right_comm j 1 k]

private lemma sum_zmod_val_eq_sum_range {M : Type*} [AddCommMonoid M] {ℓ : ℕ} [NeZero ℓ]
    (f : ℕ → M) :
    (∑ x : ZMod ℓ, f x.val) = ∑ i ∈ Finset.range ℓ, f i := by
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun x _ y _ h ↦ by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h])
    (fun i hi ↦ ⟨(i : ZMod ℓ), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
    (fun _ _ ↦ rfl)

private lemma zipDiffSum_eq_sum_range :
    ∀ (n : ℕ) (l₁ l₂ : List ℕ), l₁.length = n → l₂.length = n →
      (∀ i < n, l₁.getD i 0 < 4) → (∀ i < n, l₂.getD i 0 < 4) →
      zipDiffSum l₁ l₂ =
        (∑ i ∈ Finset.range n,
            (quatOfDigitNat (l₁.getD i 0) * star (quatOfDigitNat (l₂.getD i 0))).re,
          ∑ i ∈ Finset.range n,
            (quatOfDigitNat (l₁.getD i 0) * star (quatOfDigitNat (l₂.getD i 0))).im)
  | 0, [], [], _, _, _, _ => by simp [zipDiffSum]
  | n + 1, x :: xs, y :: ys, h₁, h₂, hv₁, hv₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    have hv₁' : ∀ i < n, xs.getD i 0 < 4 := fun i hi ↦ by
      simpa using hv₁ (i + 1) (by omega)
    have hv₂' : ∀ i < n, ys.getD i 0 < 4 := fun i hi ↦ by
      simpa using hv₂ (i + 1) (by omega)
    have hx : x < 4 := by simpa using hv₁ 0 (by omega)
    have hy : y < 4 := by simpa using hv₂ 0 (by omega)
    rw [zipDiffSum, zipDiffSum_eq_sum_range n xs ys h₁ h₂ hv₁' hv₂', diffMulPair_eq hx hy,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]
    exact ⟨add_comm _ _, add_comm _ _⟩

private lemma checkShiftsLoop_sound (rem : ℕ) :
    ∀ (step : ℕ) (da db : List ℕ) (ℓ : ℕ) [NeZero ℓ],
      da.length = ℓ → db.length = ℓ →
      (∀ i < ℓ, da.getD i 0 < 4) → (∀ i < ℓ, db.getD i 0 < 4) →
      checkShiftsLoop rem da (rotateOnce^[step] da) db (rotateOnce^[step] db) = true →
      ∀ m : ℕ, 1 ≤ m → m ≤ rem →
        Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (da.getD j.val 0))
            ((step + m : ℕ) : ZMod ℓ) +
          Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (db.getD j.val 0))
            ((step + m : ℕ) : ZMod ℓ) = -2 := by
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ m hm1 hm0
    omega
  | succ rem ih =>
    intro step da db ℓ _ hlenA hlenB hvA hvB hloop m hm1 hm0
    simp only [checkShiftsLoop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hre, him⟩, hrest⟩
    rw [← Function.iterate_succ_apply' rotateOnce step da,
      ← Function.iterate_succ_apply' rotateOnce step db] at hre him hrest
    by_cases hm : m = 1
    · subst hm
      have hlenA' : (rotateOnce^[step + 1] da).length = ℓ := by
        rw [rotateOnce_iterate_length, hlenA]
      have hlenB' : (rotateOnce^[step + 1] db).length = ℓ := by
        rw [rotateOnce_iterate_length, hlenB]
      have hvA' : ∀ i < ℓ, (rotateOnce^[step + 1] da).getD i 0 < 4 := fun i hi ↦ by
        rw [getD_rotateOnce_iterate (step + 1) (hlenA.symm ▸ hi), hlenA]
        exact hvA _ (Nat.mod_lt _ (NeZero.pos ℓ))
      have hvB' : ∀ i < ℓ, (rotateOnce^[step + 1] db).getD i 0 < 4 := fun i hi ↦ by
        rw [getD_rotateOnce_iterate (step + 1) (hlenB.symm ▸ hi), hlenB]
        exact hvB _ (Nat.mod_lt _ (NeZero.pos ℓ))
      rw [zipDiffSum_eq_sum_range ℓ da _ hlenA hlenA' hvA hvA',
        zipDiffSum_eq_sum_range ℓ db _ hlenB hlenB' hvB hvB'] at hre him
      have hpaf_re : ∀ (l : List ℕ) (hl : l.length = ℓ),
          (∑ i ∈ Finset.range ℓ,
            (quatOfDigitNat (l.getD i 0) *
              star (quatOfDigitNat ((rotateOnce^[step + 1] l).getD i 0))).re) =
            (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
              ((step + 1 : ℕ) : ZMod ℓ)).re := fun l hl ↦ by
        rw [Function.periodicAutocorr_apply]
        change _ = reHom (∑ x : ZMod ℓ, _)
        rw [map_sum]
        simp_rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [sum_zmod_val_eq_sum_range (fun i ↦ reHom (quatOfDigitNat (l.getD i 0) *
          star (quatOfDigitNat (l.getD ((i + (step + 1)) % ℓ) 0))))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i < ℓ := Finset.mem_range.mp hi
        rw [getD_rotateOnce_iterate (step + 1) (hl.symm ▸ hilt), hl]
        rfl
      have hpaf_im : ∀ (l : List ℕ) (hl : l.length = ℓ),
          (∑ i ∈ Finset.range ℓ,
            (quatOfDigitNat (l.getD i 0) *
              star (quatOfDigitNat ((rotateOnce^[step + 1] l).getD i 0))).im) =
            (Function.periodicAutocorr (fun j : ZMod ℓ ↦ quatOfDigitNat (l.getD j.val 0))
              ((step + 1 : ℕ) : ZMod ℓ)).im := fun l hl ↦ by
        rw [Function.periodicAutocorr_apply]
        change _ = imHom (∑ x : ZMod ℓ, _)
        rw [map_sum]
        simp_rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [sum_zmod_val_eq_sum_range (fun i ↦ imHom (quatOfDigitNat (l.getD i 0) *
          star (quatOfDigitNat (l.getD ((i + (step + 1)) % ℓ) 0))))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i < ℓ := Finset.mem_range.mp hi
        rw [getD_rotateOnce_iterate (step + 1) (hl.symm ▸ hilt), hl]
        rfl
      rw [hpaf_re da hlenA, hpaf_re db hlenB] at hre
      rw [hpaf_im da hlenA, hpaf_im db hlenB] at him
      ext
      · simpa using hre
      · simpa using him
    · have hrec := ih (step + 1) da db ℓ hlenA hlenB hvA hvB hrest (m - 1) (by omega) (by omega)
      have hstepm : step + 1 + (m - 1) = step + m := by omega
      rwa [hstepm] at hrec

/-- Soundness of `checkQLPChars`: if `checkQLPChars ℓ sA sB = true`, then `(seqOfDigits ℓ sA,
seqOfDigits ℓ sB)` is a quaternary Legendre pair of length `ℓ`. -/
theorem isQuaternaryLegendrePair_of_checkQLPChars {ℓ : ℕ} [NeZero ℓ] {sA sB : String}
    (h : checkQLPChars ℓ sA sB = true) :
    ZMod.IsQuaternaryLegendrePair (seqOfDigits ℓ sA) (seqOfDigits ℓ sB) := by
  simp only [checkQLPChars, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨_, hlenA⟩, hlenB⟩, hallA⟩, hallB⟩, hloop⟩
  have hvA : ∀ i < ℓ, (digitsOfString sA).getD i 0 < 4 := fun i hi ↦ by
    have hilt : i < (digitsOfString sA).length := hlenA.symm ▸ hi
    rw [getD_eq_getElem_of_lt hilt]
    exact hallA _ (List.getElem_mem _)
  have hvB : ∀ i < ℓ, (digitsOfString sB).getD i 0 < 4 := fun i hi ↦ by
    have hilt : i < (digitsOfString sB).length := hlenB.symm ▸ hi
    rw [getD_eq_getElem_of_lt hilt]
    exact hallB _ (List.getElem_mem _)
  rw [ZMod.isQuaternaryLegendrePair_iff]
  refine ⟨fun j ↦ quatOfDigitNat_mem_unitary (hvA j.val j.val_lt),
    fun j ↦ quatOfDigitNat_mem_unitary (hvB j.val j.val_lt), fun k hk ↦ ?_⟩
  have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero fun hz ↦ hk ((ZMod.val_eq_zero k).mp hz)
  have hkle : k.val ≤ ℓ - 1 := Nat.le_sub_one_of_lt k.val_lt
  have hmain := checkShiftsLoop_sound (ℓ - 1) 0 (digitsOfString sA) (digitsOfString sB) ℓ
    hlenA hlenB hvA hvB hloop k.val hkpos hkle
  simpa only [zero_add, ZMod.natCast_zmod_val, seqOfDigits_def] using hmain

private lemma sumDigitsList_eq_sum_range :
    ∀ (n : ℕ) (l : List ℕ), l.length = n →
      sumDigitsList l =
        (∑ i ∈ Finset.range n, (quatOfDigitNat (l.getD i 0)).re,
          ∑ i ∈ Finset.range n, (quatOfDigitNat (l.getD i 0)).im)
  | 0, [], _ => by simp [sumDigitsList]
  | n + 1, d :: ds, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [sumDigitsList, sumDigitsList_eq_sum_range n ds hlen,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]
    exact ⟨add_comm _ _, add_comm _ _⟩

/-- Exact Gaussian-integer total sum of `seqOfDigits ℓ s` via `sumDigitsList`. -/
theorem sum_seqOfDigits_eq {ℓ : ℕ} [NeZero ℓ] {s : String} (hlen : (digitsOfString s).length = ℓ) :
    (∑ j : ZMod ℓ, seqOfDigits ℓ s j) =
      ⟨(sumDigitsList (digitsOfString s)).1, (sumDigitsList (digitsOfString s)).2⟩ := by
  have hsum := sumDigitsList_eq_sum_range ℓ (digitsOfString s) hlen
  ext
  · change reHom (∑ j : ZMod ℓ, seqOfDigits ℓ s j) = (sumDigitsList (digitsOfString s)).1
    rw [map_sum]
    simp only [seqOfDigits_apply]
    rw [sum_zmod_val_eq_sum_range (fun i ↦ reHom (quatOfDigitNat ((digitsOfString s).getD i 0)))]
    exact (congrArg Prod.fst hsum).symm
  · change imHom (∑ j : ZMod ℓ, seqOfDigits ℓ s j) = (sumDigitsList (digitsOfString s)).2
    rw [map_sum]
    simp only [seqOfDigits_apply]
    rw [sum_zmod_val_eq_sum_range (fun i ↦ imHom (quatOfDigitNat ((digitsOfString s).getD i 0)))]
    exact (congrArg Prod.snd hsum).symm

private lemma evenSublist_length_and_getD :
    ∀ (m : ℕ) (l : List ℕ), l.length = 2 * m →
      (evenSublist l).length = m ∧ ∀ t < m, (evenSublist l).getD t 0 = l.getD (2 * t) 0
  | 0, [], _ => ⟨rfl, fun _ ht ↦ by omega⟩
  | m + 1, x :: y :: xs, hlen => by
    simp only [List.length_cons] at hlen
    obtain ⟨hlen', hget'⟩ := evenSublist_length_and_getD m xs (by omega)
    refine ⟨by simp [evenSublist, hlen'], fun t ht ↦ ?_⟩
    cases t with
    | zero => simp [evenSublist]
    | succ t =>
      simp only [evenSublist, List.getD_cons_succ]
      rw [hget' t (by omega)]
      have hidx : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      rw [hidx, List.getD_cons_succ, List.getD_cons_succ]

/-- Exact Gaussian-integer even-index sum `ZMod.evenIndexSum m (seqOfDigits (2 * m) s)` via
`sumDigitsList (evenSublist (digitsOfString s))`. -/
theorem evenIndexSum_seqOfDigits_eq {m : ℕ} {s : String}
    (hlen : (digitsOfString s).length = 2 * m) :
    ZMod.evenIndexSum m (seqOfDigits (2 * m) s) =
      ⟨(sumDigitsList (evenSublist (digitsOfString s))).1,
        (sumDigitsList (evenSublist (digitsOfString s))).2⟩ := by
  obtain ⟨helen, heget⟩ := evenSublist_length_and_getD m (digitsOfString s) hlen
  have hsum := sumDigitsList_eq_sum_range m (evenSublist (digitsOfString s)) helen
  have h2m : ∀ t : Fin m, 2 * t.val < 2 * m := fun t ↦ by omega
  have hterm : ∀ t : Fin m,
      seqOfDigits (2 * m) s ((2 * t.val : ℕ) : ZMod (2 * m)) =
        quatOfDigitNat ((evenSublist (digitsOfString s)).getD t.val 0) := fun t ↦ by
    rw [seqOfDigits_apply, ZMod.val_natCast_of_lt (h2m t), heget t.val t.isLt]
  rw [ZMod.evenIndexSum_def,
    Fin.sum_univ_eq_sum_range (fun t ↦ seqOfDigits (2 * m) s ((2 * t : ℕ) : ZMod (2 * m)))]
  ext
  · change reHom (∑ x ∈ Finset.range m, _) = (sumDigitsList (evenSublist (digitsOfString s))).1
    rw [map_sum]
    have heq : ∀ x ∈ Finset.range m,
        reHom (seqOfDigits (2 * m) s ((2 * x : ℕ) : ZMod (2 * m))) =
          (quatOfDigitNat ((evenSublist (digitsOfString s)).getD x 0)).re := fun x hx ↦ by
      have hxlt : x < m := Finset.mem_range.mp hx
      simpa [reHom] using congrArg Zsqrtd.re (hterm ⟨x, hxlt⟩)
    rw [Finset.sum_congr rfl heq]
    exact (congrArg Prod.fst hsum).symm
  · change imHom (∑ x ∈ Finset.range m, _) = (sumDigitsList (evenSublist (digitsOfString s))).2
    rw [map_sum]
    have heq : ∀ x ∈ Finset.range m,
        imHom (seqOfDigits (2 * m) s ((2 * x : ℕ) : ZMod (2 * m))) =
          (quatOfDigitNat ((evenSublist (digitsOfString s)).getD x 0)).im := fun x hx ↦ by
      have hxlt : x < m := Finset.mem_range.mp hx
      simpa [imHom] using congrArg Zsqrtd.im (hterm ⟨x, hxlt⟩)
    rw [Finset.sum_congr rfl heq]
    exact (congrArg Prod.snd hsum).symm

private lemma getD_reverse_eq {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs.reverse.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
  rw [getD_eq_getElem_of_lt (by simpa using hi),
    getD_eq_getElem_of_lt (by omega), List.getElem_reverse]

private lemma neg_zmod_val_eq {ℓ : ℕ} [NeZero ℓ] {j : ZMod ℓ} (hj : j ≠ 0) :
    (-j).val = ℓ - j.val := by
  simp [ZMod.neg_val, hj]

private lemma even_seqOfDigits_iff_checkEvenDigitsList {ℓ : ℕ} [NeZero ℓ] {s : String}
    (hlen : (digitsOfString s).length = ℓ)
    (hall : ∀ i < ℓ, (digitsOfString s).getD i 0 < 4) :
    Function.Even (seqOfDigits ℓ s) ↔ checkEvenDigitsList (digitsOfString s) = true := by
  have quat_inj : ∀ {a b : ℕ}, a < 4 → b < 4 → quatOfDigitNat a = quatOfDigitNat b → a = b := by
    intro a b ha hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (revert h; decide)
  cases hds : digitsOfString s with
  | nil =>
    rw [hds] at hlen
    simp at hlen
    exact False.elim (NeZero.ne ℓ hlen.symm)
  | cons x xs =>
    rw [hds] at hlen hall
    simp only [List.length_cons] at hlen
    simp only [checkEvenDigitsList, beq_iff_eq]
    constructor
    · intro heven
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      let j : ZMod ℓ := ((i + 1 : ℕ) : ZMod ℓ)
      have hjlt : i + 1 < ℓ := by omega
      have hjval : j.val = i + 1 := ZMod.val_natCast_of_lt hjlt
      have hjne : j ≠ 0 := fun h0 ↦ by
        have hv : j.val = 0 := by rw [h0, ZMod.val_zero]
        omega
      have hnegval : (-j).val = (xs.length - 1 - i) + 1 := by
        rw [neg_zmod_val_eq hjne, hjval]; omega
      have heq := heven j
      simp only [seqOfDigits_apply, hds, hjval, hnegval, List.getD_cons_succ] at heq
      have hdig := quat_inj (hall (xs.length - 1 - i + 1) (by omega))
        (hall (i + 1) hjlt) heq
      simp only [List.getD_cons_succ] at hdig
      have hrev := getD_reverse_eq hi1
      rw [getD_eq_getElem_of_lt (by simpa using hi1), getD_eq_getElem_of_lt (by omega)] at hrev
      rw [getD_eq_getElem_of_lt (by omega), getD_eq_getElem_of_lt hi1] at hdig
      exact hdig.symm.trans hrev.symm
    · intro hrev j
      by_cases hj : j = 0
      · subst hj; rw [neg_zero]
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun hv ↦ hj ((ZMod.val_eq_zero j).mp hv)
        have hjlt := j.val_lt
        let i : ℕ := j.val - 1
        have hilt : i < xs.length := by omega
        have hjval : j.val = i + 1 := by omega
        have hnegval : (-j).val = (xs.length - 1 - i) + 1 := by
          rw [neg_zmod_val_eq hj, hjval]; omega
        simp only [seqOfDigits_apply, hds, hjval, hnegval, List.getD_cons_succ]
        congr 1
        have hget := getD_reverse_eq hilt
        rw [← hrev] at hget
        exact hget.symm

/-- If `checkEvenDigitsList (digitsOfString s) = true`, then both inverse Gray rows
`ZMod.grayRowPos (seqOfDigits ℓ s)` and `ZMod.grayRowNeg (seqOfDigits ℓ s)` are reflection-invariant
(`Function.Even`). -/
theorem even_grayRows_of_checkEvenDigits {ℓ : ℕ} [NeZero ℓ] {s : String}
    (hlen : (digitsOfString s).length = ℓ)
    (hall : ∀ i < ℓ, (digitsOfString s).getD i 0 < 4)
    (hrev : checkEvenDigitsList (digitsOfString s) = true) :
    Function.Even (ZMod.grayRowPos (seqOfDigits ℓ s)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ s)) := by
  have heven := (even_seqOfDigits_iff_checkEvenDigitsList hlen hall).mpr hrev
  exact ⟨ZMod.even_grayRowPos heven, ZMod.even_grayRowNeg heven⟩

/-- If `checkEvenDigitsList (digitsOfString s) = false` on valid base-4 digits, then neither
inverse Gray row of `seqOfDigits ℓ s` is reflection-invariant. -/
theorem not_even_grayRows_of_checkEvenDigits_eq_false {ℓ : ℕ} [NeZero ℓ] {s : String}
    (hlen : (digitsOfString s).length = ℓ)
    (hall : ∀ i < ℓ, (digitsOfString s).getD i 0 < 4)
    (hrev : checkEvenDigitsList (digitsOfString s) = false) :
    ¬ (Function.Even (ZMod.grayRowPos (seqOfDigits ℓ s)) ∧
      Function.Even (ZMod.grayRowNeg (seqOfDigits ℓ s))) := by
  intro ⟨hpos, hneg⟩
  have hunit : ∀ j : ZMod ℓ, seqOfDigits ℓ s j ∈ unitary GaussianInt := fun j ↦
    quatOfDigitNat_mem_unitary (hall j.val j.val_lt)
  have heven : Function.Even (seqOfDigits ℓ s) := by
    rw [← ZMod.ofSignPairSeq_grayRow hunit]
    exact (ZMod.even_ofSignPairSeq_iff (ZMod.grayRowPos_eq_one_or_neg_one hunit)
      (ZMod.grayRowNeg_eq_one_or_neg_one hunit)).mpr ⟨hpos, hneg⟩
  have htrue := (even_seqOfDigits_iff_checkEvenDigitsList hlen hall).mp heven
  rw [hrev] at htrue
  exact Bool.false_ne_true htrue

/-- Extract string-length and digit-bound proofs from `checkQLPChars ℓ sA sB = true`. -/
theorem checkQLPChars_bounds {ℓ : ℕ} {sA sB : String} (h : checkQLPChars ℓ sA sB = true) :
    (digitsOfString sA).length = ℓ ∧ (digitsOfString sB).length = ℓ ∧
      (∀ i < ℓ, (digitsOfString sA).getD i 0 < 4) ∧
      (∀ i < ℓ, (digitsOfString sB).getD i 0 < 4) := by
  simp only [checkQLPChars, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨_, hlenA⟩, hlenB⟩, hallA⟩, hallB⟩, _⟩
  refine ⟨hlenA, hlenB, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hilt : i < (digitsOfString sA).length := hlenA.symm ▸ hi
    rw [getD_eq_getElem_of_lt hilt]; exact hallA _ (List.getElem_mem _)
  · have hilt : i < (digitsOfString sB).length := hlenB.symm ▸ hi
    rw [getD_eq_getElem_of_lt hilt]; exact hallB _ (List.getElem_mem _)

/-- Executable Boolean check that every digit in `s` is `'0'` or `'2'` (`±1` values). -/
def checkRealDigits (s : String) : Bool :=
  (digitsOfString s).all (fun d ↦ d == 0 || d == 2)

theorem checkRealDigits_def (s : String) :
    checkRealDigits s = (digitsOfString s).all (fun d ↦ d == 0 || d == 2) := rfl

/-- If `checkRealDigits s = true` and `(digitsOfString s).length = ℓ`, then every entry of
`seqOfDigits ℓ s` is real (`1` or `-1`). -/
theorem seqOfDigits_real_of_checkRealDigits {ℓ : ℕ} [NeZero ℓ] {s : String}
    (hlen : (digitsOfString s).length = ℓ) (hreal : checkRealDigits s = true) (j : ZMod ℓ) :
    seqOfDigits ℓ s j = 1 ∨ seqOfDigits ℓ s j = -1 := by
  simp only [checkRealDigits, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hreal
  have hjlt : j.val < (digitsOfString s).length := hlen.symm ▸ j.val_lt
  rw [seqOfDigits_apply, getD_eq_getElem_of_lt hjlt]
  rcases hreal _ (List.getElem_mem hjlt) with h0 | h2
  · rw [h0]; exact Or.inl rfl
  · rw [h2]; exact Or.inr rfl

end Papers.arxiv_2609_04589
