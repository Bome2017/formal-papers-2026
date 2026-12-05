module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import Papers.arxiv_2603_19976.Defs

/-!
# Polynomial-Time Prefix-Free Unary and Binary Token Stream Combinators

Provides total, polynomial-time computable bit-stream readers, skippers, and encoders over the
prefix-free unary token format `encodeUnaryNat k = List.replicate k true ++ [false]` and the
2-bit-delimited compact binary token format `encodeBinaryNatToken k`:
- `readUnaryToken`: decodes the unary token starting at offset `pos` in `L : List Bool`,
- `skipUnaryTokens`: advances `pos` across `count` consecutive unary tokens,
- `readNthUnaryToken`: decodes the `idx`-th unary token starting from `pos`,
- `binaryTokenBitLen`, `stepBinaryToken`, `readBinaryTokenRaw`: payload bit-length, single-token
  advance, and raw slice extraction for `encodeBinaryNatToken`,
- `stepRatTokens`, `stepGramPairRat`, `skipGramPairRats`: offset skippers across binary-encoded
  rationals and `(row, col, val)` Gram entries/terms,
- `encodeUnaryNat_computableInPolyTime`, `encode4Tokens_computableInPolyTime`,
  `encode5Tokens_computableInPolyTime`.

## Main declarations

- `BitsEnc`, `PairBitsNat`
- `readUnaryToken`, `readUnaryToken_computableInPolyTime`, `readUnaryToken_encodeUnaryNat_append`
- `skipUnaryTokens`, `skipUnaryTokens_computableInPolyTime`, `skipUnaryTokens_one_encodeUnaryNat`
- `readNthUnaryToken`, `readNthUnaryToken_computableInPolyTime`
- `binaryTokenBitLen`, `stepBinaryToken`, `readBinaryTokenRaw`, `stepRatTokens`,
  `stepGramPairRat`, `skipGramPairRats`
- `encodeUnaryNat_computableInPolyTime`, `encode4Tokens_computableInPolyTime`,
  `encode5Tokens_computableInPolyTime`

## Source correspondence

- `02_background.tex`.
- `04_reduction.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

/-- Identity bit-string encoding on `List Bool`. -/
abbrev BitsEnc : List Bool → List Bool := id

/-- Product encoding for `(List Bool) × ℕ` with unary natural numbers. -/
abbrev PairBitsNat : List Bool × ℕ → List (Bool ⊕ Unit) :=
  encodeProdList BitsEnc unaryUnit

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-! ### Bit-level unary token decoding -/

/-- Total unary token decoder: counts consecutive `true` bits starting at `L[pos]`, bounded by
`L.length`. On `pre ++ encodeUnaryNat k ++ rest` with `pos = pre.length`, returns `k`. -/
def readUnaryToken (L : List Bool) (pos : ℕ) : ℕ :=
  (List.range L.length).countP (fun d ↦
    (List.range (d + 1)).all (fun j ↦ L.getD (pos + j) false))

private lemma countP_eq_filter_length {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p x <;> simp [ih]

/-- `readUnaryToken` is computable in polynomial time. -/
theorem readUnaryToken_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readUnaryToken p.1 p.2) := by
  let encOuter := encodeProdList PairBitsNat unaryUnit
  let encInner := encodeProdList encOuter unaryUnit
  have hL : ComputableInPolyTime encInner BitsEnc (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hPos : ComputableInPolyTime encInner unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hJ : ComputableInPolyTime encInner unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hBit : ComputableInPolyTime encInner encodeBool
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD (q.1.1.2 + q.2) false) :=
    ((hL.prodMk ((hPos.prodMk hJ).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_list_getD).of_eq fun _ ↦ by dsimp only [Function.comp_apply]
  have hInnerBound : ComputableInPolyTime encOuter unaryUnit
      (fun p : (List Bool × ℕ) × ℕ ↦ p.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  have hAll : ComputableInPolyTime encOuter encodeBool
      (fun p : (List Bool × ℕ) × ℕ ↦
        (List.range (p.2 + 1)).all (fun j ↦ p.1.1.getD (p.1.2 + j) false)) :=
    (hInnerBound.forall_lt hBit).of_eq fun _ ↦ by dsimp only [Function.comp_apply]
  have hOuterBound : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length BitsEnc)
  refine (hOuterBound.count_lt hAll).of_eq fun ⟨L, pos⟩ ↦ ?_
  dsimp only [readUnaryToken]
  rw [countP_eq_filter_length]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Nat.add_right_comm, List.getD_cons_succ]
    exact ih

private lemma getD_encodeUnaryNat_append (k : ℕ) (rest : List Bool) (j : ℕ) :
    (encodeUnaryNat k ++ rest).getD j false =
      if j < k then true else if j = k then false else rest.getD (j - (k + 1)) false := by
  rw [encodeUnaryNat_def, List.append_assoc]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hlt : j < (List.replicate k true).length := by simp [hjk]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
      List.getElem_replicate]
  · simp only [hjk, ↓reduceIte]
    by_cases hjeq : j = k
    · subst hjeq
      simp
    · simp only [hjeq, ↓reduceIte]
      have hdecomp : j = (List.replicate k true ++ [false]).length + (j - (k + 1)) := by
        simp; omega
      conv_lhs => rw [← List.append_assoc, hdecomp]
      rw [getD_append_right]

private lemma countP_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    (List.range n).countP (fun d ↦ decide (d < k)) = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
        show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.countP_eq_length.mpr (fun d hd ↦ by simp only [List.mem_range] at hd; simp [hd]),
        List.length_range]

/-- Correctness of `readUnaryToken` at an exact token boundary `pre.length`. -/
theorem readUnaryToken_encodeUnaryNat_append (pre : List Bool) (k : ℕ) (rest : List Bool) :
    readUnaryToken (pre ++ (encodeUnaryNat k ++ rest)) pre.length = k := by
  dsimp only [readUnaryToken]
  have hpred : (fun d ↦ (List.range (d + 1)).all
      (fun j ↦ (pre ++ (encodeUnaryNat k ++ rest)).getD (pre.length + j) false)) =
      (fun d ↦ decide (d < k)) := by
    funext d
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, getD_append_right, getD_encodeUnaryNat_append,
      decide_eq_true_eq]
    constructor
    · intro hall
      by_contra hge
      have hk_lt : k < d + 1 := by omega
      have hfk := hall k hk_lt
      simp at hfk
    · intro hdk j hj
      have hjk : j < k := by omega
      simp [hjk]
  rw [hpred]
  apply countP_range_lt_eq
  simp only [List.length_append, length_encodeUnaryNat]
  omega

/-- Single-token advance `pos ↦ pos + readUnaryToken L pos + 1` is computable in polynomial time. -/
theorem stepUnaryToken_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ p.2 + readUnaryToken p.1 p.2 + 1) :=
  ((psnd.prodMk readUnaryToken_computableInPolyTime).comp computableInPolyTime_add_unary).comp
    computableInPolyTime_succ_unary

/-! ### Bounded multi-token skipping and indexed token lookup -/

/-- Advance offset `pos` across `count` consecutive unary tokens in `L`. -/
def skipUnaryTokens (L : List Bool) (pos count : ℕ) : ℕ :=
  Nat.iterate (fun p ↦ p + readUnaryToken L p + 1) count pos

@[simp] lemma skipUnaryTokens_zero (L : List Bool) (pos : ℕ) :
    skipUnaryTokens L pos 0 = pos := rfl

lemma skipUnaryTokens_succ (L : List Bool) (pos count : ℕ) :
    skipUnaryTokens L pos (count + 1) =
      skipUnaryTokens L (pos + readUnaryToken L pos + 1) count :=
  Function.iterate_succ_apply _ count pos

lemma skipUnaryTokens_succ_right (L : List Bool) (pos count : ℕ) :
    skipUnaryTokens L pos (count + 1) =
      let p := skipUnaryTokens L pos count
      p + readUnaryToken L p + 1 :=
  Function.iterate_succ_apply' _ count pos

lemma readUnaryToken_le_length (L : List Bool) (pos : ℕ) :
    readUnaryToken L pos ≤ L.length :=
  (List.countP_le_length).trans (by simp)

lemma skipUnaryTokens_le_add (L : List Bool) (pos count : ℕ) :
    skipUnaryTokens L pos count ≤ pos + count * (L.length + 1) := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [skipUnaryTokens_succ_right]
    dsimp only
    have h1 := readUnaryToken_le_length L (skipUnaryTokens L pos k)
    have hmul : (k + 1) * (L.length + 1) = k * (L.length + 1) + (L.length + 1) :=
      Nat.add_one_mul k (L.length + 1)
    omega

/-- `skipUnaryTokens` is computable in polynomial time. -/
theorem skipUnaryTokens_computableInPolyTime :
    ComputableInPolyTime (encodeProdList PairBitsNat unaryUnit) unaryUnit
      (fun q ↦ skipUnaryTokens q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList PairBitsNat unaryUnit
  let init : (List Bool × ℕ) × ℕ → List Bool := fun q ↦ List.replicate q.1.2 true
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun st ↦
    List.replicate (st.2.length + readUnaryToken st.1.1.1.1 st.2.length + 1) true
  have hinv : ∀ q k,
      iterUnary step init q k = List.replicate (skipUnaryTokens q.1.1 q.1.2 k) true := by
    intro q k
    induction k with
    | zero => simp [init, skipUnaryTokens_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, skipUnaryTokens_succ_right]
      simp [step]
  have hstep_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) BitsEnc) BitsEnc step := by
    let encStep := encodeProdList (encodeProdList enc unaryUnit) BitsEnc
    have hL : ComputableInPolyTime encStep BitsEnc (fun st ↦ st.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp pfst
    have hLen : ComputableInPolyTime encStep unaryUnit (fun st ↦ st.2.length) :=
      psnd.comp (computableInPolyTime_length BitsEnc)
    have hNext : ComputableInPolyTime encStep unaryUnit
        (fun st ↦ st.2.length + readUnaryToken st.1.1.1.1 st.2.length + 1) :=
      (hL.prodMk hLen).comp stepUnaryToken_computableInPolyTime
    exact (hNext.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let boundPoly : Polynomial ℕ := Polynomial.X + Polynomial.X * (Polynomial.X + Polynomial.C 1)
  have hiter := psnd.iterate_unary (ea := enc) (init := init) (step := step)
    (((pfst.comp psnd).prodMk (pconst true)).comp computableInPolyTime_list_replicate)
    hstep_poly boundPoly fun ⟨⟨L, pos⟩, count⟩ j hj ↦ by
      rw [hinv ((L, pos), count) j, List.length_replicate]
      dsimp only at hj ⊢
      have hle := skipUnaryTokens_le_add L pos j
      have hlen_enc : (enc ((L, pos), count)).length = L.length + pos + count := by
        simp only [enc, PairBitsNat, BitsEnc, length_encodeProdList, id_eq, length_unaryUnit]
      have hpoly : boundPoly.eval (L.length + pos + count) =
          (L.length + pos + count) + (L.length + pos + count) * ((L.length + pos + count) + 1) := by
        simp [boundPoly]
      have hmul_le : j * (L.length + 1) ≤
          (L.length + pos + count) * ((L.length + pos + count) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [hlen_enc, hpoly]
      omega
  exact (hiter.comp (computableInPolyTime_length BitsEnc)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv q q.2]
    simp [BitsEnc]

/-- Skipping a single `encodeUnaryNat k` advances the offset by `k + 1`. -/
theorem skipUnaryTokens_one_encodeUnaryNat (pre : List Bool) (k : ℕ) (rest : List Bool) :
    skipUnaryTokens (pre ++ (encodeUnaryNat k ++ rest)) pre.length 1 =
      pre.length + k + 1 := by
  simp [skipUnaryTokens, readUnaryToken_encodeUnaryNat_append]

/-- Decode the `idx`-th unary token starting at offset `pos` in `L`. -/
def readNthUnaryToken (L : List Bool) (pos idx : ℕ) : ℕ :=
  readUnaryToken L (skipUnaryTokens L pos idx)

/-- `readNthUnaryToken` is computable in polynomial time. -/
theorem readNthUnaryToken_computableInPolyTime :
    ComputableInPolyTime (encodeProdList PairBitsNat unaryUnit) unaryUnit
      (fun q ↦ readNthUnaryToken q.1.1 q.1.2 q.2) :=
  (((pfst.comp pfst).prodMk skipUnaryTokens_computableInPolyTime).comp
    readUnaryToken_computableInPolyTime)

/-! ### Polynomial-time unary token encoders -/

/-- `k ↦ encodeUnaryNat k` is computable in polynomial time from `unaryUnit`. -/
theorem encodeUnaryNat_computableInPolyTime :
    ComputableInPolyTime unaryUnit BitsEnc encodeUnaryNat :=
  ((((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate).prodMk
    (pconst [false])).comp computableInPolyTime_list_append

/-- Helper: appending two `BitsEnc`-computable functions is `BitsEnc`-computable. -/
theorem appendBits_computableInPolyTime {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime ea BitsEnc f) (hg : ComputableInPolyTime ea BitsEnc g) :
    ComputableInPolyTime ea BitsEnc (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-- Encoding a 4-tuple of natural numbers `(a, b, c, d)` as concatenated unary tokens is
computable in polynomial time. -/
theorem encode4Tokens_computableInPolyTime :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit unaryUnit))
      BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
        encodeUnaryNat q.1.1 ++ encodeUnaryNat q.1.2 ++
          encodeUnaryNat q.2.1 ++ encodeUnaryNat q.2.2) := by
  let u2 := encodeProdList unaryUnit unaryUnit
  have ha : ComputableInPolyTime (encodeProdList u2 u2) BitsEnc (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      encodeUnaryNat q.1.1) :=
    ((computableInPolyTime_fst u2 u2).comp (computableInPolyTime_fst unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  have hb : ComputableInPolyTime (encodeProdList u2 u2) BitsEnc (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      encodeUnaryNat q.1.2) :=
    ((computableInPolyTime_fst u2 u2).comp (computableInPolyTime_snd unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  have hc : ComputableInPolyTime (encodeProdList u2 u2) BitsEnc (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      encodeUnaryNat q.2.1) :=
    ((computableInPolyTime_snd u2 u2).comp (computableInPolyTime_fst unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  have hd : ComputableInPolyTime (encodeProdList u2 u2) BitsEnc (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      encodeUnaryNat q.2.2) :=
    ((computableInPolyTime_snd u2 u2).comp (computableInPolyTime_snd unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  exact appendBits_computableInPolyTime
    (appendBits_computableInPolyTime (appendBits_computableInPolyTime ha hb) hc) hd

/-- Encoding a 5-tuple of natural numbers `((a, b), (c, (d, e)))` as concatenated unary tokens is
computable in polynomial time. -/
theorem encode5Tokens_computableInPolyTime :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦
        encodeUnaryNat q.1.1 ++ encodeUnaryNat q.1.2 ++
          encodeUnaryNat q.2.1 ++ encodeUnaryNat q.2.2.1 ++ encodeUnaryNat q.2.2.2) := by
  let u2 := encodeProdList unaryUnit unaryUnit
  let u3 := encodeProdList unaryUnit u2
  have ha : ComputableInPolyTime (encodeProdList u2 u3) BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ encodeUnaryNat q.1.1) :=
    ((computableInPolyTime_fst u2 u3).comp (computableInPolyTime_fst unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  have hb : ComputableInPolyTime (encodeProdList u2 u3) BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ encodeUnaryNat q.1.2) :=
    ((computableInPolyTime_fst u2 u3).comp (computableInPolyTime_snd unaryUnit unaryUnit)).comp
      encodeUnaryNat_computableInPolyTime
  have hc : ComputableInPolyTime (encodeProdList u2 u3) BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ encodeUnaryNat q.2.1) :=
    ((computableInPolyTime_snd u2 u3).comp (computableInPolyTime_fst unaryUnit u2)).comp
      encodeUnaryNat_computableInPolyTime
  have hd : ComputableInPolyTime (encodeProdList u2 u3) BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ encodeUnaryNat q.2.2.1) :=
    (((computableInPolyTime_snd u2 u3).comp (computableInPolyTime_snd unaryUnit u2)).comp
      (computableInPolyTime_fst unaryUnit unaryUnit)).comp encodeUnaryNat_computableInPolyTime
  have he : ComputableInPolyTime (encodeProdList u2 u3) BitsEnc
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) ↦ encodeUnaryNat q.2.2.2) :=
    (((computableInPolyTime_snd u2 u3).comp (computableInPolyTime_snd unaryUnit u2)).comp
      (computableInPolyTime_snd unaryUnit unaryUnit)).comp encodeUnaryNat_computableInPolyTime
  exact appendBits_computableInPolyTime
    (appendBits_computableInPolyTime
      (appendBits_computableInPolyTime (appendBits_computableInPolyTime ha hb) hc) hd) he

/-- Definitional unfolding of `BitsEnc`. -/
theorem bitsEnc_def (L : List Bool) : BitsEnc L = L := rfl

/-- Definitional unfolding of `PairBitsNat`. -/
theorem pairBitsNat_def (p : List Bool × ℕ) :
    PairBitsNat p = encodeProdList BitsEnc unaryUnit p := rfl

/-- Definitional unfolding of `readUnaryToken`. -/
theorem readUnaryToken_def (L : List Bool) (pos : ℕ) :
    readUnaryToken L pos =
      (List.range L.length).countP (fun d ↦
        (List.range (d + 1)).all (fun j ↦ L.getD (pos + j) false)) := rfl

/-- Definitional unfolding of `skipUnaryTokens`. -/
theorem skipUnaryTokens_def (L : List Bool) (pos count : ℕ) :
    skipUnaryTokens L pos count =
      Nat.iterate (fun p ↦ p + readUnaryToken L p + 1) count pos := rfl

/-- Definitional unfolding of `readNthUnaryToken`. -/
theorem readNthUnaryToken_def (L : List Bool) (pos idx : ℕ) :
    readNthUnaryToken L pos idx = readUnaryToken L (skipUnaryTokens L pos idx) := rfl

/-! ### Bit-level 2-bit-delimited binary token readers and skippers -/

/-- Number of payload bits in the 2-bit-delimited binary token starting at `pos` in `L`.
On `pre ++ (encodeBinaryNatToken k ++ rest)` with `pos = pre.length`, returns
`(encodeBinaryNat k).length`. -/
def binaryTokenBitLen (L : List Bool) (pos : ℕ) : ℕ :=
  (List.range L.length).countP (fun d ↦
    (List.range (d + 1)).all (fun j ↦ L.getD (pos + 2 * j) false))

/-- Definitional unfolding of `binaryTokenBitLen`. -/
theorem binaryTokenBitLen_def (L : List Bool) (pos : ℕ) :
    binaryTokenBitLen L pos =
      (List.range L.length).countP (fun d ↦
        (List.range (d + 1)).all (fun j ↦ L.getD (pos + 2 * j) false)) := rfl

lemma binaryTokenBitLen_le_length (L : List Bool) (pos : ℕ) :
    binaryTokenBitLen L pos ≤ L.length :=
  List.countP_le_length.trans (by simp)

/-- `binaryTokenBitLen` is computable in polynomial time. -/
theorem binaryTokenBitLen_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ binaryTokenBitLen p.1 p.2) := by
  let encOuter := encodeProdList PairBitsNat unaryUnit
  let encInner := encodeProdList encOuter unaryUnit
  have hL : ComputableInPolyTime encInner BitsEnc (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hPos : ComputableInPolyTime encInner unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have h2J : ComputableInPolyTime encInner unaryUnit
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ 2 * q.2) :=
    ((pconst 2).prodMk psnd).comp computableInPolyTime_mul_unary
  have hBit : ComputableInPolyTime encInner encodeBool
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD (q.1.1.2 + 2 * q.2) false) :=
    ((hL.prodMk ((hPos.prodMk h2J).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_list_getD).of_eq fun _ ↦ by dsimp only [Function.comp_apply]
  have hInnerBound : ComputableInPolyTime encOuter unaryUnit
      (fun p : (List Bool × ℕ) × ℕ ↦ p.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  have hAll : ComputableInPolyTime encOuter encodeBool
      (fun p : (List Bool × ℕ) × ℕ ↦
        (List.range (p.2 + 1)).all (fun j ↦ p.1.1.getD (p.1.2 + 2 * j) false)) :=
    (hInnerBound.forall_lt hBit).of_eq fun _ ↦ by dsimp only [Function.comp_apply]
  have hOuterBound : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length BitsEnc)
  refine (hOuterBound.count_lt hAll).of_eq fun ⟨L, pos⟩ ↦ ?_
  dsimp only [binaryTokenBitLen]
  rw [countP_eq_filter_length]

private lemma getD_doubleBits_append (bs r : List Bool) (q : ℕ) :
    (q < bs.length →
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
    (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
  induction bs generalizing q with
  | nil => exact ⟨fun h ↦ by simp at h, by simp⟩
  | cons b bs ih =>
    refine ⟨fun hq ↦ ?_, ?_⟩
    · cases q with
      | zero => simp
      | succ q' =>
        simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
          show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using
          (ih q').1 (by simpa using hq)
    · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2

/-- Correctness of `binaryTokenBitLen` at an exact binary token boundary `pre.length`. -/
theorem binaryTokenBitLen_encodeBinaryNatToken_append (pre : List Bool) (k : ℕ)
    (rest : List Bool) :
    binaryTokenBitLen (pre ++ (encodeBinaryNatToken k ++ rest)) pre.length =
      (encodeBinaryNat k).length := by
  dsimp only [binaryTokenBitLen]
  set bs := encodeBinaryNat k
  have hpred : (fun d ↦ (List.range (d + 1)).all
      (fun j ↦ (pre ++ (encodeBinaryNatToken k ++ rest)).getD (pre.length + 2 * j) false)) =
      (fun d ↦ decide (d < bs.length)) := by
    funext d
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, getD_append_right, decide_eq_true_eq]
    have hassoc : encodeBinaryNatToken k ++ rest =
        bs.flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest) := by
      simp [encodeBinaryNatToken_def, bs, List.append_assoc]
    rw [hassoc]
    constructor
    · intro hall
      by_contra hge
      have hlt : bs.length < d + 1 := by omega
      have hfk := hall bs.length hlt
      have h0 := (getD_doubleBits_append bs ([false, false] ++ rest) 0).2
      simp only [Nat.add_zero] at h0
      rw [h0] at hfk
      simp at hfk
    · intro hd j hj
      exact ((getD_doubleBits_append bs ([false, false] ++ rest) j).1 (by omega)).1
  rw [hpred]
  apply countP_range_lt_eq
  simp only [List.length_append, length_encodeBinaryNatToken, bs]
  omega

/-- Reading payload bit `j < (encodeBinaryNat k).length` at odd offset `pre.length + 2 * j + 1`. -/
theorem getD_odd_encodeBinaryNatToken_append (pre : List Bool) (k : ℕ) (rest : List Bool)
    {j : ℕ} (hj : j < (encodeBinaryNat k).length) :
    (pre ++ (encodeBinaryNatToken k ++ rest)).getD (pre.length + 2 * j + 1) false =
      (encodeBinaryNat k)[j] := by
  rw [Nat.add_assoc, getD_append_right]
  have hassoc : encodeBinaryNatToken k ++ rest =
      (encodeBinaryNat k).flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest) := by
    simp [encodeBinaryNatToken_def, List.append_assoc]
  rw [hassoc, ((getD_doubleBits_append (encodeBinaryNat k) ([false, false] ++ rest) j).1 hj).2,
    List.getD_eq_getElem _ _ hj]

/-- Advance offset `pos` past one `encodeBinaryNatToken` in `L`. -/
def stepBinaryToken (L : List Bool) (pos : ℕ) : ℕ :=
  pos + 2 * binaryTokenBitLen L pos + 2

/-- Definitional unfolding of `stepBinaryToken`. -/
theorem stepBinaryToken_def (L : List Bool) (pos : ℕ) :
    stepBinaryToken L pos = pos + 2 * binaryTokenBitLen L pos + 2 := rfl

lemma stepBinaryToken_le_add (L : List Bool) (pos : ℕ) :
    stepBinaryToken L pos ≤ pos + 2 * L.length + 2 := by
  have h := binaryTokenBitLen_le_length L pos
  dsimp only [stepBinaryToken]
  omega

/-- `stepBinaryToken` is computable in polynomial time. -/
theorem stepBinaryToken_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ stepBinaryToken p.1 p.2) :=
  (((psnd.prodMk (((pconst 2).prodMk binaryTokenBitLen_computableInPolyTime).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_add_unary).prodMk (pconst 2)).comp
    computableInPolyTime_add_unary

/-- Stepping past `encodeBinaryNatToken k` at `pre.length` lands at
`(pre ++ encodeBinaryNatToken k).length`. -/
theorem stepBinaryToken_encodeBinaryNatToken_append (pre : List Bool) (k : ℕ) (rest : List Bool) :
    stepBinaryToken (pre ++ (encodeBinaryNatToken k ++ rest)) pre.length =
      (pre ++ encodeBinaryNatToken k).length := by
  rw [stepBinaryToken_def, binaryTokenBitLen_encodeBinaryNatToken_append, List.length_append,
    length_encodeBinaryNatToken]
  omega

/-- Extract the raw bit slice of the `encodeBinaryNatToken` starting at `pos` in `L`. -/
def readBinaryTokenRaw (L : List Bool) (pos : ℕ) : List Bool :=
  (List.range (2 * binaryTokenBitLen L pos + 2)).map fun j ↦ L.getD (pos + j) false

/-- Definitional unfolding of `readBinaryTokenRaw`. -/
theorem readBinaryTokenRaw_def (L : List Bool) (pos : ℕ) :
    readBinaryTokenRaw L pos =
      (List.range (2 * binaryTokenBitLen L pos + 2)).map fun j ↦ L.getD (pos + j) false := rfl

/-- `readBinaryTokenRaw` is computable in polynomial time. -/
theorem readBinaryTokenRaw_computableInPolyTime :
    ComputableInPolyTime PairBitsNat BitsEnc (fun p ↦ readBinaryTokenRaw p.1 p.2) := by
  let enc := encodeProdList PairBitsNat unaryUnit
  have hBound : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ 2 * binaryTokenBitLen p.1 p.2 + 2) :=
    ((((pconst 2).prodMk binaryTokenBitLen_computableInPolyTime).comp
      computableInPolyTime_mul_unary).prodMk (pconst 2)).comp computableInPolyTime_add_unary
  have hElem : ComputableInPolyTime enc encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1.getD (q.1.2 + q.2) false) :=
    (((pfst.comp pfst).prodMk (((pfst.comp psnd).prodMk psnd).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply]
  exact hBound.build_bool_list hElem

/-- Correctness of `readBinaryTokenRaw` at an exact binary token boundary `pre.length`. -/
theorem readBinaryTokenRaw_encodeBinaryNatToken_append (pre : List Bool) (k : ℕ)
    (rest : List Bool) :
    readBinaryTokenRaw (pre ++ (encodeBinaryNatToken k ++ rest)) pre.length =
      encodeBinaryNatToken k := by
  rw [readBinaryTokenRaw_def, binaryTokenBitLen_encodeBinaryNatToken_append]
  have hlen : 2 * (encodeBinaryNat k).length + 2 = (encodeBinaryNatToken k).length :=
    (length_encodeBinaryNatToken k).symm
  rw [hlen]
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp only [List.length_map, List.length_range] at hj1
  simp only [List.getElem_map, List.getElem_range, getD_append_right]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj2]

/-- Advance offset `pos` past one `encodeRatTokens` block (`[sign, binary(num), binary(den)]`). -/
def stepRatTokens (L : List Bool) (pos : ℕ) : ℕ :=
  stepBinaryToken L (stepBinaryToken L (skipUnaryTokens L pos 1))

/-- Definitional unfolding of `stepRatTokens`. -/
theorem stepRatTokens_def (L : List Bool) (pos : ℕ) :
    stepRatTokens L pos = stepBinaryToken L (stepBinaryToken L (skipUnaryTokens L pos 1)) := rfl

lemma stepRatTokens_le_add (L : List Bool) (pos : ℕ) :
    stepRatTokens L pos ≤ pos + 5 * L.length + 5 := by
  have h1 := skipUnaryTokens_le_add L pos 1
  have h2 := stepBinaryToken_le_add L (skipUnaryTokens L pos 1)
  have h3 := stepBinaryToken_le_add L (stepBinaryToken L (skipUnaryTokens L pos 1))
  dsimp only [stepRatTokens]
  omega

/-- `stepRatTokens` is computable in polynomial time. -/
theorem stepRatTokens_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ stepRatTokens p.1 p.2) := by
  have h1 : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ skipUnaryTokens p.1 p.2 1) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 1)).comp
      skipUnaryTokens_computableInPolyTime
  have h2 : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ stepBinaryToken p.1 (skipUnaryTokens p.1 p.2 1)) :=
    (pfst.prodMk h1).comp stepBinaryToken_computableInPolyTime
  exact (pfst.prodMk h2).comp stepBinaryToken_computableInPolyTime

/-- Stepping past `encodeRatTokens q` at `pre.length` lands at
`(pre ++ encodeRatTokens q).length`. -/
theorem stepRatTokens_encodeRatTokens_append (pre : List Bool) (q : ℚ) (rest : List Bool) :
    stepRatTokens (pre ++ (encodeRatTokens q ++ rest)) pre.length =
      (pre ++ encodeRatTokens q).length := by
  rw [stepRatTokens_def, encodeRatTokens_def]
  set s := if q < 0 then 1 else 0
  have h1 : pre ++ ((encodeUnaryNat s ++ encodeBinaryNatToken q.num.natAbs ++
      encodeBinaryNatToken q.den) ++ rest) =
      pre ++ (encodeUnaryNat s ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat s ++
      (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) =
      (pre ++ encodeUnaryNat s) ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest)) := by
    simp [List.append_assoc]
  have h3 : (pre ++ encodeUnaryNat s) ++
      (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest)) =
      (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken q.num.natAbs) ++
        (encodeBinaryNatToken q.den ++ rest) := by
    simp [List.append_assoc]
  have hlen1 : pre.length + s + 1 = (pre ++ encodeUnaryNat s).length := by
    simp [length_encodeUnaryNat]; omega
  rw [h1, skipUnaryTokens_one_encodeUnaryNat, hlen1, h2,
    stepBinaryToken_encodeBinaryNatToken_append, h3,
    stepBinaryToken_encodeBinaryNatToken_append]
  simp [List.append_assoc]

/-- Advance offset `pos` past one `(row, col, q)` Gram entry/term block. -/
def stepGramPairRat (L : List Bool) (pos : ℕ) : ℕ :=
  stepRatTokens L (skipUnaryTokens L pos 2)

/-- Definitional unfolding of `stepGramPairRat`. -/
theorem stepGramPairRat_def (L : List Bool) (pos : ℕ) :
    stepGramPairRat L pos = stepRatTokens L (skipUnaryTokens L pos 2) := rfl

lemma stepGramPairRat_le_add (L : List Bool) (pos : ℕ) :
    stepGramPairRat L pos ≤ pos + 7 * L.length + 7 := by
  have h1 := skipUnaryTokens_le_add L pos 2
  have h2 := stepRatTokens_le_add L (skipUnaryTokens L pos 2)
  dsimp only [stepGramPairRat]
  omega

/-- `stepGramPairRat` is computable in polynomial time. -/
theorem stepGramPairRat_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ stepGramPairRat p.1 p.2) := by
  have h1 : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ skipUnaryTokens p.1 p.2 2) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 2)).comp
      skipUnaryTokens_computableInPolyTime
  exact (pfst.prodMk h1).comp stepRatTokens_computableInPolyTime

/-- Stepping past `encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q` at `pre.length`. -/
theorem stepGramPairRat_encode_append (pre : List Bool) (a b : ℕ) (q : ℚ) (rest : List Bool) :
    stepGramPairRat
        (pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest))
        pre.length =
      (pre ++ (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q)).length := by
  rw [stepGramPairRat_def]
  have h1 : pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest) =
      pre ++ (encodeUnaryNat a ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat a ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest))) =
      (pre ++ encodeUnaryNat a) ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest)) := by
    simp [List.append_assoc]
  have h3 : (pre ++ encodeUnaryNat a) ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest)) =
      (pre ++ encodeUnaryNat a ++ encodeUnaryNat b) ++ (encodeRatTokens q ++ rest) := by
    simp [List.append_assoc]
  have hlen1 : pre.length + a + 1 = (pre ++ encodeUnaryNat a).length := by
    simp [length_encodeUnaryNat]; omega
  have hlen2 : (pre ++ encodeUnaryNat a).length + b + 1 =
      (pre ++ encodeUnaryNat a ++ encodeUnaryNat b).length := by
    simp [length_encodeUnaryNat]; omega
  rw [h1, show (2 : ℕ) = 1 + 1 from rfl, skipUnaryTokens_succ,
    readUnaryToken_encodeUnaryNat_append, hlen1, h2, skipUnaryTokens_one_encodeUnaryNat,
    hlen2, h3, stepRatTokens_encodeRatTokens_append]
  simp [List.append_assoc]

/-- Advance offset `pos` across `count` consecutive `(row, col, q)` Gram entry/term blocks. -/
def skipGramPairRats (L : List Bool) (pos count : ℕ) : ℕ :=
  Nat.iterate (stepGramPairRat L) count pos

/-- Definitional unfolding of `skipGramPairRats`. -/
theorem skipGramPairRats_def (L : List Bool) (pos count : ℕ) :
    skipGramPairRats L pos count = Nat.iterate (stepGramPairRat L) count pos := rfl

@[simp] lemma skipGramPairRats_zero (L : List Bool) (pos : ℕ) :
    skipGramPairRats L pos 0 = pos := rfl

lemma skipGramPairRats_succ_right (L : List Bool) (pos count : ℕ) :
    skipGramPairRats L pos (count + 1) = stepGramPairRat L (skipGramPairRats L pos count) :=
  Function.iterate_succ_apply' _ count pos

lemma skipGramPairRats_le_add (L : List Bool) (pos count : ℕ) :
    skipGramPairRats L pos count ≤ pos + count * (7 * L.length + 7) := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [skipGramPairRats_succ_right]
    have h1 := stepGramPairRat_le_add L (skipGramPairRats L pos k)
    have hmul : (k + 1) * (7 * L.length + 7) = k * (7 * L.length + 7) + (7 * L.length + 7) :=
      Nat.add_one_mul k (7 * L.length + 7)
    omega

/-- `skipGramPairRats` is computable in polynomial time. -/
theorem skipGramPairRats_computableInPolyTime :
    ComputableInPolyTime (encodeProdList PairBitsNat unaryUnit) unaryUnit
      (fun q ↦ skipGramPairRats q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList PairBitsNat unaryUnit
  let init : (List Bool × ℕ) × ℕ → List Bool := fun q ↦ List.replicate q.1.2 true
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun st ↦
    List.replicate (stepGramPairRat st.1.1.1.1 st.2.length) true
  have hinv : ∀ q k,
      iterUnary step init q k = List.replicate (skipGramPairRats q.1.1 q.1.2 k) true := by
    intro q k
    induction k with
    | zero => simp [init, skipGramPairRats_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, skipGramPairRats_succ_right]
      simp [step]
  have hstep_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) BitsEnc) BitsEnc step := by
    let encStep := encodeProdList (encodeProdList enc unaryUnit) BitsEnc
    have hL : ComputableInPolyTime encStep BitsEnc (fun st ↦ st.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp pfst
    have hLen : ComputableInPolyTime encStep unaryUnit (fun st ↦ st.2.length) :=
      psnd.comp (computableInPolyTime_length BitsEnc)
    have hNext : ComputableInPolyTime encStep unaryUnit
        (fun st ↦ stepGramPairRat st.1.1.1.1 st.2.length) :=
      (hL.prodMk hLen).comp stepGramPairRat_computableInPolyTime
    exact (hNext.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let X := Polynomial.X (R := ℕ)
  let boundPoly : Polynomial ℕ := X + X * (Polynomial.C 7 * X + Polynomial.C 7)
  have hiter := psnd.iterate_unary (ea := enc) (init := init) (step := step)
    (((pfst.comp psnd).prodMk (pconst true)).comp computableInPolyTime_list_replicate)
    hstep_poly boundPoly fun ⟨⟨L, pos⟩, count⟩ j hj ↦ by
      rw [hinv ((L, pos), count) j, List.length_replicate]
      dsimp only at hj ⊢
      have hle := skipGramPairRats_le_add L pos j
      have hlen_enc : (enc ((L, pos), count)).length = L.length + pos + count := by
        simp only [enc, PairBitsNat, BitsEnc, length_encodeProdList, id_eq, length_unaryUnit]
      have hpoly : boundPoly.eval (L.length + pos + count) =
          (L.length + pos + count) +
            (L.length + pos + count) * (7 * (L.length + pos + count) + 7) := by
        simp [boundPoly, X]
      have hmul_le : j * (7 * L.length + 7) ≤
          (L.length + pos + count) * (7 * (L.length + pos + count) + 7) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [hlen_enc, hpoly]
      omega
  exact (hiter.comp (computableInPolyTime_length BitsEnc)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv q q.2]
    simp [BitsEnc]

end Papers.arxiv_2603_19976
