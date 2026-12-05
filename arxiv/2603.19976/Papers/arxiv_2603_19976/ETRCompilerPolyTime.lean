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

public import Papers.arxiv_2603_19976.ETRPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Level Polynomial Expression Compiler (`compilePolyExprBits`)

Implements the bit-level compiler for `RawBuilder.compilePolyExpr` along with growth bounds and
polynomial-time computability (`compilePolyExprBits_spec`,
`compilePolyExprBits_computableInPolyTime`).

## Main declarations

- `compilePolyExprBits`
- `compilePolyExprBits_spec`
- `compilePolyExprBits_computableInPolyTime`
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Turing Computability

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

private lemma rToken {α αΓ : Type} [Finite αΓ] (idx : ℕ) {ea : α → List αΓ}
    {fL : α → List Bool} {fPos : α → ℕ}
    (hfL : ComputableInPolyTime ea BitsEnc fL)
    (hfPos : ComputableInPolyTime ea unaryUnit fPos) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ readNthUnaryToken (fL x) (fPos x) idx) :=
  ((hfL.prodMk hfPos).prodMk (pconst idx)).comp readNthUnaryToken_computableInPolyTime

private lemma packState5_computableInPolyTime {α αΓ : Type} {ea : α → List αΓ}
    {fa fb fc fd fnv : α → ℕ} {fcs : α → List Bool}
    (ha : ComputableInPolyTime ea unaryUnit fa)
    (hb : ComputableInPolyTime ea unaryUnit fb)
    (hc : ComputableInPolyTime ea unaryUnit fc)
    (hd : ComputableInPolyTime ea unaryUnit fd)
    (hnv : ComputableInPolyTime ea unaryUnit fnv)
    (hcs : ComputableInPolyTime ea BitsEnc fcs) :
    ComputableInPolyTime ea BitsEnc
      (fun x ↦ packState5 (fa x) (fb x) (fc x) (fd x) (fnv x) (fcs x)) :=
  appendBits_computableInPolyTime
    (((ha.prodMk hb).prodMk (hc.prodMk (hd.prodMk hnv))).comp encode5Tokens_computableInPolyTime)
    hcs

private lemma unpackState5_tokens (a b c d nv : ℕ) (cs : List Bool) :
    let bs := packState5 a b c d nv cs
    readUnaryToken bs 0 = a ∧
      readNthUnaryToken bs 0 1 = b ∧
      readNthUnaryToken bs 0 2 = c ∧
      readNthUnaryToken bs 0 3 = d ∧
      readNthUnaryToken bs 0 4 = nv ∧
      dropTokensBits bs 5 = cs := by
  simp only [packState5_def, readNthUnaryToken_def, dropTokensBits_def]
  have h1 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
      [] ++ (encodeUnaryNat a ++ (encodeUnaryNat b ++ (encodeUnaryNat c ++
        (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs))))) := by simp [List.append_assoc]
  have ha : readUnaryToken (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 = a := by
    rw [h1]; exact readUnaryToken_encodeUnaryNat_append [] a _
  have hs1 : skipUnaryTokens (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 1 = (encodeUnaryNat a).length := by
    rw [h1]
    simpa using skipUnaryTokens_one_encodeUnaryNat [] a
      (encodeUnaryNat b ++ (encodeUnaryNat c ++ (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs))))
  have hs2 : skipUnaryTokens (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 2 =
      (encodeUnaryNat a ++ encodeUnaryNat b).length := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, skipUnaryTokens_def, Function.iterate_add_apply]
    change skipUnaryTokens _ (skipUnaryTokens _ 0 1) 1 = _
    rw [hs1]
    have h2 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a) ++ (encodeUnaryNat b ++ (encodeUnaryNat c ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs)))) := by simp [List.append_assoc]
    rw [h2, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  have hs3 : skipUnaryTokens (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 3 =
      (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c).length := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, skipUnaryTokens_def, Function.iterate_add_apply]
    change skipUnaryTokens _ (skipUnaryTokens _ 0 2) 1 = _
    rw [hs2]
    have h3 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b) ++ (encodeUnaryNat c ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs))) := by simp [List.append_assoc]
    rw [h3, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  have hs4 : skipUnaryTokens (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 4 =
      (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++ encodeUnaryNat d).length := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, skipUnaryTokens_def, Function.iterate_add_apply]
    change skipUnaryTokens _ (skipUnaryTokens _ 0 3) 1 = _
    rw [hs3]
    have h4 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c) ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs)) := by simp [List.append_assoc]
    rw [h4, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  have hs5 : skipUnaryTokens (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv ++ cs) 0 5 =
      (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv).length := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, skipUnaryTokens_def, Function.iterate_add_apply]
    change skipUnaryTokens _ (skipUnaryTokens _ 0 4) 1 = _
    rw [hs4]
    have h5 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++ encodeUnaryNat d) ++
          (encodeUnaryNat nv ++ cs) := by simp [List.append_assoc]
    rw [h5, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]
    have h2 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a) ++ (encodeUnaryNat b ++ (encodeUnaryNat c ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs)))) := by simp [List.append_assoc]
    rw [h2]; exact readUnaryToken_encodeUnaryNat_append _ b _
  · rw [hs2]
    have h3 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b) ++ (encodeUnaryNat c ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs))) := by
      simp [List.append_assoc]
    rw [h3]; exact readUnaryToken_encodeUnaryNat_append _ c _
  · rw [hs3]
    have h4 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c) ++
          (encodeUnaryNat d ++ (encodeUnaryNat nv ++ cs)) := by
      simp [List.append_assoc]
    rw [h4]; exact readUnaryToken_encodeUnaryNat_append _ d _
  · rw [hs4]
    have h5 : encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs =
        (encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++ encodeUnaryNat d) ++
          (encodeUnaryNat nv ++ cs) := by simp [List.append_assoc]
    rw [h5]; exact readUnaryToken_encodeUnaryNat_append _ nv cs
  · rw [hs5]
    set pre := encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
      encodeUnaryNat d ++ encodeUnaryNat nv
    have hsub : (pre ++ cs).length - pre.length = cs.length := by simp
    rw [hsub]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp

/-- Polynomial-increment bounded-iteration combinator for 5-slot `packState5` bit machines,
allowing both the register increment `stepInc : Polynomial ℕ` and the tail-growth multiplier
`stepScale : Polynomial ℕ` to be polynomials in the input length `M = (ea x).length`. -/
private lemma iterate_packState5_polyStep_computableInPolyTime {α αΓ : Type}
    {ea : α → List αΓ}
    {fn : α → ℕ} {finit : α → List Bool}
    {fa fb fc fd fnv : (α × ℕ) × List Bool → ℕ}
    {fnextCs : (α × ℕ) × List Bool → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hinit : ComputableInPolyTime ea BitsEnc finit)
    (hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) BitsEnc) BitsEnc
      (fun w ↦ packState5 (fa w) (fb w) (fc w) (fd w) (fnv w) (fnextCs w)))
    (stepInc stepScale : Polynomial ℕ) (B0 E : ℕ)
    (hB0 : ∀ x,
      readUnaryToken (finit x) 0 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 1 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 2 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 3 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 4 ≤ B0 * (ea x).length + B0 ∧
      (finit x).length ≤ (5 * (B0 * (ea x).length + B0) + 5) + B0 * (ea x).length)
    (hN_le : ∀ x, fn x ≤ B0 * (ea x).length + B0)
    (hStepBound : ∀ (x : α) (t : ℕ) (s : List Bool) (B : ℕ),
      readUnaryToken s 0 ≤ B →
      readNthUnaryToken s 0 1 ≤ B →
      readNthUnaryToken s 0 2 ≤ B →
      readNthUnaryToken s 0 3 ≤ B →
      readNthUnaryToken s 0 4 ≤ B →
      let C := stepInc.eval (ea x).length
      let D := stepScale.eval (ea x).length
      fa ((x, t), s) ≤ B + C ∧
      fb ((x, t), s) ≤ B + C ∧
      fc ((x, t), s) ≤ B + C ∧
      fd ((x, t), s) ≤ B + C ∧
      fnv ((x, t), s) ≤ B + C ∧
      (fnextCs ((x, t), s)).length ≤ (dropTokensBits s 5).length + D * (B + C) + E) :
    ComputableInPolyTime ea BitsEnc
      (fun x ↦ iterUnary
        (fun w ↦ packState5 (fa w) (fb w) (fc w) (fd w) (fnv w) (fnextCs w))
        finit x (fn x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun w ↦
    packState5 (fa w) (fb w) (fc w) (fd w) (fnv w) (fnextCs w)
  let X := Polynomial.X (R := ℕ)
  let pR0 : Polynomial ℕ := Polynomial.C B0 * X + Polynomial.C B0
  let pBmax : Polynomial ℕ := pR0 + pR0 * stepInc
  let boundPoly : Polynomial ℕ :=
    (Polynomial.C 5 * pR0 + Polynomial.C 5 + Polynomial.C B0 * X) +
      pR0 * (Polynomial.C 5 * pBmax + Polynomial.C 5 + stepScale * pBmax + Polynomial.C E)
  refine hn.iterate_unary (ea := ea) (init := finit) (step := step) hinit hstep boundPoly ?_
  intro x j hj
  set M := (ea x).length
  set R0 := B0 * M + B0
  set C := stepInc.eval M
  set D := stepScale.eval M
  have hinv : ∀ t ≤ fn x,
      let st := iterUnary step finit x t
      readUnaryToken st 0 ≤ R0 + t * C ∧
      readNthUnaryToken st 0 1 ≤ R0 + t * C ∧
      readNthUnaryToken st 0 2 ≤ R0 + t * C ∧
      readNthUnaryToken st 0 3 ≤ R0 + t * C ∧
      readNthUnaryToken st 0 4 ≤ R0 + t * C ∧
      st.length ≤ (5 * R0 + 5 + B0 * M) +
        t * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) := by
    intro t ht
    induction t with
    | zero =>
      rcases hB0 x with ⟨h0, h1, h2, h3, h4, hl⟩
      simp only [iterUnary_zero, Nat.zero_mul, Nat.add_zero]
      exact ⟨h0, h1, h2, h3, h4, hl⟩
    | succ t iht =>
      rcases iht (by omega) with ⟨h0, h1, h2, h3, h4, hl⟩
      rw [iterUnary_succ]
      dsimp only [step]
      set st := iterUnary step finit x t
      rcases hStepBound x t st (R0 + t * C) h0 h1 h2 h3 h4 with
        ⟨ha, hb, hc, hd, hnv, hex⟩
      have hC_eq : stepInc.eval (ea x).length = C := rfl
      have hD_eq : stepScale.eval (ea x).length = D := rfl
      have hB_succ : R0 + t * C + C = R0 + (t + 1) * C := by ring
      rw [hC_eq, hB_succ] at ha hb hc hd hnv hex
      rw [hD_eq] at hex
      rcases unpackState5_tokens (fa ((x, t), st)) (fb ((x, t), st)) (fc ((x, t), st))
        (fd ((x, t), st)) (fnv ((x, t), st)) (fnextCs ((x, t), st)) with
        ⟨u0, u1, u2, u3, u4, _⟩
      rw [u0, u1, u2, u3, u4]
      have hN : fn x ≤ R0 := hN_le x
      have hR_le : R0 + (t + 1) * C ≤ R0 + R0 * C := by
        have : (t + 1) * C ≤ R0 * C := Nat.mul_le_mul_right C (by omega)
        omega
      have hstep_le : 5 * (R0 + (t + 1) * C) + 5 + D * (R0 + (t + 1) * C) + E ≤
          5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E := by
        have hD : D * (R0 + (t + 1) * C) ≤ D * (R0 + R0 * C) := Nat.mul_le_mul_left D hR_le
        omega
      have hdrop := length_dropTokensBits_le st 5
      have hlen_eq := length_packState5 (fa ((x, t), st)) (fb ((x, t), st)) (fc ((x, t), st))
        (fd ((x, t), st)) (fnv ((x, t), st)) (fnextCs ((x, t), st))
      have hmul : (t + 1) * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) =
          t * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) +
          (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) := by ring
      exact ⟨ha, hb, hc, hd, hnv, by omega⟩
  rcases hinv j hj with ⟨_, _, _, _, _, hl⟩
  have hpoly : boundPoly.eval M =
      (5 * R0 + 5 + B0 * M) +
        R0 * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) := by
    simp [boundPoly, pBmax, pR0, X, R0, C, D, M]
  rw [hpoly]
  have hN : fn x ≤ R0 := hN_le x
  have hmul : j * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) ≤
      R0 * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Growth bound on `natConstBits`. -/
private lemma natConstBits_bound (L : List Bool) (magPos : ℕ) (bs : List Bool) :
    let st := natConstBits L magPos bs
    let bLen := binaryTokenBitLen L magPos
    let nv := readNthUnaryToken bs 0 4
    let cs := dropTokensBits bs 5
    readUnaryToken st 0 ≤ nv + 2 * bLen + 1 ∧
    readNthUnaryToken st 0 1 = readNthUnaryToken bs 0 1 ∧
    readNthUnaryToken st 0 2 = readNthUnaryToken bs 0 2 ∧
    readNthUnaryToken st 0 4 ≤ nv + 2 * bLen ∧
    (dropTokensBits st 5).length ≤ cs.length + bLen * (5 * (nv + 2 * bLen) + 12) := by
  dsimp only
  rw [natConstBits_def]
  set bLen := binaryTokenBitLen L magPos
  set nv := readNthUnaryToken bs 0 4
  set cs := dropTokensBits bs 5
  let initNC : (List Bool × ℕ) × List Bool → List Bool := fun q ↦
    packState5 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
      (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)
  have hinv : ∀ t ≤ bLen,
      let st := iterUnary natConstStepBits initNC ((L, magPos), bs) t
      readUnaryToken st 0 ≤ nv + 2 * t + 1 ∧
      readNthUnaryToken st 0 1 = readNthUnaryToken bs 0 1 ∧
      readNthUnaryToken st 0 2 = readNthUnaryToken bs 0 2 ∧
      readNthUnaryToken st 0 4 ≤ nv + 2 * t ∧
      (dropTokensBits st 5).length ≤ cs.length + t * (5 * (nv + 2 * bLen) + 12) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only [initNC]
      rcases unpackState5_tokens 1 (readNthUnaryToken bs 0 1) (readNthUnaryToken bs 0 2)
        (readNthUnaryToken bs 0 3) nv cs with ⟨u0, u1, u2, _, u4, ucs⟩
      rw [iterUnary_zero, u0, u1, u2, u4, ucs]
      exact ⟨by omega, rfl, rfl, by omega, by simp⟩
    | succ t iht =>
      rcases iht (by omega) with ⟨h0, h1, h2, h4, hcs⟩
      rw [iterUnary_succ, natConstStepBits_def]
      dsimp only
      set st := iterUnary natConstStepBits initNC ((L, magPos), bs) t
      set bit := L.getD (magPos + 2 * (binaryTokenBitLen L magPos - 1 - t) + 1) false
      set dblCs := encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken st 0 4) ++
        encodeUnaryNat (readUnaryToken st 0) ++ encodeUnaryNat (readUnaryToken st 0)
      set add1Cs := encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken st 0 4 + 1) ++
        encodeUnaryNat (readNthUnaryToken st 0 4) ++ encodeUnaryNat 0
      rcases unpackState5_tokens
        (if bit then readNthUnaryToken st 0 4 + 1 else readNthUnaryToken st 0 4)
        (readNthUnaryToken st 0 1) (readNthUnaryToken st 0 2) (readNthUnaryToken st 0 3)
        (if bit then readNthUnaryToken st 0 4 + 2 else readNthUnaryToken st 0 4 + 1)
        (dropTokensBits st 5 ++ (if bit then dblCs ++ add1Cs else dblCs)) with
        ⟨u0, u1, u2, _, u4, ucs⟩
      rw [u0, u1, u2, u4, ucs, h1, h2]
      have hmul : (t + 1) * (5 * (nv + 2 * bLen) + 12) =
          t * (5 * (nv + 2 * bLen) + 12) + (5 * (nv + 2 * bLen) + 12) := by ring
      cases bit <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, dblCs, add1Cs,
          length_encodeUnaryNat] <;>
        refine ⟨by omega, trivial, trivial, by omega, by omega⟩
  exact hinv bLen (le_refl _)

private lemma compileMonomialProdStepBits_def
    (w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool) :
    compileMonomialProdStepBits w =
      let vLenPos := stepBinaryToken w.1.1.1.1 (skipUnaryTokens w.1.1.1.1 w.1.1.1.2.2 1)
      let v := readNthUnaryToken w.1.1.1.1 (skipUnaryTokens w.1.1.1.1 vLenPos 1) w.1.2
      let p1 := readUnaryToken w.2 0
      let p2 := readNthUnaryToken w.2 0 1
      let nv := readNthUnaryToken w.2 0 4
      let q1 := 2 + v
      let q2 := 2 + w.1.1.1.2.1 + v
      packState5 (nv + 2) (nv + 5) 0 0 (nv + 6)
        (dropTokensBits w.2 5 ++
          ((encodeUnaryNat 2 ++ encodeUnaryNat nv ++ encodeUnaryNat p1 ++ encodeUnaryNat q1) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (nv + 1) ++
             encodeUnaryNat p2 ++ encodeUnaryNat q2) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (nv + 2) ++
             encodeUnaryNat nv ++ encodeUnaryNat (nv + 1)) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (nv + 3) ++
             encodeUnaryNat p1 ++ encodeUnaryNat q2) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (nv + 4) ++
             encodeUnaryNat p2 ++ encodeUnaryNat q1) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (nv + 5) ++
             encodeUnaryNat (nv + 3) ++ encodeUnaryNat (nv + 4)))) := rfl

/-- Growth bound on `compileMonomialBits`. -/
private lemma compileMonomialBits_bound (L : List Bool) (m pos : ℕ) (bs : List Bool)
    (hm : m ≤ L.length) :
    let stMon := compileMonomialBits L m pos bs
    let nv := readNthUnaryToken bs 0 4
    let cs := dropTokensBits bs 5
    let M := L.length
    readUnaryToken stMon 0 ≤ nv + 8 * M + 2 ∧
    readNthUnaryToken stMon 0 1 ≤ nv + 8 * M + 2 ∧
    readNthUnaryToken stMon 0 4 ≤ nv + 8 * M + 2 ∧
    (dropTokensBits stMon 5).length ≤
      cs.length + 7 * M * (24 * (nv + 8 * M + 2) + 24) + 8 * (nv + 8 * M + 2) + 8 := by
  dsimp only
  rw [compileMonomialBits_def]
  dsimp only
  set M := L.length
  set nv := readNthUnaryToken bs 0 4
  set cs := dropTokensBits bs 5
  set magPos := skipUnaryTokens L pos 1
  set vLenPos := stepBinaryToken L magPos
  set vLen := readUnaryToken L vLenPos
  set bLen := binaryTokenBitLen L magPos
  have hvLen_le : vLen ≤ M := readUnaryToken_le_length L _
  have hbLen_le : bLen ≤ M := binaryTokenBitLen_le_length L _
  let initCM : ((List Bool × (ℕ × ℕ)) × List Bool) → List Bool := fun q ↦
    packState5 0 1 0 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)
  have hprod : ∀ k ≤ vLen,
      let stP := iterUnary compileMonomialProdStepBits initCM ((L, (m, pos)), bs) k
      readUnaryToken stP 0 ≤ nv + 6 * k ∧
      readNthUnaryToken stP 0 1 ≤ nv + 6 * k + 1 ∧
      readNthUnaryToken stP 0 4 ≤ nv + 6 * k ∧
      (dropTokensBits stP 5).length ≤ cs.length + 6 * k * (4 * (nv + 8 * M + 2) + 4) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [initCM]
      rcases unpackState5_tokens 0 1 0 0 nv cs with ⟨u0, u1, _, _, u4, ucs⟩
      rw [iterUnary_zero, u0, u1, u4, ucs]
      exact ⟨Nat.zero_le _, by omega, by omega, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨h0, h1, h4, hcs⟩
      rw [iterUnary_succ, compileMonomialProdStepBits_def]
      dsimp only
      set stP := iterUnary compileMonomialProdStepBits initCM ((L, (m, pos)), bs) k
      set v := readNthUnaryToken L
        (skipUnaryTokens L (stepBinaryToken L (skipUnaryTokens L pos 1)) 1) k
      have hv_le : v ≤ M := readUnaryToken_le_length L _
      rcases unpackState5_tokens (readNthUnaryToken stP 0 4 + 2) (readNthUnaryToken stP 0 4 + 5)
        0 0 (readNthUnaryToken stP 0 4 + 6)
        (dropTokensBits stP 5 ++
          ((encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stP 0 4) ++
            encodeUnaryNat (readUnaryToken stP 0) ++ encodeUnaryNat (2 + v)) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stP 0 4 + 1) ++
            encodeUnaryNat (readNthUnaryToken stP 0 1) ++ encodeUnaryNat (2 + m + v)) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken stP 0 4 + 2) ++
            encodeUnaryNat (readNthUnaryToken stP 0 4) ++
            encodeUnaryNat (readNthUnaryToken stP 0 4 + 1)) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stP 0 4 + 3) ++
            encodeUnaryNat (readUnaryToken stP 0) ++ encodeUnaryNat (2 + m + v)) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stP 0 4 + 4) ++
            encodeUnaryNat (readNthUnaryToken stP 0 1) ++ encodeUnaryNat (2 + v)) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken stP 0 4 + 5) ++
            encodeUnaryNat (readNthUnaryToken stP 0 4 + 3) ++
            encodeUnaryNat (readNthUnaryToken stP 0 4 + 4)))) with
        ⟨u0, u1, _, _, u4, ucs⟩
      rw [u0, u1, u4, ucs]
      simp only [List.length_append, length_encodeUnaryNat]
      have hadd_le : 6 * (k + 1) * (4 * (nv + 8 * M + 2) + 4) =
          6 * k * (4 * (nv + 8 * M + 2) + 4) + 6 * (4 * (nv + 8 * M + 2) + 4) := by ring
      refine ⟨by omega, by omega, by omega, by omega⟩
  rcases hprod vLen (le_refl _) with ⟨hp1, hp2, hnvP, hcsP⟩
  set stProd := iterUnary compileMonomialProdStepBits initCM ((L, (m, pos)), bs) vLen
  have hcb := natConstBits_bound L magPos (packState5 0 (readUnaryToken stProd 0)
    (readNthUnaryToken stProd 0 1) 0 (readNthUnaryToken stProd 0 4) (dropTokensBits stProd 5))
  dsimp only at hcb
  rcases unpackState5_tokens 0 (readUnaryToken stProd 0) (readNthUnaryToken stProd 0 1) 0
    (readNthUnaryToken stProd 0 4) (dropTokensBits stProd 5) with ⟨_, up1, up2, _, unvP, ucsP⟩
  rw [up1, up2, unvP, ucsP] at hcb
  rcases hcb with ⟨hrc, hsp1, hsp2, hnvC, hcsC⟩
  set stConst := natConstBits L magPos (packState5 0 (readUnaryToken stProd 0)
    (readNthUnaryToken stProd 0 1) 0 (readNthUnaryToken stProd 0 4) (dropTokensBits stProd 5))
  have hcsC' : (dropTokensBits stConst 5).length ≤
      (dropTokensBits stProd 5).length +
        bLen * (5 * (readNthUnaryToken stProd 0 4 + 2 * bLen) + 12) := hcsC
  set out1 := if readUnaryToken L pos = 1 then readNthUnaryToken stConst 0 4 + 1
    else readNthUnaryToken stConst 0 4
  set out2 := if readUnaryToken L pos = 1 then readNthUnaryToken stConst 0 4
    else readNthUnaryToken stConst 0 4 + 1
  rcases unpackState5_tokens out1 out2 0 0 (readNthUnaryToken stConst 0 4 + 2)
    (dropTokensBits stConst 5 ++
      ((encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stConst 0 4) ++
        encodeUnaryNat (readNthUnaryToken stConst 0 1) ++
        encodeUnaryNat (readUnaryToken stConst 0)) ++
       (encodeUnaryNat 2 ++ encodeUnaryNat (readNthUnaryToken stConst 0 4 + 1) ++
        encodeUnaryNat (readNthUnaryToken stConst 0 2) ++
        encodeUnaryNat (readUnaryToken stConst 0)))) with
    ⟨uo1, uo2, _, _, uonv, uocs⟩
  rw [uo1, uo2, uonv, uocs]
  simp only [List.length_append, length_encodeUnaryNat]
  have hmul_prod : 6 * vLen * (4 * (nv + 8 * M + 2) + 4) ≤ 6 * M * (4 * (nv + 8 * M + 2) + 4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hvLen_le)
  have hmul_const : bLen * (5 * (readNthUnaryToken stProd 0 4 + 2 * bLen) + 12) ≤
      M * (24 * (nv + 8 * M + 2) + 24) := by
    have h1 : 5 * (readNthUnaryToken stProd 0 4 + 2 * bLen) + 12 ≤
        24 * (nv + 8 * M + 2) + 24 := by omega
    exact Nat.mul_le_mul hbLen_le h1
  have h7M : 7 * M * (24 * (nv + 8 * M + 2) + 24) =
      6 * M * (24 * (nv + 8 * M + 2) + 24) + M * (24 * (nv + 8 * M + 2) + 24) := by ring
  have h6M : 6 * M * (4 * (nv + 8 * M + 2) + 4) ≤ 6 * M * (24 * (nv + 8 * M + 2) + 24) :=
    Nat.mul_le_mul_left _ (by omega)
  have hout1_le : out1 ≤ nv + 8 * M + 2 := by dsimp only [out1]; split_ifs <;> omega
  have hout2_le : out2 ≤ nv + 8 * M + 2 := by dsimp only [out2]; split_ifs <;> omega
  refine ⟨hout1_le, hout2_le, by omega, by omega⟩

/-- Bit-level implementation of `RawBuilder.compilePolyExpr` at offset `pos` in `L`.
Upon completion, register `a` holds `y_pos`, register `b` holds `y_neg`, register `c` holds
the offset right after `encodePolyExpr p`, register `e` holds `nextVar`, and the tail holds
`builderBits`. -/
def compilePolyExprBits (L : List Bool) (m pos : ℕ) (bs : List Bool) : List Bool :=
  let pLen := readUnaryToken L pos
  iterUnary
    (fun w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool ↦
      let acc1 := readUnaryToken w.2 0
      let acc2 := readNthUnaryToken w.2 0 1
      let mPos := readNthUnaryToken w.2 0 2
      let nv := readNthUnaryToken w.2 0 4
      let cs := dropTokensBits w.2 5
      let stMon := compileMonomialBits w.1.1.1.1 w.1.1.1.2.1 mPos (packState5 0 0 0 0 nv cs)
      let t1 := readUnaryToken stMon 0
      let t2 := readNthUnaryToken stMon 0 1
      let nvMon := readNthUnaryToken stMon 0 4
      let csMon := dropTokensBits stMon 5
      let nextMPos := skipPolyMonomialBits w.1.1.1.1 mPos
      packState5 nvMon (nvMon + 1) nextMPos 0 (nvMon + 2)
        (csMon ++
          ((encodeUnaryNat 1 ++ encodeUnaryNat nvMon ++ encodeUnaryNat acc1 ++ encodeUnaryNat t1) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (nvMon + 1) ++
             encodeUnaryNat acc2 ++ encodeUnaryNat t2))))
    (fun q ↦ packState5 1 1 (skipUnaryTokens q.1.1 q.1.2.2 1) 0
      (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
    ((L, (m, pos)), bs) pLen

/-- Specification of `compilePolyExprBits` against `RawBuilder.compilePolyExpr`. -/
lemma compilePolyExprBits_spec {m : ℕ} (pre suf : List Bool) (p : PolyExpr m)
    (a b c d : ℕ) (rb : RawBuilder) :
    let L := pre ++ (encodePolyExpr p ++ suf)
    compilePolyExprBits L m pre.length (packState5 a b c d rb.nextVar (builderBits rb)) =
      packState5 (rb.compilePolyExpr p).1.1 (rb.compilePolyExpr p).1.2
        (pre ++ encodePolyExpr p).length 0
        (rb.compilePolyExpr p).2.nextVar (builderBits (rb.compilePolyExpr p).2) := by
  dsimp only [compilePolyExprBits]
  have henc : encodePolyExpr p = encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial := rfl
  rw [henc]
  have hL : pre ++ ((encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial) ++ suf) =
      pre ++ (encodeUnaryNat p.length ++ (p.flatMap encodePolyMonomial ++ suf)) := by
    simp [List.append_assoc]
  have hpLen :
      readUnaryToken (pre ++ ((encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial) ++ suf))
        pre.length = p.length := by
    rw [hL]; exact readUnaryToken_encodeUnaryNat_append pre p.length _
  have hm0 :
      skipUnaryTokens (pre ++ ((encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial) ++ suf))
        pre.length 1 = (pre ++ encodeUnaryNat p.length).length := by
    rw [hL, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  rw [hpLen]
  set L := pre ++ ((encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial) ++ suf)
  have hfold : ∀ (k : ℕ) (hk : k ≤ p.length),
      let r := (p.take k).foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
          let rt := acc.2.compileMonomial t
          RawBuilder.addPair rt.2 acc.1 rt.1)
        ((1, 1), rb)
      iterUnary
        (fun w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool ↦
          let acc1 := readUnaryToken w.2 0
          let acc2 := readNthUnaryToken w.2 0 1
          let mPos := readNthUnaryToken w.2 0 2
          let nv := readNthUnaryToken w.2 0 4
          let cs := dropTokensBits w.2 5
          let stMon := compileMonomialBits w.1.1.1.1 w.1.1.1.2.1 mPos (packState5 0 0 0 0 nv cs)
          let t1 := readUnaryToken stMon 0
          let t2 := readNthUnaryToken stMon 0 1
          let nvMon := readNthUnaryToken stMon 0 4
          let csMon := dropTokensBits stMon 5
          let nextMPos := skipPolyMonomialBits w.1.1.1.1 mPos
          packState5 nvMon (nvMon + 1) nextMPos 0 (nvMon + 2)
            (csMon ++
              ((encodeUnaryNat 1 ++ encodeUnaryNat nvMon ++
                encodeUnaryNat acc1 ++ encodeUnaryNat t1) ++
               (encodeUnaryNat 1 ++ encodeUnaryNat (nvMon + 1) ++
                encodeUnaryNat acc2 ++ encodeUnaryNat t2))))
        (fun q ↦ packState5 1 1 (skipUnaryTokens q.1.1 q.1.2.2 1) 0
          (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
        ((L, (m, pre.length)), packState5 a b c d rb.nextVar (builderBits rb)) k =
      packState5 r.1.1 r.1.2
        (pre ++ encodeUnaryNat p.length ++ (p.take k).flatMap encodePolyMonomial).length 0
        r.2.nextVar (builderBits r.2) := by
    intro k hk
    induction k with
    | zero =>
      rcases unpackState5_tokens a b c d rb.nextVar (builderBits rb) with
        ⟨_, _, _, _, hnv, hcs⟩
      simp [iterUnary_zero, hm0, hnv, hcs]
    | succ k ih =>
      rw [iterUnary_succ]
      dsimp only
      rw [ih (by omega)]
      set r := (p.take k).foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
          let rt := acc.2.compileMonomial t
          RawBuilder.addPair rt.2 acc.1 rt.1)
        ((1, 1), rb)
      set preK := pre ++ encodeUnaryNat p.length ++ (p.take k).flatMap encodePolyMonomial
      rcases unpackState5_tokens r.1.1 r.1.2 preK.length 0 r.2.nextVar (builderBits r.2) with
        ⟨hacc1, hacc2, hmPos, _, hnv, hcs⟩
      rw [hacc1, hacc2, hmPos, hnv, hcs]
      have hdrop_k : p.drop k = p[k] :: p.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hL_split : L = preK ++ (encodePolyMonomial p[k] ++
          ((p.drop (k + 1)).flatMap encodePolyMonomial ++ suf)) := by
        have hsplit : p = p.take k ++ (p[k] :: p.drop (k + 1)) := by
          rw [← hdrop_k, List.take_append_drop]
        have hfm : p.flatMap encodePolyMonomial =
            (p.take k).flatMap encodePolyMonomial ++
              (encodePolyMonomial p[k] ++ (p.drop (k + 1)).flatMap encodePolyMonomial) := by
          conv_lhs => rw [hsplit]
          simp only [List.flatMap_append, List.flatMap_cons]
        dsimp only [L, preK]
        rw [hfm]
        simp [List.append_assoc]
      have hmon := compileMonomialBits_spec preK
        ((p.drop (k + 1)).flatMap encodePolyMonomial ++ suf) p[k] 0 0 0 0 r.2
      have hskip := skipPolyMonomialBits_eq preK
        ((p.drop (k + 1)).flatMap encodePolyMonomial ++ suf) p[k]
      rw [← hL_split] at hmon hskip
      rw [hmon, hskip]
      set rt := r.2.compileMonomial p[k]
      rcases unpackState5_tokens rt.1.1 rt.1.2 0 0 rt.2.nextVar (builderBits rt.2) with
        ⟨ht1, ht2, _, _, hnvMon, hcsMon⟩
      rw [ht1, ht2, hnvMon, hcsMon]
      have htake : p.take (k + 1) = p.take k ++ [p[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hpre_succ : preK ++ encodePolyMonomial p[k] =
          pre ++ encodeUnaryNat p.length ++ (p.take (k + 1)).flatMap encodePolyMonomial := by
        dsimp only [preK]
        rw [htake, List.flatMap_append]
        simp [List.append_assoc]
      rw [hpre_succ]
      dsimp only [rt, r]
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [RawBuilder.addPair_def, RawBuilder.freshAdd_def, builderBits_def,
        encodeRawAMIConstraint_def, List.append_assoc]
  have hres := hfold p.length (le_refl _)
  rw [List.take_length, List.append_assoc] at hres
  exact hres

/-- Growth bound on `compilePolyExprBits` when `m ≤ L.length`. -/
lemma compilePolyExprBits_bound (L : List Bool) (m pos : ℕ) (bs : List Bool)
    (hm : m ≤ L.length) :
    let stPoly := compilePolyExprBits L m pos bs
    let nv := readNthUnaryToken bs 0 4
    let cs := dropTokensBits bs 5
    let M := L.length
    readUnaryToken stPoly 0 ≤ nv + M * (8 * M + 4) + 1 ∧
    readNthUnaryToken stPoly 0 1 ≤ nv + M * (8 * M + 4) + 1 ∧
    readNthUnaryToken stPoly 0 2 ≤ pos + (M + 1) + M * (M ^ 2 + 5 * M + 4) ∧
    readNthUnaryToken stPoly 0 4 ≤ nv + M * (8 * M + 4) ∧
    (dropTokensBits stPoly 5).length ≤
      cs.length +
        M * ((175 * M + 10) * (nv + M * (8 * M + 4) + 8 * M + 4) + (175 * M + 200)) := by
  dsimp only
  set M := L.length
  set nv := readNthUnaryToken bs 0 4
  set cs := dropTokensBits bs 5
  set pLen := readUnaryToken L pos
  have hpLen_le : pLen ≤ M := readUnaryToken_le_length L pos
  let stepPE : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool → List Bool := fun w ↦
    let acc1 := readUnaryToken w.2 0
    let acc2 := readNthUnaryToken w.2 0 1
    let mPos := readNthUnaryToken w.2 0 2
    let nv := readNthUnaryToken w.2 0 4
    let cs := dropTokensBits w.2 5
    let stMon := compileMonomialBits w.1.1.1.1 w.1.1.1.2.1 mPos (packState5 0 0 0 0 nv cs)
    let t1 := readUnaryToken stMon 0
    let t2 := readNthUnaryToken stMon 0 1
    let nvMon := readNthUnaryToken stMon 0 4
    let csMon := dropTokensBits stMon 5
    let nextMPos := skipPolyMonomialBits w.1.1.1.1 mPos
    packState5 nvMon (nvMon + 1) nextMPos 0 (nvMon + 2)
      (csMon ++
        ((encodeUnaryNat 1 ++ encodeUnaryNat nvMon ++
          encodeUnaryNat acc1 ++ encodeUnaryNat t1) ++
         (encodeUnaryNat 1 ++ encodeUnaryNat (nvMon + 1) ++
           encodeUnaryNat acc2 ++ encodeUnaryNat t2)))
  let initPE : ((List Bool × (ℕ × ℕ)) × List Bool) → List Bool := fun q ↦
    packState5 1 1 (skipUnaryTokens q.1.1 q.1.2.2 1) 0
      (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)
  have hdef : compilePolyExprBits L m pos bs = iterUnary stepPE initPE ((L, (m, pos)), bs) pLen :=
    rfl
  rw [hdef]
  have hinv : ∀ k ≤ pLen,
      let stK := iterUnary stepPE initPE ((L, (m, pos)), bs) k
      readUnaryToken stK 0 ≤ nv + k * (8 * M + 4) + 1 ∧
      readNthUnaryToken stK 0 1 ≤ nv + k * (8 * M + 4) + 1 ∧
      readNthUnaryToken stK 0 2 ≤ pos + (M + 1) + k * (M ^ 2 + 5 * M + 4) ∧
      readNthUnaryToken stK 0 4 ≤ nv + k * (8 * M + 4) ∧
      (dropTokensBits stK 5).length ≤
        cs.length +
          k * ((175 * M + 10) * (nv + M * (8 * M + 4) + 8 * M + 4) + (175 * M + 200)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [initPE]
      have hsk := skipUnaryTokens_le_add L pos 1
      rcases unpackState5_tokens 1 1 (skipUnaryTokens L pos 1) 0 nv cs with
        ⟨u0, u1, u2, _, u4, ucs⟩
      rw [iterUnary_zero, u0, u1, u2, u4, ucs]
      refine ⟨by omega, by omega, by omega, by omega, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨h0, h1, h2, h4, hcs⟩
      rw [iterUnary_succ]
      dsimp only [stepPE]
      set stK := iterUnary stepPE initPE ((L, (m, pos)), bs) k
      have hmb := compileMonomialBits_bound L m (readNthUnaryToken stK 0 2)
        (packState5 0 0 0 0 (readNthUnaryToken stK 0 4) (dropTokensBits stK 5)) hm
      rcases unpackState5_tokens 0 0 0 0 (readNthUnaryToken stK 0 4) (dropTokensBits stK 5) with
        ⟨_, _, _, _, unvK, ucsK⟩
      rw [unvK, ucsK] at hmb
      rcases hmb with ⟨ht1, ht2, hnvMon, hcsMon⟩
      have hM_eq2 : L.length = M := rfl
      rw [hM_eq2] at hcsMon
      set stMon := compileMonomialBits L m (readNthUnaryToken stK 0 2)
        (packState5 0 0 0 0 (readNthUnaryToken stK 0 4) (dropTokensBits stK 5))
      have hsk_next : skipPolyMonomialBits L (readNthUnaryToken stK 0 2) ≤
          pos + (M + 1) + (k + 1) * (M ^ 2 + 5 * M + 4) := by
        rw [skipPolyMonomialBits_def]
        dsimp only
        have hsk1 := skipUnaryTokens_le_add L (readNthUnaryToken stK 0 2) 1
        have hsb := stepBinaryToken_le_add L (skipUnaryTokens L (readNthUnaryToken stK 0 2) 1)
        set vLenPos := stepBinaryToken L (skipUnaryTokens L (readNthUnaryToken stK 0 2) 1)
        have hsb' : vLenPos ≤ skipUnaryTokens L (readNthUnaryToken stK 0 2) 1 + 2 * L.length + 2 :=
          hsb
        have hsk2 := skipUnaryTokens_le_add L vLenPos (1 + readUnaryToken L vLenPos)
        have hM_eq : L.length = M := rfl
        rw [hM_eq] at hsk1 hsb' hsk2
        have hv2 : readUnaryToken L vLenPos ≤ M := readUnaryToken_le_length L _
        have hmul1 : (1 + readUnaryToken L vLenPos) * (M + 1) ≤ (1 + M) * (M + 1) :=
          Nat.mul_le_mul (by omega) (le_refl _)
        have hexp1 : (1 + M) * (M + 1) = M ^ 2 + 2 * M + 1 := by ring
        have hmul2 : (k + 1) * (M ^ 2 + 5 * M + 4) =
            k * (M ^ 2 + 5 * M + 4) + (M ^ 2 + 5 * M + 4) := by ring
        omega
      rcases unpackState5_tokens (readNthUnaryToken stMon 0 4) (readNthUnaryToken stMon 0 4 + 1)
        (skipPolyMonomialBits L (readNthUnaryToken stK 0 2)) 0 (readNthUnaryToken stMon 0 4 + 2)
        (dropTokensBits stMon 5 ++
          ((encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken stMon 0 4) ++
            encodeUnaryNat (readUnaryToken stK 0) ++ encodeUnaryNat (readUnaryToken stMon 0)) ++
           (encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken stMon 0 4 + 1) ++
            encodeUnaryNat (readNthUnaryToken stK 0 1) ++
            encodeUnaryNat (readNthUnaryToken stMon 0 1)))) with
        ⟨u0, u1, u2, _, u4, ucs⟩
      rw [u0, u1, u2, u4, ucs]
      simp only [List.length_append, length_encodeUnaryNat]
      have hmul_k : k * (8 * M + 4) ≤ M * (8 * M + 4) := Nat.mul_le_mul_right _ (by omega)
      set A := nv + M * (8 * M + 4) + 8 * M + 4
      have hnvB : readNthUnaryToken stK 0 4 + 8 * M + 2 ≤ A := by dsimp only [A]; omega
      have hmul_mon1 : 7 * M * (24 * (readNthUnaryToken stK 0 4 + 8 * M + 2) + 24) ≤
          7 * M * (24 * A + 24) := Nat.mul_le_mul_left _ (by omega)
      have hexp_mon : 7 * M * (24 * A + 24) + 8 * A + 8 =
          (168 * M + 8) * A + (168 * M + 8) := by ring
      have hlin_mon : (168 * M + 8) * A + 6 * A ≤ (175 * M + 10) * A := by
        have hstep : (168 * M + 8) * A + 6 * A = (168 * M + 14) * A := by ring
        rw [hstep]
        exact Nat.mul_le_mul_right A (by omega)
      have hmul_nv : (k + 1) * (8 * M + 4) = k * (8 * M + 4) + (8 * M + 4) := by ring
      have hmul_cs : (k + 1) * ((175 * M + 10) * A + (175 * M + 200)) =
          k * ((175 * M + 10) * A + (175 * M + 200)) +
          ((175 * M + 10) * A + (175 * M + 200)) := by ring
      refine ⟨by omega, by omega, hsk_next, by omega, by omega⟩
  rcases hinv pLen (le_refl _) with ⟨h0, h1, h2, h4, hcs⟩
  have hmul_nv : pLen * (8 * M + 4) ≤ M * (8 * M + 4) := Nat.mul_le_mul_right _ hpLen_le
  have hmul_pos : pLen * (M ^ 2 + 5 * M + 4) ≤ M * (M ^ 2 + 5 * M + 4) :=
    Nat.mul_le_mul_right _ hpLen_le
  have hmul_cs : pLen * ((175 * M + 10) * (nv + M * (8 * M + 4) + 8 * M + 4) + (175 * M + 200)) ≤
      M * ((175 * M + 10) * (nv + M * (8 * M + 4) + 8 * M + 4) + (175 * M + 200)) :=
    Nat.mul_le_mul_right _ hpLen_le
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private def compileMonomialStepBits
    (u : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool) : List Bool :=
  compileMonomialBits u.1.1.1.1 (min u.1.1.1.2.1 u.1.1.1.1.length)
    (readNthUnaryToken u.2 0 2)
    (packState5 0 0 0 0 (readNthUnaryToken u.2 0 4) (dropTokensBits u.2 5))

private def compileMonomialNextCsBits
    (u : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool) : List Bool :=
  dropTokensBits (compileMonomialStepBits u) 5 ++
    ((encodeUnaryNat 1 ++
        encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 4) ++
        encodeUnaryNat (readUnaryToken u.2 0) ++
        encodeUnaryNat (readUnaryToken (compileMonomialStepBits u) 0)) ++
      (encodeUnaryNat 1 ++
        encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 4 + 1) ++
        encodeUnaryNat (readNthUnaryToken u.2 0 1) ++
        encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 1)))

attribute [local irreducible] compileMonomialStepBits in
/-- Polynomial-time computability of `compilePolyExprBits` when `m ≤ L.length`. -/
lemma compilePolyExprBits_computableInPolyTime :
    ComputableInPolyTime
      (encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit)) BitsEnc)
      BitsEnc
      (fun w : ((List Bool × (ℕ × ℕ)) × List Bool) ↦
        compilePolyExprBits w.1.1 (min w.1.2.1 w.1.1.length) w.1.2.2 w.2) := by
  let encIn := encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit)) BitsEnc
  let encStep := encodeProdList (encodeProdList encIn unaryUnit) BitsEnc
  have hL : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.1.1) := pfst.comp pfst
  have hM : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.2.1) := pfst.comp (psnd.comp pfst)
  have hPos : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.2.2) := pfst.comp (psnd.comp psnd)
  have hBs : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.2) := psnd
  have hMinM : ComputableInPolyTime encIn unaryUnit (fun w ↦ min w.1.2.1 w.1.1.length) :=
    let hCond : ComputableInPolyTime encIn encodeBool (fun w ↦ decide (w.1.2.1 ≤ w.1.1.length)) :=
      (hM.prodMk (hL.comp (computableInPolyTime_length BitsEnc))).comp computableInPolyTime_le_unary
    (hCond.ite hM (hL.comp (computableInPolyTime_length BitsEnc))).of_eq fun _ ↦ by
      simp [Nat.min_def]
  have hPLen : ComputableInPolyTime encIn unaryUnit (fun w ↦ readUnaryToken w.1.1 w.1.2.2) :=
    (hL.prodMk hPos).comp readUnaryToken_computableInPolyTime
  have hInit : ComputableInPolyTime encIn BitsEnc
      (fun q ↦ packState5 1 1 (skipUnaryTokens q.1.1 q.1.2.2 1) 0
        (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)) :=
    packState5_computableInPolyTime (pconst 1) (pconst 1)
      (((hL.prodMk hPos).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime)
      (pconst 0)
      (rToken 4 hBs (pconst 0))
      (hBs.comp (dropTokensBits_computableInPolyTime 5))
  have hStepL : ComputableInPolyTime encStep BitsEnc (fun u ↦ u.1.1.1.1) :=
    (pfst.comp pfst).comp hL
  have hStepM : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ min u.1.1.1.2.1 u.1.1.1.1.length) :=
    (pfst.comp pfst).comp hMinM
  have hAcc1 : ComputableInPolyTime encStep unaryUnit (fun u ↦ readUnaryToken u.2 0) :=
    (psnd.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hAcc2 : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 1) :=
    rToken 1 psnd (pconst 0)
  have hMPos : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 2) :=
    rToken 2 psnd (pconst 0)
  have hNV : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 4) :=
    rToken 4 psnd (pconst 0)
  have hCS : ComputableInPolyTime encStep BitsEnc (fun u ↦ dropTokensBits u.2 5) :=
    psnd.comp (dropTokensBits_computableInPolyTime 5)
  have hStMon : ComputableInPolyTime encStep BitsEnc compileMonomialStepBits :=
    ((((hStepL.prodMk (hStepM.prodMk hMPos)).prodMk
      (packState5_computableInPolyTime (pconst 0) (pconst 0) (pconst 0) (pconst 0) hNV hCS))).comp
      compileMonomialBits_computableInPolyTime).of_eq fun _ ↦ by
        simp only [compileMonomialStepBits, Function.comp_apply]
  have hT1 : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ readUnaryToken (compileMonomialStepBits u) 0) :=
    rToken 0 hStMon (pconst 0)
  have hT2 : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ readNthUnaryToken (compileMonomialStepBits u) 0 1) :=
    rToken 1 hStMon (pconst 0)
  have hNvMon : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ readNthUnaryToken (compileMonomialStepBits u) 0 4) :=
    rToken 4 hStMon (pconst 0)
  have hCsMon := hStMon.comp (dropTokensBits_computableInPolyTime 5)
  have hNextMPos := (hStepL.prodMk hMPos).comp skipPolyMonomialBits_computableInPolyTime
  have hAdd1 : ComputableInPolyTime encStep BitsEnc
      (fun u ↦
        encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 4) ++
          encodeUnaryNat (readUnaryToken u.2 0) ++
          encodeUnaryNat (readUnaryToken (compileMonomialStepBits u) 0)) :=
    ((((pconst 1).prodMk hNvMon).prodMk (hAcc1.prodMk hT1)).comp
      encode4Tokens_computableInPolyTime)
  have hAdd2 : ComputableInPolyTime encStep BitsEnc
      (fun u ↦
        encodeUnaryNat 1 ++
          encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 4 + 1) ++
          encodeUnaryNat (readNthUnaryToken u.2 0 1) ++
          encodeUnaryNat (readNthUnaryToken (compileMonomialStepBits u) 0 1)) :=
    ((((pconst 1).prodMk (hNvMon.comp computableInPolyTime_succ_unary)).prodMk
      (hAcc2.prodMk hT2)).comp encode4Tokens_computableInPolyTime)
  have hAddExtra := appendBits_computableInPolyTime hAdd1 hAdd2
  have hStep : ComputableInPolyTime encStep BitsEnc
      (fun u ↦ packState5
        (readNthUnaryToken (compileMonomialStepBits u) 0 4)
        (readNthUnaryToken (compileMonomialStepBits u) 0 4 + 1)
        (skipPolyMonomialBits u.1.1.1.1 (readNthUnaryToken u.2 0 2))
        0
        (readNthUnaryToken (compileMonomialStepBits u) 0 4 + 2)
        (compileMonomialNextCsBits u)) :=
    packState5_computableInPolyTime hNvMon
      (hNvMon.comp computableInPolyTime_succ_unary) hNextMPos (pconst 0)
      ((hNvMon.prodMk (pconst 2)).comp computableInPolyTime_add_unary)
      ((appendBits_computableInPolyTime hCsMon hAddExtra).of_eq fun _ ↦ rfl)
  let X := Polynomial.X (R := ℕ)
  have hIter := iterate_packState5_polyStep_computableInPolyTime hPLen hInit hStep
    (Polynomial.C 1 * X ^ 2 + Polynomial.C 12 * X + Polynomial.C 8)
    (Polynomial.C 175 * X + Polynomial.C 200) 8 200 ?_ ?_ ?_
  · refine hIter.of_eq fun w ↦ ?_
    dsimp only [compilePolyExprBits]
    induction readUnaryToken w.1.1 w.1.2.2 with
    | zero => simp only [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, iterUnary_succ, ih]
      simp only [compileMonomialNextCsBits, compileMonomialStepBits]
  · intro w
    have hL_le : w.1.1.length ≤ (encIn w).length := by
      dsimp only [encIn]
      rw [length_encodeProdList, length_encodeProdList, bitsEnc_def]
      omega
    have hBs_le : w.2.length ≤ (encIn w).length := by
      dsimp only [encIn]
      rw [length_encodeProdList, bitsEnc_def]
      omega
    have hPos_le : w.1.2.2 ≤ (encIn w).length := by
      dsimp only [encIn]
      rw [length_encodeProdList, length_encodeProdList, length_encodeProdList,
        length_unaryUnit, length_unaryUnit]
      omega
    have hSum : w.1.1.length + w.2.length + w.1.2.2 ≤ (encIn w).length := by
      dsimp only [encIn]
      rw [length_encodeProdList, length_encodeProdList, length_encodeProdList,
        bitsEnc_def, bitsEnc_def, length_unaryUnit, length_unaryUnit]
      omega
    have hsk := skipUnaryTokens_le_add w.1.1 w.1.2.2 1
    have hb4 : readNthUnaryToken w.2 0 4 ≤ w.2.length := readUnaryToken_le_length w.2 _
    have hdrop := length_dropTokensBits_le w.2 5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (readUnaryToken_le_length _ 0).trans (by rw [length_packState5]; omega)
    · exact (readUnaryToken_le_length _ _).trans (by rw [length_packState5]; omega)
    · exact (readUnaryToken_le_length _ _).trans (by rw [length_packState5]; omega)
    · exact (readUnaryToken_le_length _ _).trans (by rw [length_packState5]; omega)
    · exact (readUnaryToken_le_length _ _).trans (by rw [length_packState5]; omega)
    · simp only [length_packState5]; omega
  · intro w
    have hv : readUnaryToken w.1.1 w.1.2.2 ≤ w.1.1.length := readUnaryToken_le_length w.1.1 _
    have hL_le : w.1.1.length ≤ (encIn w).length := by
      simp only [encIn, length_encodeProdList, bitsEnc_def]
      omega
    omega
  · intro w t s B h0 h1 h2 h3 h4
    simp only [compileMonomialNextCsBits, compileMonomialStepBits]
    set M := (encIn w).length
    have hL_le : w.1.1.length ≤ M := by
      simp only [M, encIn, length_encodeProdList, bitsEnc_def]
      omega
    have hmb := compileMonomialBits_bound w.1.1 (min w.1.2.1 w.1.1.length)
      (readNthUnaryToken s 0 2) (packState5 0 0 0 0 (readNthUnaryToken s 0 4) (dropTokensBits s 5))
      (Nat.min_le_right _ _)
    rcases unpackState5_tokens 0 0 0 0 (readNthUnaryToken s 0 4) (dropTokensBits s 5) with
      ⟨_, _, _, _, unv, ucs⟩
    rw [unv, ucs] at hmb
    rcases hmb with ⟨ht1_le, ht2_le, hnvMon_le, hcsMon_le⟩
    have hsk_next : skipPolyMonomialBits w.1.1 (readNthUnaryToken s 0 2) ≤
        B + (M ^ 2 + 12 * M + 8) := by
      rw [skipPolyMonomialBits_def]
      dsimp only
      have hsk1 := skipUnaryTokens_le_add w.1.1 (readNthUnaryToken s 0 2) 1
      have hsb := stepBinaryToken_le_add w.1.1 (skipUnaryTokens w.1.1 (readNthUnaryToken s 0 2) 1)
      set vLenPos := stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 (readNthUnaryToken s 0 2) 1)
      have hsb' :
          vLenPos ≤ skipUnaryTokens w.1.1 (readNthUnaryToken s 0 2) 1 + 2 * w.1.1.length + 2 :=
        hsb
      have hsk2 := skipUnaryTokens_le_add w.1.1 vLenPos (1 + readUnaryToken w.1.1 vLenPos)
      have hv2 : readUnaryToken w.1.1 vLenPos ≤ M :=
        (readUnaryToken_le_length w.1.1 _).trans hL_le
      have hmul_le :
          (1 + readUnaryToken w.1.1 vLenPos) * (w.1.1.length + 1) ≤
          (1 + M) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
      have hexp : (1 + M) * (M + 1) = M ^ 2 + 2 * M + 1 := by ring
      omega
    have heval1 : (Polynomial.C 1 * X ^ 2 + Polynomial.C 12 * X + Polynomial.C 8).eval M =
        M ^ 2 + 12 * M + 8 := by simp [X]
    have heval2 : (Polynomial.C 175 * X + Polynomial.C 200).eval M = 175 * M + 200 := by
      simp [X]
    rw [heval1, heval2]
    set C := M ^ 2 + 12 * M + 8
    have hdrop_s := length_dropTokensBits_le s 5
    simp only [List.length_append, length_encodeUnaryNat]
    have h1 : 7 * w.1.1.length ≤ 7 * M := Nat.mul_le_mul_left 7 hL_le
    have h2 : 24 * (readNthUnaryToken s 0 4 + 8 * w.1.1.length + 2) + 24 ≤
        24 * (B + C) + 24 := by
      have h8 : 8 * w.1.1.length ≤ 8 * M := Nat.mul_le_mul_left 8 hL_le
      omega
    have hmul1 : 7 * w.1.1.length * (24 * (readNthUnaryToken s 0 4 + 8 * w.1.1.length + 2) + 24) ≤
        7 * M * (24 * (B + C) + 24) := Nat.mul_le_mul h1 h2
    have hMC : M ≤ B + C := by dsimp only [C]; omega
    have hBC8 : 8 ≤ B + C := by dsimp only [C]; omega
    have h8L : 8 * w.1.1.length ≤ 8 * M := Nat.mul_le_mul_left 8 hL_le
    have hmul2 : 7 * M * (24 * (B + C) + 24) + 14 * (B + C) + 20 ≤
        (175 * M + 200) * (B + C) := by
      have hexp : 7 * M * (24 * (B + C) + 24) = 168 * M * (B + C) + 168 * M := by ring
      have hexp2 : (175 * M + 200) * (B + C) = 175 * M * (B + C) + 200 * (B + C) := by ring
      have ha : 168 * M * (B + C) ≤ 175 * M * (B + C) :=
        Nat.mul_le_mul_right _ (by omega)
      have hb : 168 * M ≤ 168 * (B + C) := by omega
      omega
    refine ⟨by omega, by omega, hsk_next, by omega, by omega, by omega⟩

end Papers.arxiv_2603_19976
