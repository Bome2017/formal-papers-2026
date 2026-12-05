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

public import Papers.arxiv_2603_19976.ETRCompilerPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Program-Level Normal-Form Compiler (`computableInPolyTime_reduceETRToETRAMI`)

Completes the bit-level compiler for `RawBuilder.compileEq`, `RawBuilder.compileGe`, and
`RawBuilder.compileETR`, establishing `computableInPolyTime_reduceETRToETRAMI`.

## Main declarations

- `compileEqLoopBits`, `compileGeLoopBits`, `compileETRBits`
- `compileETRBits_encodeETR`, `compileETRBits_computableInPolyTime`
- `computableInPolyTime_reduceETRToETRAMI`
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

/-- Bit-level loop compiling `count` polynomial equations `p(x) = 0` starting at `pos` in `L`. -/
def compileEqLoopBits (L : List Bool) (m pos count : ℕ) (bs : List Bool) : List Bool :=
  iterUnary
    (fun w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool ↦
      let pPos := readNthUnaryToken w.2 0 2
      let nv := readNthUnaryToken w.2 0 4
      let cs := dropTokensBits w.2 5
      let stPoly := compilePolyExprBits w.1.1.1.1 (min w.1.1.1.2.1 w.1.1.1.1.length) pPos
        (packState5 0 0 0 0 nv cs)
      let yPos := readUnaryToken stPoly 0
      let yNeg := readNthUnaryToken stPoly 0 1
      let nextPPos := readNthUnaryToken stPoly 0 2
      let nvPoly := readNthUnaryToken stPoly 0 4
      let csPoly := dropTokensBits stPoly 5
      packState5 0 0 nextPPos 0 nvPoly
        (csPoly ++
          (encodeUnaryNat 1 ++ encodeUnaryNat yPos ++ encodeUnaryNat yNeg ++ encodeUnaryNat 1)))
    (fun q ↦ packState5 0 0 q.1.2.2 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
    ((L, (m, pos)), bs) count

/-- Bit-level loop compiling `count` polynomial inequalities `q(x) ≥ 0` starting at `pos` in `L`. -/
def compileGeLoopBits (L : List Bool) (m pos count : ℕ) (bs : List Bool) : List Bool :=
  iterUnary
    (fun w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool ↦
      let pPos := readNthUnaryToken w.2 0 2
      let nv := readNthUnaryToken w.2 0 4
      let cs := dropTokensBits w.2 5
      let stPoly := compilePolyExprBits w.1.1.1.1 (min w.1.1.1.2.1 w.1.1.1.1.length) pPos
        (packState5 0 0 0 0 nv cs)
      let yPos := readUnaryToken stPoly 0
      let yNeg := readNthUnaryToken stPoly 0 1
      let nextPPos := readNthUnaryToken stPoly 0 2
      let nvPoly := readNthUnaryToken stPoly 0 4
      let csPoly := dropTokensBits stPoly 5
      packState5 0 0 nextPPos 0 (nvPoly + 1)
        (csPoly ++ (encodeUnaryNat 1 ++ encodeUnaryNat yPos ++
          encodeUnaryNat yNeg ++ encodeUnaryNat nvPoly)))
    (fun q ↦ packState5 0 0 q.1.2.2 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
    ((L, (m, pos)), bs) count

/-- Bit-level implementation of `reduceETRToETRAMI` on `encodeETR E`. -/
def compileETRBits (L : List Bool) : List Bool :=
  let m := readUnaryToken L 0
  let eqHdr := skipUnaryTokens L 0 1
  let eqCount := readUnaryToken L eqHdr
  let eqStart := skipUnaryTokens L eqHdr 1
  let initStream := encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
    (encodeUnaryNat 1 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 1)
  let stEq := compileEqLoopBits L m eqStart eqCount (packState5 0 0 0 0 (2 + 2 * m) initStream)
  let geHdr := readNthUnaryToken stEq 0 2
  let geCount := readUnaryToken L geHdr
  let geStart := skipUnaryTokens L geHdr 1
  let stGe := compileGeLoopBits L m geStart geCount stEq
  let nvFinal := readNthUnaryToken stGe 0 4
  let csFinal := dropTokensBits stGe 5
  if nvFinal = 0 then encodeUnaryNat 1 ++ encodeUnaryNat 0 else encodeUnaryNat nvFinal ++ csFinal

private lemma encodeETR_def (E : ETRInstance) :
    encodeETR E =
      encodeUnaryNat E.numVars ++
        encodeUnaryNat E.eqPolys.length ++ E.eqPolys.flatMap encodePolyExpr ++
        encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr := rfl

private lemma nextVar_push (b : RawBuilder) (c : RawAMIConstraint) :
    (b.push c).nextVar = b.nextVar := rfl

private lemma compileEqLoopBits_spec {m : ℕ} (pre suf : List Bool) (ps : List (PolyExpr m))
    (hm : m ≤ (pre ++ (ps.flatMap encodePolyExpr ++ suf)).length) (rb : RawBuilder) :
    let L := pre ++ (ps.flatMap encodePolyExpr ++ suf)
    compileEqLoopBits L m pre.length ps.length (packState5 0 0 0 0 rb.nextVar (builderBits rb)) =
      packState5 0 0 (pre ++ ps.flatMap encodePolyExpr).length 0
        (ps.foldl RawBuilder.compileEq rb).nextVar
        (builderBits (ps.foldl RawBuilder.compileEq rb)) := by
  set L := pre ++ (ps.flatMap encodePolyExpr ++ suf)
  have hfold : ∀ (k : ℕ) (hk : k ≤ ps.length),
      let bK := (ps.take k).foldl RawBuilder.compileEq rb
      compileEqLoopBits L m pre.length k (packState5 0 0 0 0 rb.nextVar (builderBits rb)) =
        packState5 0 0 (pre ++ (ps.take k).flatMap encodePolyExpr).length 0
          bK.nextVar (builderBits bK) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [compileEqLoopBits]
      rcases unpackState5_tokens 0 0 0 0 rb.nextVar (builderBits rb) with ⟨_, _, _, _, hnv, hcs⟩
      simp [iterUnary_zero, hnv, hcs]
    | succ k ih =>
      have hih := ih (by omega)
      dsimp only [compileEqLoopBits] at hih ⊢
      rw [iterUnary_succ]
      dsimp only
      rw [Nat.min_eq_left hm, hih]
      generalize hbK_def : (ps.take k).foldl RawBuilder.compileEq rb = bK
      set preK := pre ++ (ps.take k).flatMap encodePolyExpr
      rcases unpackState5_tokens 0 0 preK.length 0 bK.nextVar (builderBits bK) with
        ⟨_, _, hpPos, _, hnv, hcs⟩
      rw [hpPos, hnv, hcs]
      have hdrop_k : ps.drop k = ps[k] :: ps.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hL_split : L = preK ++ (encodePolyExpr ps[k] ++
          ((ps.drop (k + 1)).flatMap encodePolyExpr ++ suf)) := by
        have hsplit : ps = ps.take k ++ (ps[k] :: ps.drop (k + 1)) := by
          rw [← hdrop_k, List.take_append_drop]
        have hfm : ps.flatMap encodePolyExpr =
            (ps.take k).flatMap encodePolyExpr ++
              (encodePolyExpr ps[k] ++ (ps.drop (k + 1)).flatMap encodePolyExpr) := by
          rw [← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
        dsimp only [L, preK]
        rw [hfm]
        simp [List.append_assoc]
      have hpoly := compilePolyExprBits_spec preK ((ps.drop (k + 1)).flatMap encodePolyExpr ++ suf)
        ps[k] 0 0 0 0 bK
      rw [← hL_split] at hpoly
      rw [hpoly]
      generalize hrp_def : bK.compilePolyExpr ps[k] = rp
      rcases unpackState5_tokens rp.1.1 rp.1.2 (preK ++ encodePolyExpr ps[k]).length 0
        rp.2.nextVar (builderBits rp.2) with ⟨hyPos, hyNeg, hnextPPos, _, hnvPoly, hcsPoly⟩
      rw [hyPos, hyNeg, hnextPPos, hnvPoly, hcsPoly]
      have htake : ps.take (k + 1) = ps.take k ++ [ps[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hpre_succ : preK ++ encodePolyExpr ps[k] =
          pre ++ (ps.take (k + 1)).flatMap encodePolyExpr := by
        dsimp only [preK]; rw [htake, List.flatMap_append]; simp [List.append_assoc]
      rw [hpre_succ]
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hbK_def, RawBuilder.compileEq_def, hrp_def, builderBits_push, nextVar_push,
        encodeRawAMIConstraint_def, List.append_assoc]
  have hres := hfold ps.length (le_refl _)
  rw [List.take_length] at hres
  exact hres

private lemma compileGeLoopBits_spec {m : ℕ} (c0 : ℕ) (pre suf : List Bool)
    (qs : List (PolyExpr m)) (hm : m ≤ (pre ++ (qs.flatMap encodePolyExpr ++ suf)).length)
    (rb : RawBuilder) :
    let L := pre ++ (qs.flatMap encodePolyExpr ++ suf)
    compileGeLoopBits L m pre.length qs.length (packState5 0 0 c0 0 rb.nextVar (builderBits rb)) =
      packState5 0 0 (pre ++ qs.flatMap encodePolyExpr).length 0
        (qs.foldl RawBuilder.compileGe rb).nextVar
        (builderBits (qs.foldl RawBuilder.compileGe rb)) := by
  set L := pre ++ (qs.flatMap encodePolyExpr ++ suf)
  have hfold : ∀ (k : ℕ) (hk : k ≤ qs.length),
      let bK := (qs.take k).foldl RawBuilder.compileGe rb
      compileGeLoopBits L m pre.length k (packState5 0 0 c0 0 rb.nextVar (builderBits rb)) =
        packState5 0 0 (pre ++ (qs.take k).flatMap encodePolyExpr).length 0
          bK.nextVar (builderBits bK) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [compileGeLoopBits]
      rcases unpackState5_tokens 0 0 c0 0 rb.nextVar (builderBits rb) with ⟨_, _, _, _, hnv, hcs⟩
      simp [iterUnary_zero, hnv, hcs]
    | succ k ih =>
      have hih := ih (by omega)
      dsimp only [compileGeLoopBits] at hih ⊢
      rw [iterUnary_succ]
      dsimp only
      rw [Nat.min_eq_left hm, hih]
      generalize hbK_def : (qs.take k).foldl RawBuilder.compileGe rb = bK
      set preK := pre ++ (qs.take k).flatMap encodePolyExpr
      rcases unpackState5_tokens 0 0 preK.length 0 bK.nextVar (builderBits bK) with
        ⟨_, _, hpPos, _, hnv, hcs⟩
      rw [hpPos, hnv, hcs]
      have hdrop_k : qs.drop k = qs[k] :: qs.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hL_split : L = preK ++ (encodePolyExpr qs[k] ++
          ((qs.drop (k + 1)).flatMap encodePolyExpr ++ suf)) := by
        have hsplit : qs = qs.take k ++ (qs[k] :: qs.drop (k + 1)) := by
          rw [← hdrop_k, List.take_append_drop]
        have hfm : qs.flatMap encodePolyExpr =
            (qs.take k).flatMap encodePolyExpr ++
              (encodePolyExpr qs[k] ++ (qs.drop (k + 1)).flatMap encodePolyExpr) := by
          rw [← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
        dsimp only [L, preK]
        rw [hfm]
        simp [List.append_assoc]
      have hpoly := compilePolyExprBits_spec preK ((qs.drop (k + 1)).flatMap encodePolyExpr ++ suf)
        qs[k] 0 0 0 0 bK
      rw [← hL_split] at hpoly
      rw [hpoly]
      generalize hrp_def : bK.compilePolyExpr qs[k] = rp
      rcases unpackState5_tokens rp.1.1 rp.1.2 (preK ++ encodePolyExpr qs[k]).length 0
        rp.2.nextVar (builderBits rp.2) with ⟨hyPos, hyNeg, hnextPPos, _, hnvPoly, hcsPoly⟩
      rw [hyPos, hyNeg, hnextPPos, hnvPoly, hcsPoly]
      have htake : qs.take (k + 1) = qs.take k ++ [qs[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hpre_succ : preK ++ encodePolyExpr qs[k] =
          pre ++ (qs.take (k + 1)).flatMap encodePolyExpr := by
        dsimp only [preK]; rw [htake, List.flatMap_append]; simp [List.append_assoc]
      rw [hpre_succ]
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hbK_def, RawBuilder.compileGe_def, hrp_def, builderBits_push, nextVar_push,
        RawBuilder.freshSlack_def, encodeRawAMIConstraint_def, List.append_assoc]
      rfl
  have hres := hfold qs.length (le_refl _)
  rw [List.take_length] at hres
  exact hres

private lemma map_toETRAMI_flatMap_eq (b : RawBuilder) (hpos : 0 < b.nextVar)
    (hbnd : b.IsBounded) :
    (b.constraints.reverse.map (RawAMIConstraint.toETRAMI b.nextVar hpos)).flatMap
      encodeETRAMIConstraint = builderBits b := by
  rw [builderBits_def]
  have hrev : ∀ c ∈ b.constraints.reverse, c ∈ b.constraints :=
    fun _ hc ↦ List.mem_reverse.mp hc
  generalize b.constraints.reverse = revCs at hrev ⊢
  induction revCs with
  | nil => rfl
  | cons c cs ih =>
    have hc_bnd : c.BoundedBy b.nextVar := hbnd.2 c (hrev c (by simp))
    have ih' := ih fun x hx ↦ hrev x (by simp [hx])
    have hc_enc : encodeETRAMIConstraint (c.toETRAMI b.nextVar hpos) =
        encodeRawAMIConstraint c := by
      cases c with
      | one i =>
        simp only [RawAMIConstraint.boundedBy_def] at hc_bnd
        simp [RawAMIConstraint.toETRAMI_def, encodeETRAMIConstraint_def, encodeRawAMIConstraint_def,
          Nat.mod_eq_of_lt hc_bnd]
      | add i j k =>
        simp only [RawAMIConstraint.boundedBy_def] at hc_bnd
        rcases hc_bnd with ⟨hi, hj, hk⟩
        simp [RawAMIConstraint.toETRAMI_def, encodeETRAMIConstraint_def, encodeRawAMIConstraint_def,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
      | mul i j k =>
        simp only [RawAMIConstraint.boundedBy_def] at hc_bnd
        rcases hc_bnd with ⟨hi, hj, hk⟩
        simp [RawAMIConstraint.toETRAMI_def, encodeETRAMIConstraint_def, encodeRawAMIConstraint_def,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
    simp [List.map_cons, List.flatMap_cons, hc_enc, ih']

/-- Exact bit-level agreement between `compileETRBits (encodeETR E)` and
`encodeETRAMI (reduceETRToETRAMI E)`. -/
theorem compileETRBits_encodeETR (E : ETRInstance) :
    compileETRBits (encodeETR E) = encodeETRAMI (reduceETRToETRAMI E) := by
  dsimp only [compileETRBits]
  have hm_le : E.numVars ≤ (encodeETR E).length := by
    simp only [encodeETR_def, List.length_append, length_encodeUnaryNat]; omega
  set L := encodeETR E
  have hL0 : L = [] ++ (encodeUnaryNat E.numVars ++
      (encodeUnaryNat E.eqPolys.length ++ E.eqPolys.flatMap encodePolyExpr ++
       encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr)) := by
    dsimp only [L]; rw [encodeETR_def]; simp only [List.nil_append, List.append_assoc]
  have hm : readUnaryToken L 0 = E.numVars := by
    rw [hL0]; exact readUnaryToken_encodeUnaryNat_append [] E.numVars _
  have heqHdr : skipUnaryTokens L 0 1 = (encodeUnaryNat E.numVars).length := by
    rw [hL0, ← List.length_nil, skipUnaryTokens_one_encodeUnaryNat]
    simp only [List.length_nil, Nat.zero_add, length_encodeUnaryNat]
  rw [hm, heqHdr]
  have hL1 : L = (encodeUnaryNat E.numVars) ++ (encodeUnaryNat E.eqPolys.length ++
      (E.eqPolys.flatMap encodePolyExpr ++ encodeUnaryNat E.gePolys.length ++
       E.gePolys.flatMap encodePolyExpr)) := by
    dsimp only [L]; rw [encodeETR_def]; simp only [List.append_assoc]
  have heqCount : readUnaryToken L (encodeUnaryNat E.numVars).length = E.eqPolys.length := by
    rw [hL1]; exact readUnaryToken_encodeUnaryNat_append _ E.eqPolys.length _
  have heqStart : skipUnaryTokens L (encodeUnaryNat E.numVars).length 1 =
      (encodeUnaryNat E.numVars ++ encodeUnaryNat E.eqPolys.length).length := by
    rw [hL1, skipUnaryTokens_one_encodeUnaryNat]
    simp only [List.length_append, length_encodeUnaryNat]; omega
  rw [heqCount, heqStart]
  have hinit_eq : (2 + 2 * E.numVars) = (RawBuilder.init E.numVars).nextVar := rfl
  have hstream_eq : encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
      (encodeUnaryNat 1 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 1) =
      builderBits (RawBuilder.init E.numVars) := by
    simp only [builderBits_def, RawBuilder.init_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, encodeRawAMIConstraint_def, List.append_assoc]
  rw [hinit_eq, hstream_eq]
  have hL_eq : L = (encodeUnaryNat E.numVars ++ encodeUnaryNat E.eqPolys.length) ++
      (E.eqPolys.flatMap encodePolyExpr ++
        (encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr)) := by
    dsimp only [L]; rw [encodeETR_def]; simp only [List.append_assoc]
  have hm_eq : E.numVars ≤ ((encodeUnaryNat E.numVars ++ encodeUnaryNat E.eqPolys.length) ++
      (E.eqPolys.flatMap encodePolyExpr ++
        (encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr))).length := by
    rw [← hL_eq]; exact hm_le
  have heqSpec := compileEqLoopBits_spec
    (encodeUnaryNat E.numVars ++ encodeUnaryNat E.eqPolys.length)
    (encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr)
    E.eqPolys hm_eq (RawBuilder.init E.numVars)
  rw [← hL_eq] at heqSpec
  rw [heqSpec]
  generalize hb1_def : E.eqPolys.foldl RawBuilder.compileEq (RawBuilder.init E.numVars) = b1
  set preGeHdr := encodeUnaryNat E.numVars ++ encodeUnaryNat E.eqPolys.length ++
    E.eqPolys.flatMap encodePolyExpr
  rcases unpackState5_tokens 0 0 preGeHdr.length 0 b1.nextVar (builderBits b1) with
    ⟨_, _, hgeHdr, _, _, _⟩
  rw [hgeHdr]
  have hL2 :
      L = preGeHdr ++ (encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr) := by
    dsimp only [L, preGeHdr]; rw [encodeETR_def]; simp only [List.append_assoc]
  have hgeCount : readUnaryToken L preGeHdr.length = E.gePolys.length := by
    rw [hL2]; exact readUnaryToken_encodeUnaryNat_append preGeHdr E.gePolys.length _
  have hgeStart : skipUnaryTokens L preGeHdr.length 1 =
      (preGeHdr ++ encodeUnaryNat E.gePolys.length).length := by
    rw [hL2, skipUnaryTokens_one_encodeUnaryNat]
    simp only [List.length_append, length_encodeUnaryNat]; omega
  rw [hgeCount, hgeStart]
  have hL_ge : L = (preGeHdr ++ encodeUnaryNat E.gePolys.length) ++
      (E.gePolys.flatMap encodePolyExpr ++ []) := by
    dsimp only [L, preGeHdr]; rw [encodeETR_def]; simp only [List.append_assoc, List.append_nil]
  have hm_ge : E.numVars ≤ ((preGeHdr ++ encodeUnaryNat E.gePolys.length) ++
      (E.gePolys.flatMap encodePolyExpr ++ [])).length := by
    rw [← hL_ge]; exact hm_le
  have hgeSpec := compileGeLoopBits_spec preGeHdr.length
    (preGeHdr ++ encodeUnaryNat E.gePolys.length) [] E.gePolys hm_ge b1
  rw [← hL_ge] at hgeSpec
  rw [hgeSpec]
  generalize hbFinal_def : E.gePolys.foldl RawBuilder.compileGe b1 = bFinal
  rcases unpackState5_tokens 0 0 ((preGeHdr ++ encodeUnaryNat E.gePolys.length) ++
    E.gePolys.flatMap encodePolyExpr).length 0 bFinal.nextVar (builderBits bFinal) with
    ⟨_, _, _, _, hnvF, hcsF⟩
  rw [hnvF, hcsF]
  have hbFinal_eq : RawBuilder.compileETR E = bFinal := by
    rw [RawBuilder.compileETR_def, hb1_def, hbFinal_def]
  have hbnd : bFinal.IsBounded := hbFinal_eq ▸ (RawBuilder.compileETR_bounded E).1
  have hpos : 0 < bFinal.nextVar := by have := hbnd.1; omega
  have hne0 : bFinal.nextVar ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hInst : bFinal.toETRAMIInstance =
      { numVars := bFinal.nextVar,
        constraints := bFinal.constraints.reverse.map
          (RawAMIConstraint.toETRAMI bFinal.nextVar hpos) } := by
    rw [RawBuilder.toETRAMIInstance_def]
    split_ifs
    rfl
  rw [encodeETRAMI_def, reduceETRToETRAMI_def, hbFinal_eq, hInst,
    map_toETRAMI_flatMap_eq bFinal hpos hbnd]

/-- Helper for `compileEqLoopBits` and `compileGeLoopBits` polynomial-time computability. -/
private lemma compilePolyLoopBits_computableInPolyTime (isGe : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit))
        unaryUnit) BitsEnc)
      BitsEnc
      (fun w : (((List Bool × (ℕ × ℕ)) × ℕ) × List Bool) ↦
        if isGe then compileGeLoopBits w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2 w.2
        else compileEqLoopBits w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2 w.2) := by
  let encIn :=
    encodeProdList (encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit))
      unaryUnit) BitsEnc
  let encStep := encodeProdList (encodeProdList encIn unaryUnit) BitsEnc
  have hL : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.1.1.1) := pfst.comp (pfst.comp pfst)
  have hM : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.1.2.1) :=
    (pfst.comp pfst).comp (psnd.comp pfst)
  have hPos : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.1.2.2) :=
    (pfst.comp pfst).comp (psnd.comp psnd)
  have hCount : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.2) := pfst.comp psnd
  have hBs : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.2) := psnd
  have hInit : ComputableInPolyTime encIn BitsEnc
      (fun q ↦ packState5 0 0 q.1.1.2.2 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)) :=
    packState5_computableInPolyTime (pconst 0) (pconst 0) hPos (pconst 0)
      (rToken 4 hBs (pconst 0))
      (hBs.comp (dropTokensBits_computableInPolyTime 5))
  have hStepL : ComputableInPolyTime encStep BitsEnc (fun u ↦ u.1.1.1.1.1) :=
    (pfst.comp pfst).comp hL
  have hStepM : ComputableInPolyTime encStep unaryUnit (fun u ↦ u.1.1.1.1.2.1) :=
    (pfst.comp pfst).comp hM
  have hPPos : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 2) :=
    rToken 2 psnd (pconst 0)
  have hNV : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 4) :=
    rToken 4 psnd (pconst 0)
  have hCS : ComputableInPolyTime encStep BitsEnc (fun u ↦ dropTokensBits u.2 5) :=
    psnd.comp (dropTokensBits_computableInPolyTime 5)
  let stPolyFn : ((((List Bool × (ℕ × ℕ)) × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
    fun u ↦ compilePolyExprBits u.1.1.1.1.1
      (min u.1.1.1.1.2.1 u.1.1.1.1.1.length) (readNthUnaryToken u.2 0 2)
      (packState5 0 0 0 0 (readNthUnaryToken u.2 0 4) (dropTokensBits u.2 5))
  have hStPoly : ComputableInPolyTime encStep BitsEnc stPolyFn :=
    (((hStepL.prodMk (hStepM.prodMk hPPos)).prodMk
      (packState5_computableInPolyTime (pconst 0) (pconst 0) (pconst 0) (pconst 0) hNV hCS))).comp
      compilePolyExprBits_computableInPolyTime
  have hYPos := rToken 0 hStPoly (pconst 0)
  have hYNeg := rToken 1 hStPoly (pconst 0)
  have hNextPPos := rToken 2 hStPoly (pconst 0)
  have hNvPoly := rToken 4 hStPoly (pconst 0)
  have hCsPoly := hStPoly.comp (dropTokensBits_computableInPolyTime 5)
  have hNvOut : ComputableInPolyTime encStep unaryUnit
      (fun u ↦
        if isGe then readNthUnaryToken (stPolyFn u) 0 4 + 1
        else readNthUnaryToken (stPolyFn u) 0 4) := by
    cases isGe
    · exact hNvPoly
    · exact hNvPoly.comp computableInPolyTime_succ_unary
  have hZOut : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ if isGe then readNthUnaryToken (stPolyFn u) 0 4 else 1) := by
    cases isGe
    · exact pconst 1
    · exact hNvPoly
  have hStep := packState5_computableInPolyTime (pconst 0) (pconst 0) hNextPPos (pconst 0) hNvOut
    (appendBits_computableInPolyTime hCsPoly
      ((((pconst 1).prodMk hYPos).prodMk (hYNeg.prodMk hZOut)).comp
        encode4Tokens_computableInPolyTime))
  let X := Polynomial.X (R := ℕ)
  have hIter := iterate_packState5_polyStep_computableInPolyTime hCount hInit hStep
    (Polynomial.C 1 * X ^ 3 + Polynomial.C 13 * X ^ 2 + Polynomial.C 20 * X + Polynomial.C 9)
    (Polynomial.C 175 * X ^ 2 + Polynomial.C 185 * X + Polynomial.C 205) 1 8 ?_ ?_ ?_
  · refine hIter.of_eq fun w ↦ ?_
    cases isGe
    · simp only [Bool.false_eq_true, ↓reduceIte, compileEqLoopBits]
      induction w.1.2 with
      | zero => simp only [iterUnary_zero]
      | succ k ih =>
        rw [iterUnary_succ, iterUnary_succ, ih]
        rfl
    · simp only [↓reduceIte, compileGeLoopBits]
      induction w.1.2 with
      | zero => simp only [iterUnary_zero]
      | succ k ih =>
        rw [iterUnary_succ, iterUnary_succ, ih]
        rfl
  · intro w
    set M := (encIn w).length
    have hPos_le : w.1.1.2.2 ≤ M := by
      dsimp only [M, encIn]
      rw [length_encodeProdList, length_encodeProdList, length_encodeProdList,
        length_encodeProdList, length_unaryUnit, length_unaryUnit]
      omega
    have hBs_le : w.2.length ≤ M := by
      dsimp only [M, encIn]
      rw [length_encodeProdList, bitsEnc_def]
      omega
    have hb4 : readNthUnaryToken w.2 0 4 ≤ w.2.length := readUnaryToken_le_length w.2 _
    have hdrop := length_dropTokensBits_le w.2 5
    have hfin_len :=
      length_packState5 0 0 w.1.1.2.2 0 (readNthUnaryToken w.2 0 4) (dropTokensBits w.2 5)
    rcases unpackState5_tokens 0 0 w.1.1.2.2 0 (readNthUnaryToken w.2 0 4)
        (dropTokensBits w.2 5) with
      ⟨u0, u1, u2, u3, u4, _⟩
    dsimp only [M] at hPos_le hBs_le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u0]; omega
    · rw [u1]; omega
    · rw [u2]; omega
    · rw [u3]; omega
    · rw [u4]; omega
    · omega
  · intro w
    dsimp only [encIn]
    rw [length_encodeProdList, length_encodeProdList, length_unaryUnit]
    omega
  · intro w t s B h0 h1 h2 h3 h4
    set M := (encIn w).length
    have hL_le : w.1.1.1.length ≤ M := by
      dsimp only [M, encIn]
      rw [length_encodeProdList, length_encodeProdList, length_encodeProdList, bitsEnc_def]
      omega
    have hpb := compilePolyExprBits_bound w.1.1.1 (min w.1.1.2.1 w.1.1.1.length)
      (readNthUnaryToken s 0 2) (packState5 0 0 0 0 (readNthUnaryToken s 0 4) (dropTokensBits s 5))
      (Nat.min_le_right _ _)
    rcases unpackState5_tokens 0 0 0 0 (readNthUnaryToken s 0 4) (dropTokensBits s 5) with
      ⟨_, _, _, _, unv, ucs⟩
    rw [unv, ucs] at hpb
    rcases hpb with ⟨hyPos, hyNeg, hnextPPos, hnvPoly, hcsPoly⟩
    have heval1 :
        (Polynomial.C 1 * X ^ 3 + Polynomial.C 13 * X ^ 2 + Polynomial.C 20 * X +
          Polynomial.C 9).eval M = M ^ 3 + 13 * M ^ 2 + 20 * M + 9 := by simp [X]
    have heval2 : (Polynomial.C 175 * X ^ 2 + Polynomial.C 185 * X + Polynomial.C 205).eval M =
        175 * M ^ 2 + 185 * M + 205 := by simp [X]
    rw [heval1, heval2]
    set C := M ^ 3 + 13 * M ^ 2 + 20 * M + 9
    have hmul_nv : w.1.1.1.length * (8 * w.1.1.1.length + 4) ≤ M * (8 * M + 4) :=
      Nat.mul_le_mul hL_le (by omega)
    have hexp_nv : M * (8 * M + 4) = 8 * M ^ 2 + 4 * M := by ring
    have hmul_pos : w.1.1.1.length * (w.1.1.1.length ^ 2 + 5 * w.1.1.1.length + 4) ≤
        M * (M ^ 2 + 5 * M + 4) := by
      have : w.1.1.1.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hL_le 2
      exact Nat.mul_le_mul hL_le (by omega)
    have hexp_pos : M * (M ^ 2 + 5 * M + 4) = M ^ 3 + 5 * M ^ 2 + 4 * M := by ring
    have h8L : 8 * w.1.1.1.length ≤ 8 * M := Nat.mul_le_mul_left 8 hL_le
    have hnv_bound : readNthUnaryToken s 0 4 + w.1.1.1.length * (8 * w.1.1.1.length + 4) +
        8 * w.1.1.1.length + 4 ≤ B + C := by dsimp only [C]; omega
    have hmul_cs1 : w.1.1.1.length * ((175 * w.1.1.1.length + 10) *
        (readNthUnaryToken s 0 4 + w.1.1.1.length * (8 * w.1.1.1.length + 4) +
          8 * w.1.1.1.length + 4) + (175 * w.1.1.1.length + 200)) ≤
        M * ((175 * M + 10) * (B + C) + (175 * M + 200)) :=
      Nat.mul_le_mul hL_le (Nat.add_le_add (Nat.mul_le_mul (by omega) hnv_bound) (by omega))
    have hexp_cs : M * ((175 * M + 10) * (B + C) + (175 * M + 200)) =
        (175 * M ^ 2 + 10 * M) * (B + C) + M * (175 * M + 200) := by ring
    have hMC : M ≤ B + C := by dsimp only [C]; omega
    have hmul_cs2 : M * (175 * M + 200) ≤ (B + C) * (175 * M + 200) :=
      Nat.mul_le_mul_right _ hMC
    dsimp only [stPolyFn, Function.comp_apply]
    have h00 : ∀ bs, readNthUnaryToken bs 0 0 = readUnaryToken bs 0 := fun _ ↦ rfl
    simp only [List.length_append, length_encodeUnaryNat, h00]
    set stPolyW := compilePolyExprBits w.1.1.1 (min w.1.1.2.1 w.1.1.1.length)
      (readNthUnaryToken s 0 2) (packState5 0 0 0 0 (readNthUnaryToken s 0 4) (dropTokensBits s 5))
    have hnv_out :
        (if isGe then readNthUnaryToken stPolyW 0 4 + 1 else readNthUnaryToken stPolyW 0 4) ≤
          B + C := by
      cases isGe <;> simp <;> omega
    have hz_out : (if isGe then readNthUnaryToken stPolyW 0 4 else 1) ≤ B + C := by
      cases isGe <;> simp <;> omega
    have hd_mul : (175 * M ^ 2 + 185 * M + 205) * (B + C) =
        (175 * M ^ 2 + 10 * M) * (B + C) + (B + C) * (175 * M + 200) + 5 * (B + C) := by ring
    refine ⟨by omega, by omega, by omega, by omega, hnv_out, by omega⟩

/-- Polynomial-time computability of `compileETRBits`. -/
theorem compileETRBits_computableInPolyTime :
    ComputableInPolyTime BitsEnc BitsEnc compileETRBits := by
  have hId := computableInPolyTime_id BitsEnc
  have hM : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L 0) :=
    (hId.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hEqHdr : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ skipUnaryTokens L 0 1) :=
    ((hId.prodMk (pconst 0)).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  have hEqCount : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ readUnaryToken L (skipUnaryTokens L 0 1)) :=
    (hId.prodMk hEqHdr).comp readUnaryToken_computableInPolyTime
  have hEqStart : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ skipUnaryTokens L (skipUnaryTokens L 0 1) 1) :=
    ((hId.prodMk hEqHdr).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  let initStream := encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++
    (encodeUnaryNat 1 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 1)
  have hInitNV : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ 2 + 2 * readUnaryToken L 0) :=
    ((pconst 2).prodMk (((pconst 2).prodMk hM).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary
  have hInitBs : ComputableInPolyTime BitsEnc BitsEnc
      (fun L ↦ packState5 0 0 0 0 (2 + 2 * readUnaryToken L 0) initStream) :=
    packState5_computableInPolyTime (pconst 0) (pconst 0) (pconst 0) (pconst 0)
      hInitNV (pconst initStream)
  let stEqFn : List Bool → List Bool := fun L ↦
    compileEqLoopBits L (readUnaryToken L 0)
      (skipUnaryTokens L (skipUnaryTokens L 0 1) 1)
      (readUnaryToken L (skipUnaryTokens L 0 1))
      (packState5 0 0 0 0 (2 + 2 * readUnaryToken L 0) initStream)
  have hStEq : ComputableInPolyTime BitsEnc BitsEnc stEqFn := by
    have hLoop := (compilePolyLoopBits_computableInPolyTime false).of_eq
      (f := fun w : (((List Bool × (ℕ × ℕ)) × ℕ) × List Bool) ↦
        compileEqLoopBits w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2 w.2) fun _ ↦ rfl
    exact (((((hId.prodMk (hM.prodMk hEqStart)).prodMk hEqCount).prodMk hInitBs)).comp hLoop)
  have hGeHdr := rToken 2 hStEq (pconst 0)
  have hGeCount : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ readUnaryToken L (readNthUnaryToken (stEqFn L) 0 2)) :=
    (hId.prodMk hGeHdr).comp readUnaryToken_computableInPolyTime
  have hGeStart : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ skipUnaryTokens L (readNthUnaryToken (stEqFn L) 0 2) 1) :=
    ((hId.prodMk hGeHdr).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  let stGeFn : List Bool → List Bool := fun L ↦
    compileGeLoopBits L (readUnaryToken L 0)
      (skipUnaryTokens L (readNthUnaryToken (stEqFn L) 0 2) 1)
      (readUnaryToken L (readNthUnaryToken (stEqFn L) 0 2)) (stEqFn L)
  have hStGe : ComputableInPolyTime BitsEnc BitsEnc stGeFn := by
    have hLoop := (compilePolyLoopBits_computableInPolyTime true).of_eq
      (f := fun w : (((List Bool × (ℕ × ℕ)) × ℕ) × List Bool) ↦
        compileGeLoopBits w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2 w.2) fun _ ↦ rfl
    exact (((((hId.prodMk (hM.prodMk hGeStart)).prodMk hGeCount).prodMk hStEq)).comp hLoop)
  have hNvFinal := rToken 4 hStGe (pconst 0)
  have hCsFinal := hStGe.comp (dropTokensBits_computableInPolyTime 5)
  have hCond : ComputableInPolyTime BitsEnc encodeBool
      (fun L ↦ decide (readNthUnaryToken (stGeFn L) 0 4 = 0)) :=
    (hNvFinal.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hThen : ComputableInPolyTime BitsEnc BitsEnc
      (fun _ : List Bool ↦ encodeUnaryNat 1 ++ encodeUnaryNat 0) :=
    pconst (encodeUnaryNat 1 ++ encodeUnaryNat 0)
  have hElse : ComputableInPolyTime BitsEnc BitsEnc
      (fun L ↦ encodeUnaryNat (readNthUnaryToken (stGeFn L) 0 4) ++ dropTokensBits (stGeFn L) 5) :=
    appendBits_computableInPolyTime (hNvFinal.comp encodeUnaryNat_computableInPolyTime) hCsFinal
  exact (hCond.ite hThen hElse).of_eq fun L ↦ by
    dsimp only [compileETRBits, stGeFn, stEqFn, Function.comp_apply]
    simp only [initStream, readNthUnaryToken_def]
    congr 1
    exact propext decide_eq_true_iff

/-- Polynomial-time computability of the $\exists\mathbb{R} \le_p \textsc{ETR-AMI}$
normal-form reduction. -/
theorem computableInPolyTime_reduceETRToETRAMI :
    ComputableInPolyTime encodeETR encodeETRAMI reduceETRToETRAMI :=
  compileETRBits_computableInPolyTime.reencode fun E ↦ (compileETRBits_encodeETR E).symm

end Papers.arxiv_2603_19976
