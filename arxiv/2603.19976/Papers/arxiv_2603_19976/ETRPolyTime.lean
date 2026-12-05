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

public import Papers.arxiv_2603_19976.NormalFormBounds
public import Papers.arxiv_2603_19976.NormalFormProofs
public import Papers.arxiv_2603_19976.TokenParsers

import Mathlib.Tactic.Ring

/-!
# Bit-Level Monomial and Binary Constant Compiler (`ETRPolyTime`)

Implements the 5-slot bit-state representation (`packState5`, `dropTokensBits`), the
`O(log(|c| + 1))`-step binary Horner constant builder (`natConstBits`), and the bit-level monomial
compiler and skipper (`compileMonomialBits`, `skipPolyMonomialBits`) over binary-encoded integer
coefficients (`encodeSignedInt`).

## Main declarations

- `dropTokensBits`, `packState5`, `encodeRawAMIConstraint`, `builderBits`
- `natConstStepBits`, `natConstBits`
- `compileMonomialProdStepBits`, `compileMonomialBits`, `compileMonomialBits_spec`,
  `compileMonomialBits_computableInPolyTime`
- `skipPolyMonomialBits`, `skipPolyMonomialBits_eq`, `skipPolyMonomialBits_computableInPolyTime`

## Source correspondence

- `02_background.tex`.
- `04_reduction.tex`.

## Formalization Notes

None.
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

/-! ### Five-slot `RawBuilder` bit-state representation -/

/-- Drop the first `k` unary tokens from `bs : List Bool`. -/
def dropTokensBits (bs : List Bool) (k : ℕ) : List Bool :=
  (List.range (bs.length - skipUnaryTokens bs 0 k)).map fun i ↦
    bs.getD (skipUnaryTokens bs 0 k + i) false

lemma length_dropTokensBits_le (bs : List Bool) (k : ℕ) :
    (dropTokensBits bs k).length ≤ bs.length := by
  simp only [dropTokensBits, List.length_map, List.length_range]
  omega

lemma dropTokensBits_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime BitsEnc BitsEnc (fun bs ↦ dropTokensBits bs k) := by
  let enc := encodeProdList BitsEnc unaryUnit
  have hSkip : ComputableInPolyTime BitsEnc unaryUnit (fun bs ↦ skipUnaryTokens bs 0 k) :=
    (((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).prodMk (pconst k)).comp
      skipUnaryTokens_computableInPolyTime
  have hBound : ComputableInPolyTime BitsEnc unaryUnit
      (fun bs ↦ bs.length - skipUnaryTokens bs 0 k) :=
    ((computableInPolyTime_length BitsEnc).prodMk hSkip).comp computableInPolyTime_sub_unary
  have hElem : ComputableInPolyTime enc encodeBool
      (fun q : List Bool × ℕ ↦ q.1.getD (skipUnaryTokens q.1 0 k + q.2) false) :=
    ((pfst.prodMk (((pfst.comp hSkip).prodMk psnd).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_list_getD).of_eq fun _ ↦ by dsimp only [Function.comp_apply]
  exact hBound.build_bool_list hElem

/-- Pack 5 register tokens `(a, b, c, d, nv)` followed by forward-ordered constraint bits `cs`. -/
def packState5 (a b c d nv : ℕ) (cs : List Bool) : List Bool :=
  encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
    encodeUnaryNat d ++ encodeUnaryNat nv ++ cs

lemma length_packState5 (a b c d nv : ℕ) (cs : List Bool) :
    (packState5 a b c d nv cs).length = a + b + c + d + nv + 5 + cs.length := by
  simp only [packState5, List.length_append, length_encodeUnaryNat]
  omega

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
  simp only [packState5, readNthUnaryToken_def, dropTokensBits]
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

/-- Uniform bounded-iteration combinator for 5-slot `packState5` bit machines: if each step
increments the 5 registers by at most `C` and appends at most `D * (B + C) + E` bits to the
tail stream, then `fn x` iterations run in polynomial time. -/
private lemma iterate_packState5_computableInPolyTime {α αΓ : Type}
    {ea : α → List αΓ}
    {fn : α → ℕ} {finit : α → List Bool}
    {fa fb fc fd fnv : (α × ℕ) × List Bool → ℕ}
    {fextra : (α × ℕ) × List Bool → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hinit : ComputableInPolyTime ea BitsEnc finit)
    (hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) BitsEnc) BitsEnc
      (fun w ↦ packState5 (fa w) (fb w) (fc w) (fd w) (fnv w)
        (dropTokensBits w.2 5 ++ fextra w)))
    (B0 C D E : ℕ)
    (hB0_pos : 1 ≤ B0)
    (hB0 : ∀ x,
      readUnaryToken (finit x) 0 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 1 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 2 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 3 ≤ B0 * (ea x).length + B0 ∧
      readNthUnaryToken (finit x) 0 4 ≤ B0 * (ea x).length + B0 ∧
      (finit x).length ≤ (5 * (B0 * (ea x).length + B0) + 5) + B0 * (ea x).length)
    (hN_le : ∀ x, fn x ≤ B0 * (ea x).length + B0)
    (hStepBound : ∀ (x : α) (t : ℕ) (s : List Bool) (B : ℕ),
      (ea x).length ≤ B →
      readUnaryToken s 0 ≤ B →
      readNthUnaryToken s 0 1 ≤ B →
      readNthUnaryToken s 0 2 ≤ B →
      readNthUnaryToken s 0 3 ≤ B →
      readNthUnaryToken s 0 4 ≤ B →
      fa ((x, t), s) ≤ B + C ∧
      fb ((x, t), s) ≤ B + C ∧
      fc ((x, t), s) ≤ B + C ∧
      fd ((x, t), s) ≤ B + C ∧
      fnv ((x, t), s) ≤ B + C ∧
      (fextra ((x, t), s)).length ≤ D * (B + C) + E) :
    ComputableInPolyTime ea BitsEnc
      (fun x ↦ iterUnary
        (fun w ↦ packState5 (fa w) (fb w) (fc w) (fd w) (fnv w)
          (dropTokensBits w.2 5 ++ fextra w))
        finit x (fn x)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun w ↦
    packState5 (fa w) (fb w) (fc w) (fd w) (fnv w) (dropTokensBits w.2 5 ++ fextra w)
  let X := Polynomial.X (R := ℕ)
  let Bmax : Polynomial ℕ :=
    (Polynomial.C B0 * X + Polynomial.C B0) +
      (Polynomial.C B0 * X + Polynomial.C B0) * Polynomial.C C
  let boundPoly : Polynomial ℕ :=
    (Polynomial.C 5 * (Polynomial.C B0 * X + Polynomial.C B0) +
      Polynomial.C 5 + Polynomial.C B0 * X) +
      (Polynomial.C B0 * X + Polynomial.C B0) *
        (Polynomial.C 5 * Bmax + Polynomial.C 5 + Polynomial.C D * Bmax + Polynomial.C E)
  refine hn.iterate_unary (ea := ea) (init := finit) (step := step) hinit hstep boundPoly ?_
  intro x j hj
  set M := (ea x).length
  set R0 := B0 * M + B0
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
      have hMB : M ≤ R0 + t * C := by
        have h1M : 1 * M ≤ B0 * M := Nat.mul_le_mul_right M hB0_pos
        dsimp only [R0]
        omega
      rcases hStepBound x t st (R0 + t * C) hMB h0 h1 h2 h3 h4 with
        ⟨ha, hb, hc, hd, hnv, hex⟩
      rcases unpackState5_tokens (fa ((x, t), st)) (fb ((x, t), st)) (fc ((x, t), st))
        (fd ((x, t), st)) (fnv ((x, t), st)) (dropTokensBits st 5 ++ fextra ((x, t), st)) with
        ⟨u0, u1, u2, u3, u4, _⟩
      have hB_succ : R0 + t * C + C = R0 + (t + 1) * C := by ring
      rw [hB_succ] at ha hb hc hd hnv hex
      rw [u0, u1, u2, u3, u4]
      refine ⟨ha, hb, hc, hd, hnv, ?_⟩
      rw [length_packState5, List.length_append]
      have hdrop := length_dropTokensBits_le st 5
      have hN := hN_le x
      dsimp only [M, R0] at *
      have hR_le : (B0 * (ea x).length + B0) + (t + 1) * C ≤
          (B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C := by
        have : (t + 1) * C ≤ (B0 * (ea x).length + B0) * C := Nat.mul_le_mul_right C (by omega)
        omega
      have hstep_le : 5 * ((B0 * (ea x).length + B0) + (t + 1) * C) + 5 +
          D * ((B0 * (ea x).length + B0) + (t + 1) * C) + E ≤
          5 * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + 5 +
            D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E := by
        have hD : D * ((B0 * (ea x).length + B0) + (t + 1) * C) ≤
            D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) :=
          Nat.mul_le_mul_left D hR_le
        omega
      have hmul : (t + 1) * (5 * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) +
          5 + D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E) =
          t * (5 * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + 5 +
            D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E) +
          (5 * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + 5 +
            D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E) := by ring
      omega
  rcases hinv j hj with ⟨_, _, _, _, _, hl⟩
  have hpoly : boundPoly.eval M =
      (5 * R0 + 5 + B0 * M) +
        R0 * (5 * (R0 + R0 * C) + 5 + D * (R0 + R0 * C) + E) := by
    simp [boundPoly, Bmax, R0, M, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [hpoly]
  have hN := hN_le x
  dsimp only [M, R0] at *
  have hmul : j * (5 * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + 5 +
      D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E) ≤
      (B0 * (ea x).length + B0) * (5 * ((B0 * (ea x).length + B0) +
        (B0 * (ea x).length + B0) * C) + 5 +
        D * ((B0 * (ea x).length + B0) + (B0 * (ea x).length + B0) * C) + E) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Bit-level `RawBuilder` operations and polynomial-time computability -/

/-- Fixed-width 4-token unary encoding of a `RawAMIConstraint`. -/
def encodeRawAMIConstraint (c : RawAMIConstraint) : List Bool :=
  match c with
  | .one i => encodeUnaryNat 0 ++ encodeUnaryNat i ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
  | .add i j k => encodeUnaryNat 1 ++ encodeUnaryNat i ++ encodeUnaryNat j ++ encodeUnaryNat k
  | .mul i j k => encodeUnaryNat 2 ++ encodeUnaryNat i ++ encodeUnaryNat j ++ encodeUnaryNat k

/-- Definitional unfolding of `encodeRawAMIConstraint`. -/
theorem encodeRawAMIConstraint_def (c : RawAMIConstraint) :
    encodeRawAMIConstraint c =
      match c with
      | .one i => encodeUnaryNat 0 ++ encodeUnaryNat i ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
      | .add i j k => encodeUnaryNat 1 ++ encodeUnaryNat i ++ encodeUnaryNat j ++ encodeUnaryNat k
      | .mul i j k =>
        encodeUnaryNat 2 ++ encodeUnaryNat i ++ encodeUnaryNat j ++ encodeUnaryNat k :=
  rfl

/-- Forward-encoded bit stream of a `RawBuilder`'s constraint list. -/
def builderBits (b : RawBuilder) : List Bool :=
  b.constraints.reverse.flatMap encodeRawAMIConstraint

lemma builderBits_push (b : RawBuilder) (c : RawAMIConstraint) :
    builderBits (b.push c) = builderBits b ++ encodeRawAMIConstraint c := by
  simp [builderBits, RawBuilder.push_def, List.flatMap_append]

lemma builderBits_freshAdd (b : RawBuilder) (i j : ℕ) :
    builderBits (b.freshAdd i j).2 =
      builderBits b ++ encodeRawAMIConstraint (.add b.nextVar i j) :=
  builderBits_push b (.add b.nextVar i j)

lemma builderBits_freshMul (b : RawBuilder) (i j : ℕ) :
    builderBits (b.freshMul i j).2 =
      builderBits b ++ encodeRawAMIConstraint (.mul b.nextVar i j) :=
  builderBits_push b (.mul b.nextVar i j)

/-- Single MSB-to-LSB Horner doubling and unit-addition step for `natConstBits`. -/
def natConstStepBits (w : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool) : List Bool :=
  let L := w.1.1.1.1
  let magPos := w.1.1.1.2
  let bLen := binaryTokenBitLen L magPos
  let bit := L.getD (magPos + 2 * (bLen - 1 - w.1.2) + 1) false
  let v := readUnaryToken w.2 0
  let sb := readNthUnaryToken w.2 0 1
  let sc := readNthUnaryToken w.2 0 2
  let sd := readNthUnaryToken w.2 0 3
  let snv := readNthUnaryToken w.2 0 4
  let dblCs := encodeUnaryNat 1 ++ encodeUnaryNat snv ++ encodeUnaryNat v ++ encodeUnaryNat v
  let add1Cs :=
    encodeUnaryNat 1 ++ encodeUnaryNat (snv + 1) ++ encodeUnaryNat snv ++ encodeUnaryNat 0
  packState5 (if bit then snv + 1 else snv) sb sc sd (if bit then snv + 2 else snv + 1)
    (dropTokensBits w.2 5 ++ (if bit then dblCs ++ add1Cs else dblCs))

/-- Definitional unfolding of `natConstStepBits`. -/
theorem natConstStepBits_def (w : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool) :
    natConstStepBits w =
      let L := w.1.1.1.1
      let magPos := w.1.1.1.2
      let bLen := binaryTokenBitLen L magPos
      let bit := L.getD (magPos + 2 * (bLen - 1 - w.1.2) + 1) false
      let v := readUnaryToken w.2 0
      let sb := readNthUnaryToken w.2 0 1
      let sc := readNthUnaryToken w.2 0 2
      let sd := readNthUnaryToken w.2 0 3
      let snv := readNthUnaryToken w.2 0 4
      let dblCs := encodeUnaryNat 1 ++ encodeUnaryNat snv ++ encodeUnaryNat v ++ encodeUnaryNat v
      let add1Cs :=
        encodeUnaryNat 1 ++ encodeUnaryNat (snv + 1) ++ encodeUnaryNat snv ++ encodeUnaryNat 0
      packState5 (if bit then snv + 1 else snv) sb sc sd (if bit then snv + 2 else snv + 1)
        (dropTokensBits w.2 5 ++ (if bit then dblCs ++ add1Cs else dblCs)) := rfl

/-- Bit-level implementation of `RawBuilder.natConst k`: reads `encodeBinaryNatToken k` at offset
`magPos` in `L`, preserves `(b, c, d)`, and writes the resulting constant variable index into
register `a` while advancing `nv` and `cs` in `O(log(k + 1))` steps. -/
def natConstBits (L : List Bool) (magPos : ℕ) (bs : List Bool) : List Bool :=
  iterUnary natConstStepBits
    (fun q ↦ packState5 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
      (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
    ((L, magPos), bs) (binaryTokenBitLen L magPos)

private lemma natConstBits_spec (pre suf : List Bool) (k a0 b c d : ℕ) (rb : RawBuilder) :
    let L := pre ++ (encodeBinaryNatToken k ++ suf)
    natConstBits L pre.length (packState5 a0 b c d rb.nextVar (builderBits rb)) =
      packState5 (RawBuilder.natConst k rb).1 b c d
        (RawBuilder.natConst k rb).2.nextVar (builderBits (RawBuilder.natConst k rb).2) := by
  set L := pre ++ (encodeBinaryNatToken k ++ suf)
  have hbLen : binaryTokenBitLen L pre.length = (encodeBinaryNat k).length :=
    binaryTokenBitLen_encodeBinaryNatToken_append pre k suf
  dsimp only [natConstBits]
  rw [hbLen]
  set bits := encodeBinaryNat k
  have hiter : ∀ (t : ℕ) (ht : t ≤ bits.length),
      let r := RawBuilder.bitsConst (bits.drop (bits.length - t)) rb
      iterUnary natConstStepBits
        (fun q ↦ packState5 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
          (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
        ((L, pre.length), packState5 a0 b c d rb.nextVar (builderBits rb)) t =
      packState5 r.1 b c d r.2.nextVar (builderBits r.2) := by
    intro t ht
    induction t with
    | zero =>
      rcases unpackState5_tokens a0 b c d rb.nextVar (builderBits rb) with
        ⟨_, hb0, hc0, hd0, hnv0, hcs0⟩
      simp [iterUnary_zero, RawBuilder.bitsConst_nil, hb0, hc0, hd0, hnv0, hcs0]
    | succ t ih =>
      rw [iterUnary_succ]
      dsimp only [natConstStepBits]
      rw [hbLen, ih (by omega)]
      set r := RawBuilder.bitsConst (bits.drop (bits.length - t)) rb
      rcases unpackState5_tokens r.1 b c d r.2.nextVar (builderBits r.2) with
        ⟨hv, hb', hc', hd', hnv', hcs'⟩
      rw [hv, hb', hc', hd', hnv', hcs']
      set idx := bits.length - 1 - t
      have hidx : idx < bits.length := by omega
      have hbit : L.getD (pre.length + 2 * idx + 1) false = bits[idx] :=
        getD_odd_encodeBinaryNatToken_append pre k suf hidx
      rw [hbit]
      have hdrop :
          bits.drop (bits.length - (t + 1)) = bits[idx] :: bits.drop (bits.length - t) := by
        rw [show bits.length - (t + 1) = idx by omega, show bits.length - t = idx + 1 by omega]
        exact List.drop_eq_getElem_cons hidx
      conv_rhs => simp only [hdrop, RawBuilder.bitsConst_cons]
      cases bits[idx] <;>
        simp only [Bool.false_eq_true, ↓reduceIte, builderBits_freshAdd] <;>
        simp only [RawBuilder.freshAdd_def, encodeRawAMIConstraint, List.append_assoc] <;> rfl
  have hfinal := hiter bits.length le_rfl
  simpa [Nat.sub_self, List.drop_zero, RawBuilder.natConst_def, bits] using hfinal

private lemma natConstBits_computableInPolyTime :
    ComputableInPolyTime (encodeProdList PairBitsNat BitsEnc) BitsEnc
      (fun q ↦ natConstBits q.1.1 q.1.2 q.2) := by
  let encIn := encodeProdList PairBitsNat BitsEnc
  let encLoop := encodeProdList encIn unaryUnit
  let encStep := encodeProdList encLoop BitsEnc
  let r0 {α αΓ : Type} [Finite αΓ] (idx : ℕ) {ea : α → List αΓ} {f : α → List Bool}
      (hf : ComputableInPolyTime ea BitsEnc f) :
      ComputableInPolyTime ea unaryUnit (fun x ↦ readNthUnaryToken (f x) 0 idx) :=
    ((hf.prodMk (pconst 0)).prodMk (pconst idx)).comp readNthUnaryToken_computableInPolyTime
  have hBLen : ComputableInPolyTime encIn unaryUnit
      (fun q ↦ binaryTokenBitLen q.1.1 q.1.2) :=
    pfst.comp binaryTokenBitLen_computableInPolyTime
  have hInit : ComputableInPolyTime encIn BitsEnc
      (fun q ↦ packState5 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
        (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5)) :=
    packState5_computableInPolyTime (pconst 1) (r0 1 psnd) (r0 2 psnd) (r0 3 psnd) (r0 4 psnd)
      (psnd.comp (dropTokensBits_computableInPolyTime 5))
  have hStepL : ComputableInPolyTime encStep BitsEnc (fun w ↦ w.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hStepMagPos : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hStepBLen : ComputableInPolyTime encStep unaryUnit
      (fun w ↦ binaryTokenBitLen w.1.1.1.1 w.1.1.1.2) :=
    (pfst.comp pfst).comp hBLen
  have hStepT : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.2) := pfst.comp psnd
  have hIdx : ComputableInPolyTime encStep unaryUnit
      (fun w ↦ binaryTokenBitLen w.1.1.1.1 w.1.1.1.2 - 1 - w.1.2) :=
    (((hStepBLen.prodMk (pconst 1)).comp computableInPolyTime_sub_unary).prodMk hStepT).comp
      computableInPolyTime_sub_unary
  have hBitOff : ComputableInPolyTime encStep unaryUnit
      (fun w ↦ w.1.1.1.2 + 2 * (binaryTokenBitLen w.1.1.1.1 w.1.1.1.2 - 1 - w.1.2) + 1) :=
    ((hStepMagPos.prodMk (((pconst 2).prodMk hIdx).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary).comp computableInPolyTime_succ_unary
  have hBit : ComputableInPolyTime encStep encodeBool
      (fun w ↦ w.1.1.1.1.getD
        (w.1.1.1.2 + 2 * (binaryTokenBitLen w.1.1.1.1 w.1.1.1.2 - 1 - w.1.2) + 1) false) :=
    ((hStepL.prodMk hBitOff).comp computableInPolyTime_list_getD).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply]
  have hV : ComputableInPolyTime encStep unaryUnit (fun w ↦ readUnaryToken w.2 0) :=
    (psnd.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hB : ComputableInPolyTime encStep unaryUnit (fun w ↦ readNthUnaryToken w.2 0 1) :=
    r0 1 psnd
  have hC : ComputableInPolyTime encStep unaryUnit (fun w ↦ readNthUnaryToken w.2 0 2) :=
    r0 2 psnd
  have hD : ComputableInPolyTime encStep unaryUnit (fun w ↦ readNthUnaryToken w.2 0 3) :=
    r0 3 psnd
  have hNV : ComputableInPolyTime encStep unaryUnit (fun w ↦ readNthUnaryToken w.2 0 4) :=
    r0 4 psnd
  have hNV1 := hNV.comp computableInPolyTime_succ_unary
  have hNV2 := (hNV.prodMk (pconst 2)).comp computableInPolyTime_add_unary
  have hDblCs : ComputableInPolyTime encStep BitsEnc
      (fun w ↦ encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken w.2 0 4) ++
        encodeUnaryNat (readUnaryToken w.2 0) ++ encodeUnaryNat (readUnaryToken w.2 0)) :=
    (((pconst 1).prodMk hNV).prodMk (hV.prodMk hV)).comp encode4Tokens_computableInPolyTime
  have hAdd1Cs : ComputableInPolyTime encStep BitsEnc
      (fun w ↦ encodeUnaryNat 1 ++ encodeUnaryNat (readNthUnaryToken w.2 0 4 + 1) ++
        encodeUnaryNat (readNthUnaryToken w.2 0 4) ++ encodeUnaryNat 0) :=
    (((pconst 1).prodMk hNV1).prodMk (hNV.prodMk (pconst 0))).comp
      encode4Tokens_computableInPolyTime
  have hExtra := hBit.ite (appendBits_computableInPolyTime hDblCs hAdd1Cs) hDblCs
  have hStep := packState5_computableInPolyTime
    (hBit.ite hNV1 hNV) hB hC hD (hBit.ite hNV2 hNV1)
    (appendBits_computableInPolyTime
      ((psnd (ea := encLoop) (eb := BitsEnc)).comp (dropTokensBits_computableInPolyTime 5)) hExtra)
  refine iterate_packState5_computableInPolyTime hBLen hInit hStep 1 2 5 10 (le_refl 1) ?_ ?_ ?_
  · intro q
    have hdrop := length_dropTokensBits_le q.2 5
    rcases unpackState5_tokens 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
      (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5) with
      ⟨u0, u1, u2, u3, u4, _⟩
    rw [u0, u1, u2, u3, u4]
    have hq2 : q.2.length ≤ (encIn q).length := by
      dsimp only [encIn]; rw [length_encodeProdList, bitsEnc_def]; omega
    have hb1 : readNthUnaryToken q.2 0 1 ≤ q.2.length := readUnaryToken_le_length q.2 _
    have hb2 : readNthUnaryToken q.2 0 2 ≤ q.2.length := readUnaryToken_le_length q.2 _
    have hb3 : readNthUnaryToken q.2 0 3 ≤ q.2.length := readUnaryToken_le_length q.2 _
    have hb4 : readNthUnaryToken q.2 0 4 ≤ q.2.length := readUnaryToken_le_length q.2 _
    dsimp only [encIn] at hq2 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [length_packState5]
    omega
  · intro q
    have hbl := binaryTokenBitLen_le_length q.1.1 q.1.2
    have hq1 : q.1.1.length ≤ (encIn q).length := by
      dsimp only [encIn]
      rw [length_encodeProdList, pairBitsNat_def, length_encodeProdList, bitsEnc_def]
      omega
    dsimp only [encIn] at hq1 ⊢
    omega
  · intro q t s B _hlenB h0 h1 h2 h3 h4
    dsimp only
    split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
      simp only [List.length_append, length_encodeUnaryNat] <;> omega

/-- Single variable step in `compileMonomialBits`. -/
def compileMonomialProdStepBits
    (w : (((List Bool × (ℕ × ℕ)) × List Bool) × ℕ) × List Bool) : List Bool :=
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
         encodeUnaryNat (nv + 3) ++ encodeUnaryNat (nv + 4))))

/-- Bit-level implementation of `RawBuilder.compileMonomial` at offset `pos` in `L`. -/
def compileMonomialBits (L : List Bool) (m pos : ℕ) (bs : List Bool) : List Bool :=
  let sign := readUnaryToken L pos
  let magPos := skipUnaryTokens L pos 1
  let vLenPos := stepBinaryToken L magPos
  let vLen := readUnaryToken L vLenPos
  let stProd := iterUnary compileMonomialProdStepBits
    (fun q ↦ packState5 0 1 0 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
    ((L, (m, pos)), bs) vLen
  let p1 := readUnaryToken stProd 0
  let p2 := readNthUnaryToken stProd 0 1
  let nvProd := readNthUnaryToken stProd 0 4
  let csProd := dropTokensBits stProd 5
  let stConst := natConstBits L magPos (packState5 0 p1 p2 0 nvProd csProd)
  let rc := readUnaryToken stConst 0
  let sp1 := readNthUnaryToken stConst 0 1
  let sp2 := readNthUnaryToken stConst 0 2
  let nvC := readNthUnaryToken stConst 0 4
  let csC := dropTokensBits stConst 5
  let out1 := if sign = 1 then nvC + 1 else nvC
  let out2 := if sign = 1 then nvC else nvC + 1
  packState5 out1 out2 0 0 (nvC + 2)
    (csC ++
      ((encodeUnaryNat 2 ++ encodeUnaryNat nvC ++ encodeUnaryNat sp1 ++ encodeUnaryNat rc) ++
       (encodeUnaryNat 2 ++ encodeUnaryNat (nvC + 1) ++ encodeUnaryNat sp2 ++ encodeUnaryNat rc)))

private lemma encodeSignedInt_def (c : ℤ) :
    encodeSignedInt c =
      encodeUnaryNat (if c < 0 then 1 else 0) ++ encodeBinaryNatToken c.natAbs := rfl

private lemma encodePolyMonomial_def {m : ℕ} (t : PolyMonomial m) :
    encodePolyMonomial t =
      encodeSignedInt t.coeff ++ encodeUnaryNat t.vars.length ++
        t.vars.flatMap fun v ↦ encodeUnaryNat v.val := rfl

private lemma read_encodePolyMonomial_append {m : ℕ} (pre suf : List Bool) (t : PolyMonomial m) :
    let L := pre ++ (encodePolyMonomial t ++ suf)
    let pos := pre.length
    let magPos := skipUnaryTokens L pos 1
    let vLenPos := stepBinaryToken L magPos
    readUnaryToken L pos = (if t.coeff < 0 then 1 else 0) ∧
      magPos = (pre ++ encodeUnaryNat (if t.coeff < 0 then 1 else 0)).length ∧
      readUnaryToken L vLenPos = t.vars.length ∧
      (∀ (idx : ℕ) (hidx : idx < t.vars.length),
        readNthUnaryToken L (skipUnaryTokens L vLenPos 1) idx = t.vars[idx].val) ∧
      skipUnaryTokens L vLenPos (1 + t.vars.length) = (pre ++ encodePolyMonomial t).length := by
  simp only [encodePolyMonomial_def, encodeSignedInt_def, readNthUnaryToken_def]
  set s := if t.coeff < 0 then 1 else 0
  set mag := t.coeff.natAbs
  set vLen := t.vars.length
  set vBits := t.vars.flatMap fun v ↦ encodeUnaryNat v.val
  set L :=
    pre ++ ((encodeUnaryNat s ++ encodeBinaryNatToken mag) ++ encodeUnaryNat vLen ++ vBits ++ suf)
  have hL :
      L = pre ++ (encodeUnaryNat s ++
        (encodeBinaryNatToken mag ++ (encodeUnaryNat vLen ++ (vBits ++ suf)))) := by
    dsimp only [L]; simp [List.append_assoc]
  have hs0 : readUnaryToken L pre.length = s := by
    rw [hL]; exact readUnaryToken_encodeUnaryNat_append pre s _
  have hsk1 : skipUnaryTokens L pre.length 1 = (pre ++ encodeUnaryNat s).length := by
    rw [hL, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  have hL1 : L = (pre ++ encodeUnaryNat s) ++
      (encodeBinaryNatToken mag ++ (encodeUnaryNat vLen ++ (vBits ++ suf))) := by
    dsimp only [L]; simp [List.append_assoc]
  have hsk2 : stepBinaryToken L (skipUnaryTokens L pre.length 1) =
      (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag).length := by
    rw [hsk1, hL1, stepBinaryToken_encodeBinaryNatToken_append]
  have hs2 : readUnaryToken L (stepBinaryToken L (skipUnaryTokens L pre.length 1)) = vLen := by
    rw [hsk2]
    have hL2 : L = (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag) ++
        (encodeUnaryNat vLen ++ (vBits ++ suf)) := by
      dsimp only [L]; simp [List.append_assoc]
    rw [hL2]; exact readUnaryToken_encodeUnaryNat_append _ vLen _
  have hsk3 : skipUnaryTokens L (stepBinaryToken L (skipUnaryTokens L pre.length 1)) 1 =
      (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag ++ encodeUnaryNat vLen).length := by
    rw [hsk2]
    have hL2 : L = (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag) ++
        (encodeUnaryNat vLen ++ (vBits ++ suf)) := by
      dsimp only [L]; simp [List.append_assoc]
    rw [hL2, skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega
  have hvars : ∀ (vs : List (Fin m)) (p0 s0 : List Bool) (idx : ℕ) (hidx : idx < vs.length),
      skipUnaryTokens (p0 ++ (vs.flatMap (fun v ↦ encodeUnaryNat v.val) ++ s0)) p0.length idx =
        (p0 ++ (vs.take idx).flatMap (fun v ↦ encodeUnaryNat v.val)).length ∧
      readUnaryToken (p0 ++ (vs.flatMap (fun v ↦ encodeUnaryNat v.val) ++ s0))
        (skipUnaryTokens (p0 ++ (vs.flatMap (fun v ↦ encodeUnaryNat v.val) ++ s0)) p0.length idx) =
        vs[idx].val := by
    intro vs
    induction vs with
    | nil => intro _ _ _ hidx; simp at hidx
    | cons v vs ih =>
      intro p0 s0 idx hidx
      cases idx with
      | zero =>
        simp only [skipUnaryTokens_def, Function.iterate_zero_apply, List.take_zero,
          List.flatMap_nil, List.append_nil, List.getElem_cons_zero, true_and]
        have hcons : p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0) =
            p0 ++ (encodeUnaryNat v.val ++ (vs.flatMap (fun w ↦ encodeUnaryNat w.val) ++ s0)) := by
          simp [List.flatMap_cons, List.append_assoc]
        rw [hcons]; exact readUnaryToken_encodeUnaryNat_append p0 v.val _
      | succ idx =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
        simp only [skipUnaryTokens_def, Function.iterate_succ_apply]
        simp only [← skipUnaryTokens_def]
        have hcons : p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0) =
            p0 ++ (encodeUnaryNat v.val ++ (vs.flatMap (fun w ↦ encodeUnaryNat w.val) ++ s0)) := by
          simp [List.flatMap_cons, List.append_assoc]
        have hstep1 :
            skipUnaryTokens (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
              p0.length 1 = (p0 ++ encodeUnaryNat v.val).length := by
          rw [hcons, skipUnaryTokens_one_encodeUnaryNat]
          simp [length_encodeUnaryNat]; omega
        rw [show p0.length +
            readUnaryToken (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
              p0.length + 1 =
            skipUnaryTokens (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
              p0.length 1 from rfl, hstep1]
        have hcons2 : p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0) =
            (p0 ++ encodeUnaryNat v.val) ++ (vs.flatMap (fun w ↦ encodeUnaryNat w.val) ++ s0) := by
          simp [List.flatMap_cons, List.append_assoc]
        rw [hcons2]
        rcases ih (p0 ++ encodeUnaryNat v.val) s0 idx hidx with ⟨hsk_ih, hrd_ih⟩
        simp only [List.take_succ_cons, List.flatMap_cons, List.getElem_cons_succ]
        exact ⟨by simpa only [List.append_assoc] using hsk_ih,
          by simpa only [List.append_assoc] using hrd_ih⟩
  have hvars_all : ∀ (vs : List (Fin m)) (p0 s0 : List Bool),
      skipUnaryTokens (p0 ++ (vs.flatMap (fun v ↦ encodeUnaryNat v.val) ++ s0))
        p0.length vs.length = (p0 ++ vs.flatMap (fun v ↦ encodeUnaryNat v.val)).length := by
    intro vs
    induction vs with
    | nil => simp [skipUnaryTokens_def]
    | cons v vs ih =>
      intro p0 s0
      simp only [List.length_cons, skipUnaryTokens_def, Function.iterate_succ_apply]
      simp only [← skipUnaryTokens_def]
      have hcons : p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0) =
          p0 ++ (encodeUnaryNat v.val ++ (vs.flatMap (fun w ↦ encodeUnaryNat w.val) ++ s0)) := by
        simp [List.flatMap_cons, List.append_assoc]
      have hstep1 : skipUnaryTokens (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
          p0.length 1 = (p0 ++ encodeUnaryNat v.val).length := by
        rw [hcons, skipUnaryTokens_one_encodeUnaryNat]
        simp [length_encodeUnaryNat]; omega
      rw [show p0.length +
          readUnaryToken (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
            p0.length + 1 =
          skipUnaryTokens (p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0))
            p0.length 1 from rfl, hstep1]
      have hcons2 : p0 ++ (((v :: vs).flatMap fun w ↦ encodeUnaryNat w.val) ++ s0) =
          (p0 ++ encodeUnaryNat v.val) ++ (vs.flatMap (fun w ↦ encodeUnaryNat w.val) ++ s0) := by
        simp [List.flatMap_cons, List.append_assoc]
      rw [hcons2, ih]
      simp [List.flatMap_cons, List.append_assoc]
  refine ⟨hs0, hsk1, hs2, ?_, ?_⟩
  · intro idx hidx
    rw [hsk3]
    have hL3 : L = (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag ++ encodeUnaryNat vLen) ++
        (vBits ++ suf) := by
      dsimp only [L]; simp [List.append_assoc]
    rw [hL3]
    exact (hvars t.vars _ suf idx hidx).2
  · conv_lhs =>
      simp only [skipUnaryTokens_def]
      rw [Nat.add_comm 1 vLen, Function.iterate_add_apply]
      simp only [← skipUnaryTokens_def]
    rw [hsk3]
    have hL3 : L = (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken mag ++ encodeUnaryNat vLen) ++
        (vBits ++ suf) := by
      dsimp only [L]; simp [List.append_assoc]
    rw [hL3, hvars_all]
    dsimp only [vBits, vLen]
    simp [List.append_assoc]

/-- Specification of `compileMonomialBits` against `RawBuilder.compileMonomial`. -/
lemma compileMonomialBits_spec {m : ℕ} (pre suf : List Bool) (t : PolyMonomial m)
    (a b c d : ℕ) (rb : RawBuilder) :
    let L := pre ++ (encodePolyMonomial t ++ suf)
    compileMonomialBits L m pre.length (packState5 a b c d rb.nextVar (builderBits rb)) =
      packState5 (rb.compileMonomial t).1.1 (rb.compileMonomial t).1.2 0 0
        (rb.compileMonomial t).2.nextVar (builderBits (rb.compileMonomial t).2) := by
  dsimp only [compileMonomialBits]
  rcases read_encodePolyMonomial_append pre suf t with ⟨hsign, hmagPos, hvlen, hvars, _⟩
  set L := pre ++ (encodePolyMonomial t ++ suf)
  rw [hsign, hvlen]
  have hfold : ∀ (k : ℕ) (hk : k ≤ t.vars.length),
      let r := (t.vars.take k).foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
          RawBuilder.mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val))
        ((0, 1), rb)
      iterUnary compileMonomialProdStepBits
        (fun q ↦ packState5 0 1 0 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
        ((L, (m, pre.length)), packState5 a b c d rb.nextVar (builderBits rb)) k =
      packState5 r.1.1 r.1.2 0 0 r.2.nextVar (builderBits r.2) := by
    intro k hk
    induction k with
    | zero =>
      rcases unpackState5_tokens a b c d rb.nextVar (builderBits rb) with
        ⟨_, _, _, _, hnv, hcs⟩
      rw [iterUnary_zero]
      dsimp only
      rw [hnv, hcs]
      simp only [List.take_zero, List.foldl_nil]
    | succ k ih =>
      rw [iterUnary_succ]
      dsimp only [compileMonomialProdStepBits]
      rw [ih (by omega)]
      set r := (t.vars.take k).foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
          RawBuilder.mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val))
        ((0, 1), rb)
      rcases unpackState5_tokens r.1.1 r.1.2 0 0 r.2.nextVar (builderBits r.2) with
        ⟨hp1, hp2, _, _, hnv, hcs⟩
      rw [hp1, hp2, hnv, hcs, hvars k (by omega)]
      have htake : t.vars.take (k + 1) = t.vars.take k ++ [t.vars[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      conv_rhs =>
        change packState5 (r.2.mulPair r.1 (2 + t.vars[k].val, 2 + m + t.vars[k].val)).1.1
          (r.2.mulPair r.1 (2 + t.vars[k].val, 2 + m + t.vars[k].val)).1.2 0 0
          (r.2.mulPair r.1 (2 + t.vars[k].val, 2 + m + t.vars[k].val)).2.nextVar
          (builderBits (r.2.mulPair r.1 (2 + t.vars[k].val, 2 + m + t.vars[k].val)).2)
      simp only [RawBuilder.mulPair_def, builderBits_freshAdd, builderBits_freshMul]
      simp only [RawBuilder.freshAdd_def, RawBuilder.freshMul_def, encodeRawAMIConstraint,
        List.append_assoc]
  have hprod := hfold t.vars.length (le_refl _)
  rw [List.take_length] at hprod
  rw [hprod]
  set rprod := t.vars.foldl
    (fun (acc : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
      RawBuilder.mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val))
    ((0, 1), rb)
  rcases unpackState5_tokens rprod.1.1 rprod.1.2 0 0 rprod.2.nextVar (builderBits rprod.2) with
    ⟨hp1, hp2, _, _, hnv, hcs⟩
  rw [hp1, hp2, hnv, hcs, hmagPos]
  have hL_mag : L = (pre ++ encodeUnaryNat (if t.coeff < 0 then 1 else 0)) ++
      (encodeBinaryNatToken t.coeff.natAbs ++
        (encodeUnaryNat t.vars.length ++
          ((t.vars.flatMap fun v ↦ encodeUnaryNat v.val) ++ suf))) := by
    dsimp only [L]
    simp [encodePolyMonomial_def, encodeSignedInt_def, List.append_assoc]
  have hnc := natConstBits_spec (pre ++ encodeUnaryNat (if t.coeff < 0 then 1 else 0))
    (encodeUnaryNat t.vars.length ++ ((t.vars.flatMap fun v ↦ encodeUnaryNat v.val) ++ suf))
    t.coeff.natAbs 0 rprod.1.1 rprod.1.2 0 rprod.2
  rw [← hL_mag] at hnc
  rw [hnc]
  set rc := RawBuilder.natConst t.coeff.natAbs rprod.2
  rcases unpackState5_tokens rc.1 rprod.1.1 rprod.1.2 0 rc.2.nextVar (builderBits rc.2) with
    ⟨hrc, hsp1, hsp2, _, hnvC, hcsC⟩
  rw [hrc, hsp1, hsp2, hnvC, hcsC]
  simp only [RawBuilder.compileMonomial_def, RawBuilder.scalePair_def]
  split_ifs with hneg hsign1
  · simp only [rc, rprod, builderBits_freshMul]
    simp only [RawBuilder.freshMul_def, encodeRawAMIConstraint, List.append_assoc]
  · exfalso; simp at hsign1
  · exfalso; omega
  · simp only [rc, rprod, builderBits_freshMul]
    simp only [RawBuilder.freshMul_def, encodeRawAMIConstraint, List.append_assoc]

/-- Polynomial-time computability of `compileMonomialBits`. -/
lemma compileMonomialBits_computableInPolyTime :
    ComputableInPolyTime
      (encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit)) BitsEnc)
      BitsEnc
      (fun w : ((List Bool × (ℕ × ℕ)) × List Bool) ↦
        compileMonomialBits w.1.1 w.1.2.1 w.1.2.2 w.2) := by
  let encIn := encodeProdList (encodeProdList BitsEnc (encodeProdList unaryUnit unaryUnit)) BitsEnc
  let encLoop := encodeProdList encIn unaryUnit
  let encStep := encodeProdList encLoop BitsEnc
  let rToken {α αΓ : Type} [Finite αΓ] (idx : ℕ) {ea : α → List αΓ}
      {fL : α → List Bool} {fPos : α → ℕ}
      (hfL : ComputableInPolyTime ea BitsEnc fL)
      (hfPos : ComputableInPolyTime ea unaryUnit fPos) :
      ComputableInPolyTime ea unaryUnit (fun x ↦ readNthUnaryToken (fL x) (fPos x) idx) :=
    ((hfL.prodMk hfPos).prodMk (pconst idx)).comp readNthUnaryToken_computableInPolyTime
  have hL : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.1.1) := pfst.comp pfst
  have hM : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.2.1) := pfst.comp (psnd.comp pfst)
  have hPos : ComputableInPolyTime encIn unaryUnit (fun w ↦ w.1.2.2) := pfst.comp (psnd.comp psnd)
  have hBs : ComputableInPolyTime encIn BitsEnc (fun w ↦ w.2) := psnd
  have hSign : ComputableInPolyTime encIn unaryUnit (fun w ↦ readUnaryToken w.1.1 w.1.2.2) :=
    (hL.prodMk hPos).comp readUnaryToken_computableInPolyTime
  have hMagPos : ComputableInPolyTime encIn unaryUnit
      (fun w ↦ skipUnaryTokens w.1.1 w.1.2.2 1) :=
    ((hL.prodMk hPos).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  have hVLenPos : ComputableInPolyTime encIn unaryUnit
      (fun w ↦ stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)) :=
    (hL.prodMk hMagPos).comp stepBinaryToken_computableInPolyTime
  have hVLen : ComputableInPolyTime encIn unaryUnit
      (fun w ↦ readUnaryToken w.1.1 (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1))) :=
    (hL.prodMk hVLenPos).comp readUnaryToken_computableInPolyTime
  have hVStart : ComputableInPolyTime encIn unaryUnit
      (fun w ↦ skipUnaryTokens w.1.1
        (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)) 1) :=
    ((hL.prodMk hVLenPos).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  have hInit : ComputableInPolyTime encIn BitsEnc
      (fun w ↦ packState5 0 1 0 0 (readNthUnaryToken w.2 0 4) (dropTokensBits w.2 5)) :=
    packState5_computableInPolyTime (pconst 0) (pconst 1) (pconst 0) (pconst 0)
      (rToken 4 hBs (pconst 0))
      (hBs.comp (dropTokensBits_computableInPolyTime 5))
  have hVStep : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ readNthUnaryToken u.1.1.1.1
        (skipUnaryTokens u.1.1.1.1
          (stepBinaryToken u.1.1.1.1 (skipUnaryTokens u.1.1.1.1 u.1.1.1.2.2 1)) 1) u.1.2) :=
    (((pfst.comp (pfst.comp (pfst.comp pfst))).prodMk
      ((pfst.comp pfst).comp hVStart)).prodMk (pfst.comp psnd)).comp
      readNthUnaryToken_computableInPolyTime
  have hP1 : ComputableInPolyTime encStep unaryUnit (fun u ↦ readUnaryToken u.2 0) :=
    (psnd.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hP2 : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 1) :=
    rToken 1 psnd (pconst 0)
  have hNV : ComputableInPolyTime encStep unaryUnit (fun u ↦ readNthUnaryToken u.2 0 4) :=
    rToken 4 psnd (pconst 0)
  have hIn : ComputableInPolyTime encStep encIn (fun u ↦ u.1.1) := pfst.comp pfst
  have hMStep : ComputableInPolyTime encStep unaryUnit (fun u ↦ u.1.1.1.2.1) :=
    hIn.comp hM
  have hQ1 : ComputableInPolyTime encStep unaryUnit (fun u ↦ 2 + readNthUnaryToken _ _ _) :=
    ((pconst 2).prodMk hVStep).comp computableInPolyTime_add_unary
  have hQ2 : ComputableInPolyTime encStep unaryUnit
      (fun u ↦ 2 + u.1.1.1.2.1 + readNthUnaryToken _ _ _) :=
    ((((pconst 2).prodMk hMStep).comp computableInPolyTime_add_unary).prodMk hVStep).comp
      computableInPolyTime_add_unary
  have hC0 := (((pconst 2).prodMk hNV).prodMk (hP1.prodMk hQ1)).comp
    encode4Tokens_computableInPolyTime
  have hC1 := (((pconst 2).prodMk (hNV.comp computableInPolyTime_succ_unary)).prodMk
    (hP2.prodMk hQ2)).comp encode4Tokens_computableInPolyTime
  have hNV2 := ((hNV.prodMk (pconst 2)).comp computableInPolyTime_add_unary)
  have hNV3 := ((hNV.prodMk (pconst 3)).comp computableInPolyTime_add_unary)
  have hNV4 := ((hNV.prodMk (pconst 4)).comp computableInPolyTime_add_unary)
  have hNV5 := ((hNV.prodMk (pconst 5)).comp computableInPolyTime_add_unary)
  have hNV6 := ((hNV.prodMk (pconst 6)).comp computableInPolyTime_add_unary)
  have hC2 := (((pconst 1).prodMk hNV2).prodMk
    (hNV.prodMk (hNV.comp computableInPolyTime_succ_unary))).comp encode4Tokens_computableInPolyTime
  have hC3 := (((pconst 2).prodMk hNV3).prodMk (hP1.prodMk hQ2)).comp
    encode4Tokens_computableInPolyTime
  have hC4 := (((pconst 2).prodMk hNV4).prodMk (hP2.prodMk hQ1)).comp
    encode4Tokens_computableInPolyTime
  have hC5 := (((pconst 1).prodMk hNV5).prodMk (hNV3.prodMk hNV4)).comp
    encode4Tokens_computableInPolyTime
  have hExtra :=
    appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          (appendBits_computableInPolyTime
            (appendBits_computableInPolyTime hC0 hC1) hC2) hC3) hC4) hC5
  have hStep := packState5_computableInPolyTime hNV2 hNV5 (pconst 0) (pconst 0) hNV6
    (appendBits_computableInPolyTime (psnd.comp (dropTokensBits_computableInPolyTime 5)) hExtra)
  let initProd : ((List Bool × (ℕ × ℕ)) × List Bool) → List Bool :=
    fun w ↦ packState5 0 1 0 0 (readNthUnaryToken w.2 0 4) (dropTokensBits w.2 5)
  have hStProd : ComputableInPolyTime encIn BitsEnc
      (fun w ↦ iterUnary compileMonomialProdStepBits initProd w
        (readUnaryToken w.1.1 (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)))) := by
    refine iterate_packState5_computableInPolyTime hVLen hInit hStep 1 6 18 54 (le_refl 1) ?_ ?_ ?_
    · intro w
      dsimp only [initProd]
      have hb4 : readNthUnaryToken w.2 0 4 ≤ w.2.length := readUnaryToken_le_length w.2 _
      have hdrop := length_dropTokensBits_le w.2 5
      rcases unpackState5_tokens 0 1 0 0 (readNthUnaryToken w.2 0 4) (dropTokensBits w.2 5) with
        ⟨u0, u1, u2, u3, u4, _⟩
      rw [u0, u1, u2, u3, u4]
      have hlen : w.2.length ≤ (encIn w).length := by
        dsimp only [encIn]
        rw [length_encodeProdList, bitsEnc_def]
        omega
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      rw [length_packState5]
      omega
    · intro w
      have hv : readUnaryToken w.1.1 (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)) ≤
          w.1.1.length := readUnaryToken_le_length w.1.1 _
      have hlen : w.1.1.length ≤ (encIn w).length := by
        dsimp only [encIn]
        rw [length_encodeProdList, length_encodeProdList, bitsEnc_def]
        omega
      omega
    · intro w t s B hlenB h0 h1 h2 h3 h4
      dsimp only [compileMonomialProdStepBits]
      have hv_le : readNthUnaryToken w.1.1
          (skipUnaryTokens w.1.1
            (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)) 1) t ≤
          w.1.1.length := readUnaryToken_le_length w.1.1 _
      have hlen_w : w.1.1.length + w.1.2.1 ≤ (encIn w).length := by
        dsimp only [encIn]
        rw [length_encodeProdList, length_encodeProdList, length_encodeProdList,
          bitsEnc_def, length_unaryUnit]
        omega
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      simp only [List.length_append, length_encodeUnaryNat]
      omega
  let stConst : ((List Bool × (ℕ × ℕ)) × List Bool) → List Bool := fun w ↦
    let stProd := iterUnary compileMonomialProdStepBits initProd w
      (readUnaryToken w.1.1 (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)))
    natConstBits w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)
      (packState5 0 (readUnaryToken stProd 0) (readNthUnaryToken stProd 0 1) 0
        (readNthUnaryToken stProd 0 4) (dropTokensBits stProd 5))
  have hStConst : ComputableInPolyTime encIn BitsEnc stConst :=
    (((hL.prodMk hMagPos).prodMk
      (packState5_computableInPolyTime (pconst 0)
        (rToken 0 hStProd (pconst 0))
        (rToken 1 hStProd (pconst 0))
        (pconst 0)
        (rToken 4 hStProd (pconst 0))
        (hStProd.comp (dropTokensBits_computableInPolyTime 5)))).comp
      natConstBits_computableInPolyTime).of_eq fun _ ↦ rfl
  have hRc := rToken 0 hStConst (pconst 0)
  have hSp1 := rToken 1 hStConst (pconst 0)
  have hSp2 := rToken 2 hStConst (pconst 0)
  have hNvC := rToken 4 hStConst (pconst 0)
  have hCsC := hStConst.comp (dropTokensBits_computableInPolyTime 5)
  have hCond : ComputableInPolyTime encIn encodeBool
      (fun w ↦ decide (readUnaryToken w.1.1 w.1.2.2 = 1)) :=
    (hSign.prodMk (pconst 1)).comp computableInPolyTime_eq_unary
  have hOut1 := hCond.ite (hNvC.comp computableInPolyTime_succ_unary) hNvC
  have hOut2 := hCond.ite hNvC (hNvC.comp computableInPolyTime_succ_unary)
  have hScaleExtra :=
    appendBits_computableInPolyTime
      ((((pconst 2).prodMk hNvC).prodMk (hSp1.prodMk hRc)).comp encode4Tokens_computableInPolyTime)
      ((((pconst 2).prodMk (hNvC.comp computableInPolyTime_succ_unary)).prodMk
        (hSp2.prodMk hRc)).comp encode4Tokens_computableInPolyTime)
  refine (packState5_computableInPolyTime hOut1 hOut2 (pconst 0) (pconst 0)
    ((hNvC.prodMk (pconst 2)).comp computableInPolyTime_add_unary)
    (appendBits_computableInPolyTime hCsC hScaleExtra)).of_eq ?_
  intro w
  dsimp only [compileMonomialBits, stConst, Function.comp_apply]
  have hw : ((w.1.1, (w.1.2.1, w.1.2.2)), w.2) = w := rfl
  rw [hw]
  generalize iterUnary compileMonomialProdStepBits initProd w
    (readUnaryToken w.1.1 (stepBinaryToken w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1))) = stP
  generalize natConstBits w.1.1 (skipUnaryTokens w.1.1 w.1.2.2 1)
    (packState5 0 (readUnaryToken stP 0) (readNthUnaryToken stP 0 1) 0
      (readNthUnaryToken stP 0 4) (dropTokensBits stP 5)) = stC
  simp only [decide_eq_true_eq, readNthUnaryToken_def, skipUnaryTokens_zero,
    Nat.succ_eq_add_one, List.append_assoc]

/-- Advance past one encoded `PolyMonomial` starting at `pos` in `L`. -/
def skipPolyMonomialBits (L : List Bool) (pos : ℕ) : ℕ :=
  let vLenPos := stepBinaryToken L (skipUnaryTokens L pos 1)
  skipUnaryTokens L vLenPos (1 + readUnaryToken L vLenPos)

lemma skipPolyMonomialBits_eq {m : ℕ} (pre suf : List Bool) (t : PolyMonomial m) :
    skipPolyMonomialBits (pre ++ (encodePolyMonomial t ++ suf)) pre.length =
      (pre ++ encodePolyMonomial t).length := by
  rcases read_encodePolyMonomial_append pre suf t with ⟨_, _, h2, _, h4⟩
  dsimp only [skipPolyMonomialBits]
  rw [h2]
  exact h4

lemma skipPolyMonomialBits_computableInPolyTime :
    ComputableInPolyTime (encodeProdList BitsEnc unaryUnit) unaryUnit
      (fun q : List Bool × ℕ ↦ skipPolyMonomialBits q.1 q.2) := by
  let enc := encodeProdList BitsEnc unaryUnit
  have hMagPos : ComputableInPolyTime enc unaryUnit
      (fun q : List Bool × ℕ ↦ skipUnaryTokens q.1 q.2 1) :=
    ((computableInPolyTime_id enc).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
  have hVLenPos : ComputableInPolyTime enc unaryUnit
      (fun q : List Bool × ℕ ↦ stepBinaryToken q.1 (skipUnaryTokens q.1 q.2 1)) :=
    (pfst.prodMk hMagPos).comp stepBinaryToken_computableInPolyTime
  have hVLen : ComputableInPolyTime enc unaryUnit
      (fun q : List Bool × ℕ ↦
        readUnaryToken q.1 (stepBinaryToken q.1 (skipUnaryTokens q.1 q.2 1))) :=
    (pfst.prodMk hVLenPos).comp readUnaryToken_computableInPolyTime
  exact ((pfst.prodMk hVLenPos).prodMk
    (((pconst 1).prodMk hVLen).comp computableInPolyTime_add_unary)).comp
    skipUnaryTokens_computableInPolyTime

/-- Definitional unfolding of `dropTokensBits`. -/
theorem dropTokensBits_def (bs : List Bool) (k : ℕ) :
    dropTokensBits bs k =
      (List.range (bs.length - skipUnaryTokens bs 0 k)).map fun i ↦
        bs.getD (skipUnaryTokens bs 0 k + i) false := rfl

/-- Definitional unfolding of `packState5`. -/
theorem packState5_def (a b c d nv : ℕ) (cs : List Bool) :
    packState5 a b c d nv cs =
      encodeUnaryNat a ++ encodeUnaryNat b ++ encodeUnaryNat c ++
        encodeUnaryNat d ++ encodeUnaryNat nv ++ cs := rfl

/-- Definitional unfolding of `builderBits`. -/
theorem builderBits_def (b : RawBuilder) :
    builderBits b = b.constraints.reverse.flatMap encodeRawAMIConstraint := rfl

/-- Definitional unfolding of `natConstBits`. -/
theorem natConstBits_def (L : List Bool) (magPos : ℕ) (bs : List Bool) :
    natConstBits L magPos bs =
      iterUnary natConstStepBits
        (fun q ↦ packState5 1 (readNthUnaryToken q.2 0 1) (readNthUnaryToken q.2 0 2)
          (readNthUnaryToken q.2 0 3) (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
        ((L, magPos), bs) (binaryTokenBitLen L magPos) := rfl

/-- Definitional unfolding of `compileMonomialBits`. -/
theorem compileMonomialBits_def (L : List Bool) (m pos : ℕ) (bs : List Bool) :
    compileMonomialBits L m pos bs =
      let sign := readUnaryToken L pos
      let magPos := skipUnaryTokens L pos 1
      let vLenPos := stepBinaryToken L magPos
      let vLen := readUnaryToken L vLenPos
      let stProd := iterUnary compileMonomialProdStepBits
        (fun q ↦ packState5 0 1 0 0 (readNthUnaryToken q.2 0 4) (dropTokensBits q.2 5))
        ((L, (m, pos)), bs) vLen
      let p1 := readUnaryToken stProd 0
      let p2 := readNthUnaryToken stProd 0 1
      let nvProd := readNthUnaryToken stProd 0 4
      let csProd := dropTokensBits stProd 5
      let stConst := natConstBits L magPos (packState5 0 p1 p2 0 nvProd csProd)
      let rc := readUnaryToken stConst 0
      let sp1 := readNthUnaryToken stConst 0 1
      let sp2 := readNthUnaryToken stConst 0 2
      let nvC := readNthUnaryToken stConst 0 4
      let csC := dropTokensBits stConst 5
      let out1 := if sign = 1 then nvC + 1 else nvC
      let out2 := if sign = 1 then nvC else nvC + 1
      packState5 out1 out2 0 0 (nvC + 2)
        (csC ++
          ((encodeUnaryNat 2 ++ encodeUnaryNat nvC ++ encodeUnaryNat sp1 ++ encodeUnaryNat rc) ++
           (encodeUnaryNat 2 ++ encodeUnaryNat (nvC + 1) ++
             encodeUnaryNat sp2 ++ encodeUnaryNat rc))) := rfl

/-- Definitional unfolding of `skipPolyMonomialBits`. -/
theorem skipPolyMonomialBits_def (L : List Bool) (pos : ℕ) :
    skipPolyMonomialBits L pos =
      let vLenPos := stepBinaryToken L (skipUnaryTokens L pos 1)
      skipUnaryTokens L vLenPos (1 + readUnaryToken L vLenPos) := rfl

end Papers.arxiv_2603_19976
