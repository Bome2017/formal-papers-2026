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

public import Papers.arxiv_2603_19976.NormalForm

/-!
# Structural Boundedness and Linear Size Bounds for `reduceETRToETRAMI`

Proves variable-index boundedness (`RawBuilder.IsBounded`) and linear upper bounds on variable
count (`numVars_reduceETRToETRAMI_le`) and constraint count
(`constraints_length_reduceETRToETRAMI_le`) for `reduceETRToETRAMI`.

## Main declarations

- `RawBuilder.compileETR_bounded`
- `numVars_reduceETRToETRAMI_le`
- `constraints_length_reduceETRToETRAMI_le`

## Source correspondence

- `02_background.tex` (Subsection 2.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

private lemma encodeSignedInt_eq (c : ℤ) :
    encodeSignedInt c =
      encodeUnaryNat (if c < 0 then 1 else 0) ++ encodeBinaryNatToken c.natAbs := rfl

private lemma encodePolyMonomial_eq {m : ℕ} (t : PolyMonomial m) :
    encodePolyMonomial t =
      encodeSignedInt t.coeff ++ encodeUnaryNat t.vars.length ++
        t.vars.flatMap fun v ↦ encodeUnaryNat v.val := rfl

private lemma encodePolyExpr_eq {m : ℕ} (p : PolyExpr m) :
    encodePolyExpr p = encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial := rfl

private lemma encodeETR_eq (E : ETRInstance) :
    encodeETR E =
      encodeUnaryNat E.numVars ++
        encodeUnaryNat E.eqPolys.length ++ E.eqPolys.flatMap encodePolyExpr ++
        encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr := rfl

namespace RawBuilder

lemma bitsConst_bounded (bs : List Bool) {b : RawBuilder} (hb : b.IsBounded) :
    (bitsConst bs b).2.IsBounded ∧ (bitsConst bs b).1 < (bitsConst bs b).2.nextVar ∧
      b.nextVar ≤ (bitsConst bs b).2.nextVar ∧
      (bitsConst bs b).2.nextVar ≤ b.nextVar + 2 * bs.length ∧
      (bitsConst bs b).2.constraints.length ≤ b.constraints.length + 2 * bs.length := by
  induction bs generalizing b with
  | nil =>
    rw [bitsConst_nil]
    dsimp only
    have := hb.1
    exact ⟨hb, by omega, le_rfl, by simp, by simp⟩
  | cons bit bs ih =>
    rcases ih hb with ⟨hb₁, hlt₁, hle₁, hvar₁, hcs₁⟩
    have hb₂ := freshAdd_isBounded hb₁ hlt₁ hlt₁
    rw [bitsConst_cons, List.length_cons]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hb₂, ?_, ?_, ?_, ?_⟩ <;> simp only [freshAdd_def, List.length_cons] <;> omega
    · simp only [↓reduceIte]
      have hlt₂ :
          ((bitsConst bs b).2.freshAdd (bitsConst bs b).1 (bitsConst bs b).1).1 <
            ((bitsConst bs b).2.freshAdd (bitsConst bs b).1 (bitsConst bs b).1).2.nextVar := by
        simp only [freshAdd_def]; omega
      have h0lt :
          0 < ((bitsConst bs b).2.freshAdd (bitsConst bs b).1 (bitsConst bs b).1).2.nextVar := by
        have := hb₂.1; omega
      have hb₃ := freshAdd_isBounded hb₂ hlt₂ h0lt
      refine ⟨hb₃, ?_, ?_, ?_, ?_⟩ <;> simp only [freshAdd_def, List.length_cons] <;> omega

lemma natConst_bounded (k : ℕ) {b : RawBuilder} (hb : b.IsBounded) :
    (natConst k b).2.IsBounded ∧ (natConst k b).1 < (natConst k b).2.nextVar ∧
      b.nextVar ≤ (natConst k b).2.nextVar ∧
      (natConst k b).2.nextVar ≤ b.nextVar + 2 * (encodeBinaryNat k).length ∧
      (natConst k b).2.constraints.length ≤
        b.constraints.length + 2 * (encodeBinaryNat k).length := by
  simpa [natConst_def] using bitsConst_bounded (encodeBinaryNat k) hb

lemma addPair_bounded {b : RawBuilder} (hb : b.IsBounded) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < b.nextVar ∧ p₁.2 < b.nextVar) (hp₂ : p₂.1 < b.nextVar ∧ p₂.2 < b.nextVar) :
    (b.addPair p₁ p₂).2.IsBounded ∧
      (b.addPair p₁ p₂).1.1 < (b.addPair p₁ p₂).2.nextVar ∧
      (b.addPair p₁ p₂).1.2 < (b.addPair p₁ p₂).2.nextVar ∧
      (b.addPair p₁ p₂).2.nextVar = b.nextVar + 2 ∧
      (b.addPair p₁ p₂).2.constraints.length = b.constraints.length + 2 := by
  have hb₁ := freshAdd_isBounded hb hp₁.1 hp₂.1
  have hp₁₂ : p₁.2 < (b.freshAdd p₁.1 p₂.1).2.nextVar := by
    simp only [freshAdd_def]; omega
  have hp₂₂ : p₂.2 < (b.freshAdd p₁.1 p₂.1).2.nextVar := by
    simp only [freshAdd_def]; omega
  refine ⟨freshAdd_isBounded hb₁ hp₁₂ hp₂₂, ?_, ?_, ?_, ?_⟩
  · simp only [addPair_def, freshAdd_def]; omega
  · simp only [addPair_def, freshAdd_def]; omega
  · simp only [addPair_def, freshAdd_def]
  · simp only [addPair_def, freshAdd_def, List.length_cons]

lemma mulPair_bounded {b : RawBuilder} (hb : b.IsBounded) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < b.nextVar ∧ p₁.2 < b.nextVar) (hp₂ : p₂.1 < b.nextVar ∧ p₂.2 < b.nextVar) :
    (b.mulPair p₁ p₂).2.IsBounded ∧
      (b.mulPair p₁ p₂).1.1 < (b.mulPair p₁ p₂).2.nextVar ∧
      (b.mulPair p₁ p₂).1.2 < (b.mulPair p₁ p₂).2.nextVar ∧
      (b.mulPair p₁ p₂).2.nextVar = b.nextVar + 6 ∧
      (b.mulPair p₁ p₂).2.constraints.length = b.constraints.length + 6 := by
  let r₁ := b.freshMul p₁.1 p₂.1
  let r₂ := r₁.2.freshMul p₁.2 p₂.2
  let r₃ := r₂.2.freshAdd r₁.1 r₂.1
  let r₄ := r₃.2.freshMul p₁.1 p₂.2
  let r₅ := r₄.2.freshMul p₁.2 p₂.1
  have hb₁ : r₁.2.IsBounded := freshMul_isBounded hb hp₁.1 hp₂.1
  have hb₂ : r₂.2.IsBounded := freshMul_isBounded hb₁
    (by simp only [r₁, freshMul_def]; omega) (by simp only [r₁, freshMul_def]; omega)
  have hb₃ : r₃.2.IsBounded := freshAdd_isBounded hb₂
    (by simp only [r₁, r₂, freshMul_def]; omega) (by simp only [r₁, r₂, freshMul_def]; omega)
  have hb₄ : r₄.2.IsBounded := freshMul_isBounded hb₃
    (by simp only [r₁, r₂, r₃, freshMul_def, freshAdd_def]; omega)
    (by simp only [r₁, r₂, r₃, freshMul_def, freshAdd_def]; omega)
  have hb₅ : r₅.2.IsBounded := freshMul_isBounded hb₄
    (by simp only [r₁, r₂, r₃, r₄, freshMul_def, freshAdd_def]; omega)
    (by simp only [r₁, r₂, r₃, r₄, freshMul_def, freshAdd_def]; omega)
  have hb₆ : (r₅.2.freshAdd r₄.1 r₅.1).2.IsBounded := freshAdd_isBounded hb₅
    (by simp only [r₁, r₂, r₃, r₄, r₅, freshMul_def, freshAdd_def]; omega)
    (by simp only [r₁, r₂, r₃, r₄, r₅, freshMul_def, freshAdd_def]; omega)
  refine ⟨hb₆, ?_, ?_, ?_, ?_⟩
  · simp only [mulPair_def, freshMul_def, freshAdd_def]; omega
  · simp only [mulPair_def, freshMul_def, freshAdd_def]; omega
  · simp only [mulPair_def, freshMul_def, freshAdd_def]
  · simp only [mulPair_def, freshMul_def, freshAdd_def, List.length_cons]

lemma scalePair_bounded (c : ℤ) {b : RawBuilder} (hb : b.IsBounded) {p : ℕ × ℕ}
    (hp : p.1 < b.nextVar ∧ p.2 < b.nextVar) :
    (b.scalePair c p).2.IsBounded ∧
      (b.scalePair c p).1.1 < (b.scalePair c p).2.nextVar ∧
      (b.scalePair c p).1.2 < (b.scalePair c p).2.nextVar ∧
      b.nextVar ≤ (b.scalePair c p).2.nextVar ∧
      (b.scalePair c p).2.nextVar ≤ b.nextVar + 2 * (encodeBinaryNat c.natAbs).length + 2 ∧
      (b.scalePair c p).2.constraints.length ≤
        b.constraints.length + 2 * (encodeBinaryNat c.natAbs).length + 2 := by
  rcases natConst_bounded c.natAbs hb with ⟨hbc, hltc, hlec, hvarc, hcsc⟩
  have hb₁ := freshMul_isBounded hbc (lt_of_lt_of_le hp.1 hlec) hltc
  have hp₂' : p.2 < ((natConst c.natAbs b).2.freshMul p.1 (natConst c.natAbs b).1).2.nextVar := by
    simp only [freshMul_def]; omega
  have hltc' : (natConst c.natAbs b).1 <
      ((natConst c.natAbs b).2.freshMul p.1 (natConst c.natAbs b).1).2.nextVar := by
    simp only [freshMul_def]; omega
  have hb₂ := freshMul_isBounded hb₁ hp₂' hltc'
  rw [scalePair_def]
  dsimp only
  split_ifs
  · refine ⟨hb₂, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [freshMul_def, List.length_cons] <;> omega
  · refine ⟨hb₂, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [freshMul_def, List.length_cons] <;> omega

lemma compileMonomial_bounded {m : ℕ} (t : PolyMonomial m) {b : RawBuilder} (hb : b.IsBounded)
    (hm : 2 + 2 * m ≤ b.nextVar) :
    (b.compileMonomial t).2.IsBounded ∧
      (b.compileMonomial t).1.1 < (b.compileMonomial t).2.nextVar ∧
      (b.compileMonomial t).1.2 < (b.compileMonomial t).2.nextVar ∧
      b.nextVar ≤ (b.compileMonomial t).2.nextVar ∧
      (b.compileMonomial t).2.nextVar ≤
        b.nextVar + 6 * t.vars.length + 2 * (encodeBinaryNat t.coeff.natAbs).length + 2 ∧
      (b.compileMonomial t).2.constraints.length ≤
        b.constraints.length + 6 * t.vars.length +
          2 * (encodeBinaryNat t.coeff.natAbs).length + 2 := by
  have hfold : ∀ (vs : List (Fin m)) (acc : (ℕ × ℕ) × RawBuilder),
      acc.2.IsBounded →
      acc.1.1 < acc.2.nextVar ∧ acc.1.2 < acc.2.nextVar →
      2 + 2 * m ≤ acc.2.nextVar →
      let rf := vs.foldl
        (fun (a : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
          mulPair a.2 a.1 (2 + v.val, 2 + m + v.val)) acc
      rf.2.IsBounded ∧ rf.1.1 < rf.2.nextVar ∧ rf.1.2 < rf.2.nextVar ∧
        acc.2.nextVar ≤ rf.2.nextVar ∧
        rf.2.nextVar = acc.2.nextVar + 6 * vs.length ∧
        rf.2.constraints.length = acc.2.constraints.length + 6 * vs.length := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc_b hacc_p _
      exact ⟨hacc_b, hacc_p.1, hacc_p.2, le_rfl, by simp, by simp⟩
    | cons v vs ih =>
      intro acc hacc_b hacc_p hacc_m
      have hv_lt : (2 + v.val, 2 + m + v.val).1 < acc.2.nextVar ∧
          (2 + v.val, 2 + m + v.val).2 < acc.2.nextVar := ⟨by omega, by omega⟩
      rcases mulPair_bounded hacc_b hacc_p hv_lt with ⟨hb₁, h1, h2, hvar₁, hcs₁⟩
      rcases ih (mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val)) hb₁ ⟨h1, h2⟩
        (by omega) with ⟨hb₂, h3, h4, hle₂, hvar₂, hcs₂⟩
      simp only [List.foldl_cons, List.length_cons] at *
      refine ⟨hb₂, h3, h4, by omega, by omega, by omega⟩
  rcases hfold t.vars ((0, 1), b) hb ⟨by dsimp only; omega, by dsimp only; omega⟩ hm with
    ⟨hb₁, h1, h2, hle₁, hvar₁, hcs₁⟩
  rcases scalePair_bounded t.coeff hb₁ ⟨h1, h2⟩ with ⟨hb₂, h3, h4, hle₂, hvar₂, hcs₂⟩
  rw [compileMonomial_def]
  dsimp only at *
  refine ⟨hb₂, h3, h4, le_trans hle₁ hle₂, by omega, by omega⟩

lemma compilePolyExpr_bounded {m : ℕ} (p : PolyExpr m) {b : RawBuilder} (hb : b.IsBounded)
    (hm : 2 + 2 * m ≤ b.nextVar) :
    (b.compilePolyExpr p).2.IsBounded ∧
      (b.compilePolyExpr p).1.1 < (b.compilePolyExpr p).2.nextVar ∧
      (b.compilePolyExpr p).1.2 < (b.compilePolyExpr p).2.nextVar ∧
      b.nextVar ≤ (b.compilePolyExpr p).2.nextVar ∧
      (b.compilePolyExpr p).2.nextVar + 8 ≤ b.nextVar + 8 * (encodePolyExpr p).length ∧
      (b.compilePolyExpr p).2.constraints.length + 8 ≤
        b.constraints.length + 8 * (encodePolyExpr p).length := by
  have hfold : ∀ (ts : PolyExpr m) (acc : (ℕ × ℕ) × RawBuilder),
      acc.2.IsBounded →
      acc.1.1 < acc.2.nextVar ∧ acc.1.2 < acc.2.nextVar →
      2 + 2 * m ≤ acc.2.nextVar →
      let rf := ts.foldl
        (fun (a : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
          let rt := compileMonomial a.2 t
          addPair rt.2 a.1 rt.1) acc
      rf.2.IsBounded ∧ rf.1.1 < rf.2.nextVar ∧ rf.1.2 < rf.2.nextVar ∧
        acc.2.nextVar ≤ rf.2.nextVar ∧
        rf.2.nextVar ≤ acc.2.nextVar + 8 * (ts.flatMap encodePolyMonomial).length ∧
        rf.2.constraints.length ≤
          acc.2.constraints.length + 8 * (ts.flatMap encodePolyMonomial).length := by
    intro ts
    induction ts with
    | nil =>
      intro acc hacc_b hacc_p _
      exact ⟨hacc_b, hacc_p.1, hacc_p.2, le_rfl, by simp, by simp⟩
    | cons t ts ih =>
      intro acc hacc_b hacc_p hacc_m
      rcases compileMonomial_bounded t hacc_b hacc_m with ⟨hb₁, h1, h2, hle₁, hvar₁, hcs₁⟩
      have hacc_p₁ : acc.1.1 < (compileMonomial acc.2 t).2.nextVar ∧
          acc.1.2 < (compileMonomial acc.2 t).2.nextVar :=
        ⟨lt_of_lt_of_le hacc_p.1 hle₁, lt_of_lt_of_le hacc_p.2 hle₁⟩
      rcases addPair_bounded hb₁ hacc_p₁ ⟨h1, h2⟩ with ⟨hb₂, h3, h4, hvar₂, hcs₂⟩
      rcases ih (addPair (compileMonomial acc.2 t).2 acc.1 (compileMonomial acc.2 t).1)
        hb₂ ⟨h3, h4⟩ (by omega) with ⟨hb₃, h5, h6, hle₃, hvar₃, hcs₃⟩
      have hmon_len :
          6 * t.vars.length + 2 * (encodeBinaryNat t.coeff.natAbs).length + 4 ≤
            8 * (encodePolyMonomial t).length := by
        simp only [encodePolyMonomial_eq, encodeSignedInt_eq, length_encodeUnaryNat,
          length_encodeBinaryNatToken, List.length_append]
        have hvars_len : t.vars.length ≤
            (t.vars.flatMap fun v ↦ encodeUnaryNat v.val).length := by
          induction t.vars with
          | nil => simp
          | cons v vs ihv =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append,
              length_encodeUnaryNat]
            omega
        omega
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append] at *
      refine ⟨hb₃, h5, h6, by omega, by omega, by omega⟩
  rcases hfold p ((1, 1), b) hb ⟨by dsimp only; omega, by dsimp only; omega⟩ hm with
    ⟨hb₁, h1, h2, hle₁, hvar₁, hcs₁⟩
  have henc_len : (p.flatMap encodePolyMonomial).length + 1 ≤ (encodePolyExpr p).length := by
    simp only [encodePolyExpr_eq, length_encodeUnaryNat, List.length_append]
    omega
  rw [compilePolyExpr_def]
  dsimp only at *
  exact ⟨hb₁, h1, h2, hle₁, by omega, by omega⟩

lemma compileETR_bounded (E : ETRInstance) :
    (compileETR E).IsBounded ∧
      (compileETR E).nextVar ≤ 10 * (encodeETR E).length ∧
      (compileETR E).constraints.length ≤ 10 * (encodeETR E).length := by
  have heq : ∀ (ps : List (PolyExpr E.numVars)) (b : RawBuilder),
      b.IsBounded → 2 + 2 * E.numVars ≤ b.nextVar →
      (ps.foldl compileEq b).IsBounded ∧
        2 + 2 * E.numVars ≤ (ps.foldl compileEq b).nextVar ∧
        (ps.foldl compileEq b).nextVar ≤ b.nextVar + 8 * (ps.flatMap encodePolyExpr).length ∧
        (ps.foldl compileEq b).constraints.length ≤
          b.constraints.length + 8 * (ps.flatMap encodePolyExpr).length := by
    intro ps
    induction ps with
    | nil => intro b hb hm; exact ⟨hb, hm, by simp, by simp⟩
    | cons p ps ih =>
      intro b hb hm
      rcases compilePolyExpr_bounded p hb hm with ⟨hb₁, h1, h2, hle₁, hvar₁, hcs₁⟩
      have hcb :
          (RawAMIConstraint.add (b.compilePolyExpr p).1.1 (b.compilePolyExpr p).1.2 1).BoundedBy
          (b.compilePolyExpr p).2.nextVar :=
        ⟨h1, h2, by have := hb₁.1; omega⟩
      have hb₂ : (b.compileEq p).IsBounded := push_isBounded hb₁ hcb
      have hm₂ : 2 + 2 * E.numVars ≤ (b.compileEq p).nextVar := by
        simp only [compileEq_def, push_def]; omega
      rcases ih (b.compileEq p) hb₂ hm₂ with ⟨hb₃, hm₃, hvar₃, hcs₃⟩
      have hv_eq : (b.compileEq p).nextVar = (b.compilePolyExpr p).2.nextVar := rfl
      have hc_eq : (b.compileEq p).constraints.length =
          (b.compilePolyExpr p).2.constraints.length + 1 := rfl
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append] at *
      exact ⟨hb₃, hm₃, by omega, by omega⟩
  have hge : ∀ (qs : List (PolyExpr E.numVars)) (b : RawBuilder),
      b.IsBounded → 2 + 2 * E.numVars ≤ b.nextVar →
      (qs.foldl compileGe b).IsBounded ∧
        (qs.foldl compileGe b).nextVar ≤ b.nextVar + 8 * (qs.flatMap encodePolyExpr).length ∧
        (qs.foldl compileGe b).constraints.length ≤
          b.constraints.length + 8 * (qs.flatMap encodePolyExpr).length := by
    intro qs
    induction qs with
    | nil => intro b hb _; exact ⟨hb, by simp, by simp⟩
    | cons q qs ih =>
      intro b hb hm
      rcases compilePolyExpr_bounded q hb hm with ⟨hb₁, h1, h2, hle₁, hvar₁, hcs₁⟩
      have hb₂ := freshSlack_isBounded hb₁
      have hcb : (RawAMIConstraint.add (b.compilePolyExpr q).1.1 (b.compilePolyExpr q).1.2
          (b.compilePolyExpr q).2.freshSlack.1).BoundedBy
          (b.compilePolyExpr q).2.freshSlack.2.nextVar := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [freshSlack_def] <;> omega
      have hb₃ : (b.compileGe q).IsBounded := push_isBounded hb₂ hcb
      have hm₃ : 2 + 2 * E.numVars ≤ (b.compileGe q).nextVar := by
        simp only [compileGe_def, push_def, freshSlack_def]; omega
      rcases ih (b.compileGe q) hb₃ hm₃ with ⟨hb₄, hvar₄, hcs₄⟩
      have hv_ge : (b.compileGe q).nextVar = (b.compilePolyExpr q).2.nextVar + 1 := rfl
      have hc_ge : (b.compileGe q).constraints.length =
          (b.compilePolyExpr q).2.constraints.length + 1 := rfl
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append] at *
      exact ⟨hb₄, by omega, by omega⟩
  rcases heq E.eqPolys (init E.numVars) (init_isBounded E.numVars)
    (by simp only [init_def, le_rfl]) with ⟨hb₁, hm₁, hvar₁, hcs₁⟩
  rcases hge E.gePolys (E.eqPolys.foldl compileEq (init E.numVars)) hb₁ hm₁ with
    ⟨hb₂, hvar₂, hcs₂⟩
  rw [compileETR_def, encodeETR_eq]
  simp only [init_def, length_encodeUnaryNat, List.length_append, List.length_cons,
    List.length_nil] at hvar₁ hcs₁ hvar₂ hcs₂ ⊢
  exact ⟨hb₂, by omega, by omega⟩

end RawBuilder

/-- Linear variable-count upper bound for `reduceETRToETRAMI`. -/
theorem numVars_reduceETRToETRAMI_le (E : ETRInstance) :
    (reduceETRToETRAMI E).numVars ≤ 10 * (encodeETR E).length := by
  rcases RawBuilder.compileETR_bounded E with ⟨hb, hvar, _⟩
  have hpos : 0 < (RawBuilder.compileETR E).nextVar := by have := hb.1; omega
  simp only [reduceETRToETRAMI_def, RawBuilder.toETRAMIInstance_def, hpos, ↓reduceDIte]
  exact hvar

/-- Linear constraint-count upper bound for `reduceETRToETRAMI`. -/
theorem constraints_length_reduceETRToETRAMI_le (E : ETRInstance) :
    (reduceETRToETRAMI E).constraints.length ≤ 10 * (encodeETR E).length := by
  rcases RawBuilder.compileETR_bounded E with ⟨hb, _, hcs⟩
  have hpos : 0 < (RawBuilder.compileETR E).nextVar := by have := hb.1; omega
  have hdef : reduceETRToETRAMI E =
      { numVars := (RawBuilder.compileETR E).nextVar
        constraints := (RawBuilder.compileETR E).constraints.reverse.map
          (RawAMIConstraint.toETRAMI (RawBuilder.compileETR E).nextVar hpos) } := by
    simp only [reduceETRToETRAMI_def, RawBuilder.toETRAMIInstance_def, hpos, ↓reduceDIte]
  rw [hdef]
  simp only [List.length_map, List.length_reverse]
  exact hcs

end Papers.arxiv_2603_19976
