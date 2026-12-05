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

public import Papers.arxiv_2603_19976.GramMembershipPolyTime

import Mathlib.Tactic.NormNum

/-!
# $\exists\mathbb{R}$ Membership of Constrained Nonnegative Gram Feasibility

Bridges the bit-level compiler `reduceGramToETRLinearBits` to `encodeETR ∘ reduceGramToETRLinear`
and establishes Proposition `\label{prop:er-membership}` (`constrainedGramFeasAnyRankLanguage_inER`)
together with fixed-rank $\exists\mathbb{R}$ membership (`constrainedGramFeasLanguage_inER`).

## Main declarations

- `computableInPolyTime_reduceGramToETRLinear`
- `constrainedGramFeasAnyRankLanguage_inER`
- `constrainedGramFeasLanguage_inER`

## Source correspondence

- `02_background.tex` (Proposition `\label{prop:er-membership}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

private lemma flatMap_range_eq {α : Type} (l : List α) (f : ℕ → List Bool) (g : α → List Bool)
    (hfg : ∀ idx (hidx : idx < l.length), f idx = g l[idx]) :
    (List.range l.length).flatMap f = l.flatMap g := by
  induction l generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · exact hfg 0 (by simp)
    · exact ih (fun i ↦ f (i + 1)) (fun i hi ↦ hfg (i + 1) (Nat.succ_lt_succ hi))

private lemma flatMap_range_fin_eq {k : ℕ} (f : ℕ → List Bool) (g : Fin k → List Bool)
    (hfg : ∀ idx (hidx : idx < k), f idx = g ⟨idx, hidx⟩) :
    (List.range k).flatMap f = (List.finRange k).flatMap g := by
  have h1 := flatMap_range_eq (List.finRange k) f g fun idx hidx ↦ by
    simp only [List.length_finRange] at hidx
    rw [List.getElem_finRange]
    exact hfg idx hidx
  simpa [List.length_finRange] using h1

private lemma skipGramPairRats_prefix_specified (pre : List Bool) {n : ℕ}
    (es : List (SpecifiedGramEntry n)) (rest : List Bool) :
    skipGramPairRats (pre ++ (es.flatMap encodeSpecifiedGramEntry ++ rest))
        pre.length es.length =
      (pre ++ es.flatMap encodeSpecifiedGramEntry).length := by
  induction es generalizing pre with
  | nil => simp
  | cons e es ih =>
    have hlen : (e :: es).length = es.length + 1 := rfl
    rw [hlen, skipGramPairRats_def, Function.iterate_succ_apply, ← skipGramPairRats_def]
    have h1 : pre ++ ((e :: es).flatMap encodeSpecifiedGramEntry ++ rest) =
        pre ++ ((encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++
          encodeRatTokens e.val) ++ (es.flatMap encodeSpecifiedGramEntry ++ rest)) := by
      simp [encodeSpecifiedGramEntry_def, List.append_assoc]
    have h2 : pre ++ ((encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++
          encodeRatTokens e.val) ++ (es.flatMap encodeSpecifiedGramEntry ++ rest)) =
        (pre ++ (encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++
          encodeRatTokens e.val)) ++ (es.flatMap encodeSpecifiedGramEntry ++ rest) := by
      simp [List.append_assoc]
    rw [h1, stepGramPairRat_encode_append, h2, ih]
    simp [encodeSpecifiedGramEntry_def, List.append_assoc]

private lemma skipGramPairRats_prefix_affineTerms (pre : List Bool) {n : ℕ}
    (ts : List (AffineGramTerm n)) (rest : List Bool) :
    skipGramPairRats (pre ++ (ts.flatMap encodeAffineGramTerm ++ rest))
        pre.length ts.length =
      (pre ++ ts.flatMap encodeAffineGramTerm).length := by
  induction ts generalizing pre with
  | nil => simp
  | cons t ts ih =>
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    rw [hlen, skipGramPairRats_def, Function.iterate_succ_apply, ← skipGramPairRats_def]
    have h1 : pre ++ ((t :: ts).flatMap encodeAffineGramTerm ++ rest) =
        pre ++ ((encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++
          encodeRatTokens t.coeff) ++ (ts.flatMap encodeAffineGramTerm ++ rest)) := by
      simp [encodeAffineGramTerm_def, List.append_assoc]
    have h2 : pre ++ ((encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++
          encodeRatTokens t.coeff) ++ (ts.flatMap encodeAffineGramTerm ++ rest)) =
        (pre ++ (encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++
          encodeRatTokens t.coeff)) ++ (ts.flatMap encodeAffineGramTerm ++ rest) := by
      simp [List.append_assoc]
    rw [h1, stepGramPairRat_encode_append, h2, ih]
    simp [encodeAffineGramTerm_def, List.append_assoc]

private lemma stepAffineBits_encodeAffineGramConstraint (pre : List Bool) {n : ℕ}
    (ac : AffineGramConstraint n) (rest : List Bool) :
    stepAffineBits (pre ++ (encodeAffineGramConstraint ac ++ rest)) pre.length =
      (pre ++ encodeAffineGramConstraint ac).length := by
  rw [stepAffineBits_def, encodeAffineGramConstraint_def]
  dsimp only
  have h1 : pre ++ ((encodeUnaryNat ac.terms.length ++
      ac.terms.flatMap encodeAffineGramTerm ++ encodeRatTokens ac.rhs) ++ rest) =
      pre ++ (encodeUnaryNat ac.terms.length ++
        (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat ac.terms.length ++
      (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ rest))) =
      (pre ++ encodeUnaryNat ac.terms.length) ++
        (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ rest)) := by
    simp [List.append_assoc]
  have h3 : (pre ++ encodeUnaryNat ac.terms.length) ++
      (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ rest)) =
      (pre ++ encodeUnaryNat ac.terms.length ++ ac.terms.flatMap encodeAffineGramTerm) ++
        (encodeRatTokens ac.rhs ++ rest) := by
    simp [List.append_assoc]
  have hlen1 : pre.length + ac.terms.length + 1 =
      (pre ++ encodeUnaryNat ac.terms.length).length := by
    simp [length_encodeUnaryNat]; omega
  rw [h1, readUnaryToken_encodeUnaryNat_append, skipUnaryTokens_one_encodeUnaryNat, hlen1,
    h2, skipGramPairRats_prefix_affineTerms, h3, stepRatTokens_encodeRatTokens_append]
  simp [List.append_assoc]

private lemma readGramPairHeader (pre : List Bool) (a b : ℕ) (q : ℚ) (rest : List Bool) :
    let L := pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest)
    readNthUnaryToken L pre.length 0 = a ∧
      readNthUnaryToken L pre.length 1 = b ∧
      skipUnaryTokens L pre.length 2 =
        (pre ++ encodeUnaryNat a ++ encodeUnaryNat b).length := by
  simp only [readNthUnaryToken_def]
  have h1 : pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest) =
      pre ++ (encodeUnaryNat a ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat a ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest))) =
      (pre ++ encodeUnaryNat a) ++ (encodeUnaryNat b ++ (encodeRatTokens q ++ rest)) := by
    simp [List.append_assoc]
  have hlena : pre.length + a + 1 = (pre ++ encodeUnaryNat a).length := by
    simp [length_encodeUnaryNat]; omega
  have hlenb : (pre ++ encodeUnaryNat a).length + b + 1 =
      (pre ++ encodeUnaryNat a ++ encodeUnaryNat b).length := by
    simp [length_encodeUnaryNat]; omega
  have hs1 : skipUnaryTokens
      (pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest))
      pre.length 1 = (pre ++ encodeUnaryNat a).length := by
    rw [h1, skipUnaryTokens_one_encodeUnaryNat, hlena]
  have hs2 : skipUnaryTokens
      (pre ++ ((encodeUnaryNat a ++ encodeUnaryNat b ++ encodeRatTokens q) ++ rest))
      pre.length 2 = (pre ++ encodeUnaryNat a ++ encodeUnaryNat b).length := by
    rw [h1, show (2 : ℕ) = 1 + 1 from rfl, skipUnaryTokens_succ,
      readUnaryToken_encodeUnaryNat_append, hlena, h2, skipUnaryTokens_one_encodeUnaryNat, hlenb]
  refine ⟨?_, ?_, hs2⟩
  · rw [h1, skipUnaryTokens_zero]; exact readUnaryToken_encodeUnaryNat_append pre a _
  · rw [hs1, h1, h2]; exact readUnaryToken_encodeUnaryNat_append (pre ++ encodeUnaryNat a) b _

private lemma header_tokens_encodeRankedConstrainedGram (P : RankedConstrainedGramInstance) :
    let L := encodeRankedConstrainedGram P
    readUnaryToken L 0 = P.rank ∧
      readNthUnaryToken L 0 1 = P.inst.numRows ∧
      readNthUnaryToken L 0 2 = P.inst.specifiedEntries.length ∧
      skipUnaryTokens L 0 3 =
        (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
          encodeUnaryNat P.inst.specifiedEntries.length).length := by
  simp only [encodeRankedConstrainedGram_def, encodeConstrainedGram_def, readNthUnaryToken_def]
  set rB := encodeUnaryNat P.rank
  set nB := encodeUnaryNat P.inst.numRows
  set sB := encodeUnaryNat P.inst.specifiedEntries.length
  set tail := P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
    (encodeUnaryNat P.inst.affineConstraints.length ++
      P.inst.affineConstraints.flatMap encodeAffineGramConstraint)
  have hAssoc : encodeUnaryNat P.rank ++
      (encodeUnaryNat P.inst.numRows ++ encodeUnaryNat P.inst.specifiedEntries.length ++
        P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
        encodeUnaryNat P.inst.affineConstraints.length ++
        P.inst.affineConstraints.flatMap encodeAffineGramConstraint) =
      rB ++ (nB ++ (sB ++ tail)) := by
    simp [rB, nB, sB, tail, List.append_assoc]
  rw [hAssoc]
  have h0 : rB ++ (nB ++ (sB ++ tail)) = [] ++ (rB ++ (nB ++ (sB ++ tail))) := rfl
  have h1 : [] ++ (rB ++ (nB ++ (sB ++ tail))) = rB ++ (nB ++ (sB ++ tail)) := rfl
  have h2 : rB ++ (nB ++ (sB ++ tail)) = (rB ++ nB) ++ (sB ++ tail) := by
    simp [List.append_assoc]
  have h3 : (rB ++ nB) ++ (sB ++ tail) = (rB ++ nB ++ sB) ++ tail := by
    simp [List.append_assoc]
  have hlen1 : rB.length = 0 + P.rank + 1 := by simp [rB, length_encodeUnaryNat]
  have hlen2 : (rB ++ nB).length = rB.length + P.inst.numRows + 1 := by
    simp [nB, length_encodeUnaryNat]; omega
  have hlen3 : (rB ++ nB ++ sB).length =
      (rB ++ nB).length + P.inst.specifiedEntries.length + 1 := by
    simp [sB, length_encodeUnaryNat]; omega
  have hs1 : skipUnaryTokens (rB ++ (nB ++ (sB ++ tail))) 0 1 = rB.length := by
    rw [h0, ← List.length_nil (α := Bool)]
    dsimp only [rB]
    rw [skipUnaryTokens_one_encodeUnaryNat, hlen1]
    simp
  have hs2 : skipUnaryTokens (rB ++ (nB ++ (sB ++ tail))) 0 2 = (rB ++ nB).length := by
    rw [h0, ← List.length_nil (α := Bool)]
    dsimp only [rB]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append, h1, List.length_nil, ← hlen1]
    dsimp only [nB]
    rw [skipUnaryTokens_one_encodeUnaryNat, hlen2]
  have hs3 : skipUnaryTokens (rB ++ (nB ++ (sB ++ tail))) 0 3 = (rB ++ nB ++ sB).length := by
    rw [h0, ← List.length_nil (α := Bool)]
    dsimp only [rB]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append, h1, List.length_nil, ← hlen1]
    dsimp only [nB]
    rw [skipUnaryTokens_succ, readUnaryToken_encodeUnaryNat_append, h2, ← hlen2]
    dsimp only [sB]
    rw [skipUnaryTokens_one_encodeUnaryNat, hlen3]
  refine ⟨?_, ?_, ?_, hs3⟩
  · rw [h0, ← List.length_nil (α := Bool)]; dsimp only [rB]
    exact readUnaryToken_encodeUnaryNat_append [] P.rank _
  · rw [hs1]; dsimp only [nB]; exact readUnaryToken_encodeUnaryNat_append rB P.inst.numRows _
  · rw [hs2, h2, h3]; dsimp only [sB]
    rw [List.append_assoc]
    exact readUnaryToken_encodeUnaryNat_append (rB ++ nB) P.inst.specifiedEntries.length tail

private lemma affine_header_encodeRankedConstrainedGram (P : RankedConstrainedGramInstance) :
    let L := encodeRankedConstrainedGram P
    let sStart := skipUnaryTokens L 0 3
    let aCountPos := skipGramPairRats L sStart P.inst.specifiedEntries.length
    readUnaryToken L aCountPos = P.inst.affineConstraints.length ∧
      skipUnaryTokens L aCountPos 1 =
        (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
          encodeUnaryNat P.inst.specifiedEntries.length ++
          P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
          encodeUnaryNat P.inst.affineConstraints.length).length := by
  rcases header_tokens_encodeRankedConstrainedGram P with ⟨_, _, _, hsStart⟩
  dsimp only
  rw [hsStart]
  have hL : encodeRankedConstrainedGram P =
      (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
        encodeUnaryNat P.inst.specifiedEntries.length) ++
      (P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
        (encodeUnaryNat P.inst.affineConstraints.length ++
          P.inst.affineConstraints.flatMap encodeAffineGramConstraint)) := by
    simp [encodeRankedConstrainedGram_def, encodeConstrainedGram_def, List.append_assoc]
  have haPos : skipGramPairRats (encodeRankedConstrainedGram P)
      (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
        encodeUnaryNat P.inst.specifiedEntries.length).length
      P.inst.specifiedEntries.length =
      (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
        encodeUnaryNat P.inst.specifiedEntries.length ++
        P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry).length := by
    conv_lhs => rw [hL]
    rw [skipGramPairRats_prefix_specified]
  rw [haPos]
  have hL2 : encodeRankedConstrainedGram P =
      (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
        encodeUnaryNat P.inst.specifiedEntries.length ++
        P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry) ++
      (encodeUnaryNat P.inst.affineConstraints.length ++
        P.inst.affineConstraints.flatMap encodeAffineGramConstraint) := by
    simp [encodeRankedConstrainedGram_def, encodeConstrainedGram_def, List.append_assoc]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hL2]
    exact readUnaryToken_encodeUnaryNat_append _ P.inst.affineConstraints.length _
  · conv_lhs => rw [hL2]
    rw [skipUnaryTokens_one_encodeUnaryNat]
    simp [length_encodeUnaryNat]; omega

private lemma scanAffineAt_zero_local (L : List Bool) (aStart : ℕ) :
    scanAffineAt L aStart 0 = (aStart, 0) := rfl

private lemma scanAffineAt_succ_local (L : List Bool) (aStart cIdx : ℕ) :
    scanAffineAt L aStart (cIdx + 1) =
      let st := scanAffineAt L aStart cIdx
      let k := readUnaryToken L st.1
      (stepAffineBits L st.1, st.2 + (k + 1)) :=
  Function.iterate_succ_apply' _ cIdx (aStart, 0)

private lemma scanAffineAt_encodeRankedConstrainedGram (P : RankedConstrainedGramInstance)
    (cIdx : ℕ) (hc : cIdx ≤ P.inst.affineConstraints.length) :
    let L := encodeRankedConstrainedGram P
    let sStart := skipUnaryTokens L 0 3
    let aCountPos := skipGramPairRats L sStart P.inst.specifiedEntries.length
    let aStart := skipUnaryTokens L aCountPos 1
    scanAffineAt L aStart cIdx =
      ((encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
        encodeUnaryNat P.inst.specifiedEntries.length ++
        P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
        encodeUnaryNat P.inst.affineConstraints.length ++
        (P.inst.affineConstraints.take cIdx).flatMap encodeAffineGramConstraint).length,
       ((P.inst.affineConstraints.take cIdx).map fun ac ↦ ac.terms.length + 1).sum) := by
  induction cIdx with
  | zero =>
    rcases affine_header_encodeRankedConstrainedGram P with ⟨_, haStart⟩
    dsimp only
    rw [scanAffineAt_zero_local, haStart]
    simp
  | succ cIdx ih =>
    have hlt : cIdx < P.inst.affineConstraints.length := by omega
    have hih := ih (by omega)
    dsimp only at hih ⊢
    rw [scanAffineAt_succ_local]
    dsimp only
    rw [hih]
    set ac := P.inst.affineConstraints[cIdx]
    have htake_succ : P.inst.affineConstraints.take (cIdx + 1) =
        P.inst.affineConstraints.take cIdx ++ [ac] :=
      (List.take_concat_get' P.inst.affineConstraints cIdx hlt).symm
    have hsplit : P.inst.affineConstraints =
        P.inst.affineConstraints.take cIdx ++
          (ac :: P.inst.affineConstraints.drop (cIdx + 1)) := by
      have h1 := List.take_append_drop cIdx P.inst.affineConstraints
      have h2 : P.inst.affineConstraints.drop cIdx =
          ac :: P.inst.affineConstraints.drop (cIdx + 1) := by
        rw [← List.cons_head_tail (l := P.inst.affineConstraints.drop cIdx)
          (by intro h; have := congrArg List.length h; simp at this; omega)]
        simp [ac]
      rw [← h2, h1]
    set pre := encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
      encodeUnaryNat P.inst.specifiedEntries.length ++
      P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
      encodeUnaryNat P.inst.affineConstraints.length ++
      (P.inst.affineConstraints.take cIdx).flatMap encodeAffineGramConstraint
    have hL : encodeRankedConstrainedGram P =
        pre ++ (encodeAffineGramConstraint ac ++
          (P.inst.affineConstraints.drop (cIdx + 1)).flatMap encodeAffineGramConstraint) := by
      dsimp only [pre]
      rw [encodeRankedConstrainedGram_def, encodeConstrainedGram_def]
      conv_lhs => arg 2; arg 2; rw [hsplit]
      simp [List.append_assoc]
    have hk : readUnaryToken (encodeRankedConstrainedGram P) pre.length = ac.terms.length := by
      rw [hL, encodeAffineGramConstraint_def]
      have h2 : pre ++ ((encodeUnaryNat ac.terms.length ++
          ac.terms.flatMap encodeAffineGramTerm ++ encodeRatTokens ac.rhs) ++
          (P.inst.affineConstraints.drop (cIdx + 1)).flatMap encodeAffineGramConstraint) =
          pre ++ (encodeUnaryNat ac.terms.length ++
            (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++
              (P.inst.affineConstraints.drop (cIdx + 1)).flatMap
                encodeAffineGramConstraint))) := by
        simp [List.append_assoc]
      rw [h2]
      exact readUnaryToken_encodeUnaryNat_append pre ac.terms.length _
    rw [hk, hL, stepAffineBits_encodeAffineGramConstraint, htake_succ]
    simp [pre, List.append_assoc]

private lemma encodePolyMonomial_def {m : ℕ} (t : PolyMonomial m) :
    encodePolyMonomial t =
      encodeSignedInt t.coeff ++ encodeUnaryNat t.vars.length ++
        t.vars.flatMap fun v ↦ encodeUnaryNat v.val := rfl

private lemma encodePolyExpr_def {m : ℕ} (p : PolyExpr m) :
    encodePolyExpr p =
      encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial := rfl

private lemma encodeETR_def (E : ETRInstance) :
    encodeETR E =
      encodeUnaryNat E.numVars ++
        encodeUnaryNat E.eqPolys.length ++ E.eqPolys.flatMap encodePolyExpr ++
        encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr := rfl

/-- Exact bit-string agreement between `reduceGramToETRLinearBits (encodeRankedConstrainedGram P)`
and `encodeETR (reduceGramToETRLinear P)`. -/
theorem reduceGramToETRLinearBits_encodeRankedConstrainedGram (P : RankedConstrainedGramInstance) :
    reduceGramToETRLinearBits (encodeRankedConstrainedGram P) =
      encodeETR (reduceGramToETRLinear P) := by
  rcases header_tokens_encodeRankedConstrainedGram P with ⟨hr, hn, hsCount, hsStart⟩
  rcases affine_header_encodeRankedConstrainedGram P with ⟨haCount, haStart⟩
  have hscanEnd := scanAffineAt_encodeRankedConstrainedGram P P.inst.affineConstraints.length le_rfl
  dsimp only at hscanEnd
  rw [reduceGramToETRLinearBits_def, encodeETR_def, reduceGramToETRLinear_def]
  dsimp only
  rw [hr, hn, hsCount, haCount]
  have haux : (scanAffineAt (encodeRankedConstrainedGram P)
      (skipUnaryTokens (encodeRankedConstrainedGram P)
        (skipGramPairRats (encodeRankedConstrainedGram P)
          (skipUnaryTokens (encodeRankedConstrainedGram P) 0 3)
          P.inst.specifiedEntries.length)
        1)
      P.inst.affineConstraints.length).2 =
      (P.inst.affineConstraints.map fun ac ↦ ac.terms.length + 1).sum := by
    rw [hscanEnd]
    simp
  rw [haux]
  have hspec_eq :
      ((List.range P.inst.specifiedEntries.length).flatMap fun sIdx ↦
        let r := readUnaryToken (encodeRankedConstrainedGram P) 0
        let sPos := skipGramPairRats (encodeRankedConstrainedGram P)
          (skipUnaryTokens (encodeRankedConstrainedGram P) 0 3) sIdx
        let row := readNthUnaryToken (encodeRankedConstrainedGram P) sPos 0
        let col := readNthUnaryToken (encodeRankedConstrainedGram P) sPos 1
        let rPos := skipUnaryTokens (encodeRankedConstrainedGram P) sPos 2
        let denBits := ratDenSignedBits (encodeRankedConstrainedGram P) rPos
        let negNumBits := ratNegNumSignedBits (encodeRankedConstrainedGram P) rPos
        encodeUnaryNat (r + 1) ++
          ((List.range r).flatMap fun t ↦
            denBits ++ encodeUnaryNat 2 ++
              encodeUnaryNat (row * r + t) ++ encodeUnaryNat (col * r + t)) ++
          (negNumBits ++ encodeUnaryNat 0)) =
      (P.inst.specifiedEntries.map fun e ↦
        ((List.finRange P.rank).map fun t ↦
          ⟨(e.val.den : ℤ),
            [⟨gramEntryIndex P.inst.numRows P.rank e.row t,
                lt_of_lt_of_le (gramEntryIndex_lt e.row t)
                  (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩,
             ⟨gramEntryIndex P.inst.numRows P.rank e.col t,
                lt_of_lt_of_le (gramEntryIndex_lt e.col t)
                  (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩) ++
          [⟨-e.val.num, ([] : List (Fin (reduceGramToETRLinearTotalVars P)))⟩]).flatMap
        encodePolyExpr := by
    rw [List.flatMap_map]
    refine flatMap_range_eq P.inst.specifiedEntries _ _ fun sIdx hsIdx ↦ ?_
    set e := P.inst.specifiedEntries[sIdx]
    have hsplit : P.inst.specifiedEntries =
        P.inst.specifiedEntries.take sIdx ++
          (e :: P.inst.specifiedEntries.drop (sIdx + 1)) := by
      have h1 := List.take_append_drop sIdx P.inst.specifiedEntries
      have h2 : P.inst.specifiedEntries.drop sIdx =
          e :: P.inst.specifiedEntries.drop (sIdx + 1) := by
        rw [← List.cons_head_tail (l := P.inst.specifiedEntries.drop sIdx)
          (by intro h; have := congrArg List.length h; simp at this; omega)]
        simp [e]
      rw [← h2, h1]
    set pre := encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
      encodeUnaryNat P.inst.specifiedEntries.length ++
      (P.inst.specifiedEntries.take sIdx).flatMap encodeSpecifiedGramEntry
    have hlen_sp :
        (P.inst.specifiedEntries.take sIdx ++
          (e :: P.inst.specifiedEntries.drop (sIdx + 1))).length =
        P.inst.specifiedEntries.length := by rw [← hsplit]
    set sRest := (P.inst.specifiedEntries.drop (sIdx + 1)).flatMap encodeSpecifiedGramEntry ++
      (encodeUnaryNat P.inst.affineConstraints.length ++
        P.inst.affineConstraints.flatMap encodeAffineGramConstraint)
    have hL : encodeRankedConstrainedGram P =
        pre ++ ((encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++ encodeRatTokens e.val) ++
          sRest) := by
      dsimp only [pre, sRest]
      rw [encodeRankedConstrainedGram_def, encodeConstrainedGram_def]
      conv_lhs => rw [hsplit]
      rw [hlen_sp]
      simp [encodeSpecifiedGramEntry_def, List.append_assoc]
    have htake_len : (P.inst.specifiedEntries.take sIdx).length = sIdx :=
      List.length_take_of_le (by omega)
    have hsPos : skipGramPairRats (encodeRankedConstrainedGram P)
        (skipUnaryTokens (encodeRankedConstrainedGram P) 0 3) sIdx = pre.length := by
      rw [hsStart]
      have hL0 : encodeRankedConstrainedGram P =
          (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
            encodeUnaryNat P.inst.specifiedEntries.length) ++
          ((P.inst.specifiedEntries.take sIdx).flatMap encodeSpecifiedGramEntry ++
            ((e :: P.inst.specifiedEntries.drop (sIdx + 1)).flatMap encodeSpecifiedGramEntry ++
              (encodeUnaryNat P.inst.affineConstraints.length ++
                P.inst.affineConstraints.flatMap encodeAffineGramConstraint))) := by
        rw [encodeRankedConstrainedGram_def, encodeConstrainedGram_def]
        conv_lhs => rw [hsplit]
        rw [hlen_sp]
        simp [List.append_assoc]
      rw [hL0]
      have hskip_sp := skipGramPairRats_prefix_specified
        (encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
          encodeUnaryNat P.inst.specifiedEntries.length)
        (P.inst.specifiedEntries.take sIdx)
        ((e :: P.inst.specifiedEntries.drop (sIdx + 1)).flatMap encodeSpecifiedGramEntry ++
          (encodeUnaryNat P.inst.affineConstraints.length ++
            P.inst.affineConstraints.flatMap encodeAffineGramConstraint))
      rw [htake_len] at hskip_sp
      rw [hskip_sp]
    dsimp only
    rw [hr, hsPos]
    have hhdr := readGramPairHeader pre e.row.val e.col.val e.val sRest
    rw [← hL] at hhdr
    rcases hhdr with ⟨hrow, hcol, hrPos⟩
    have hLr : encodeRankedConstrainedGram P =
        (pre ++ encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val) ++
          (encodeRatTokens e.val ++ sRest) := by
      rw [hL]
      simp [List.append_assoc]
    have hden : ratDenSignedBits (encodeRankedConstrainedGram P)
        (pre ++ encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val).length =
        encodeSignedInt (e.val.den : ℤ) := by
      rw [hLr]
      exact ratDenSignedBits_encodeRatTokens_append _ e.val sRest
    have hneg : ratNegNumSignedBits (encodeRankedConstrainedGram P)
        (pre ++ encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val).length =
        encodeSignedInt (-e.val.num) := by
      rw [hLr]
      exact ratNegNumSignedBits_encodeRatTokens_append _ e.val sRest
    rw [hrow, hcol, hrPos, hden, hneg]
    have hInner :
        ((List.range P.rank).flatMap fun t ↦
          encodeSignedInt (e.val.den : ℤ) ++ encodeUnaryNat 2 ++
            encodeUnaryNat (e.row.val * P.rank + t) ++
            encodeUnaryNat (e.col.val * P.rank + t)) =
        ((List.finRange P.rank).map fun t ↦
          (⟨(e.val.den : ℤ),
            [⟨gramEntryIndex P.inst.numRows P.rank e.row t,
                lt_of_lt_of_le (gramEntryIndex_lt e.row t)
                  (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩,
             ⟨gramEntryIndex P.inst.numRows P.rank e.col t,
                lt_of_lt_of_le (gramEntryIndex_lt e.col t)
                  (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩ :
            PolyMonomial (reduceGramToETRLinearTotalVars P))).flatMap
          encodePolyMonomial := by
      conv_rhs => rw [List.flatMap_map]
      refine flatMap_range_fin_eq _ _ fun t ht ↦ ?_
      simp [encodePolyMonomial_def, gramEntryIndex_def, List.append_assoc]
    rw [hInner, encodePolyExpr_def, List.flatMap_append, List.flatMap_singleton,
      encodePolyMonomial_def]
    simp [e, List.append_assoc]
    congr 1
  have haff_eq :
      ((List.range P.inst.affineConstraints.length).flatMap fun cIdx ↦
        let sStart := skipUnaryTokens (encodeRankedConstrainedGram P) 0 3
        let aCountPos := skipGramPairRats (encodeRankedConstrainedGram P) sStart
          P.inst.specifiedEntries.length
        let aStart := skipUnaryTokens (encodeRankedConstrainedGram P) aCountPos 1
        let st := scanAffineAt (encodeRankedConstrainedGram P) aStart cIdx
        let pos := st.1
        let off := P.inst.numRows * P.rank + st.2
        let k := readUnaryToken (encodeRankedConstrainedGram P) pos
        let termsStart := skipUnaryTokens (encodeRankedConstrainedGram P) pos 1
        let rhsPos := skipGramPairRats (encodeRankedConstrainedGram P) termsStart k
        let rhsEqBits :=
          encodeUnaryNat 2 ++
            (ratDenSignedBits (encodeRankedConstrainedGram P) rhsPos ++ encodeUnaryNat 1 ++
              encodeUnaryNat off) ++
            (ratNegNumSignedBits (encodeRankedConstrainedGram P) rhsPos ++ encodeUnaryNat 0)
        let termEqsBits :=
          (List.range k).flatMap fun ℓ ↦
            let tPos := skipGramPairRats (encodeRankedConstrainedGram P) termsStart ℓ
            let tRow := readNthUnaryToken (encodeRankedConstrainedGram P) tPos 0
            let tCol := readNthUnaryToken (encodeRankedConstrainedGram P) tPos 1
            let tRatPos := skipUnaryTokens (encodeRankedConstrainedGram P) tPos 2
            let tDenBits := ratDenSignedBits (encodeRankedConstrainedGram P) tRatPos
            let tNegNumBits := ratNegNumSignedBits (encodeRankedConstrainedGram P) tRatPos
            encodeUnaryNat (1 + P.rank) ++
              (tDenBits ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
              ((List.range P.rank).flatMap fun s ↦
                tNegNumBits ++ encodeUnaryNat 2 ++
                  encodeUnaryNat (tRow * P.rank + s) ++ encodeUnaryNat (tCol * P.rank + s))
        let sumEqBits :=
          encodeUnaryNat (k + 1) ++
            ((List.range k).flatMap fun ℓ ↦
              encodeSignedInt 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
            (encodeSignedInt (-1) ++ encodeUnaryNat 1 ++ encodeUnaryNat off)
        rhsEqBits ++ termEqsBits ++ sumEqBits) =
      ((List.finRange P.inst.affineConstraints.length).flatMap
        fun (cIdx : Fin P.inst.affineConstraints.length) ↦
        let ac := P.inst.affineConstraints[cIdx]
        let N := reduceGramToETRLinearTotalVars P
        let zVar (u : ℕ) (hu : u < ac.terms.length + 1) : Fin N :=
          ⟨affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + u,
            affAuxOffset_add_lt_totalVars P cIdx.isLt hu⟩
        let rhsEq : PolyExpr N :=
          [⟨(ac.rhs.den : ℤ), [zVar 0 (by omega)]⟩, ⟨-ac.rhs.num, []⟩]
        let termEqs : List (PolyExpr N) :=
          (List.finRange ac.terms.length).map fun ℓ ↦
            let t := ac.terms[ℓ]
            ⟨(t.coeff.den : ℤ), [zVar (ℓ.val + 1) (by omega)]⟩ ::
              ((List.finRange P.rank).map fun s ↦
                ⟨-t.coeff.num,
                  [⟨gramEntryIndex P.inst.numRows P.rank t.row s,
                      lt_of_lt_of_le (gramEntryIndex_lt t.row s)
                        (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩,
                   ⟨gramEntryIndex P.inst.numRows P.rank t.col s,
                      lt_of_lt_of_le (gramEntryIndex_lt t.col s)
                        (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩)
        let sumEq : PolyExpr N :=
          ((List.finRange ac.terms.length).map fun ℓ ↦
            ⟨1, [zVar (ℓ.val + 1) (by omega)]⟩) ++
          [⟨-1, [zVar 0 (by omega)]⟩]
        rhsEq :: (termEqs ++ [sumEq])).flatMap encodePolyExpr := by
    conv_rhs => rw [List.flatMap_assoc]
    refine flatMap_range_fin_eq _ _ fun cIdx hcIdx ↦ ?_
    have hscan := scanAffineAt_encodeRankedConstrainedGram P cIdx (by omega)
    dsimp only
    rw [hscan]
    set ac := P.inst.affineConstraints[cIdx]
    have hsplit : P.inst.affineConstraints =
        P.inst.affineConstraints.take cIdx ++
          (ac :: P.inst.affineConstraints.drop (cIdx + 1)) := by
      have h1 := List.take_append_drop cIdx P.inst.affineConstraints
      have h2 : P.inst.affineConstraints.drop cIdx =
          ac :: P.inst.affineConstraints.drop (cIdx + 1) := by
        rw [← List.cons_head_tail (l := P.inst.affineConstraints.drop cIdx)
          (by intro h; have := congrArg List.length h; simp at this; omega)]
        simp [ac]
      rw [← h2, h1]
    set pre := encodeUnaryNat P.rank ++ encodeUnaryNat P.inst.numRows ++
      encodeUnaryNat P.inst.specifiedEntries.length ++
      P.inst.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
      encodeUnaryNat P.inst.affineConstraints.length ++
      (P.inst.affineConstraints.take cIdx).flatMap encodeAffineGramConstraint
    set aRest := (P.inst.affineConstraints.drop (cIdx + 1)).flatMap encodeAffineGramConstraint
    have hL : encodeRankedConstrainedGram P =
        pre ++ (encodeAffineGramConstraint ac ++ aRest) := by
      dsimp only [pre, aRest]
      rw [encodeRankedConstrainedGram_def, encodeConstrainedGram_def]
      conv_lhs => arg 2; arg 2; rw [hsplit]
      simp [List.append_assoc]
    have hLac : encodeRankedConstrainedGram P =
        pre ++ (encodeUnaryNat ac.terms.length ++
          (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ aRest))) := by
      rw [hL, encodeAffineGramConstraint_def]
      simp [List.append_assoc]
    have hk : readUnaryToken (encodeRankedConstrainedGram P) pre.length = ac.terms.length := by
      rw [hLac]
      exact readUnaryToken_encodeUnaryNat_append pre ac.terms.length _
    have htermsStart : skipUnaryTokens (encodeRankedConstrainedGram P) pre.length 1 =
        (pre ++ encodeUnaryNat ac.terms.length).length := by
      rw [hLac, skipUnaryTokens_one_encodeUnaryNat]
      simp [length_encodeUnaryNat]; omega
    rw [hk, htermsStart]
    have hLterms : encodeRankedConstrainedGram P =
        (pre ++ encodeUnaryNat ac.terms.length) ++
          (ac.terms.flatMap encodeAffineGramTerm ++ (encodeRatTokens ac.rhs ++ aRest)) := by
      rw [hLac]; simp [List.append_assoc]
    have hrhsPos : skipGramPairRats (encodeRankedConstrainedGram P)
        (pre ++ encodeUnaryNat ac.terms.length).length ac.terms.length =
        (pre ++ encodeUnaryNat ac.terms.length ++
          ac.terms.flatMap encodeAffineGramTerm).length := by
      conv_lhs => rw [hLterms]
      rw [skipGramPairRats_prefix_affineTerms]
    rw [hrhsPos]
    have hLrhs : encodeRankedConstrainedGram P =
        (pre ++ encodeUnaryNat ac.terms.length ++ ac.terms.flatMap encodeAffineGramTerm) ++
        (encodeRatTokens ac.rhs ++ aRest) := by
      rw [hLac]; simp [List.append_assoc]
    have hrhsDen : ratDenSignedBits (encodeRankedConstrainedGram P)
        (pre ++ encodeUnaryNat ac.terms.length ++ ac.terms.flatMap encodeAffineGramTerm).length =
        encodeSignedInt (ac.rhs.den : ℤ) := by
      rw [hLrhs]
      exact ratDenSignedBits_encodeRatTokens_append _ ac.rhs aRest
    have hrhsNeg : ratNegNumSignedBits (encodeRankedConstrainedGram P)
        (pre ++ encodeUnaryNat ac.terms.length ++ ac.terms.flatMap encodeAffineGramTerm).length =
        encodeSignedInt (-ac.rhs.num) := by
      rw [hLrhs]
      exact ratNegNumSignedBits_encodeRatTokens_append _ ac.rhs aRest
    rw [hrhsDen, hrhsNeg]
    have hac_len : ac.terms.length = P.inst.affineConstraints[cIdx].terms.length := rfl
    have hTermsEq :
        ((List.range ac.terms.length).flatMap fun ℓ ↦
          let tPos := skipGramPairRats (encodeRankedConstrainedGram P)
            (pre ++ encodeUnaryNat ac.terms.length).length ℓ
          let tRow := readNthUnaryToken (encodeRankedConstrainedGram P) tPos 0
          let tCol := readNthUnaryToken (encodeRankedConstrainedGram P) tPos 1
          let tRatPos := skipUnaryTokens (encodeRankedConstrainedGram P) tPos 2
          let tDenBits := ratDenSignedBits (encodeRankedConstrainedGram P) tRatPos
          let tNegNumBits := ratNegNumSignedBits (encodeRankedConstrainedGram P) tRatPos
          encodeUnaryNat (1 + P.rank) ++
            (tDenBits ++ encodeUnaryNat 1 ++
              encodeUnaryNat (P.inst.numRows * P.rank +
                ((P.inst.affineConstraints.take cIdx).map fun c ↦ c.terms.length + 1).sum +
                (ℓ + 1))) ++
            ((List.range P.rank).flatMap fun s ↦
              tNegNumBits ++ encodeUnaryNat 2 ++
                encodeUnaryNat (tRow * P.rank + s) ++ encodeUnaryNat (tCol * P.rank + s))) =
        ((List.finRange ac.terms.length).map fun ℓ ↦
          let t := ac.terms[ℓ]
          ⟨(t.coeff.den : ℤ),
            [⟨affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + (ℓ.val + 1),
              affAuxOffset_add_lt_totalVars P (by omega) (by omega)⟩]⟩ ::
            ((List.finRange P.rank).map fun s ↦
              ⟨-t.coeff.num,
                [⟨gramEntryIndex P.inst.numRows P.rank t.row s,
                    lt_of_lt_of_le (gramEntryIndex_lt t.row s)
                      (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩,
                 ⟨gramEntryIndex P.inst.numRows P.rank t.col s,
                    lt_of_lt_of_le (gramEntryIndex_lt t.col s)
                      (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩)).flatMap
          encodePolyExpr := by
      conv_rhs => rw [List.flatMap_map]
      refine flatMap_range_fin_eq _ _ fun ℓ hℓ ↦ ?_
      set t := ac.terms[ℓ]
      have htsplit : ac.terms = ac.terms.take ℓ ++ (t :: ac.terms.drop (ℓ + 1)) := by
        have h1 := List.take_append_drop ℓ ac.terms
        have h2 : ac.terms.drop ℓ = t :: ac.terms.drop (ℓ + 1) := by
          rw [← List.cons_head_tail (l := ac.terms.drop ℓ)
            (by intro h; have := congrArg List.length h; simp at this; omega)]
          simp [t]
        rw [← h2, h1]
      have htsplitMap : ac.terms.flatMap encodeAffineGramTerm =
          (ac.terms.take ℓ).flatMap encodeAffineGramTerm ++
            (encodeAffineGramTerm t ++
              (ac.terms.drop (ℓ + 1)).flatMap encodeAffineGramTerm) := by
        conv_lhs => rw [htsplit]
        simp
      set tpre := pre ++ encodeUnaryNat ac.terms.length ++
        (ac.terms.take ℓ).flatMap encodeAffineGramTerm
      set tRest := (ac.terms.drop (ℓ + 1)).flatMap encodeAffineGramTerm ++
        (encodeRatTokens ac.rhs ++ aRest)
      have htPos : skipGramPairRats (encodeRankedConstrainedGram P)
          (pre ++ encodeUnaryNat ac.terms.length).length ℓ = tpre.length := by
        have hL2 : encodeRankedConstrainedGram P =
            (pre ++ encodeUnaryNat ac.terms.length) ++
              ((ac.terms.take ℓ).flatMap encodeAffineGramTerm ++
                (encodeAffineGramTerm t ++ tRest)) := by
          rw [hLac, htsplitMap]
          simp [tRest, List.append_assoc]
        have httake : (ac.terms.take ℓ).length = ℓ := List.length_take_of_le (by omega)
        have hskip_aff := skipGramPairRats_prefix_affineTerms
          (pre ++ encodeUnaryNat ac.terms.length) (ac.terms.take ℓ)
          (encodeAffineGramTerm t ++ tRest)
        rw [httake] at hskip_aff
        rw [hL2, hskip_aff]
      have hLt : encodeRankedConstrainedGram P =
          tpre ++ ((encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++
            encodeRatTokens t.coeff) ++ tRest) := by
        rw [hLac, htsplitMap]
        simp [tpre, tRest, encodeAffineGramTerm_def, List.append_assoc]
      dsimp only
      rw [htPos]
      have hthdr := readGramPairHeader tpre t.row.val t.col.val t.coeff tRest
      rw [← hLt] at hthdr
      rcases hthdr with ⟨htrow, htcol, htratPos⟩
      have hLtr : encodeRankedConstrainedGram P =
          (tpre ++ encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val) ++
            (encodeRatTokens t.coeff ++ tRest) := by
        rw [hLt]; simp [List.append_assoc]
      have htden : ratDenSignedBits (encodeRankedConstrainedGram P)
          (tpre ++ encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val).length =
          encodeSignedInt (t.coeff.den : ℤ) := by
        rw [hLtr]
        exact ratDenSignedBits_encodeRatTokens_append _ t.coeff tRest
      have htneg : ratNegNumSignedBits (encodeRankedConstrainedGram P)
          (tpre ++ encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val).length =
          encodeSignedInt (-t.coeff.num) := by
        rw [hLtr]
        exact ratNegNumSignedBits_encodeRatTokens_append _ t.coeff tRest
      rw [htrow, htcol, htratPos, htden, htneg]
      have hMonList :
          ((List.range P.rank).flatMap fun s ↦
            encodeSignedInt (-t.coeff.num) ++ encodeUnaryNat 2 ++
              encodeUnaryNat (t.row.val * P.rank + s) ++
              encodeUnaryNat (t.col.val * P.rank + s)) =
          ((List.finRange P.rank).map fun s ↦
            (⟨-t.coeff.num,
              [⟨gramEntryIndex P.inst.numRows P.rank t.row s,
                  lt_of_lt_of_le (gramEntryIndex_lt t.row s)
                    (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩,
               ⟨gramEntryIndex P.inst.numRows P.rank t.col s,
                  lt_of_lt_of_le (gramEntryIndex_lt t.col s)
                    (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩ :
              PolyMonomial (reduceGramToETRLinearTotalVars P))).flatMap encodePolyMonomial := by
        conv_rhs => rw [List.flatMap_map]
        refine flatMap_range_fin_eq _ _ fun s hs ↦ ?_
        simp [encodePolyMonomial_def, gramEntryIndex_def, List.append_assoc]
      rw [hMonList]
      simp [t, encodePolyExpr_def, encodePolyMonomial_def, affAuxOffset_def,
        Nat.add_comm 1 P.rank, List.append_assoc]
    have hSumEq :
        ((List.range ac.terms.length).flatMap fun ℓ ↦
          encodeSignedInt 1 ++ encodeUnaryNat 1 ++
            encodeUnaryNat (P.inst.numRows * P.rank +
              ((P.inst.affineConstraints.take cIdx).map fun c ↦ c.terms.length + 1).sum +
              (ℓ + 1))) =
        ((List.finRange ac.terms.length).map fun ℓ ↦
          (⟨1, [⟨affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + (ℓ.val + 1),
            affAuxOffset_add_lt_totalVars P (by omega) (by omega)⟩]⟩ :
            PolyMonomial (reduceGramToETRLinearTotalVars P))).flatMap encodePolyMonomial := by
      conv_rhs => rw [List.flatMap_map]
      refine flatMap_range_fin_eq _ _ fun ℓ hℓ ↦ ?_
      simp [encodePolyMonomial_def, affAuxOffset_def, List.append_assoc]
    rw [hTermsEq, hSumEq, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton,
      encodePolyExpr_def]
    simp only [ac, Fin.getElem_fin, encodePolyExpr_def, encodePolyMonomial_def, affAuxOffset_def,
      List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.append_nil, List.length_cons, List.length_nil, List.length_append, List.length_map,
      List.length_finRange, List.append_assoc, Nat.zero_add, Nat.add_zero, Nat.one_add]
  have hge_eq :
      ((List.range P.inst.numRows).flatMap fun i ↦
        (List.range P.rank).flatMap fun t ↦
          encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1 ++
            encodeUnaryNat (i * P.rank + t)) =
      ((List.finRange P.inst.numRows).flatMap fun i ↦
        (List.finRange P.rank).map fun t ↦
          ([⟨1, [⟨gramEntryIndex P.inst.numRows P.rank i t,
            lt_of_lt_of_le (gramEntryIndex_lt i t)
              (Nat.le_add_right (P.inst.numRows * P.rank) _)⟩]⟩] :
            PolyExpr (reduceGramToETRLinearTotalVars P))).flatMap encodePolyExpr := by
    conv_rhs => rw [List.flatMap_assoc]
    refine flatMap_range_fin_eq _ _ fun i hi ↦ ?_
    conv_rhs => rw [List.flatMap_map]
    refine flatMap_range_fin_eq _ _ fun t ht ↦ ?_
    simp [encodePolyExpr_def, encodePolyMonomial_def, gramEntryIndex_def, List.append_assoc]
  have hlen_eq :
      P.inst.specifiedEntries.length +
        (P.inst.affineConstraints.length +
          (P.inst.affineConstraints.map fun ac ↦ ac.terms.length + 1).sum) =
      (reduceGramToETRLinear P).eqPolys.length := by
    rw [reduceGramToETRLinear_def]
    simp only [List.length_append, List.length_map, List.length_flatMap, List.length_cons,
      List.length_nil, List.length_finRange, Nat.zero_add]
    congr 1
    have hsum : ((List.finRange P.inst.affineConstraints.length).map fun cIdx ↦
        P.inst.affineConstraints[cIdx].terms.length + 1 + 1).sum =
        P.inst.affineConstraints.length +
          (P.inst.affineConstraints.map fun ac ↦ ac.terms.length + 1).sum := by
      have h1 : ∀ (cs : List (AffineGramConstraint P.inst.numRows)),
          ((List.finRange cs.length).map fun cIdx ↦ cs[cIdx].terms.length + 1 + 1).sum =
            cs.length + (cs.map fun ac ↦ ac.terms.length + 1).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons ac cs ih =>
          simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
            List.sum_cons, Function.comp_def, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]
          dsimp only [Fin.getElem_fin] at ih
          omega
      exact h1 P.inst.affineConstraints
    exact hsum.symm
  have hge_len : P.inst.numRows * P.rank = (reduceGramToETRLinear P).gePolys.length := by
    rw [reduceGramToETRLinear_def]
    simp [List.length_flatMap, List.map_const', List.sum_replicate, List.length_finRange,
      smul_eq_mul]
  rw [reduceGramToETRLinear_def] at hlen_eq hge_len
  dsimp only at hspec_eq haff_eq ⊢
  rw [hr] at hspec_eq
  rw [List.flatMap_append]
  simp only [List.append_assoc] at hspec_eq haff_eq hge_eq ⊢
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (congrArg encodeUnaryNat hlen_eq)
    (congrArg₂ (· ++ ·) hspec_eq (congrArg₂ (· ++ ·) haff_eq
      (congrArg₂ (· ++ ·) (congrArg encodeUnaryNat hge_len) hge_eq))))

/-- Polynomial-time computability of `reduceGramToETRLinear`. -/
theorem computableInPolyTime_reduceGramToETRLinear :
    ComputableInPolyTime encodeRankedConstrainedGram encodeETR reduceGramToETRLinear :=
  computableInPolyTime_reduceGramToETRLinearBits.reencode
    fun P ↦ (reduceGramToETRLinearBits_encodeRankedConstrainedGram P).symm

/-- Variable-rank constrained nonnegative Gram feasibility belongs to $\exists\mathbb{R}$. -/
theorem constrainedGramFeasAnyRankLanguage_inER :
    InER encodeRankedConstrainedGram constrainedGramFeasAnyRankLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reduceGramToETRLinear, computableInPolyTime_reduceGramToETRLinear,
      fun P ↦ isFeasibleInRank_iff_reduceGramToETRLinear P⟩

/-- Fixed-rank constrained nonnegative Gram feasibility belongs to $\exists\mathbb{R}$ for every
rank `r : ℕ`. -/
theorem constrainedGramFeasLanguage_inER (r : ℕ) :
    InER encodeConstrainedGram (constrainedGramFeasLanguage r) := by
  have hEmbed : PolyTimeManyOneReducible encodeConstrainedGram encodeRankedConstrainedGram
      (constrainedGramFeasLanguage r) constrainedGramFeasAnyRankLanguage := by
    rw [polyTimeManyOneReducible_iff]
    refine ⟨fun G ↦ ⟨r, G⟩, ?_, fun _ ↦ Iff.rfl⟩
    have hBits : ComputableInPolyTime BitsEnc BitsEnc (fun bs ↦ encodeUnaryNat r ++ bs) :=
      appendBits_computableInPolyTime
        (computableInPolyTime_const BitsEnc BitsEnc (encodeUnaryNat r))
        (computableInPolyTime_id BitsEnc)
    exact hBits.reencode fun _ ↦ rfl
  exact InER.of_manyOneReducible hEmbed constrainedGramFeasAnyRankLanguage_inER

end Papers.arxiv_2603_19976
