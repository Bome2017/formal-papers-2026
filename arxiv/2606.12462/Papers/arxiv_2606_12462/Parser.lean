module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Chaitin and of the surprise incompleteness Theorem", arXiv:2606.12462,
   https://arxiv.org/abs/2606.12462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12462.Internalize

/-!
# Ternary Program Encoding and Object-Level Parser `\parse`

This module formalizes Section 7.1 of `arXiv:2606.12462`:
- Reverse Polish ternary encoding `funToTrits`, `encodeProg : Fun → Nat` with length bound
  `progLen (encodeProg f) ≤ 2 * astSize f` (`encodeProg f < 3 ^ (2 * astSize f + 1)`).
- Object-level base-3 parser `parseComb` (`\parse ∈ Fun_1`), with exact meta-level evaluation
  `evalFun_parseComb_encodeProg` and object-level theorem `dParseEncodeProg` inside `T`.
-/

namespace Papers.arxiv_2606_12462

public section

/-- Reverse Polish ternary digit string encoding a combinator `f : Fun` (digits in `{0, 1, 2}`):
`0` = `comp`, `[1, 0]` = `zero`, `[1, 1]` = `succ`, `[1, 2]` = `left`,
`[2, 0]` = `right`, `[2, 1]` = `pair`, `[2, 2]` = `prec`. -/
public def funToTrits : Fun → List Nat
  | .zero => [1, 0]
  | .succ => [1, 1]
  | .left => [1, 2]
  | .right => [2, 0]
  | .comp f g => funToTrits f ++ funToTrits g ++ [0]
  | .pair f g => funToTrits f ++ funToTrits g ++ [2, 1]
  | .prec f g => funToTrits f ++ funToTrits g ++ [2, 2]

/-- Ternary natural-number program code for a combinator `f : Fun` (`arXiv:2606.12462`, §7.1). -/
public def encodeProg (f : Fun) : Nat := tritsToNat (funToTrits f)

/-- Every digit emitted by `funToTrits f` is strictly less than `3`. -/
public theorem funToTrits_lt_three (f : Fun) : ∀ d ∈ funToTrits f, d < 3 := by
  induction f with
  | zero | succ | left | right =>
    intro d hd; simp only [funToTrits, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  | comp f g ihf ihg =>
    intro d hd; simp only [funToTrits, List.mem_append, List.mem_singleton] at hd
    rcases hd with (hf | hg) | rfl
    · exact ihf d hf
    · exact ihg d hg
    · omega
  | pair f g ihf ihg =>
    intro d hd
    simp only [funToTrits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hf | hg) | (rfl | rfl)
    · exact ihf d hf
    · exact ihg d hg
    · omega
    · omega
  | prec f g ihf ihg =>
    intro d hd
    simp only [funToTrits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hf | hg) | (rfl | rfl)
    · exact ihf d hf
    · exact ihg d hg
    · omega
    · omega

/-- Length bound: `(funToTrits f).length ≤ 2 * astSize f`. -/
public theorem funToTrits_length_le (f : Fun) : (funToTrits f).length ≤ 2 * astSize f := by
  induction f with
  | zero => simp only [funToTrits, astSize_zero, List.length_cons, List.length_nil]; omega
  | succ => simp only [funToTrits, astSize_succ, List.length_cons, List.length_nil]; omega
  | left => simp only [funToTrits, astSize_left, List.length_cons, List.length_nil]; omega
  | right => simp only [funToTrits, astSize_right, List.length_cons, List.length_nil]; omega
  | comp f g ihf ihg =>
    simp only [funToTrits, astSize_comp, List.length_append, List.length_cons, List.length_nil]
    omega
  | pair f g ihf ihg =>
    simp only [funToTrits, astSize_pair, List.length_append, List.length_cons, List.length_nil]
    omega
  | prec f g ihf ihg =>
    simp only [funToTrits, astSize_prec, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Program length bound `progLen (encodeProg f) ≤ 2 * astSize f`. -/
public theorem progLen_encodeProg_le (f : Fun) : progLen (encodeProg f) ≤ 2 * astSize f :=
  Nat.le_trans (progLen_tritsToNat_le (funToTrits_lt_three f)) (funToTrits_length_le f)

/-- Upper bound `encodeProg f < 3 ^ (2 * astSize f + 1)`. -/
public theorem encodeProg_lt_pow3 (f : Fun) : encodeProg f < 3 ^ (2 * astSize f + 1) :=
  (progLen_le_iff (encodeProg f) (2 * astSize f)).1 (progLen_encodeProg_le f)

private def parseStepBody : Term :=
  let st := Term.var 0
  let rem := Term.app .left st
  let mode := Term.app .left (.app .right st)
  let stk := Term.app .right (.app .right st)
  let rem' := Term.app div3Comb rem
  let d := Term.app mod3Comb rem
  let g := Term.app headComb stk
  let f := Term.app headComb (.app tailComb stk)
  let rest := Term.app tailComb (.app tailComb stk)
  let m0 := Term.app ifZeroComb (.pair (.pair
    (.pair rem' (.pair .zero (consTerm (codeFunCompTerm f g) rest)))
    (.app ifZeroComb (.pair (.pair
      (.pair rem' (.pair (numeral 1) stk))
      (.pair rem' (.pair (numeral 2) stk)))
      (.app eq0Comb (.pair d (numeral 1))))))
    d)
  let m1 := Term.app ifZeroComb (.pair (.pair
    (.pair rem' (.pair .zero (consTerm codeFunZeroTerm stk)))
    (.app ifZeroComb (.pair (.pair
      (.pair rem' (.pair .zero (consTerm codeFunSuccTerm stk)))
      (.pair rem' (.pair .zero (consTerm codeFunLeftTerm stk))))
      (.app eq0Comb (.pair d (numeral 1))))))
    d)
  let m2 := Term.app ifZeroComb (.pair (.pair
    (.pair rem' (.pair .zero (consTerm codeFunRightTerm stk)))
    (.app ifZeroComb (.pair (.pair
      (.pair rem' (.pair .zero (consTerm (codeFunPairTerm f g) rest)))
      (.pair rem' (.pair .zero (consTerm (codeFunPrecTerm f g) rest))))
      (.app eq0Comb (.pair d (numeral 1))))))
    d)
  let stepActive := Term.app ifZeroComb (.pair (.pair m0
    (.app ifZeroComb (.pair (.pair m1 m2) (.app eq0Comb (.pair mode (numeral 1))))))
    mode)
  Term.app ifZeroComb (.pair (.pair st stepActive) (.app subComb (.pair rem (numeral 1))))

/-- Single base-3 parser transition on state `⟨rem, ⟨mode, stack⟩⟩`. -/
public def parseStepComb : Fun := abstract parseStepBody

private def parseBody : Term :=
  let p := Term.var 0
  let st := Term.app (iterComb parseStepComb) (.pair (.pair p (.pair .zero .zero)) p)
  let res := Term.app headComb (.app .right (.app .right st))
  Term.app ifZeroComb (.pair (.pair res .zero) (.app isFunComb res))

/-- Object-level ternary program parser `\parse ∈ Fun_1`: parses `p` as a base-3 RPN string and
returns a valid `codeFun` code (or `O` if ill-formed). -/
public def parseComb : Fun := abstract parseBody

private theorem eval_numeral_subst (n v : Nat) (u : Term) :
    (numeral n).subst v u = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

private theorem eval_parseStepComb (rem mode stk : Nat) :
    evalFun parseStepComb (cantorPair rem (cantorPair mode stk)) =
      if rem ≤ 1 then cantorPair rem (cantorPair mode stk)
      else
        let rem' := rem / 3
        let d := rem % 3
        let g := evalFun headComb stk
        let f := evalFun headComb (evalFun tailComb stk)
        let rest := evalFun tailComb (evalFun tailComb stk)
        if mode = 0 then
          if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 5 (cantorPair f g)) rest))
          else if d = 1 then cantorPair rem' (cantorPair 1 stk)
          else cantorPair rem' (cantorPair 2 stk)
        else if mode = 1 then
          if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 0 0) stk))
          else if d = 1 then cantorPair rem' (cantorPair 0 (consCode (tagCode 1 0) stk))
          else cantorPair rem' (cantorPair 0 (consCode (tagCode 2 0) stk))
        else
          if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 3 0) stk))
          else if d = 1 then
            cantorPair rem' (cantorPair 0 (consCode (tagCode 4 (cantorPair f g)) rest))
          else cantorPair rem' (cantorPair 0 (consCode (tagCode 6 (cantorPair f g)) rest)) := by
  have h := (dAbstract parseStepBody rfl (numeral (cantorPair rem (cantorPair mode stk)))).sound
    (fun _ ↦ 0)
  simp only [parseStepBody, codeFunCompTerm_subst, codeFunZeroTerm_subst, codeFunSuccTerm_subst,
    codeFunLeftTerm_subst, codeFunRightTerm_subst, codeFunPairTerm_subst, codeFunPrecTerm_subst,
    consTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral,
    evalTerm_consTerm, evalTerm_codeFunZeroTerm, evalTerm_codeFunSuccTerm,
    evalTerm_codeFunLeftTerm, evalTerm_codeFunRightTerm, evalTerm_codeFunPairTerm,
    evalTerm_codeFunCompTerm, evalTerm_codeFunPrecTerm, evalFun_ifZeroComb, evalFun_subComb,
    evalFun_eq0Comb, evalFun_div3Comb, evalFun_mod3Comb, evalFun_left, evalFun_right,
    cantorLeft_cantorPair, cantorRight_cantorPair] at h
  change evalFun parseStepComb (cantorPair rem (cantorPair mode stk)) = _ at h
  rw [h]
  simp only [consCode_eq, tagCode_eq]
  have hle : (rem - 1 = 0) ↔ rem ≤ 1 := by omega
  have heq1 : ∀ x : Nat, ((x - 1) + (1 - x) = 0) ↔ x = 1 := fun x ↦ by omega
  simp only [hle, heq1]

private theorem eval_parseStep_trit {d : Nat} (hd : d < 3) (ds : List Nat) (mode stk : Nat) :
    evalFun parseStepComb (cantorPair (tritsToNat (d :: ds)) (cantorPair mode stk)) =
      let rem' := tritsToNat ds
      let g := evalFun headComb stk
      let f := evalFun headComb (evalFun tailComb stk)
      let rest := evalFun tailComb (evalFun tailComb stk)
      if mode = 0 then
        if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 5 (cantorPair f g)) rest))
        else if d = 1 then cantorPair rem' (cantorPair 1 stk)
        else cantorPair rem' (cantorPair 2 stk)
      else if mode = 1 then
        if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 0 0) stk))
        else if d = 1 then cantorPair rem' (cantorPair 0 (consCode (tagCode 1 0) stk))
        else cantorPair rem' (cantorPair 0 (consCode (tagCode 2 0) stk))
      else
        if d = 0 then cantorPair rem' (cantorPair 0 (consCode (tagCode 3 0) stk))
        else if d = 1 then
          cantorPair rem' (cantorPair 0 (consCode (tagCode 4 (cantorPair f g)) rest))
        else cantorPair rem' (cantorPair 0 (consCode (tagCode 6 (cantorPair f g)) rest)) := by
  rw [eval_parseStepComb]
  have hgt : ¬ tritsToNat (d :: ds) ≤ 1 := by
    have := tritsToNat_gt_one (d := d) (ds := ds); omega
  have hdiv : tritsToNat (d :: ds) / 3 = tritsToNat ds := by
    rw [tritsToNat_cons]; omega
  have hmod : tritsToNat (d :: ds) % 3 = d := by
    rw [tritsToNat_cons]; omega
  simp only [hgt, ↓reduceIte, hdiv, hmod]

private theorem natIter_add (f : Nat → Nat) (a b x : Nat) :
    natIter f (a + b) x = natIter f b (natIter f a x) := by
  induction b with
  | zero => simp only [Nat.add_zero, natIter_zero]
  | succ b ih => rw [Nat.add_succ, natIter_succ, natIter_succ, ih]

private theorem natIter_fixed {f : Nat → Nat} {x : Nat} (hx : f x = x) (n : Nat) :
    natIter f n x = x := by
  induction n with
  | zero => rw [natIter_zero]
  | succ n ih => rw [natIter_succ, ih, hx]

private theorem parseStep_funToTrits (f : Fun) :
    ∀ (suf : List Nat) (stk : Nat),
      natIter (evalFun parseStepComb) (funToTrits f).length
        (cantorPair (tritsToNat (funToTrits f ++ suf)) (cantorPair 0 stk)) =
      cantorPair (tritsToNat suf) (cantorPair 0 (consCode (codeFun f) stk)) := by
  induction f with
  | zero =>
    intro suf stk
    simp only [funToTrits, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [codeFun_zero, Nat.one_ne_zero, ↓reduceIte]
  | succ =>
    intro suf stk
    simp only [funToTrits, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [codeFun_succ, Nat.one_ne_zero, ↓reduceIte]
  | left =>
    intro suf stk
    simp only [funToTrits, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [codeFun_left, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  | right =>
    intro suf stk
    simp only [funToTrits, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [codeFun_right, Nat.reduceEqDiff, ↓reduceIte]
  | comp f g ihf ihg =>
    intro suf stk
    simp only [funToTrits, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    rw [natIter_add, natIter_add, ihf, ihg]
    simp only [List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [↓reduceIte, evalFun_headComb_cons, evalFun_tailComb_cons, codeFun_comp]
  | pair f g ihf ihg =>
    intro suf stk
    simp only [funToTrits, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    rw [natIter_add, natIter_add, ihf, ihg]
    simp only [List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [Nat.reduceEqDiff, Nat.one_ne_zero, ↓reduceIte, evalFun_headComb_cons,
      evalFun_tailComb_cons, codeFun_pair]
  | prec f g ihf ihg =>
    intro suf stk
    simp only [funToTrits, List.length_append, List.length_cons, List.length_nil, List.append_assoc]
    rw [natIter_add, natIter_add, ihf, ihg]
    simp only [List.cons_append, List.nil_append]
    rw [natIter_succ_left, eval_parseStep_trit (by omega)]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [natIter_succ_left, eval_parseStep_trit (by omega), natIter_zero]
    simp only [Nat.reduceEqDiff, ↓reduceIte, evalFun_headComb_cons, evalFun_tailComb_cons,
      codeFun_prec]

private theorem length_le_tritsToNat (ds : List Nat) : ds.length ≤ tritsToNat ds := by
  induction ds with
  | nil => simp only [List.length_nil, tritsToNat_nil]; omega
  | cons d ds ih =>
    simp only [List.length_cons, tritsToNat_cons]
    have hpos := tritsToNat_pos ds
    omega

/-- Meta-level exact parsing: `evalFun parseComb (encodeProg f) = codeFun f`. -/
@[simp]
public theorem evalFun_parseComb_encodeProg (f : Fun) :
    evalFun parseComb (encodeProg f) = codeFun f := by
  have hUnf := (dAbstract parseBody rfl (numeral (encodeProg f))).sound (fun _ ↦ 0)
  simp only [parseBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte] at hUnf
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral,
    evalFun_ifZeroComb, evalFun_iterComb, evalFun_right] at hUnf
  change evalFun parseComb (encodeProg f) = _ at hUnf
  rw [hUnf]
  have hLen := length_le_tritsToNat (funToTrits f)
  have hSplit : encodeProg f = (funToTrits f).length + (encodeProg f - (funToTrits f).length) := by
    dsimp only [encodeProg]; omega
  have hRun := parseStep_funToTrits f [] 0
  simp only [List.append_nil, tritsToNat_nil] at hRun
  have hFix : evalFun parseStepComb (cantorPair 1 (cantorPair 0 (consCode (codeFun f) 0))) =
      cantorPair 1 (cantorPair 0 (consCode (codeFun f) 0)) := by
    rw [eval_parseStepComb]; simp only [Nat.le_refl, ↓reduceIte]
  have hIter : natIter (evalFun parseStepComb) (encodeProg f)
      (cantorPair (encodeProg f) (cantorPair 0 0)) =
      cantorPair 1 (cantorPair 0 (consCode (codeFun f) 0)) := by
    refine Eq.trans (congrArg (fun n ↦ natIter (evalFun parseStepComb) n
      (cantorPair (encodeProg f) (cantorPair 0 0))) hSplit) ?_
    rw [natIter_add, show encodeProg f = tritsToNat (funToTrits f) from rfl, hRun,
      natIter_fixed hFix]
  rw [hIter, cantorRight_cantorPair, cantorRight_cantorPair,
    evalFun_headComb_cons, evalFun_isFunComb_codeFun f]
  simp only [↓reduceIte]

/-- Object-level parsing theorem in `T`: `parseComb · k_{encodeProg f} = k_{codeFun f}`. -/
public def dParseEncodeProg (f : Fun) :
    Deriv (.eq (.app parseComb (numeral (encodeProg f))) (numeral (codeFun f))) :=
  dEqTrans (evalFun_numeral parseComb (encodeProg f))
    (by rw [evalFun_parseComb_encodeProg f]; exact .axRefl _)

end

end Papers.arxiv_2606_12462
