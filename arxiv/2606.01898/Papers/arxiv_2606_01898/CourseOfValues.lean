module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.Pairing

/-!
# Course-of-Values Recursion and Fuel-Stability in BRA (Section 6)

This module formalizes course-of-values recursion `cov base step` inside Church's primitive
recursor `R` (Section 6.2 & 6.4 of Coquand, `arXiv:2606.01898`), threading a history state
`⟨n, ⟨p, table_n⟩⟩` where `table_n = ⟨v_n, ⟨v_{n-1}, ... ⟨v_0, O⟩⟩⟩`.

## Main definitions

- `stCnt`, `stParam`, `stTbl`, `stVal`, `stCur`, `stTag`, `stPay`: state projections.
- `covLookup`: history table lookup `fst(iter snd (stTbl, sub(stCnt, idx)))`.
- `covState`, `cov`: parameterized course-of-values recursion in Church's `Fun₂`.

## Main results

- `cov_zero`, `cov_succ`, `cov_pair`: internal defining equations of `cov`.
- `cov_lookup_add`, `cov_lookup_imp`, `imp_covLookup_eq`: internal fuel-stability and history
  lookup for any index `k ≤ n`.
- `eval₂_cov_zero`, `eval₂_cov_succ`, `eval₁_covLookup_covState`: standard-model evaluation laws.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Ordering helpers for nested pairs -/

/-- Unconditional transitivity of internal `≤` (`sub(a, b) = O`). -/
def le_trans_deriv {a b c : Term}
    (h1 : Deriv (.eq (.ap₂ sub a b) .O)) (h2 : Deriv (.eq (.ap₂ sub b c) .O)) :
    Deriv (.eq (.ap₂ sub a c) .O) :=
  .mp (.mp (sub_eq_zero_trans a b c) h1) h2

/-- Internal bound `x ≤ pair(x, y)`. -/
def le_pair_left (x y : Term) : Deriv (.eq (.ap₂ sub x (.ap₂ pair x y)) .O) :=
  let h1 := sub_left_cantorJ x y
  let h2 : Deriv (.eq (.ap₂ sub (.ap₂ cantorJ x y) (.ap₁ .s (.ap₂ cantorJ x y))) .O) :=
    eqTrans (eqCongR sub (.ap₂ cantorJ x y)
      (eqSymm (eqTrans (add_succ (.ap₂ cantorJ x y) .O)
        (eqCong₁ .s (add_zero (.ap₂ cantorJ x y))))))
      (sub_add_right_zero (.ap₂ cantorJ x y) (numeral 1))
  let h3 := le_trans_deriv h1 h2
  eqTrans (eqCongR sub x (pair_eq_succ x y)) h3

/-- Internal bound `y ≤ pair(x, y)`. -/
def le_pair_right (x y : Term) : Deriv (.eq (.ap₂ sub y (.ap₂ pair x y)) .O) :=
  let h1 := sub_right_cantorJ x y
  let h2 : Deriv (.eq (.ap₂ sub (.ap₂ cantorJ x y) (.ap₁ .s (.ap₂ cantorJ x y))) .O) :=
    eqTrans (eqCongR sub (.ap₂ cantorJ x y)
      (eqSymm (eqTrans (add_succ (.ap₂ cantorJ x y) .O)
        (eqCong₁ .s (add_zero (.ap₂ cantorJ x y))))))
      (sub_add_right_zero (.ap₂ cantorJ x y) (numeral 1))
  let h3 := le_trans_deriv h1 h2
  eqTrans (eqCongR sub y (pair_eq_succ x y)) h3

/-! ### History state, projections, lookup, and `cov` (Section 6.2 & 6.4) -/

/-- Counter projection `stCnt(⟨n, ⟨p, tbl⟩⟩) = n`. -/
@[expose] def stCnt : Fun₁ := fst

/-- Parameter projection `stParam(⟨n, ⟨p, tbl⟩⟩) = p`. -/
@[expose] def stParam : Fun₁ := comp₁ fst snd

/-- History table projection `stTbl(⟨n, ⟨p, tbl⟩⟩) = tbl`. -/
@[expose] def stTbl : Fun₁ := comp₁ snd snd

/-- Head value read-off `stVal(⟨n, ⟨p, ⟨v, rest⟩⟩⟩) = v`. -/
@[expose] def stVal : Fun₁ := comp₁ fst stTbl

/-- Current node being computed in `step`: `stCur(st) = s(stCnt(st))`. -/
@[expose] def stCur : Fun₁ := comp₁ .s stCnt

/-- Tag of current node `stTag(st) = fst(s(stCnt(st)))`. -/
@[expose] def stTag : Fun₁ := comp₁ fst stCur

/-- Payload of current node `stPay(st) = snd(s(stCnt(st)))`. -/
@[expose] def stPay : Fun₁ := comp₁ snd stCur

/-- History lookup `covLookup idx (st) = fst(iter snd (stTbl(st), sub(stCnt(st), idx(st))))`. -/
@[expose] def covLookup (idx : Fun₁) : Fun₁ :=
  comp₁ fst (.C (iter snd) stTbl (.C sub stCnt idx))

/-- Initial state `covInit base (p) = ⟨O, ⟨p, ⟨base(p), O⟩⟩⟩`. -/
@[expose] def covInit (base : Fun₁) : Fun₁ :=
  .C pair .o (.C pair .u (.C pair base .o))

/-- State transition `covNext step (st) = ⟨s(stCnt(st)), ⟨stParam(st), ⟨step(st), stTbl(st)⟩⟩⟩`. -/
@[expose] def covNext (step : Fun₁) : Fun₁ :=
  .C pair (comp₁ .s stCnt) (.C pair stParam (.C pair step stTbl))

/-- Course-of-values state `covState base step (p, n)`. -/
@[expose] def covState (base step : Fun₁) : Fun₂ :=
  pairWith (.C (iter (covNext step)) (comp₁ (covInit base) fst) snd)

/-- Course-of-values recursion `cov base step (p, n) = stVal(covState base step (p, n))`. -/
@[expose] def cov (base step : Fun₁) : Fun₂ :=
  pairWith (comp₁ stVal (.C (iter (covNext step)) (comp₁ (covInit base) fst) snd))

/-- Internal equation `cov base step (p, n) = stVal(covState base step (p, n))`. -/
def cov_eq_stVal (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₂ (cov base step) p n) (.ap₁ stVal (.ap₂ (covState base step) p n))) :=
  let body := Fun₁.C (iter (covNext step)) (comp₁ (covInit base) fst) snd
  eqTrans (pairWith_eq (comp₁ stVal body) p n)
    (eqTrans (comp₁_eq stVal body (.ap₂ pair p n))
      (eqCong₁ stVal (eqSymm (pairWith_eq body p n))))

/-- Internal equation `covState base step (p, n) = iter (covNext step) (covInit base (p), n)`. -/
def covState_eq_iter (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₂ (covState base step) p n)
      (.ap₂ (iter (covNext step)) (.ap₁ (covInit base) p) n)) :=
  let pr := Term.ap₂ pair p n
  let h1 := pairWith_eq (.C (iter (covNext step)) (comp₁ (covInit base) fst) snd) p n
  let h2 := Deriv.ax_C (iter (covNext step)) (comp₁ (covInit base) fst) snd pr
  let hL := eqTrans (comp₁_eq (covInit base) fst pr) (eqCong₁ (covInit base) (fst_pair p n))
  let hR := snd_pair p n
  eqTrans (eqTrans h1 h2) (eqCong₂ (iter (covNext step)) hL hR)

/-- Internal base equation for `covState`. -/
def covState_zero (base step : Fun₁) (p : Term) :
    Deriv (.eq (.ap₂ (covState base step) p .O)
      (.ap₂ pair .O (.ap₂ pair p (.ap₂ pair (.ap₁ base p) .O)))) :=
  let h1 := eqTrans (covState_eq_iter base step p .O)
    (iter_zero (covNext step) (.ap₁ (covInit base) p))
  let h2 := Deriv.ax_C pair .o (.C pair .u (.C pair base .o)) p
  let h3 := eqCong₂ pair (.ax_o p)
    (eqTrans (.ax_C pair .u (.C pair base .o) p)
      (eqCong₂ pair (.ax_u p)
        (eqTrans (.ax_C pair base .o p) (eqCongR pair (.ap₁ base p) (.ax_o p)))))
  eqTrans (eqTrans h1 h2) h3

/-- Internal step equation for `covState`. -/
def covState_succ (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₂ (covState base step) p (.ap₁ .s n))
      (.ap₁ (covNext step) (.ap₂ (covState base step) p n))) :=
  let h1 := covState_eq_iter base step p (.ap₁ .s n)
  let h2 := iter_succ (covNext step) (.ap₁ (covInit base) p) n
  let h3 := eqCong₁ (covNext step) (eqSymm (covState_eq_iter base step p n))
  eqTrans (eqTrans h1 h2) h3

/-- Internal unfolding of `covNext step (st)`. -/
def covNext_eq (step : Fun₁) (st : Term) :
    Deriv (.eq (.ap₁ (covNext step) st)
      (.ap₂ pair (.ap₁ .s (.ap₁ stCnt st))
        (.ap₂ pair (.ap₁ stParam st) (.ap₂ pair (.ap₁ step st) (.ap₁ stTbl st))))) :=
  let h1 := Deriv.ax_C pair (comp₁ .s stCnt) (.C pair stParam (.C pair step stTbl)) st
  let hL := comp₁_eq .s stCnt st
  let hR := eqTrans (.ax_C pair stParam (.C pair step stTbl) st)
    (eqCongR pair (.ap₁ stParam st) (.ax_C pair step stTbl st))
  eqTrans h1 (eqCong₂ pair hL hR)

/-- Internal projection `stCnt(covState base step (p, n)) = n`. -/
def stCnt_covState (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₁ stCnt (.ap₂ (covState base step) p n)) n) :=
  let a := freshVarT p
  have hap : occursT a p = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r p = p := substT_of_not_occursT hap r
  let A : Formula := .eq (.ap₁ stCnt (.ap₂ (covState base step) p (.var a))) (.var a)
  let hBase : Deriv (substF a .O A) := by
    have h1 := eqCong₁ stCnt (covState_zero base step p)
    have h2 := fst_pair .O (.ap₂ pair p (.ap₂ pair (.ap₁ base p) .O))
    simpa [A, stCnt, hsub] using eqTrans h1 h2
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let st := Term.ap₂ (covState base step) p (.var a)
    have h1 : Deriv (.eq (.ap₁ stCnt (.ap₂ (covState base step) p (.ap₁ .s (.var a))))
        (.ap₁ .s (.ap₁ stCnt st))) :=
      eqTrans (eqCong₁ stCnt (eqTrans (covState_succ base step p (.var a)) (covNext_eq step st)))
        (fst_pair (.ap₁ .s (.ap₁ stCnt st)) _)
    simpa [A, st, hsub] using
      impEqTrans (impLift A h1) (impCong₁ .s (impRefl A))
  by simpa [A, hsub] using
    Deriv.ruleInst a n (.ruleIndNat a hBase hStep)

/-- Internal projection `stParam(covState base step (p, n)) = p`. -/
def stParam_covState (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₁ stParam (.ap₂ (covState base step) p n)) p) :=
  let a := freshVarT p
  have hap : occursT a p = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r p = p := substT_of_not_occursT hap r
  let A : Formula := .eq (.ap₁ stParam (.ap₂ (covState base step) p (.var a))) p
  let hBase : Deriv (substF a .O A) := by
    have h1 := eqTrans (comp₁_eq fst snd (.ap₂ (covState base step) p .O))
      (eqCong₁ fst (eqTrans (eqCong₁ snd (covState_zero base step p))
        (snd_pair .O (.ap₂ pair p (.ap₂ pair (.ap₁ base p) .O)))))
    have h2 := fst_pair p (.ap₂ pair (.ap₁ base p) .O)
    simpa [A, stParam, hsub] using eqTrans h1 h2
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let st := Term.ap₂ (covState base step) p (.var a)
    have h1 : Deriv (.eq (.ap₁ stParam (.ap₂ (covState base step) p (.ap₁ .s (.var a))))
        (.ap₁ stParam st)) :=
      eqTrans (comp₁_eq fst snd (.ap₂ (covState base step) p (.ap₁ .s (.var a))))
        (eqTrans (eqCong₁ fst (eqTrans (eqCong₁ snd (eqTrans (covState_succ base step p (.var a))
          (covNext_eq step st))) (snd_pair (.ap₁ .s (.ap₁ stCnt st)) _)))
          (fst_pair (.ap₁ stParam st) _))
    simpa [A, st, hsub] using
      impEqTrans (impLift A h1) (impRefl A)
  by simpa [A, hsub] using
    Deriv.ruleInst a n (.ruleIndNat a hBase hStep)

/-- Internal table base equation `stTbl(covState(p, O)) = pair(base(p), O)`. -/
def stTbl_covState_zero (base step : Fun₁) (p : Term) :
    Deriv (.eq (.ap₁ stTbl (.ap₂ (covState base step) p .O)) (.ap₂ pair (.ap₁ base p) .O)) :=
  eqTrans (comp₁_eq snd snd (.ap₂ (covState base step) p .O))
    (eqTrans (eqCong₁ snd (eqTrans (eqCong₁ snd (covState_zero base step p))
      (snd_pair .O (.ap₂ pair p (.ap₂ pair (.ap₁ base p) .O)))))
      (snd_pair p (.ap₂ pair (.ap₁ base p) .O)))

/-- Internal table step equation `stTbl(covState(p, s(n))) = pair(step(st), stTbl(st))`. -/
def stTbl_covState_succ (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₁ .s n)))
      (.ap₂ pair (.ap₁ step (.ap₂ (covState base step) p n))
        (.ap₁ stTbl (.ap₂ (covState base step) p n)))) :=
  let st := Term.ap₂ (covState base step) p n
  eqTrans (comp₁_eq snd snd (.ap₂ (covState base step) p (.ap₁ .s n)))
    (eqTrans (eqCong₁ snd (eqTrans (eqCong₁ snd (eqTrans (covState_succ base step p n)
      (covNext_eq step st))) (snd_pair (.ap₁ .s (.ap₁ stCnt st)) _)))
      (snd_pair (.ap₁ stParam st) _))

/-- Internal base equation `cov base step (p, O) = base(p)`. -/
def cov_zero (base step : Fun₁) (p : Term) :
    Deriv (.eq (.ap₂ (cov base step) p .O) (.ap₁ base p)) :=
  eqTrans (cov_eq_stVal base step p .O)
    (eqTrans (comp₁_eq fst stTbl (.ap₂ (covState base step) p .O))
      (eqTrans (eqCong₁ fst (stTbl_covState_zero base step p)) (fst_pair (.ap₁ base p) .O)))

/-- Internal step equation `cov base step (p, s(n)) = step(covState base step (p, n))`. -/
def cov_succ (base step : Fun₁) (p n : Term) :
    Deriv (.eq (.ap₂ (cov base step) p (.ap₁ .s n))
      (.ap₁ step (.ap₂ (covState base step) p n))) :=
  eqTrans (cov_eq_stVal base step p (.ap₁ .s n))
    (eqTrans (comp₁_eq fst stTbl (.ap₂ (covState base step) p (.ap₁ .s n)))
      (eqTrans (eqCong₁ fst (stTbl_covState_succ base step p n))
        (fst_pair (.ap₁ step (.ap₂ (covState base step) p n)) _)))

/-- Internal pair equation `cov(p, pair(a, b)) = step(covState(p, cantorJ(a, b)))`. -/
def cov_pair (base step : Fun₁) (p a b : Term) :
    Deriv (.eq (.ap₂ (cov base step) p (.ap₂ pair a b))
      (.ap₁ step (.ap₂ (covState base step) p (.ap₂ cantorJ a b)))) :=
  eqTrans (eqCongR (cov base step) p (pair_eq_succ a b))
    (cov_succ base step p (.ap₂ cantorJ a b))

/-- Internal `stCur` on `covState(p, cantorJ(a, b))`: returns `pair(a, b)`. -/
def stCur_covState_cantorJ (base step : Fun₁) (p a b : Term) :
    Deriv (.eq (.ap₁ stCur (.ap₂ (covState base step) p (.ap₂ cantorJ a b))) (.ap₂ pair a b)) :=
  eqTrans (comp₁_eq .s stCnt (.ap₂ (covState base step) p (.ap₂ cantorJ a b)))
    (eqTrans (eqCong₁ .s (stCnt_covState base step p (.ap₂ cantorJ a b)))
      (eqSymm (pair_eq_succ a b)))

/-- Internal `stTag` on `covState(p, cantorJ(a, b))`: returns `a`. -/
def stTag_covState_cantorJ (base step : Fun₁) (p a b : Term) :
    Deriv (.eq (.ap₁ stTag (.ap₂ (covState base step) p (.ap₂ cantorJ a b))) a) :=
  eqTrans (comp₁_eq fst stCur (.ap₂ (covState base step) p (.ap₂ cantorJ a b)))
    (eqTrans (eqCong₁ fst (stCur_covState_cantorJ base step p a b)) (fst_pair a b))

/-- Internal `stPay` on `covState(p, cantorJ(a, b))`: returns `b`. -/
def stPay_covState_cantorJ (base step : Fun₁) (p a b : Term) :
    Deriv (.eq (.ap₁ stPay (.ap₂ (covState base step) p (.ap₂ cantorJ a b))) b) :=
  eqTrans (comp₁_eq snd stCur (.ap₂ (covState base step) p (.ap₂ cantorJ a b)))
    (eqTrans (eqCong₁ snd (stCur_covState_cantorJ base step p a b)) (snd_pair a b))

/-- Internal fuel-stability theorem (Section 6.4): looking up depth `d` in `table_{k + d}`
    recovers `cov(p, k)` independently of surplus fuel `d`. -/
def cov_lookup_add (base step : Fun₁) (p k d : Term) :
    Deriv (.eq (.ap₁ fst (.ap₂ (iter snd)
      (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₂ add k d))) d))
      (.ap₂ (cov base step) p k)) :=
  let a := max (freshVarT p) (freshVarT k)
  have hap : occursT a p = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_left _ _)
  have hak : occursT a k = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_right _ _)
  have hsubp (r : Term) : substT a r p = p := substT_of_not_occursT hap r
  have hsubk (r : Term) : substT a r k = k := substT_of_not_occursT hak r
  let A : Formula :=
    .eq (.ap₁ fst (.ap₂ (iter snd)
      (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₂ add k (.var a)))) (.var a)))
      (.ap₂ (cov base step) p k)
  let hBase : Deriv (substF a .O A) := by
    have h1 := eqCong₁ fst (iter_zero snd
      (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₂ add k .O))))
    have h2 := eqCong₁ fst (eqCong₁ stTbl (eqCongR (covState base step) p (add_zero k)))
    have h3 := eqSymm (comp₁_eq fst stTbl (.ap₂ (covState base step) p k))
    have h4 := eqSymm (cov_eq_stVal base step p k)
    simpa [A, stVal, hsubp, hsubk] using
      eqTrans (eqTrans (eqTrans h1 h2) h3) h4
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let stPrev := Term.ap₂ (covState base step) p (.ap₂ add k (.var a))
    have hTbl : Deriv (.eq
        (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₂ add k (.ap₁ .s (.var a)))))
        (.ap₂ pair (.ap₁ step stPrev) (.ap₁ stTbl stPrev))) :=
      eqTrans (eqCong₁ stTbl (eqCongR (covState base step) p (add_succ k (.var a))))
        (stTbl_covState_succ base step p (.ap₂ add k (.var a)))
    have hIter : Deriv (.eq (.ap₂ (iter snd)
        (.ap₁ stTbl (.ap₂ (covState base step) p (.ap₂ add k (.ap₁ .s (.var a)))))
        (.ap₁ .s (.var a)))
        (.ap₂ (iter snd) (.ap₁ stTbl stPrev) (.var a))) :=
      eqTrans (eqCongL (iter snd) (.ap₁ .s (.var a)) hTbl)
        (eqTrans (iter_succ_inner snd (.ap₂ pair (.ap₁ step stPrev) (.ap₁ stTbl stPrev)) (.var a))
          (eqCongL (iter snd) (.var a) (snd_pair (.ap₁ step stPrev) (.ap₁ stTbl stPrev))))
    have hRes := impEqTrans (impLift A (eqCong₁ fst hIter)) (impRefl A)
    simpa [A, stPrev, hsubp, hsubk] using hRes
  by simpa [A, hsubp, hsubk] using
    Deriv.ruleInst a d (.ruleIndNat a hBase hStep)

/-- Internal history lookup: if `k ≤ n` (`sub(k, n) = O`), then looking up `k` in `covState(p, n)`
    yields `cov(p, k)`. -/
def cov_lookup_imp (base step : Fun₁) (p n k : Term) :
    Deriv (.imp (.eq (.ap₂ sub k n) .O)
      (.eq (.ap₁ fst (.ap₂ (iter snd) (.ap₁ stTbl (.ap₂ (covState base step) p n)) (.ap₂ sub n k)))
        (.ap₂ (cov base step) p k))) :=
  let P := Formula.eq (.ap₂ sub k n) .O
  let hN : Deriv (.imp P (.eq n (.ap₂ add k (.ap₂ sub n k)))) :=
    impEqSymm (add_sub_of_sub_eq_zero k n)
  let h1 := impCong₁ fst (impCongL (iter snd) (.ap₂ sub n k)
    (impCong₁ stTbl (impCongR (covState base step) p hN)))
  let h2 := impLift P (cov_lookup_add base step p k (.ap₂ sub n k))
  impEqTrans h1 h2

/-- Carneiro-lifted `covLookup`: if `P ⊃ idx(st) = k` and `P ⊃ sub(k, n) = O`, then
    `P ⊃ covLookup idx (covState(p, n)) = cov(p, k)`. -/
def imp_covLookup_eq (base step idx : Fun₁) {P : Formula} {p n k : Term}
    (hIdx : Deriv (.imp P (.eq (.ap₁ idx (.ap₂ (covState base step) p n)) k)))
    (hLe : Deriv (.imp P (.eq (.ap₂ sub k n) .O))) :
    Deriv (.imp P (.eq (.ap₁ (covLookup idx) (.ap₂ (covState base step) p n))
      (.ap₂ (cov base step) p k))) :=
  let st := Term.ap₂ (covState base step) p n
  let hUnfold : Deriv (.imp P (.eq (.ap₁ (covLookup idx) st)
      (.ap₁ fst (.ap₂ (iter snd) (.ap₁ stTbl st) (.ap₂ sub (.ap₁ stCnt st) (.ap₁ idx st)))))) :=
    impLift P (eqTrans (comp₁_eq fst (.C (iter snd) stTbl (.C sub stCnt idx)) st)
      (eqCong₁ fst (eqTrans (.ax_C (iter snd) stTbl (.C sub stCnt idx) st)
        (eqCongR (iter snd) (.ap₁ stTbl st) (.ax_C sub stCnt idx st)))))
  let hSub : Deriv (.imp P (.eq (.ap₂ sub (.ap₁ stCnt st) (.ap₁ idx st)) (.ap₂ sub n k))) :=
    impCong₂ sub (impLift P (stCnt_covState base step p n)) hIdx
  let h1 := impEqTrans hUnfold (impCong₁ fst (impCongR (iter snd) (.ap₁ stTbl st) hSub))
  let h2 := impComp (cov_lookup_imp base step p n k) hLe
  impEqTrans h1 h2

/-- Unconditional `covLookup`: when `⊢ idx(st) = k` and `⊢ sub(k, n) = O`. -/
def covLookup_eq (base step idx : Fun₁) {p n k : Term}
    (hIdx : Deriv (.eq (.ap₁ idx (.ap₂ (covState base step) p n)) k))
    (hLe : Deriv (.eq (.ap₂ sub k n) .O)) :
    Deriv (.eq (.ap₁ (covLookup idx) (.ap₂ (covState base step) p n))
      (.ap₂ (cov base step) p k)) :=
  .mp (imp_covLookup_eq base step idx (impLift (.eq .O .O) hIdx) (impLift (.eq .O .O) hLe))
    (eqRefl .O)

/-! ### Standard-model evaluation lemmas for `cov` -/

/-- Standard-model evaluation of `cov` at `0`. -/
@[simp] theorem eval₂_cov_zero (base step : Fun₁) (p : ℕ) :
    eval₂ (cov base step) p 0 = eval₁ base p := by
  have h := bra_sound (cov_zero base step (.var 0)) (fun _ ↦ p)
  simpa using h

/-- Standard-model evaluation of `cov` at `n + 1`. -/
@[simp] theorem eval₂_cov_succ (base step : Fun₁) (p n : ℕ) :
    eval₂ (cov base step) p (n + 1) = eval₁ step (eval₂ (covState base step) p n) := by
  have h := bra_sound (cov_succ base step (.var 0) (.var 1)) (fun k ↦ if k = 0 then p else n)
  simpa [eval₁, show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `stCnt` on `covState`. -/
@[simp] theorem eval₁_stCnt_covState (base step : Fun₁) (p n : ℕ) :
    eval₁ stCnt (eval₂ (covState base step) p n) = n := by
  have h := bra_sound (stCnt_covState base step (.var 0) (.var 1)) (fun k ↦ if k = 0 then p else n)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `stParam` on `covState`. -/
@[simp] theorem eval₁_stParam_covState (base step : Fun₁) (p n : ℕ) :
    eval₁ stParam (eval₂ (covState base step) p n) = p := by
  have h := bra_sound (stParam_covState base step (.var 0) (.var 1))
    (fun k ↦ if k = 0 then p else n)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `stCur` on `covState`. -/
@[simp] theorem eval₁_stCur_covState (base step : Fun₁) (p n : ℕ) :
    eval₁ stCur (eval₂ (covState base step) p n) = n + 1 := by
  simp only [stCur, eval₁_comp₁, eval₁, eval₁_stCnt_covState]

/-- Standard-model evaluation of `stTag` on `covState`. -/
@[simp] theorem eval₁_stTag_covState (base step : Fun₁) (p n : ℕ) :
    eval₁ stTag (eval₂ (covState base step) p n) = eval₁ fst (n + 1) := by
  simp only [stTag, eval₁_comp₁, eval₁_stCur_covState]

/-- Standard-model evaluation of `stPay` on `covState`. -/
@[simp] theorem eval₁_stPay_covState (base step : Fun₁) (p n : ℕ) :
    eval₁ stPay (eval₂ (covState base step) p n) = eval₁ snd (n + 1) := by
  simp only [stPay, eval₁_comp₁, eval₁_stCur_covState]

/-- Standard-model evaluation of `covLookup` on `covState` when the queried index is `≤ n`. -/
theorem eval₁_covLookup_covState (base step idx : Fun₁) (p n : ℕ)
    (hLe : eval₁ idx (eval₂ (covState base step) p n) ≤ n) :
    eval₁ (covLookup idx) (eval₂ (covState base step) p n) =
      eval₂ (cov base step) p (eval₁ idx (eval₂ (covState base step) p n)) := by
  let k := eval₁ idx (eval₂ (covState base step) p n)
  have h := bra_sound (cov_lookup_imp base step (.var 0) (.var 1) (.var 2))
    (fun m ↦ if m = 0 then p else if m = 1 then n else k)
  simp only [evalFormula_imp, evalFormula_eq, evalTerm_O, evalTerm_var, evalTerm_ap₁,
    evalTerm_ap₂, eval₂_sub, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at h
  have hsub : k - n = 0 := Nat.sub_eq_zero_of_le hLe
  have hEq := h hsub
  simp only [covLookup, eval₁_comp₁, eval₁, eval₂_sub, eval₁_stCnt_covState]
  exact hEq

end Papers.arxiv_2606_01898
