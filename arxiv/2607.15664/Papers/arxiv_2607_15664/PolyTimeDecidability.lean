module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Papers.arxiv_2607_15664.ClassicalComplexity
public import Papers.arxiv_2607_15664.Decidability

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Decidability of $\mathbf{W}$

Formalization of the second half of Section 8 (`sec:7`, Algorithm `alg:WR` and Theorem
`th:W:p:decidability`, together with Turing-machine decidability `th:W:decidability`) of
Gorbunov and Rybakov, *Semantics for the minimal well-determined logic*
(`arXiv:2607.15664`, CC0 1.0):

- Bottom-up postfix dynamic programming (`alg:WR`) over the prefix-free unary token encoding
  `encodeWFormula` (`WFormula ℕ → List Bool`), proving `computableInPolyTime_isWTautology`,
  `tm2Computable_isWTautology`, and `inP_logicW : InP encodeWFormula (logicW (α := ℕ))`.

## Main declarations

- `Papers.arxiv_2607_15664.computableInPolyTime_isWTautology`
- `Papers.arxiv_2607_15664.tm2Computable_isWTautology`
- `Papers.arxiv_2607_15664.inP_logicW`
- `Papers.arxiv_2607_15664.inP_logicW_witness`

## Source correspondence

- `main-v9-eng-arXiv.tex` (`sec:7`, `th:W:decidability`,
  `alg:WR`, `th:W:p:decidability`): `computableInPolyTime_isWTautology`,
  `tm2Computable_isWTautology`, `inP_logicW`, `inP_logicW_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma wFormula_encode_id :
    ComputableInPolyTime encodeWFormula (id : List Bool → List Bool) encodeWFormula :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private abbrev eid := (id : List Bool → List Bool)
private abbrev encWI := encodeProdList eid unaryUnit
private abbrev encWII := encodeProdList encWI unaryUnit
private def tok (w : List Bool) (p : ℕ) : ℕ := nthUnaryToken w p
private def varsRange (w : List Bool) (i j : ℕ) : ℕ :=
  ((List.range (j + 1)).filter fun p ↦ decide (i ≤ p) && decide (2 ≤ tok w p)).length
private def opsRange (w : List Bool) (i j : ℕ) : ℕ :=
  ((List.range (j + 1)).filter fun p ↦ decide (i ≤ p) && decide (tok w p < 2)).length
private def subtreeStart (w : List Bool) (j : ℕ) : ℕ :=
  ((List.range (j + 1)).filter fun k ↦ (List.range (j + 1)).any fun i ↦
    decide (k < i) && decide (varsRange w i j = opsRange w i j + 1)).length
private def leftRoot (w : List Bool) (j : ℕ) : ℕ := subtreeStart w (j - 1) - 1
private def isElemRoot (w : List Bool) (r k : ℕ) : Bool :=
  decide (subtreeStart w r ≤ k) && decide (k ≤ r) && !(decide (tok w k = 0)) &&
    ((List.range (r + 1)).all fun u ↦
      !(decide (k < u)) || !(decide (subtreeStart w u ≤ k)) || decide (tok w u = 0))
private def subtreeEq (w : List Bool) (k₁ k₂ : ℕ) : Bool :=
  let l₁ := subtreeStart w k₁; let l₂ := subtreeStart w k₂
  decide (k₁ - l₁ = k₂ - l₂) &&
    (List.range (k₁ - l₁ + 1)).all fun d ↦ decide (tok w (l₁ + d) = tok w (l₂ + d))
private def dpBit (w : List Bool) (r : ℕ) (wt : List Bool) : Bool :=
  if 2 ≤ tok w r then false
  else if tok w r = 0 then wt.getD (leftRoot w r) false && wt.getD (r - 1) false
  else (List.range (r + 1)).all fun k ↦ !(isElemRoot w (r - 1) k) || wt.getD k false ||
    (List.range (r + 1)).any fun k' ↦ isElemRoot w (leftRoot w r) k' && subtreeEq w k k'
private def dpStep (q : (List Bool × ℕ) × List Bool) : List Bool :=
  q.2.set q.1.2 (dpBit q.1.1 q.1.2 q.2)
private def decideLogicWBitstring (w : List Bool) : Bool :=
  (iterUnary dpStep (fun w ↦ List.replicate (falseBefore w w.length) false) w
    (falseBefore w w.length)).getD (falseBefore w w.length - 1) false

private lemma computableInPolyTime_tokRange (pred : ℕ → Bool)
    (hpred : ComputableInPolyTime unaryUnit encodeBool pred) :
    ComputableInPolyTime encWII unaryUnit (fun x ↦ ((List.range (x.2 + 1)).filter
      fun p ↦ decide (x.1.2 ≤ p) && pred (tok x.1.1 p)).length) := by
  let encP := encodeProdList encWII unaryUnit
  have hw : ComputableInPolyTime encP eid (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hi : ComputableInPolyTime encP unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hp : ComputableInPolyTime encP unaryUnit (fun q ↦ q.2) := psnd
  exact (padd (ea := encWII) psnd (pconst 1)).count_lt
    ((ple hi hp).and (((hw.prodMk hp).comp computableInPolyTime_nthUnaryToken).comp hpred))
private lemma computableInPolyTime_varsRange :
    ComputableInPolyTime encWII unaryUnit (fun x ↦ varsRange x.1.1 x.1.2 x.2) :=
  computableInPolyTime_tokRange (fun t ↦ decide (2 ≤ t))
    (((pconst 2).prodMk (computableInPolyTime_id unaryUnit)).comp computableInPolyTime_le_unary)
private lemma computableInPolyTime_opsRange :
    ComputableInPolyTime encWII unaryUnit (fun x ↦ opsRange x.1.1 x.1.2 x.2) :=
  computableInPolyTime_tokRange (fun t ↦ decide (t < 2))
    (((computableInPolyTime_id unaryUnit).prodMk (pconst 2)).comp computableInPolyTime_lt_unary)
private lemma computableInPolyTime_subtreeStart :
    ComputableInPolyTime encWI unaryUnit (fun x ↦ subtreeStart x.1 x.2) := by
  let encWJKI := encodeProdList encWII unaryUnit
  have hw : ComputableInPolyTime encWJKI eid (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hj : ComputableInPolyTime encWJKI unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hk : ComputableInPolyTime encWJKI unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hwij := (hw.prodMk psnd).prodMk hj
  exact (padd (ea := encWI) psnd (pconst 1)).count_lt
    ((padd (ea := encWII) (pfst.comp psnd) (pconst 1)).exists_lt
      ((plt hk psnd).and (peq (hwij.comp computableInPolyTime_varsRange)
        (padd (hwij.comp computableInPolyTime_opsRange) (pconst 1)))))
private lemma computableInPolyTime_leftRoot :
    ComputableInPolyTime encWI unaryUnit (fun x ↦ leftRoot x.1 x.2) :=
  psub ((pfst.prodMk (psub psnd (pconst 1))).comp computableInPolyTime_subtreeStart) (pconst 1)
private lemma computableInPolyTime_isElemRoot :
    ComputableInPolyTime encWII encodeBool (fun x ↦ isElemRoot x.1.1 x.1.2 x.2) := by
  let encQ := encodeProdList encWII unaryUnit
  have h1 := ple (ea := encWII) (pfst.comp computableInPolyTime_subtreeStart) psnd
  have h2 := ple (ea := encWII) psnd (pfst.comp psnd)
  have h3 := (peq (ea := encWII)
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_nthUnaryToken) (pconst 0)).not
  have hw : ComputableInPolyTime encQ eid (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hk : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  exact ((h1.and h2).and h3).and ((padd (ea := encWII) (pfst.comp psnd) (pconst 1)).forall_lt
    ((((plt hk psnd).not).or ((ple ((hw.prodMk psnd).comp
      computableInPolyTime_subtreeStart) hk).not)).or
      (peq ((hw.prodMk psnd).comp computableInPolyTime_nthUnaryToken) (pconst 0))))
private lemma computableInPolyTime_subtreeEq :
    ComputableInPolyTime encWII encodeBool (fun x ↦ subtreeEq x.1.1 x.1.2 x.2) := by
  let encQ := encodeProdList encWII unaryUnit
  have hl₁ := (pfst (ea := encWI) (eb := unaryUnit)).comp computableInPolyTime_subtreeStart
  have hl₂ := (((pfst (ea := encWI) (eb := unaryUnit)).comp pfst).prodMk psnd).comp
    computableInPolyTime_subtreeStart
  have hlen₁ := psub (pfst.comp psnd) hl₁
  have hhw : ComputableInPolyTime encQ eid (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  exact (peq hlen₁ (psub psnd hl₂)).and ((padd hlen₁ (pconst 1)).forall_lt
    (peq ((hhw.prodMk (padd (pfst.comp hl₁) psnd)).comp computableInPolyTime_nthUnaryToken)
      ((hhw.prodMk (padd (pfst.comp hl₂) psnd)).comp computableInPolyTime_nthUnaryToken)))
private lemma computableInPolyTime_dpStep :
    ComputableInPolyTime (encodeProdList encWI eid) eid dpStep := by
  let encStep := encodeProdList encWI eid
  let encK := encodeProdList encStep unaryUnit; let encKK' := encodeProdList encK unaryUnit
  have hwr : ComputableInPolyTime encStep encWI (fun q ↦ q.1) := pfst
  have hw : ComputableInPolyTime encStep eid (fun q ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hwt : ComputableInPolyTime encStep eid (fun q ↦ q.2) := psnd
  have htok := hwr.comp computableInPolyTime_nthUnaryToken
  have hlr := hwr.comp computableInPolyTime_leftRoot
  have hkw : ComputableInPolyTime encK eid (fun q ↦ q.1.1.1) := pfst.comp hw
  have hkr : ComputableInPolyTime encK unaryUnit (fun q ↦ q.1.1.2) := pfst.comp hr
  have hkwt : ComputableInPolyTime encK eid (fun q ↦ q.1.2) := pfst.comp hwt
  have hk : ComputableInPolyTime encK unaryUnit (fun q ↦ q.2) := psnd
  have hkkw : ComputableInPolyTime encKK' eid (fun q ↦ q.1.1.1.1) := pfst.comp hkw
  have hkklr : ComputableInPolyTime encKK' unaryUnit (fun q ↦ leftRoot q.1.1.1.1 q.1.1.1.2) :=
    (pfst.comp pfst).comp hlr
  have hany := (padd hkr (pconst 1)).exists_lt
    ((((hkkw.prodMk hkklr).prodMk psnd).comp computableInPolyTime_isElemRoot).and
      (((hkkw.prodMk (pfst.comp hk)).prodMk psnd).comp computableInPolyTime_subtreeEq))
  have himpBranch := (padd hr (pconst 1)).forall_lt
    (((((hkw.prodMk (psub hkr (pconst 1))).prodMk hk).comp
      computableInPolyTime_isElemRoot).not.or (pgetD hkwt hk)).or hany)
  have hbit : ComputableInPolyTime encStep encodeBool (fun q ↦ dpBit q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (ple (pconst 2) htok) (pconst false)
      (ComputableInPolyTime.ite (peq htok (pconst 0))
        ((pgetD hwt hlr).and (pgetD hwt (psub hr (pconst 1)))) himpBranch)).of_eq fun q ↦ by
      dsimp only [dpBit, tok, Function.comp_apply]; simp only [decide_eq_true_eq]; rfl
  exact ((hwt.prodMk hr).prodMk hbit).comp computableInPolyTime_list_set
private lemma computableInPolyTime_decideLogicWBitstring :
    ComputableInPolyTime eid encodeBool decideLogicWBitstring := by
  let init : List Bool → List Bool := fun w ↦ List.replicate (falseBefore w w.length) false
  have hbound : ComputableInPolyTime eid unaryUnit (fun w ↦ falseBefore w w.length) :=
    ((computableInPolyTime_id eid).prodMk (computableInPolyTime_length eid)).comp
      computableInPolyTime_falseBefore
  have hinit := (hbound.prodMk (pconst (ea := eid) false)).comp computableInPolyTime_list_replicate
  have hlen : ∀ (w : List Bool) (j : ℕ), j ≤ falseBefore w w.length →
      (iterUnary dpStep init w j).length ≤ Polynomial.X.eval w.length := fun w j _ ↦ by
    have hstepLen : ∀ k, (iterUnary dpStep init w k).length = falseBefore w w.length := fun k ↦ by
      induction k with | zero => simp [init] | succ k ih => rw [iterUnary_succ, dpStep,
        List.length_set, ih]
    rw [hstepLen j, Polynomial.eval_X, falseBefore_def]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  exact ((hbound.iterate_unary hinit computableInPolyTime_dpStep Polynomial.X hlen).prodMk
    (psub hbound (pconst 1))).comp computableInPolyTime_list_getD

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma count_range_ge_pred (p : ℕ → Bool) (i r : ℕ) (hir : i ≤ r + 1) :
    ((List.range (r + 1)).filter fun q ↦ decide (i ≤ q) && p q).length =
      ((List.range (r + 1 - i)).filter fun d ↦ p (i + d)).length := by
  conv_lhs => rw [show r + 1 = i + (r + 1 - i) by omega]
  rw [list_range_add, List.filter_append, List.length_append]
  have hpre : ((List.range i).filter fun q ↦ decide (i ≤ q) && p q).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    exact fun q hq ↦ by simp [show ¬ (i ≤ q) by have := List.mem_range.mp hq; omega]
  have hpost : (((List.range (r + 1 - i)).map (i + ·)).filter
      fun q ↦ decide (i ≤ q) && p q).length =
      ((List.range (r + 1 - i)).filter fun d ↦ p (i + d)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun d _ ↦ by simp
  omega

private lemma count_list_eq_range_filter (ts : List ℕ) (p : ℕ → Bool) :
    (ts.filter p).length = ((List.range ts.length).filter fun d ↦ p (ts.getD d 0)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    conv_rhs =>
      rw [List.length_cons, Nat.add_comm, list_range_add 1 ts.length, List.filter_append,
        List.length_append]
    have h0 : ((List.range 1).filter fun d ↦ p ((t :: ts).getD d 0)).length =
        ([t].filter p).length := by
      rw [List.range_one, List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil,
        List.getD_cons_zero]
      cases p t <;> rfl
    have htail : (((List.range ts.length).map (1 + ·)).filter
        fun d ↦ p ((t :: ts).getD d 0)).length =
        ((List.range ts.length).filter fun d ↦ p (ts.getD d 0)).length := by
      rw [List.filter_map, List.length_map]; congr 1
      exact List.filter_congr fun d _ ↦ by simp [Nat.add_comm]
    rw [h0, htail, ← ih]
    cases hpt : p t <;> simp [hpt]; omega

private def varsCount (ts : List ℕ) : ℕ := (ts.filter fun t ↦ decide (2 ≤ t)).length
private def opsCount (ts : List ℕ) : ℕ := (ts.filter fun t ↦ decide (t < 2)).length

private lemma varsCount_append (ts₁ ts₂ : List ℕ) :
    varsCount (ts₁ ++ ts₂) = varsCount ts₁ + varsCount ts₂ := by
  simp [varsCount, List.filter_append]
private lemma opsCount_append (ts₁ ts₂ : List ℕ) :
    opsCount (ts₁ ++ ts₂) = opsCount ts₁ + opsCount ts₂ := by
  simp [opsCount, List.filter_append]
private lemma varsCount_wFormulaTokens (ψ : WFormula ℕ) :
    varsCount (wFormulaTokens ψ) = opsCount (wFormulaTokens ψ) + 1 := by
  induction ψ with
  | var a => simp [varsCount, opsCount]
  | and α β ihα ihβ =>
    rw [wFormulaTokens_and, varsCount_append, varsCount_append, opsCount_append, opsCount_append]
    have hcV : varsCount [0] = 0 := rfl; have hcO : opsCount [0] = 1 := rfl; omega
  | imp α β ihα ihβ =>
    rw [wFormulaTokens_imp, varsCount_append, varsCount_append, opsCount_append, opsCount_append]
    have hcV : varsCount [1] = 0 := rfl; have hcO : opsCount [1] = 1 := rfl; omega

private lemma varsCount_drop_le_opsCount_bin {α β : WFormula ℕ} {c : ℕ} (hc : c < 2)
    (ihα : ∀ k, 0 < k → k < α.size →
      varsCount ((wFormulaTokens α).drop k) ≤ opsCount ((wFormulaTokens α).drop k))
    (ihβ : ∀ k, 0 < k → k < β.size →
      varsCount ((wFormulaTokens β).drop k) ≤ opsCount ((wFormulaTokens β).drop k))
    {k : ℕ} (hk0 : 0 < k) (hklt : k < α.size + β.size + 1) :
    varsCount ((wFormulaTokens α ++ wFormulaTokens β ++ [c]).drop k) ≤
      opsCount ((wFormulaTokens α ++ wFormulaTokens β ++ [c]).drop k) := by
  have hcV : varsCount [c] = 0 := by simp [varsCount, show ¬ (2 ≤ c) by omega]
  have hcO : opsCount [c] = 1 := by
    dsimp only [opsCount]; rw [List.filter_cons, decide_eq_true hc]; rfl
  rw [List.append_assoc, List.drop_append, wFormulaTokens_length_eq_size]
  by_cases hkα : k < α.size
  · rw [Nat.sub_eq_zero_of_le hkα.le, List.drop_zero, varsCount_append, varsCount_append,
      opsCount_append, opsCount_append, hcV, hcO, varsCount_wFormulaTokens β]
    have hα := ihα k hk0 hkα; omega
  · rw [List.drop_eq_nil_of_le (by rw [wFormulaTokens_length_eq_size]; omega), List.nil_append,
      List.drop_append, wFormulaTokens_length_eq_size]
    by_cases hkeq : k = α.size
    · subst hkeq; rw [Nat.sub_self, List.drop_zero]
      simp [varsCount_append, opsCount_append, hcV, hcO, varsCount_wFormulaTokens β]
    · by_cases hkβlt : k - α.size < β.size
      · rw [Nat.sub_eq_zero_of_le hkβlt.le, List.drop_zero, varsCount_append, opsCount_append,
          hcV, hcO]; have hβ := ihβ (k - α.size) (by omega) hkβlt; omega
      · rw [show k - α.size = β.size by omega,
          List.drop_eq_nil_of_le (by rw [wFormulaTokens_length_eq_size])]; simp [hcV, hcO]

private lemma varsCount_drop_le_opsCount (ψ : WFormula ℕ) :
    ∀ k, 0 < k → k < ψ.size →
      varsCount ((wFormulaTokens ψ).drop k) ≤ opsCount ((wFormulaTokens ψ).drop k) := by
  induction ψ with
  | var a => intro k hk0 hklt; simp only [WFormula.size_var] at hklt; omega
  | and α β ihα ihβ =>
    intro k hk0 hklt; rw [wFormulaTokens_and]
    exact varsCount_drop_le_opsCount_bin (by omega) ihα ihβ hk0 hklt
  | imp α β ihα ihβ =>
    intro k hk0 hklt; rw [wFormulaTokens_imp]
    exact varsCount_drop_le_opsCount_bin (by omega) ihα ihβ hk0 hklt

private def postfixNodes (base : ℕ) : WFormula ℕ → List (WFormula ℕ × ℕ × ℕ)
  | .var a => [(.var a, base, base)]
  | .and ψ χ => postfixNodes base ψ ++ postfixNodes (base + ψ.size) χ ++
      [(ψ.and χ, base, base + ψ.size + χ.size)]
  | .imp ψ χ => postfixNodes base ψ ++ postfixNodes (base + ψ.size) χ ++
      [(ψ.imp χ, base, base + ψ.size + χ.size)]
private lemma postfixNodes_length (base : ℕ) (φ : WFormula ℕ) :
    (postfixNodes base φ).length = φ.size := by
  induction φ generalizing base with
  | var _ => rfl
  | and ψ χ ihψ ihχ | imp ψ χ ihψ ihχ => simp [postfixNodes, ihψ, ihχ, Nat.add_assoc]
private def pnode (base : ℕ) (φ : WFormula ℕ) (i : ℕ) : WFormula ℕ × ℕ × ℕ :=
  (postfixNodes base φ).getD i (.var 0, 0, 0)
private lemma pnode_last (base : ℕ) (φ : WFormula ℕ) :
    pnode base φ (φ.size - 1) = (φ, base, base + φ.size - 1) := by
  have hbin : ∀ {ψ χ φ₀ : WFormula ℕ}, φ₀.size = ψ.size + χ.size + 1 →
      postfixNodes base φ₀ = postfixNodes base ψ ++ postfixNodes (base + ψ.size) χ ++
        [(φ₀, base, base + ψ.size + χ.size)] →
      pnode base φ₀ (φ₀.size - 1) = (φ₀, base, base + φ₀.size - 1) := by
    intro ψ χ φ₀ hsz hpost
    have hlen : (postfixNodes base ψ ++ postfixNodes (base + ψ.size) χ).length =
        ψ.size + χ.size := by simp [postfixNodes_length]
    rw [pnode, List.getD_eq_getElem?_getD, hsz, Nat.add_sub_cancel, hpost,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some, Prod.mk.injEq, true_and]; omega
  cases φ with | var a => rfl | and ψ χ => exact hbin rfl rfl | imp ψ χ => exact hbin rfl rfl

private def PNodeInv (φ : WFormula ℕ) : Prop :=
  ∀ base i, i < φ.size →
    let n := pnode base φ i
    n.2.2 = base + i ∧ base ≤ n.2.1 ∧ n.2.1 ≤ base + i ∧ n.2.1 + n.1.size = base + i + 1 ∧
      ((postfixNodes base φ).drop (n.2.1 - base)).take n.1.size = postfixNodes n.2.1 n.1 ∧
      ((wFormulaTokens φ).drop (n.2.1 - base)).take n.1.size = wFormulaTokens n.1

private lemma pnode_bin_step {ψ χ φ : WFormula ℕ} {c : ℕ}
    (hφ_size : φ.size = ψ.size + χ.size + 1)
    (hφ_tok : wFormulaTokens φ = wFormulaTokens ψ ++ wFormulaTokens χ ++ [c])
    (hφ_post : ∀ b, postfixNodes b φ =
      postfixNodes b ψ ++ postfixNodes (b + ψ.size) χ ++ [(φ, b, b + ψ.size + χ.size)])
    (ihψ : PNodeInv ψ) (ihχ : PNodeInv χ) : PNodeInv φ := by
  intro base i hi
  have hlen12 : (postfixNodes base ψ ++ postfixNodes (base + ψ.size) χ).length =
      ψ.size + χ.size := by simp [postfixNodes_length]
  by_cases hi1 : i < ψ.size
  · have hget : pnode base φ i = pnode base ψ i := by
      rw [pnode, pnode, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hφ_post base,
        List.getElem?_append_left (by rw [hlen12]; omega),
        List.getElem?_append_left (by rw [postfixNodes_length]; exact hi1)]
    have hψ := ihψ base i hi1; dsimp only at hψ ⊢; rw [hget]
    exact ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1,
      by rw [hφ_post base, List.append_assoc,
          List.drop_append_of_le_length (by rw [postfixNodes_length]; omega),
          List.take_append_of_le_length (by simp [postfixNodes_length]; omega)]; exact hψ.2.2.2.2.1,
      by rw [hφ_tok, List.append_assoc,
          List.drop_append_of_le_length (by rw [wFormulaTokens_length_eq_size]; omega),
          List.take_append_of_le_length (by simp [wFormulaTokens_length_eq_size]; omega)]
         exact hψ.2.2.2.2.2⟩
  · by_cases hi2 : i < ψ.size + χ.size
    · have hi' : i - ψ.size < χ.size := by omega
      have hget : pnode base φ i = pnode (base + ψ.size) χ (i - ψ.size) := by
        rw [pnode, pnode, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hφ_post base,
          List.getElem?_append_left (by rw [hlen12]; exact hi2),
          List.getElem?_append_right (by rw [postfixNodes_length]; omega), postfixNodes_length]
      have hχ := ihχ (base + ψ.size) (i - ψ.size) hi'; dsimp only at hχ ⊢; rw [hget]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hφ_post base, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (by rw [postfixNodes_length]; omega), List.nil_append,
          postfixNodes_length, show (pnode (base + ψ.size) χ (i - ψ.size)).2.1 - base - ψ.size =
            (pnode (base + ψ.size) χ (i - ψ.size)).2.1 - (base + ψ.size) by omega,
          List.drop_append_of_le_length (by rw [postfixNodes_length]; omega),
          List.take_append_of_le_length (by simp [postfixNodes_length]; omega)]
        exact hχ.2.2.2.2.1
      · rw [hφ_tok, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (by rw [wFormulaTokens_length_eq_size]; omega), List.nil_append,
          wFormulaTokens_length_eq_size,
          show (pnode (base + ψ.size) χ (i - ψ.size)).2.1 - base - ψ.size =
            (pnode (base + ψ.size) χ (i - ψ.size)).2.1 - (base + ψ.size) by omega,
          List.drop_append_of_le_length (by rw [wFormulaTokens_length_eq_size]; omega),
          List.take_append_of_le_length (by simp [wFormulaTokens_length_eq_size]; omega)]
        exact hχ.2.2.2.2.2
    · obtain rfl : i = ψ.size + χ.size := by omega
      have hget : pnode base φ (ψ.size + χ.size) = (φ, base, base + ψ.size + χ.size) := by
        rw [pnode, List.getD_eq_getElem?_getD, hφ_post base,
          List.getElem?_append_right (by rw [hlen12]), hlen12, Nat.sub_self]; rfl
      dsimp only; rw [hget]
      refine ⟨by dsimp only; omega, le_rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
      · rw [Nat.sub_self, List.drop_zero, ← postfixNodes_length base φ, List.take_length]
      · rw [Nat.sub_self, List.drop_zero, ← wFormulaTokens_length_eq_size φ, List.take_length]

private lemma pnode_spec (φ : WFormula ℕ) : PNodeInv φ := by
  induction φ with
  | var a =>
    intro base i hi
    have hieq : i = 0 := by simp only [WFormula.size_var] at hi; omega
    subst hieq; simp [pnode, postfixNodes]
  | and ψ χ ihψ ihχ => exact pnode_bin_step rfl (wFormulaTokens_and ψ χ) (fun _ ↦ rfl) ihψ ihχ
  | imp ψ χ ihψ ihχ => exact pnode_bin_step rfl (wFormulaTokens_imp ψ χ) (fun _ ↦ rfl) ihψ ihχ

private lemma pnode_sub (φ : WFormula ℕ) {r u : ℕ} (hr : r < φ.size)
    (hlu : (pnode 0 φ r).2.1 ≤ u) (hur : u ≤ r) :
    pnode 0 φ u = pnode (pnode 0 φ r).2.1 (pnode 0 φ r).1 (u - (pnode 0 φ r).2.1) := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs
  have hu_lt : u - (pnode 0 φ r).2.1 < (pnode 0 φ r).1.size := by omega
  have htake := congrArg (fun xs ↦ xs.getD (u - (pnode 0 φ r).2.1) (.var 0, 0, 0)) hs.2.2.2.2.1
  rwa [Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu_lt,
    List.getElem?_drop, show (pnode 0 φ r).2.1 + (u - (pnode 0 φ r).2.1) = u by omega,
    ← List.getD_eq_getElem?_getD] at htake

private lemma wFormulaTokens_sub_getD (φ : WFormula ℕ) {r d : ℕ} (hr : r < φ.size)
    (hd : d < (pnode 0 φ r).1.size) :
    (wFormulaTokens φ).getD ((pnode 0 φ r).2.1 + d) 0 =
      (wFormulaTokens (pnode 0 φ r).1).getD d 0 := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs
  have htake := congrArg (fun xs ↦ xs.getD d 0) hs.2.2.2.2.2
  rwa [Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hd,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD] at htake

private lemma tok_encodeWFormula_sub (φ : WFormula ℕ) {r : ℕ} (hr : r < φ.size) :
    tok (encodeWFormula φ) r = match (pnode 0 φ r).1 with
      | .var a => a + 2 | .and _ _ => 0 | .imp _ _ => 1 := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs
  have hget := wFormulaTokens_sub_getD φ hr (d := r - (pnode 0 φ r).2.1) (by omega)
  rw [show (pnode 0 φ r).2.1 + (r - (pnode 0 φ r).2.1) = r by omega] at hget
  rw [tok, nthUnaryToken_encodeWFormula, hget, show r - (pnode 0 φ r).2.1 =
    (pnode 0 φ r).1.size - 1 by omega]
  have hbin : ∀ {α β : WFormula ℕ} {c : ℕ},
      (wFormulaTokens α ++ wFormulaTokens β ++ [c]).getD (α.size + β.size) 0 = c := by
    intro α β c; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      List.length_append, wFormulaTokens_length_eq_size, wFormulaTokens_length_eq_size,
      Nat.sub_self]; rfl
  cases (pnode 0 φ r).1 with | var a => rfl | and α β => exact hbin | imp α β => exact hbin

private lemma rangeCount_encodeWFormula (φ : WFormula ℕ) (pred : ℕ → Bool) {r i : ℕ}
    (hr : r < φ.size) (hi₁ : (pnode 0 φ r).2.1 ≤ i) (hi₂ : i ≤ r) :
    ((List.range (r + 1)).filter
        fun p ↦ decide (i ≤ p) && pred (tok (encodeWFormula φ) p)).length =
      (((wFormulaTokens (pnode 0 φ r).1).drop (i - (pnode 0 φ r).2.1)).filter pred).length := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs
  rw [count_range_ge_pred _ i r (by omega),
    count_list_eq_range_filter ((wFormulaTokens (pnode 0 φ r).1).drop (i - (pnode 0 φ r).2.1)),
    show ((wFormulaTokens (pnode 0 φ r).1).drop (i - (pnode 0 φ r).2.1)).length = r + 1 - i by
      rw [List.length_drop, wFormulaTokens_length_eq_size]; omega]
  congr 1; refine List.filter_congr fun d hd ↦ ?_
  have hdlt := List.mem_range.mp hd
  have htok := wFormulaTokens_sub_getD φ hr (d := (i - (pnode 0 φ r).2.1) + d) (by omega)
  rw [show (pnode 0 φ r).2.1 + ((i - (pnode 0 φ r).2.1) + d) = i + d by omega] at htok
  rw [tok, nthUnaryToken_encodeWFormula, htok, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma subtreeStart_encodeWFormula (φ : WFormula ℕ) {r : ℕ} (hr : r < φ.size) :
    subtreeStart (encodeWFormula φ) r = (pnode 0 φ r).2.1 := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs; rw [subtreeStart]
  have heq : (List.range (r + 1)).filter (fun k ↦ (List.range (r + 1)).any fun i ↦
      decide (k < i) && decide (varsRange (encodeWFormula φ) i r =
        opsRange (encodeWFormula φ) i r + 1)) =
      (List.range (r + 1)).filter (fun k ↦ decide (k < (pnode 0 φ r).2.1)) := by
    refine List.filter_congr fun k _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi_lt, hki, hbal⟩
      have hil : i ≤ (pnode 0 φ r).2.1 := by
        by_contra hgt
        have hv := rangeCount_encodeWFormula φ (fun t ↦ decide (2 ≤ t)) (r := r) (i := i)
          hr (by omega) (by omega)
        have ho := rangeCount_encodeWFormula φ (fun t ↦ decide (t < 2)) (r := r) (i := i)
          hr (by omega) (by omega)
        change varsRange (encodeWFormula φ) i r = varsCount _ at hv
        change opsRange (encodeWFormula φ) i r = opsCount _ at ho
        rw [hv, ho] at hbal
        have hle := varsCount_drop_le_opsCount (pnode 0 φ r).1 (i - (pnode 0 φ r).2.1)
          (by omega) (by omega)
        omega
      omega
    · intro hkl; refine ⟨(pnode 0 φ r).2.1, by omega, hkl, ?_⟩
      have hv := rangeCount_encodeWFormula φ (fun t ↦ decide (2 ≤ t)) (r := r)
        (i := (pnode 0 φ r).2.1) hr le_rfl (by omega)
      have ho := rangeCount_encodeWFormula φ (fun t ↦ decide (t < 2)) (r := r)
        (i := (pnode 0 φ r).2.1) hr le_rfl (by omega)
      change varsRange (encodeWFormula φ) (pnode 0 φ r).2.1 r = varsCount _ at hv
      change opsRange (encodeWFormula φ) (pnode 0 φ r).2.1 r = opsCount _ at ho
      rw [hv, ho, Nat.sub_self, List.drop_zero]; exact varsCount_wFormulaTokens (pnode 0 φ r).1
  rw [heq, show r + 1 = (pnode 0 φ r).2.1 + (r + 1 - (pnode 0 φ r).2.1) by omega,
    list_range_add, List.filter_append,
    List.filter_eq_self.mpr (fun k hk ↦ by simp [List.mem_range.mp hk]),
    List.filter_eq_nil_iff.mpr (fun k hk ↦ by rcases List.mem_map.mp hk with ⟨_, _, rfl⟩; simp),
    List.append_nil, List.length_range]

private lemma leftRoot_rightRoot_encodeWFormula_bin (φ : WFormula ℕ) {r : ℕ} (hr : r < φ.size)
    {α β : WFormula ℕ} (hsub : (pnode 0 φ r).1 = α.and β ∨ (pnode 0 φ r).1 = α.imp β) :
    let l := (pnode 0 φ r).2.1
    0 < r ∧ r - 1 < φ.size ∧ pnode 0 φ (r - 1) = (β, l + α.size, r - 1) ∧
      leftRoot (encodeWFormula φ) r = l + α.size - 1 ∧ l + α.size - 1 < r - 1 ∧
      pnode 0 φ (l + α.size - 1) = (α, l, l + α.size - 1) := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs ⊢; set l := (pnode 0 φ r).2.1
  have hsub_size : (pnode 0 φ r).1.size = α.size + β.size + 1 := by
    rcases hsub with h | h <;> rw [h] <;> rfl
  have hα_pos := α.size_pos; have hβ_pos := β.size_pos
  have hbin : postfixNodes l (pnode 0 φ r).1 = postfixNodes l α ++
      postfixNodes (l + α.size) β ++ [((pnode 0 φ r).1, l, l + α.size + β.size)] := by
    rcases hsub with h | h <;> (rw [h]; rfl)
  have hright : pnode 0 φ (r - 1) = (β, l + α.size, r - 1) := by
    rw [pnode_sub φ hr (by omega) (by omega), pnode, List.getD_eq_getElem?_getD, hbin]
    have hlen1 : (postfixNodes l α).length = α.size := postfixNodes_length _ _
    have hlen2 : (postfixNodes (l + α.size) β).length = β.size := postfixNodes_length _ _
    rw [show r - 1 - l = α.size + (β.size - 1) by omega,
      List.getElem?_append_left (by simp [hlen1, hlen2]; omega),
      List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left]
    have hlast := pnode_last (l + α.size) β; rw [pnode, List.getD_eq_getElem?_getD] at hlast
    rw [hlast]; ext <;> simp; omega
  have hleftRoot : leftRoot (encodeWFormula φ) r = l + α.size - 1 := by
    rw [leftRoot, subtreeStart_encodeWFormula φ (by omega), hright]
  have hleft : pnode 0 φ (l + α.size - 1) = (α, l, l + α.size - 1) := by
    rw [pnode_sub φ hr (by omega) (by omega), pnode, List.getD_eq_getElem?_getD, hbin]
    have hlen1 : (postfixNodes l α).length = α.size := postfixNodes_length _ _
    rw [show l + α.size - 1 - l = α.size - 1 by omega,
      List.getElem?_append_left (by simp [hlen1]; omega),
      List.getElem?_append_left (by rw [hlen1]; exact Nat.sub_lt hα_pos zero_lt_one)]
    have hlast := pnode_last l α; rw [pnode, List.getD_eq_getElem?_getD] at hlast; exact hlast
  exact ⟨by omega, by omega, hright, hleftRoot, by omega, hleft⟩

private lemma isElemRoot_encodeWFormula_leaf (φ : WFormula ℕ) {r k : ℕ} (hr : r < φ.size)
    (hnotAnd : ∀ α β : WFormula ℕ, (pnode 0 φ r).1 ≠ α.and β) :
    isElemRoot (encodeWFormula φ) r k = true ↔ k = r := by
  have hs := pnode_spec φ 0 r hr; dsimp only at hs
  have htokr : tok (encodeWFormula φ) r ≠ 0 := by
    rw [tok_encodeWFormula_sub φ hr]
    cases hsub : (pnode 0 φ r).1 with
    | var a => simp | and α β => exact False.elim (hnotAnd α β hsub) | imp α β => simp
  rw [isElemRoot, subtreeStart_encodeWFormula φ hr]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨hlk, hkr⟩, _⟩, hall⟩; by_contra hne
    rcases hall r (Nat.lt_succ_self r) with (hnotlt | hnotle) | hzero
    · exact hnotlt (lt_of_le_of_ne hkr hne)
    · rw [subtreeStart_encodeWFormula φ hr] at hnotle; exact hnotle hlk
    · exact htokr hzero
  · rintro rfl; exact ⟨⟨⟨by omega, le_rfl⟩, htokr⟩, fun u _ ↦ Or.inl (Or.inl (by omega))⟩

private lemma isElemRoot_encodeWFormula_and (φ : WFormula ℕ) {r k : ℕ} (hr : r < φ.size)
    {α β : WFormula ℕ} (hand : (pnode 0 φ r).1 = α.and β) :
    isElemRoot (encodeWFormula φ) r k = true ↔
      isElemRoot (encodeWFormula φ) (leftRoot (encodeWFormula φ) r) k = true ∨
        isElemRoot (encodeWFormula φ) (r - 1) k = true := by
  have hs := pnode_spec φ 0 r hr
  have hch := leftRoot_rightRoot_encodeWFormula_bin φ hr (Or.inl hand); dsimp only at hs hch
  set l := (pnode 0 φ r).2.1; set r₁ := l + α.size - 1; set r₂ := r - 1
  have hsub_size : (pnode 0 φ r).1.size = α.size + β.size + 1 := by rw [hand]; rfl
  have hα_pos := α.size_pos
  have hstart_r : subtreeStart (encodeWFormula φ) r = l := subtreeStart_encodeWFormula φ hr
  have hstart_r₁ : subtreeStart (encodeWFormula φ) r₁ = l := by
    rw [subtreeStart_encodeWFormula φ (by omega), hch.2.2.2.2.2]
  have hstart_r₂ : subtreeStart (encodeWFormula φ) r₂ = l + α.size := by
    rw [subtreeStart_encodeWFormula φ hch.2.1, hch.2.2.1]
  have htok_r : tok (encodeWFormula φ) r = 0 := by rw [tok_encodeWFormula_sub φ hr, hand]
  have hstart_right_sub : ∀ u, l + α.size ≤ u → u ≤ r₂ →
      l + α.size ≤ subtreeStart (encodeWFormula φ) u := fun u hu₁ hu₂ ↦ by
    rw [subtreeStart_encodeWFormula φ (by omega), pnode_sub φ hch.2.1]
    · rw [hch.2.2.1]; exact (pnode_spec β (l + α.size) (u - (l + α.size)) (by omega)).2.1
    · rw [hch.2.2.1]; exact hu₁
    · exact hu₂
  rw [hch.2.2.2.1]
  simp only [isElemRoot, hstart_r, hstart_r₁, hstart_r₂, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨hlk, hkr⟩, htokk⟩, hall⟩
    have hkne : k ≠ r := fun h ↦ htokk (h ▸ htok_r)
    by_cases hkr₁ : k ≤ r₁
    · exact Or.inl ⟨⟨⟨hlk, hkr₁⟩, htokk⟩, fun u hu ↦ hall u (by omega)⟩
    · exact Or.inr ⟨⟨⟨by omega, by omega⟩, htokk⟩, fun u hu ↦ hall u (by omega)⟩
  · rintro (⟨⟨⟨hlk, hkr₁⟩, htokk⟩, hall⟩ | ⟨⟨⟨hklα, hkr₂⟩, htokk⟩, hall⟩)
    · refine ⟨⟨⟨hlk, by omega⟩, htokk⟩, fun u hu ↦ ?_⟩
      by_cases hu1 : u < r₁ + 1; · exact hall u hu1
      · by_cases hur : u = r; · exact Or.inr (hur ▸ htok_r)
        · have hge := hstart_right_sub u (by omega) (by omega); exact Or.inl (Or.inr (by omega))
    · refine ⟨⟨⟨by omega, by omega⟩, htokk⟩, fun u hu ↦ ?_⟩
      by_cases hu2 : u < r₂ + 1
      · by_cases hku : k < u; · exact hall u hu2
        · exact Or.inl (Or.inl hku)
      · exact Or.inr (show u = r by omega ▸ htok_r)

private lemma isElemRoot_sound_complete (φ : WFormula ℕ) :
    ∀ (sub : WFormula ℕ) (r : ℕ), r < φ.size → (pnode 0 φ r).1 = sub →
      (∀ k, isElemRoot (encodeWFormula φ) r k = true → k ≤ r ∧ (pnode 0 φ k).1 ∈ sub.elemConj) ∧
      (∀ γ ∈ sub.elemConj, ∃ k ≤ r,
        isElemRoot (encodeWFormula φ) r k = true ∧ (pnode 0 φ k).1 = γ) := by
  have hleafCase : ∀ {sub : WFormula ℕ} {r : ℕ} (hr : r < φ.size),
      (pnode 0 φ r).1 = sub → sub.elemConj = {sub} → (∀ α β : WFormula ℕ, sub ≠ α.and β) →
      (∀ k, isElemRoot (encodeWFormula φ) r k = true → k ≤ r ∧ (pnode 0 φ k).1 ∈ sub.elemConj) ∧
      (∀ γ ∈ sub.elemConj, ∃ k ≤ r,
        isElemRoot (encodeWFormula φ) r k = true ∧ (pnode 0 φ k).1 = γ) := by
    intro sub r hr hsub hElem hNotAnd
    have hleaf (k : ℕ) := isElemRoot_encodeWFormula_leaf φ hr (k := k)
      (fun α β h ↦ hNotAnd α β (hsub ▸ h))
    refine ⟨fun k hk ↦ ⟨(hleaf k).mp hk |>.le, by rw [(hleaf k).mp hk, hsub, hElem]; simp⟩,
      fun γ hγ ↦ ?_⟩
    rw [hElem, Finset.mem_singleton] at hγ; subst hγ
    exact ⟨r, le_rfl, (hleaf r).mpr rfl, hsub⟩
  intro sub
  induction sub with
  | var a => intro r hr hsub; exact hleafCase hr hsub (by simp) (by simp)
  | imp α β => intro r hr hsub; exact hleafCase hr hsub (by simp) (by simp)
  | and α β ihα ihβ =>
    intro r hr hsub
    have hch := leftRoot_rightRoot_encodeWFormula_bin φ hr (Or.inl hsub)
    have hspec := pnode_spec φ 0 r hr; dsimp only at hch hspec
    set l := (pnode 0 φ r).2.1; set r₁ := l + α.size - 1; set r₂ := r - 1
    have hsub_size : (pnode 0 φ r).1.size = α.size + β.size + 1 := by rw [hsub]; rfl
    have hα_ih := ihα r₁ (by omega) (by rw [show r₁ = l + α.size - 1 from rfl, hch.2.2.2.2.2])
    have hβ_ih := ihβ r₂ hch.2.1 (by rw [show r₂ = r - 1 from rfl, hch.2.2.1])
    have hand_iff (k : ℕ) := isElemRoot_encodeWFormula_and φ (k := k) hr hsub
    simp only [hch.2.2.2.1] at hand_iff
    constructor
    · intro k hk
      rcases (hand_iff k).mp hk with hk₁ | hk₂
      · obtain ⟨_, hmem⟩ := hα_ih.1 k hk₁
        exact ⟨by omega, by rw [WFormula.elemConj_and, Finset.mem_union]; exact Or.inl hmem⟩
      · obtain ⟨_, hmem⟩ := hβ_ih.1 k hk₂
        exact ⟨by omega, by rw [WFormula.elemConj_and, Finset.mem_union]; exact Or.inr hmem⟩
    · intro γ hγ; rw [WFormula.elemConj_and, Finset.mem_union] at hγ
      rcases hγ with hγα | hγβ
      · obtain ⟨k, _, hk_root, hk_eq⟩ := hα_ih.2 γ hγα
        exact ⟨k, by omega, (hand_iff k).mpr (Or.inl hk_root), hk_eq⟩
      · obtain ⟨k, _, hk_root, hk_eq⟩ := hβ_ih.2 γ hγβ
        exact ⟨k, by omega, (hand_iff k).mpr (Or.inr hk_root), hk_eq⟩

private lemma subtreeEq_encodeWFormula (φ : WFormula ℕ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < φ.size) (hk₂ : k₂ < φ.size) :
    subtreeEq (encodeWFormula φ) k₁ k₂ = true ↔ (pnode 0 φ k₁).1 = (pnode 0 φ k₂).1 := by
  have hs₁ := pnode_spec φ 0 k₁ hk₁; have hs₂ := pnode_spec φ 0 k₂ hk₂; dsimp only at hs₁ hs₂
  rw [subtreeEq, subtreeStart_encodeWFormula φ hk₁, subtreeStart_encodeWFormula φ hk₂]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hsz₁ : k₁ - (pnode 0 φ k₁).2.1 + 1 = (pnode 0 φ k₁).1.size := by omega
  have hsz₂ : k₂ - (pnode 0 φ k₂).2.1 + 1 = (pnode 0 φ k₂).1.size := by omega
  constructor
  · rintro ⟨hlen, hall⟩
    refine wFormulaTokens_injective (List.ext_getElem (by simp; omega) fun d hd₁ hd₂ ↦ ?_)
    rw [wFormulaTokens_length_eq_size] at hd₁ hd₂
    have hd_eq := hall d (by omega)
    rwa [tok, nthUnaryToken_encodeWFormula, tok, nthUnaryToken_encodeWFormula,
      wFormulaTokens_sub_getD φ hk₁ hd₁, wFormulaTokens_sub_getD φ hk₂ hd₂,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [wFormulaTokens_length_eq_size]; exact hd₁),
      List.getElem?_eq_getElem (by rw [wFormulaTokens_length_eq_size]; exact hd₂)] at hd_eq
  · intro heq; refine ⟨by rw [heq] at hsz₁; omega, fun d hd ↦ ?_⟩
    have hd₁ : d < (pnode 0 φ k₁).1.size := by omega
    have hd₂ : d < (pnode 0 φ k₂).1.size := by rw [← heq]; exact hd₁
    rw [tok, nthUnaryToken_encodeWFormula, tok, nthUnaryToken_encodeWFormula,
      wFormulaTokens_sub_getD φ hk₁ hd₁, wFormulaTokens_sub_getD φ hk₂ hd₂, heq]

private lemma getD_set_of_lt (L : List Bool) {r i : ℕ} (b : Bool) (hL : r < L.length) :
    (L.set r b).getD i false = if i = r then b else L.getD i false := by
  by_cases hir : i = r
  · subst hir; simp only [↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa), Option.getD_some,
      List.getElem_set_self (by simpa using hL)]
  · simp only [hir, ↓reduceIte, List.getD_eq_getElem?_getD]
    by_cases hi : i < L.length
    · rw [List.getElem?_eq_getElem (by simpa), List.getElem?_eq_getElem hi,
        List.getElem_set_ne (Ne.symm hir)]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
        List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]

private lemma decideLogicWBitstring_encodeWFormula (φ : WFormula ℕ) :
    decideLogicWBitstring (encodeWFormula φ) = isWTautology φ := by
  let w := encodeWFormula φ
  let init : List Bool → List Bool := fun bs ↦ List.replicate (falseBefore bs bs.length) false
  have hfb : falseBefore w w.length = φ.size := falseBefore_encodeWFormula φ
  have hlen : ∀ m, (iterUnary dpStep init w m).length = φ.size := fun m ↦ by
    induction m with
    | zero => simp [init, hfb]
    | succ m ih => rw [iterUnary_succ, dpStep, List.length_set, ih]
  have hinv : ∀ m, m ≤ φ.size → ∀ i, i < m →
      (iterUnary dpStep init w m).getD i false = isWTautology (pnode 0 φ i).1 := by
    intro m hm
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi; have hm_lt : m < φ.size := hm; have ih' := ih (Nat.le_of_lt hm_lt)
      rw [iterUnary_succ, dpStep, getD_set_of_lt _ _ (by rw [hlen m]; exact hm_lt)]
      by_cases him : i = m
      · subst him; simp only [↓reduceIte]
        have htok : tok w i = match (pnode 0 φ i).1 with
            | .var a => a + 2 | .and _ _ => 0 | .imp _ _ => 1 := tok_encodeWFormula_sub φ hm_lt
        cases hsub : (pnode 0 φ i).1 with
        | var a => rw [hsub] at htok; simp [dpBit, htok]
        | and α β =>
          rw [hsub] at htok; dsimp only at htok
          have hch := leftRoot_rightRoot_encodeWFormula_bin φ hm_lt (Or.inl hsub)
          dsimp only at hch
          have hwt_l : (iterUnary dpStep init w i).getD (leftRoot w i) false =
              isWTautology α := by
            rw [ih' (leftRoot w i) (by rw [hch.2.2.2.1]; omega), hch.2.2.2.1, hch.2.2.2.2.2]
          have hwt_r : (iterUnary dpStep init w i).getD (i - 1) false = isWTautology β := by
            rw [ih' (i - 1) (by have hpos := hch.1; omega), hch.2.2.1]
          rw [dpBit, ite_eq_right_of_eq_false _ _ (eq_false (by rw [htok]; omega)),
            ite_eq_left_of_eq_true _ _ (eq_true htok), hwt_l, hwt_r, isWTautology_and]
        | imp α β =>
          rw [hsub] at htok
          have hch := leftRoot_rightRoot_encodeWFormula_bin φ hm_lt (Or.inr hsub)
          dsimp only at hch
          have hscL := isElemRoot_sound_complete φ α (leftRoot w i)
            (by rw [hch.2.2.2.1]; omega) (by rw [hch.2.2.2.1, hch.2.2.2.2.2])
          have hscR := isElemRoot_sound_complete φ β (i - 1) hch.2.1 (by rw [hch.2.2.1])
          apply Bool.eq_iff_iff.mpr; rw [isWTautology_imp_eq_true]
          simp only [dpBit, htok, show ¬ (2 ≤ 1) by omega, ↓reduceIte,
            show (1 = 0) ↔ False by decide, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true]
          constructor
          · intro hall γ hγ; obtain ⟨k, hk_le, hk_root, hk_eq⟩ := hscR.2 γ hγ
            rcases hall k (by omega) with (hnot | hwtk) | ⟨k', hk'i, hk'_root, hsubeq⟩
            · exact False.elim (Bool.noConfusion (hnot.symm.trans hk_root))
            · rw [ih' k (by omega), hk_eq] at hwtk; exact Or.inl hwtk
            · right; obtain ⟨hk'_le, hk'_mem⟩ := hscL.1 k' hk'_root
              have heq := (subtreeEq_encodeWFormula φ (by omega)
                (by rw [hch.2.2.2.1] at hk'_le; omega)).mp hsubeq
              rw [hk_eq] at heq; exact heq ▸ hk'_mem
          · intro hAll k hk_lt
            by_cases hk_root : isElemRoot w (i - 1) k = true
            · obtain ⟨hk_le, hk_mem⟩ := hscR.1 k hk_root
              rcases hAll _ hk_mem with hT | hα
              · left; right; rwa [ih' k (by omega)]
              · right; obtain ⟨k', hk'_le, hk'_root, hk'_eq⟩ := hscL.2 _ hα
                have hk'i : k' < i := by rw [hch.2.2.2.1] at hk'_le; omega
                exact ⟨k', Nat.lt_succ_of_lt hk'i, hk'_root,
                  (subtreeEq_encodeWFormula φ (by omega) (by omega)).mpr hk'_eq.symm⟩
            · left; left; exact Bool.eq_false_iff.mpr hk_root
      · simp only [him, ↓reduceIte]; exact ih' i (by omega)
  rw [decideLogicWBitstring, hfb]
  have hfinal := hinv φ.size le_rfl (φ.size - 1) (Nat.sub_lt φ.size_pos zero_lt_one)
  rwa [pnode_last] at hfinal

/-- The recursive decision procedure `isWTautology` over `ℕ` is computable in polynomial time
under `encodeWFormula` (`alg:WR`, `th:W:p:decidability`). -/
theorem computableInPolyTime_isWTautology :
    ComputableInPolyTime encodeWFormula encodeBool (isWTautology (α := ℕ)) :=
  (wFormula_encode_id.comp computableInPolyTime_decideLogicWBitstring).of_eq fun φ ↦
    decideLogicWBitstring_encodeWFormula φ

/-- Explicit `TM2`-decidability of `isWTautology` under `encodeWFormula` (`th:W:decidability`). -/
theorem tm2Computable_isWTautology :
    Nonempty (Turing.TM2Computable encodeWFormula encodeBool (isWTautology (α := ℕ))) :=
  let ⟨h⟩ := computableInPolyTime_iff.mp computableInPolyTime_isWTautology
  ⟨h.toTM2ComputableInTime.toTM2Computable⟩

/-- `logicW (α := ℕ)` is decidable in polynomial time under `encodeWFormula`
(`th:W:p:decidability`). -/
theorem inP_logicW : InP encodeWFormula (logicW (α := ℕ)) :=
  inP_iff.mpr ⟨isWTautology, mem_logicW_iff_isWTautology, computableInPolyTime_isWTautology⟩

/-- Non-vacuity witness for `inP_logicW`: `Ax1` (`var 0 → var 0 ∧ var 0`) belongs to `logicW`,
whereas `var 0` does not. -/
theorem inP_logicW_witness :
    (WFormula.var 0).imp ((WFormula.var 0).and (WFormula.var 0)) ∈ (logicW : Set (WFormula ℕ)) ∧
      WFormula.var 0 ∉ (logicW : Set (WFormula ℕ)) :=
  ⟨DerivesW.ax1 (WFormula.var 0), var_notMem_logicW 0⟩

end Papers.arxiv_2607_15664
