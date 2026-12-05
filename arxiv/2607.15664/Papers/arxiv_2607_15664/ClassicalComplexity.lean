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

public import PaperLib.Computability.Complexity.CoNP
public import Papers.arxiv_2607_15664.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Classical Conjunctive-Implicative Tautologies: $\mathrm{coNP}$-Completeness

This module formalizes the $\mathrm{coNP}$-completeness of the conjunctive-implicative fragment
of classical propositional logic (`Papers.arxiv_2607_15664.ClassicalTautologies ℕ`) over
`ℕ`-indexed variables (`Papers.arxiv_2607_15664.WFormula ℕ`) under a prefix-free unary postfix
encoding (`Papers.arxiv_2607_15664.encodeWFormula`).

## Main declarations

- **Postfix unary encoding & parser API**: `Papers.arxiv_2607_15664.wFormulaTokens`,
  `Papers.arxiv_2607_15664.wFormulaTokens_length_eq_size`,
  `Papers.arxiv_2607_15664.wFormulaTokens_injective`,
  `Papers.arxiv_2607_15664.encodeWFormula`,
  `Papers.arxiv_2607_15664.encodeWFormula_injective`,
  `Papers.arxiv_2607_15664.falseBefore_encodeWFormula`,
  `Papers.arxiv_2607_15664.nthUnaryToken_encodeWFormula`,
  `Papers.arxiv_2607_15664.size_le_length_encodeWFormula`,
  `Papers.arxiv_2607_15664.var_lt_length_encodeWFormula`.
- **Polynomial-time Boolean evaluation & $\mathrm{coNP}$ membership**:
  `Papers.arxiv_2607_15664.computableInPolyTime_evalBool_list`,
  `Papers.arxiv_2607_15664.classicalTautologies_inCoNP`.
- **Polynomial-time reduction from 3-SAT & $\mathrm{coNP}$-completeness**:
  `Papers.arxiv_2607_15664.litToWFormula`, `Papers.arxiv_2607_15664.clauseToWFormula`,
  `Papers.arxiv_2607_15664.conjListW`, `Papers.arxiv_2607_15664.threeSATToWFormula`,
  `Papers.arxiv_2607_15664.threeSATToWFormula_notMem_iff`,
  `Papers.arxiv_2607_15664.computableInPolyTime_threeSATToWFormula`,
  `Papers.arxiv_2607_15664.polyTimeManyOneReducible_threeSAT_compl_classicalTautologies`,
  `Papers.arxiv_2607_15664.classicalTautologies_isCoNPHard`,
  `Papers.arxiv_2607_15664.classicalTautologies_isCoNPComplete`,
  `Papers.arxiv_2607_15664.classicalTautologies_witness`.

## Source correspondence

- `main-v9-eng-arXiv.tex` (`sec:8`, lines 1512–1563):
  Proposition stating that the conjunctive-implicative fragment of $\mathbf{Cl}$ is
  $\mathrm{coNP}$-complete (`classicalTautologies_inCoNP`, `threeSATToWFormula_notMem_iff`,
  `computableInPolyTime_threeSATToWFormula`,
  `polyTimeManyOneReducible_threeSAT_compl_classicalTautologies`,
  `classicalTautologies_isCoNPHard`, `classicalTautologies_isCoNPComplete`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

open Computability

/-! ### 1. Postfix token encoding and prefix-free unary bit-string representation -/

/-- Postfix token sequence representing a conjunctive-implicative formula over `ℕ`:
variables `a` map to `a + 2`, conjunctions append `0`, and implications append `1`. -/
def wFormulaTokens : WFormula ℕ → List ℕ
  | .var a => [a + 2]
  | .and φ ψ => wFormulaTokens φ ++ wFormulaTokens ψ ++ [0]
  | .imp φ ψ => wFormulaTokens φ ++ wFormulaTokens ψ ++ [1]

/-- Definitional unfolding of `wFormulaTokens`. -/
lemma wFormulaTokens_def (φ : WFormula ℕ) :
    wFormulaTokens φ = match φ with
      | .var a => [a + 2]
      | .and ψ χ => wFormulaTokens ψ ++ wFormulaTokens χ ++ [0]
      | .imp ψ χ => wFormulaTokens ψ ++ wFormulaTokens χ ++ [1] := by
  cases φ <;> rfl

@[simp, grind =]
lemma wFormulaTokens_var (a : ℕ) : wFormulaTokens (.var a) = [a + 2] := rfl

@[simp, grind =]
lemma wFormulaTokens_and (φ ψ : WFormula ℕ) :
    wFormulaTokens (φ.and ψ) = wFormulaTokens φ ++ wFormulaTokens ψ ++ [0] := rfl

@[simp, grind =]
lemma wFormulaTokens_imp (φ ψ : WFormula ℕ) :
    wFormulaTokens (φ.imp ψ) = wFormulaTokens φ ++ wFormulaTokens ψ ++ [1] := rfl

/-- The token list length of `φ` equals its syntactic node count `φ.size`. -/
@[simp, grind =]
theorem wFormulaTokens_length_eq_size (φ : WFormula ℕ) :
    (wFormulaTokens φ).length = φ.size := by
  induction φ <;> simp [*, Nat.add_assoc]

private def parseWTokensStep (st : List (WFormula ℕ)) : ℕ → Option (List (WFormula ℕ))
  | 0 => match st with
    | ψ :: φ :: rest => some (φ.and ψ :: rest)
    | _ => none
  | 1 => match st with
    | ψ :: φ :: rest => some (φ.imp ψ :: rest)
    | _ => none
  | a + 2 => some (.var a :: st)

private def parseWTokens : List ℕ → List (WFormula ℕ) → Option (List (WFormula ℕ))
  | [], st => some st
  | t :: ts, st => (parseWTokensStep st t).bind (parseWTokens ts)

private lemma parseWTokens_append (ts₁ ts₂ : List ℕ) (st : List (WFormula ℕ)) :
    parseWTokens (ts₁ ++ ts₂) st = (parseWTokens ts₁ st).bind (parseWTokens ts₂) := by
  induction ts₁ generalizing st with
  | nil => rfl
  | cons t ts₁ ih =>
    dsimp only [List.cons_append, parseWTokens]
    cases parseWTokensStep st t with
    | none => rfl
    | some st' => exact ih st'

private lemma parseWTokens_wFormulaTokens (φ : WFormula ℕ) (st : List (WFormula ℕ)) :
    parseWTokens (wFormulaTokens φ) st = some (φ :: st) := by
  induction φ generalizing st with
  | var a => rfl
  | and ψ χ ihψ ihχ =>
    rw [wFormulaTokens_and, List.append_assoc, parseWTokens_append, ihψ, Option.bind_some,
      parseWTokens_append, ihχ, Option.bind_some]
    rfl
  | imp ψ χ ihψ ihχ =>
    rw [wFormulaTokens_imp, List.append_assoc, parseWTokens_append, ihψ, Option.bind_some,
      parseWTokens_append, ihχ, Option.bind_some]
    rfl

/-- `wFormulaTokens` is injective on `WFormula ℕ`. -/
theorem wFormulaTokens_injective : Function.Injective wFormulaTokens := by
  intro φ₁ φ₂ h
  have hp := congrArg (fun ts ↦ parseWTokens ts []) h
  rw [parseWTokens_wFormulaTokens, parseWTokens_wFormulaTokens] at hp
  exact List.cons.inj (Option.some.inj hp) |>.1

/-- Prefix-free binary encoding of `WFormula ℕ`, encoding each postfix token `t` as `1^t 0` via
`encodeUnaryNat`. -/
def encodeWFormula (φ : WFormula ℕ) : List Bool :=
  (wFormulaTokens φ).flatMap encodeUnaryNat

/-- Definitional unfolding of `encodeWFormula`. -/
lemma encodeWFormula_def (φ : WFormula ℕ) :
    encodeWFormula φ = (wFormulaTokens φ).flatMap encodeUnaryNat := rfl

@[simp, grind =]
lemma encodeWFormula_var (a : ℕ) :
    encodeWFormula (.var a) = encodeUnaryNat (a + 2) := by
  simp [encodeWFormula_def]

@[simp, grind =]
lemma encodeWFormula_and (φ ψ : WFormula ℕ) :
    encodeWFormula (φ.and ψ) = encodeWFormula φ ++ encodeWFormula ψ ++ [false] := by
  simp [encodeWFormula_def, encodeUnaryNat_def, List.append_assoc]

@[simp, grind =]
lemma encodeWFormula_imp (φ ψ : WFormula ℕ) :
    encodeWFormula (φ.imp ψ) = encodeWFormula φ ++ encodeWFormula ψ ++ [true, false] := by
  simp [encodeWFormula_def, encodeUnaryNat_def, List.append_assoc]

private lemma falseBefore_eq_count_false (L : List Bool) :
    falseBefore L L.length = (L.filter fun b ↦ !b).length := by
  rw [falseBefore_def]
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append, List.filter_append, List.length_append]
    have hpre : (List.range xs.length).filter (fun q ↦ !((xs ++ [b]).getD q false)) =
        (List.range xs.length).filter (fun q ↦ !(xs.getD q false)) :=
      List.filter_congr fun q hq ↦ by
        have hlt := List.mem_range.mp hq
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_eq_getElem hlt]
    have hlast : ([xs.length].filter fun q ↦ !((xs ++ [b]).getD q false)).length =
        ([b].filter fun x ↦ !x).length := by
      have hget : (xs ++ [b]).getD xs.length false = b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      rw [List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil, hget]
      cases b <;> rfl
    rw [hpre, ih, hlast]

private lemma falseBefore_length_flatMap_encodeUnaryNat (ts : List ℕ) :
    falseBefore (ts.flatMap encodeUnaryNat) (ts.flatMap encodeUnaryNat).length = ts.length := by
  rw [falseBefore_eq_count_false]
  induction ts with
  | nil => rfl
  | cons k ts ih =>
    have hrep : (List.replicate k true).filter (fun b ↦ !b) = [] := by
      induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, ihk]
    simp [encodeUnaryNat_def, List.filter_append, hrep, ih]

/-- The number of `false` delimiter bits in `encodeWFormula φ` equals `φ.size`. -/
@[simp, grind =]
theorem falseBefore_encodeWFormula (φ : WFormula ℕ) :
    falseBefore (encodeWFormula φ) (encodeWFormula φ).length = φ.size := by
  rw [encodeWFormula_def, falseBefore_length_flatMap_encodeUnaryNat, wFormulaTokens_length_eq_size]

/-- `nthUnaryToken` extracts the `r`-th postfix token from `encodeWFormula φ`. -/
@[simp, grind =]
theorem nthUnaryToken_encodeWFormula (φ : WFormula ℕ) (r : ℕ) :
    nthUnaryToken (encodeWFormula φ) r = (wFormulaTokens φ).getD r 0 := by
  rw [encodeWFormula_def, nthUnaryToken_flatMap_encodeUnaryNat]

/-- `encodeWFormula` is injective on `WFormula ℕ`. -/
theorem encodeWFormula_injective : Function.Injective encodeWFormula := by
  intro φ₁ φ₂ h
  have hlen : (wFormulaTokens φ₁).length = (wFormulaTokens φ₂).length := by
    have hfb := congrArg (fun bs ↦ falseBefore bs bs.length) h
    simpa only [encodeWFormula_def, falseBefore_length_flatMap_encodeUnaryNat] using hfb
  have htok : wFormulaTokens φ₁ = wFormulaTokens φ₂ := by
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hn := congrArg (fun bs ↦ nthUnaryToken bs i) h
    simp only [encodeWFormula_def, nthUnaryToken_flatMap_encodeUnaryNat,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.getD_some] at hn
    exact hn
  exact wFormulaTokens_injective htok

/-- The syntactic size of `φ` is bounded above by the bit-length of `encodeWFormula φ`. -/
theorem size_le_length_encodeWFormula (φ : WFormula ℕ) :
    φ.size ≤ (encodeWFormula φ).length := by
  rw [← falseBefore_encodeWFormula φ, falseBefore_def]
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-- Every propositional variable occurring in `φ` is strictly less than
`(encodeWFormula φ).length`. -/
theorem var_lt_length_encodeWFormula {φ : WFormula ℕ} {a : ℕ} (ha : a ∈ φ.varSet) :
    a < (encodeWFormula φ).length := by
  induction φ with
  | var b =>
    simp only [WFormula.varSet_var, Set.mem_singleton_iff] at ha
    subst ha
    simp only [encodeWFormula_var, length_encodeUnaryNat]
    omega
  | and ψ χ ihψ ihχ =>
    simp only [WFormula.varSet_and, Set.mem_union] at ha
    simp only [encodeWFormula_and, List.length_append, List.length_singleton]
    rcases ha with h | h
    · have := ihψ h; omega
    · have := ihχ h; omega
  | imp ψ χ ihψ ihχ =>
    simp only [WFormula.varSet_imp, Set.mem_union] at ha
    simp only [encodeWFormula_imp, List.length_append, List.length_cons, List.length_nil]
    rcases ha with h | h
    · have := ihψ h; omega
    · have := ihχ h; omega

/-! ### 2. Local `ArrayMachine` combinators, Boolean evaluation, and $\mathrm{coNP}$ membership -/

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
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma wFormula_encode_id :
    ComputableInPolyTime encodeWFormula (id : List Bool → List Bool) encodeWFormula :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private def evalTokensStep (v : ℕ → Bool) (st : List Bool) (t : ℕ) : List Bool :=
  if t = 0 then (st.tail.headD false && st.headD false) :: st.tail.tail
  else if t = 1 then (!(st.tail.headD false) || st.headD false) :: st.tail.tail
  else v (t - 2) :: st

private lemma length_evalTokensStep_le (v : ℕ → Bool) (st : List Bool) (t : ℕ) :
    (evalTokensStep v st t).length ≤ st.length + 1 := by
  dsimp only [evalTokensStep]
  split_ifs <;> simp only [List.length_cons]
  · have := List.length_tail (l := st); have := List.length_tail (l := st.tail); omega
  · have := List.length_tail (l := st); have := List.length_tail (l := st.tail); omega
  · exact le_rfl

private lemma take_succ_eq_append_getElem {α : Type*} (ts : List α) {k : ℕ}
    (hk : k < ts.length) : ts.take (k + 1) = ts.take k ++ [ts[k]'hk] := by
  induction ts generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change x :: xs.take (k + 1) = _
      rw [ih (Nat.lt_of_succ_lt_succ hk)]
      rfl

private lemma foldl_evalTokensStep_wFormulaTokens (v : ℕ → Bool) (φ : WFormula ℕ)
    (st : List Bool) :
    (wFormulaTokens φ).foldl (evalTokensStep v) st = φ.evalBool v :: st := by
  induction φ generalizing st with
  | var a =>
    rw [wFormulaTokens_var, List.foldl_cons, List.foldl_nil, evalTokensStep,
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, WFormula.evalBool_var]
  | and ψ χ ihψ ihχ =>
    simp only [wFormulaTokens_and, List.foldl_append, ihψ, ihχ, List.foldl_cons, List.foldl_nil,
      WFormula.evalBool_and]
    rfl
  | imp ψ χ ihψ ihχ =>
    simp only [wFormulaTokens_imp, List.foldl_append, ihψ, ihχ, List.foldl_cons, List.foldl_nil,
      WFormula.evalBool_imp]
    rfl

private lemma evalBool_eq_of_eqOn {α : Type*} {v₁ v₂ : α → Bool} {φ : WFormula α}
    (h : Set.EqOn v₁ v₂ φ.varSet) : φ.evalBool v₁ = φ.evalBool v₂ := by
  induction φ with
  | var a => exact h (by simp)
  | and ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]
  | imp ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]

/-- Classical Boolean evaluation `(φ, w) ↦ φ.evalBool (fun a ↦ w.getD a false)` is computable in
polynomial time from `encodeProdList encodeWFormula id` to `encodeBool`. -/
theorem computableInPolyTime_evalBool_list :
    ComputableInPolyTime (encodeProdList encodeWFormula (id : List Bool → List Bool))
      encodeBool (fun p ↦ p.1.evalBool (fun a ↦ p.2.getD a false)) := by
  let encP := encodeProdList encodeWFormula (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
  let step : ((WFormula ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ evalTokensStep (fun a ↦ q.1.1.2.getD a false) q.2
      (nthUnaryToken (encodeWFormula q.1.1.1) q.1.2)
  let bound : WFormula ℕ × List Bool → ℕ :=
    fun p ↦ falseBefore (encodeWFormula p.1) (encodeWFormula p.1).length
  have hΦ : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ encodeWFormula q.1.1.1) := ((pfst.comp pfst).comp pfst).comp wFormula_encode_id
  have hw : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.2) := psnd
  have htok : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ nthUnaryToken (encodeWFormula q.1.1.1) q.1.2) :=
    (hΦ.prodMk hk).comp computableInPolyTime_nthUnaryToken
  have hhead : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.headD false) :=
    hst.comp computableInPolyTime_list_headD
  have htail : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.2.tail) :=
    hst.comp computableInPolyTime_list_tail
  have htailHead : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.tail.headD false) :=
    htail.comp computableInPolyTime_list_headD
  have htailTail : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ q.2.tail.tail) :=
    htail.comp computableInPolyTime_list_tail
  have handRes : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ (q.2.tail.headD false && q.2.headD false) :: q.2.tail.tail) :=
    ((htailHead.and hhead).prodMk htailTail).comp computableInPolyTime_list_cons
  have himpRes : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ (!(q.2.tail.headD false) || q.2.headD false) :: q.2.tail.tail) :=
    ((htailHead.not.or hhead).prodMk htailTail).comp computableInPolyTime_list_cons
  have hvarRes : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ q.1.1.2.getD (nthUnaryToken (encodeWFormula q.1.1.1) q.1.2 - 2) false :: q.2) :=
    ((pgetD hw (psub htok (pconst 2))).prodMk hst).comp computableInPolyTime_list_cons
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite (peq htok (pconst 0)) handRes
      (ComputableInPolyTime.ite (peq htok (pconst 1)) himpRes hvarRes)).of_eq fun q ↦ by
        dsimp only [step, evalTokensStep]
        simp only [decide_eq_true_eq]
  have hpΦ : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p ↦ encodeWFormula p.1) := pfst.comp wFormula_encode_id
  have hbound : ComputableInPolyTime encP unaryUnit bound :=
    (hpΦ.prodMk (hpΦ.comp (computableInPolyTime_length (id : List Bool → List Bool)))).comp
      computableInPolyTime_falseBefore
  have hlen : ∀ (p : WFormula ℕ × List Bool) (j : ℕ), j ≤ bound p →
      (iterUnary step (fun _ ↦ []) p j).length ≤ Polynomial.X.eval (encP p).length := by
    intro p j hj
    have hstepLen : ∀ k, (iterUnary step (fun _ ↦ []) p k).length ≤ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterUnary_succ]
        exact (length_evalTokensStep_le _ _ _).trans (Nat.add_le_add_right ih 1)
    have hbd : bound p ≤ (encodeWFormula p.1).length := by
      dsimp only [bound]
      rw [falseBefore_encodeWFormula]
      exact size_le_length_encodeWFormula p.1
    calc (iterUnary step (fun _ ↦ []) p j).length
        ≤ j := hstepLen j
      _ ≤ bound p := hj
      _ ≤ (encodeWFormula p.1).length := hbd
      _ ≤ Polynomial.X.eval (encP p).length := by
        simp only [encP, Polynomial.eval_X, length_encodeProdList, id_eq]
        omega
  have hiter := hbound.iterate_unary (pconst []) hstep Polynomial.X hlen
  refine (hiter.comp computableInPolyTime_list_headD).of_eq fun p ↦ ?_
  have htake : ∀ k ≤ (wFormulaTokens p.1).length,
      iterUnary step (fun _ ↦ []) p k =
        ((wFormulaTokens p.1).take k).foldl (evalTokensStep (fun a ↦ p.2.getD a false)) [] := by
    intro k hk
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih =>
      have hklt : k < (wFormulaTokens p.1).length := hk
      rw [iterUnary_succ, ih (Nat.le_of_lt hklt), take_succ_eq_append_getElem _ hklt,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rw [nthUnaryToken_encodeWFormula, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hklt, Option.getD_some]
  have hbd_eq : bound p = (wFormulaTokens p.1).length := by
    dsimp only [bound]
    rw [falseBefore_encodeWFormula, wFormulaTokens_length_eq_size]
  dsimp only [Function.comp_apply]
  rw [htake (bound p) (le_of_eq hbd_eq), hbd_eq, List.take_length,
    foldl_evalTokensStep_wFormulaTokens]
  rfl

/-- `ClassicalTautologies ℕ` belongs to `InCoNP encodeWFormula`. -/
theorem classicalTautologies_inCoNP :
    InCoNP encodeWFormula (ClassicalTautologies ℕ) := by
  refine inCoNP_iff.mpr ⟨Polynomial.X, fun p ↦ p.1.evalBool (fun a ↦ p.2.getD a false),
    computableInPolyTime_evalBool_list, fun φ ↦ ?_⟩
  simp only [mem_classicalTautologies_iff, Polynomial.eval_X]
  refine ⟨fun h w _ ↦ h _, fun hw v ↦ ?_⟩
  let w : List Bool := (List.finRange (encodeWFormula φ).length).map fun i ↦ v i.1
  have hwlen : w.length ≤ (encodeWFormula φ).length := by simp [w]
  have heq : Set.EqOn v (fun a ↦ w.getD a false) φ.varSet := by
    intro a ha
    have halt : a < (encodeWFormula φ).length := var_lt_length_encodeWFormula ha
    simp [w, List.getD_eq_getElem?_getD, halt]
  rw [evalBool_eq_of_eqOn heq]
  exact hw w hwlen

/-! ### 3. Polynomial-time reduction from 3-SAT and $\mathrm{coNP}$-completeness -/

/-- Translates a 3-SAT literal `l` relative to a fresh variable index `q`: positive literals `p`
map to `p → q` and negative literals `¬p` map to `p`. -/
def litToWFormula {n : ℕ} (q : ℕ) (l : ThreeSATLiteral n) : WFormula ℕ :=
  if l.2 then (WFormula.var l.1.1).imp (WFormula.var q) else WFormula.var l.1.1

/-- Definitional unfolding of `litToWFormula`. -/
lemma litToWFormula_def {n : ℕ} (q : ℕ) (l : ThreeSATLiteral n) :
    litToWFormula q l =
      if l.2 then (WFormula.var l.1.1).imp (WFormula.var q) else WFormula.var l.1.1 := rfl

/-- Translates a 3-SAT clause `c = (l₁, l₂, l₃)` relative to `q` into the implication
`(λ₁ ∧ λ₂ ∧ λ₃) → q`. -/
def clauseToWFormula {n : ℕ} (q : ℕ) (c : ThreeSATClause n) : WFormula ℕ :=
  (((litToWFormula q c.1).and (litToWFormula q c.2.1)).and
    (litToWFormula q c.2.2)).imp (WFormula.var q)

/-- Definitional unfolding of `clauseToWFormula`. -/
lemma clauseToWFormula_def {n : ℕ} (q : ℕ) (c : ThreeSATClause n) :
    clauseToWFormula q c =
      (((litToWFormula q c.1).and (litToWFormula q c.2.1)).and
        (litToWFormula q c.2.2)).imp (WFormula.var q) := rfl

/-- Left-associated conjunction folding a list of formulas onto an initial accumulator `acc`. -/
def conjListW {α : Type*} (acc : WFormula α) : List (WFormula α) → WFormula α
  | [] => acc
  | φ :: φs => conjListW (acc.and φ) φs

/-- Definitional unfolding of `conjListW`. -/
lemma conjListW_def {α : Type*} (acc : WFormula α) (fs : List (WFormula α)) :
    conjListW acc fs = match fs with
      | [] => acc
      | φ :: φs => conjListW (acc.and φ) φs := by
  cases fs <;> rfl

@[simp, grind =]
lemma conjListW_nil {α : Type*} (acc : WFormula α) : conjListW acc [] = acc := rfl

@[simp, grind =]
lemma conjListW_cons {α : Type*} (acc φ : WFormula α) (φs : List (WFormula α)) :
    conjListW acc (φ :: φs) = conjListW (acc.and φ) φs := rfl

/-- Reduction mapping a 3-SAT instance `Φ` to a conjunctive-implicative formula whose classical
non-tautology is equivalent to satisfiability of `Φ`. -/
def threeSATToWFormula (Φ : ThreeSATInstance) : WFormula ℕ :=
  match Φ.clauses with
  | [] => WFormula.var Φ.numVars
  | c :: cs =>
    (conjListW (clauseToWFormula Φ.numVars c)
      (cs.map (clauseToWFormula Φ.numVars))).imp (WFormula.var Φ.numVars)

/-- Definitional unfolding of `threeSATToWFormula`. -/
lemma threeSATToWFormula_def (Φ : ThreeSATInstance) :
    threeSATToWFormula Φ = match Φ.clauses with
      | [] => WFormula.var Φ.numVars
      | c :: cs =>
        (conjListW (clauseToWFormula Φ.numVars c)
          (cs.map (clauseToWFormula Φ.numVars))).imp (WFormula.var Φ.numVars) := rfl

lemma threeSATToWFormula_nil {Φ : ThreeSATInstance} (h : Φ.clauses = []) :
    threeSATToWFormula Φ = WFormula.var Φ.numVars := by
  rw [threeSATToWFormula_def, h]

lemma threeSATToWFormula_cons {Φ : ThreeSATInstance} {c : ThreeSATClause Φ.numVars}
    {cs : List (ThreeSATClause Φ.numVars)} (h : Φ.clauses = c :: cs) :
    threeSATToWFormula Φ =
      (conjListW (clauseToWFormula Φ.numVars c)
        (cs.map (clauseToWFormula Φ.numVars))).imp (WFormula.var Φ.numVars) := by
  rw [threeSATToWFormula_def, h]

private lemma evalBool_litToWFormula_of_false {n : ℕ} {q : ℕ} {v : ℕ → Bool}
    (hq : v q = false) (l : ThreeSATLiteral n) :
    (litToWFormula q l).evalBool v = false ↔ v l.1.1 = l.2 := by
  rw [litToWFormula_def]
  cases hl : l.2
  · simp
  · simp [hq]

private lemma evalBool_clauseToWFormula_of_false {n : ℕ} {q : ℕ} {v : ℕ → Bool}
    (hq : v q = false) (c : ThreeSATClause n) :
    (clauseToWFormula q c).evalBool v = true ↔ c.Satisfies (fun i ↦ v i.1) := by
  rw [clauseToWFormula_def, ThreeSATClause.satisfies_iff]
  simp only [WFormula.evalBool_imp, WFormula.evalBool_and, WFormula.evalBool_var, hq,
    Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_iff,
    ← evalBool_litToWFormula_of_false hq]
  simp only [or_assoc]

private lemma evalBool_conjListW {α : Type*} (v : α → Bool) (acc : WFormula α)
    (fs : List (WFormula α)) :
    (conjListW acc fs).evalBool v = true ↔
      acc.evalBool v = true ∧ ∀ ψ ∈ fs, ψ.evalBool v = true := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [conjListW_cons, ih, WFormula.evalBool_and, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, and_assoc]

/-- `threeSATToWFormula Φ` is not a classical tautology if and only if `Φ` is satisfiable. -/
theorem threeSATToWFormula_notMem_iff (Φ : ThreeSATInstance) :
    threeSATToWFormula Φ ∉ ClassicalTautologies ℕ ↔ Φ ∈ threeSATLanguage := by
  rw [mem_classicalTautologies_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  cases hcl : Φ.clauses with
  | nil =>
    rw [threeSATToWFormula_nil hcl]
    refine ⟨fun _ ↦ ⟨fun _ ↦ false, fun _ hc ↦ by simp at hc⟩, fun _ h ↦ ?_⟩
    exact var_notMem_classicalTautologies Φ.numVars h
  | cons c cs =>
    rw [threeSATToWFormula_cons hcl]
    constructor
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨v, hv⟩
      have hvf : ((conjListW (clauseToWFormula Φ.numVars c)
          (cs.map (clauseToWFormula Φ.numVars))).imp (WFormula.var Φ.numVars)).evalBool v =
          false := Bool.eq_false_iff.mpr hv
      simp only [WFormula.evalBool_imp, WFormula.evalBool_var, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hvf
      rcases hvf with ⟨hconj, hq⟩
      rw [evalBool_conjListW] at hconj
      refine ⟨fun i ↦ v i.1, fun c' hc' ↦ ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact (evalBool_clauseToWFormula_of_false hq c').mp hconj.1
      · exact (evalBool_clauseToWFormula_of_false hq c').mp
          (hconj.2 _ (List.mem_map.mpr ⟨c', hc', rfl⟩))
    · rintro ⟨τ, hτ⟩ htau
      let v : ℕ → Bool := fun a ↦ if h : a < Φ.numVars then τ ⟨a, h⟩ else false
      have hq : v Φ.numVars = false := by simp [v]
      have hv_fin : (fun i : Fin Φ.numVars ↦ v i.1) = τ :=
        funext fun i ↦ by simp [v, i.2]
      have hconj : (conjListW (clauseToWFormula Φ.numVars c)
          (cs.map (clauseToWFormula Φ.numVars))).evalBool v = true := by
        rw [evalBool_conjListW]
        refine ⟨(evalBool_clauseToWFormula_of_false hq c).mpr ?_, ?_⟩
        · rw [hv_fin]; exact hτ c (List.mem_cons_self ..)
        · intro ψ hψ
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hψ
          rw [evalBool_clauseToWFormula_of_false hq, hv_fin]
          exact hτ c' (List.mem_cons_of_mem _ hc')
      have hval := htau v
      simp only [WFormula.evalBool_imp, WFormula.evalBool_var, hconj, hq] at hval
      cases hval

private lemma encodeWFormula_litToWFormula {n : ℕ} (q : ℕ) (l : ThreeSATLiteral n) :
    encodeWFormula (litToWFormula q l) =
      if l.2 then encodeUnaryNat (l.1.1 + 2) ++ encodeUnaryNat (q + 2) ++ [true, false]
      else encodeUnaryNat (l.1.1 + 2) := by
  rw [litToWFormula_def]
  cases l.2 <;> simp

private lemma encodeWFormula_clauseToWFormula {n : ℕ} (q : ℕ) (c : ThreeSATClause n) :
    encodeWFormula (clauseToWFormula q c) =
      encodeWFormula (litToWFormula q c.1) ++ encodeWFormula (litToWFormula q c.2.1) ++ [false] ++
        encodeWFormula (litToWFormula q c.2.2) ++ [false] ++
        encodeUnaryNat (q + 2) ++ [true, false] := by
  simp only [clauseToWFormula_def, encodeWFormula_imp, encodeWFormula_and, encodeWFormula_var,
    List.append_assoc]

private lemma encodeWFormula_conjListW (acc : WFormula ℕ) (fs : List (WFormula ℕ)) :
    encodeWFormula (conjListW acc fs) =
      encodeWFormula acc ++ fs.flatMap (fun ψ ↦ encodeWFormula ψ ++ [false]) := by
  induction fs generalizing acc with
  | nil => simp
  | cons φ fs ih =>
    simp only [conjListW_cons, ih, encodeWFormula_and, List.flatMap_cons, List.append_assoc]

private lemma flatMap_range_getElem {α β : Type*} (L : List α) (f : α → List β) :
    (List.range L.length).flatMap (fun j ↦ (L[j]?.map f).getD []) = L.flatMap f := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hrange : List.range (as.length + 1) = 0 :: (List.range as.length).map (· + 1) := by
      induction as.length with
      | zero => rfl
      | succ n ihn =>
        conv_lhs => rw [List.range_succ, ihn]
        rw [List.range_succ, List.map_append]; rfl
    rw [List.length_cons, hrange, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp [ih]

private lemma computableInPolyTime_encLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {q v : α → ℕ} {pol : α → Bool}
    (hq : ComputableInPolyTime ea unaryUnit q) (hv : ComputableInPolyTime ea unaryUnit v)
    (hpol : ComputableInPolyTime ea encodeBool pol) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ if pol x then encodeUnaryNat (v x + 2) ++ encodeUnaryNat (q x + 2) ++ [true, false]
        else encodeUnaryNat (v x + 2)) :=
  have hvEnc := (padd hv (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  have hqEnc := (padd hq (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  ComputableInPolyTime.ite hpol (papp (papp hvEnc hqEnc) (pconst [true, false])) hvEnc

/-- The reduction `threeSATToWFormula` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToWFormula :
    ComputableInPolyTime encodeThreeSAT encodeWFormula threeSATToWFormula := by
  let encJ := encodeProdList encodeThreeSAT unaryUnit
  let qVar : ThreeSATInstance × ℕ → ℕ := fun p ↦ p.1.numVars
  have hqJ : ComputableInPolyTime encJ unaryUnit qVar :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  let encLit1 (p : ThreeSATInstance × ℕ) : List Bool :=
    if clauseLit1Pol p.1 p.2 then
      encodeUnaryNat (clauseLit1Var p.1 p.2 + 2) ++
        encodeUnaryNat (p.1.numVars + 2) ++ [true, false]
    else encodeUnaryNat (clauseLit1Var p.1 p.2 + 2)
  let encLit2 (p : ThreeSATInstance × ℕ) : List Bool :=
    if clauseLit2Pol p.1 p.2 then
      encodeUnaryNat (clauseLit2Var p.1 p.2 + 2) ++
        encodeUnaryNat (p.1.numVars + 2) ++ [true, false]
    else encodeUnaryNat (clauseLit2Var p.1 p.2 + 2)
  let encLit3 (p : ThreeSATInstance × ℕ) : List Bool :=
    if clauseLit3Pol p.1 p.2 then
      encodeUnaryNat (clauseLit3Var p.1 p.2 + 2) ++
        encodeUnaryNat (p.1.numVars + 2) ++ [true, false]
    else encodeUnaryNat (clauseLit3Var p.1 p.2 + 2)
  let encClause (p : ThreeSATInstance × ℕ) : List Bool :=
    encLit1 p ++ encLit2 p ++ [false] ++ encLit3 p ++ [false] ++
      encodeUnaryNat (p.1.numVars + 2) ++ [true, false]
  have hL1 := computableInPolyTime_encLit hqJ
    computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol
  have hL2 := computableInPolyTime_encLit hqJ
    computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol
  have hL3 := computableInPolyTime_encLit hqJ
    computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol
  have hqEncJ : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (p.1.numVars + 2)) :=
    (padd hqJ (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  have hClause : ComputableInPolyTime encJ (id : List Bool → List Bool) encClause :=
    papp (papp (papp (papp (papp (papp hL1 hL2) (pconst [false])) hL3) (pconst [false])) hqEncJ)
      (pconst [true, false])
  have hClause0 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encClause (Φ, 0)) :=
    ((computableInPolyTime_id encodeThreeSAT).prodMk (pconst 0)).comp hClause
  have hBound : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length - 1) :=
    psub computableInPolyTime_numClauses_threeSAT (pconst 1)
  have hStep : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun p ↦ encClause (p.1, p.2 + 1) ++ [false]) :=
    papp ((pfst.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp hClause) (pconst [false])
  have hRest := hBound.build_flatMap_bool hStep
  have hqEnc : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encodeUnaryNat (Φ.numVars + 2)) :=
    (padd computableInPolyTime_numVars_threeSAT (pconst 2)).comp computableInPolyTime_encodeUnaryNat
  have hNonEmpty : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ encClause (Φ, 0) ++
        (List.range (Φ.clauses.length - 1)).flatMap (fun j ↦ encClause (Φ, j + 1) ++ [false]) ++
        encodeUnaryNat (Φ.numVars + 2) ++ [true, false]) :=
    papp (papp (papp hClause0 hRest) hqEnc) (pconst [true, false])
  have hCond := peq computableInPolyTime_numClauses_threeSAT (pconst 0)
  refine (ComputableInPolyTime.ite hCond hqEnc hNonEmpty).of_encode_eq fun Φ ↦ ?_
  have hLitEq (n : ℕ) (q : ℕ) (v : ℕ) (pol : Bool) (cLit : ThreeSATLiteral n)
      (hv : v = cLit.1.1) (hpol : pol = cLit.2) :
      (if pol then encodeUnaryNat (v + 2) ++ encodeUnaryNat (q + 2) ++ [true, false]
        else encodeUnaryNat (v + 2)) = encodeWFormula (litToWFormula q cLit) := by
    rw [hv, hpol, encodeWFormula_litToWFormula]
  have hClauseEq (j : ℕ) (hj : j < Φ.clauses.length) :
      encClause (Φ, j) = encodeWFormula (clauseToWFormula Φ.numVars (Φ.clauses[j]'hj)) := by
    dsimp only [encClause, encLit1, encLit2, encLit3]
    rw [encodeWFormula_clauseToWFormula,
      hLitEq Φ.numVars Φ.numVars _ _ _ (clauseLit1Var_of_lt hj) (clauseLit1Pol_of_lt hj),
      hLitEq Φ.numVars Φ.numVars _ _ _ (clauseLit2Var_of_lt hj) (clauseLit2Pol_of_lt hj),
      hLitEq Φ.numVars Φ.numVars _ _ _ (clauseLit3Var_of_lt hj) (clauseLit3Pol_of_lt hj)]
  cases hcl : Φ.clauses with
  | nil =>
    rw [threeSATToWFormula_nil hcl]
    simp
  | cons c cs =>
    have h0 : 0 < Φ.clauses.length := by simp [hcl]
    have hc0 : Φ.clauses[0]'h0 = c := by simp [hcl]
    have hmap : (List.range cs.length).flatMap
        (fun j ↦ encClause (Φ, j + 1) ++ [false]) =
        (cs.map (clauseToWFormula Φ.numVars)).flatMap
          (fun ψ ↦ encodeWFormula ψ ++ [false]) := by
      rw [List.flatMap_map]
      have hcongr : (List.range cs.length).flatMap (fun j ↦ encClause (Φ, j + 1) ++ [false]) =
          (List.range cs.length).flatMap
            (fun j ↦ (cs[j]?.map fun c' ↦
              encodeWFormula (clauseToWFormula Φ.numVars c') ++ [false]).getD []) := by
        refine List.flatMap_congr fun j hj ↦ ?_
        have hjlt := List.mem_range.mp hj
        have hj1 : j + 1 < Φ.clauses.length := by simp [hcl, hjlt]
        have hgetΦ : Φ.clauses[j + 1]'hj1 = cs[j]'hjlt := by simp [hcl]
        rw [hClauseEq (j + 1) hj1, hgetΦ, List.getElem?_eq_getElem hjlt]
        rfl
      rw [hcongr, flatMap_range_getElem]
    rw [threeSATToWFormula_cons hcl, encodeWFormula_imp, encodeWFormula_conjListW,
      encodeWFormula_var]
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    rw [hClauseEq 0 h0, hc0, hmap]

/-- `threeSATLanguage` polynomial-time many-one reduces to `(ClassicalTautologies ℕ)ᶜ`. -/
theorem polyTimeManyOneReducible_threeSAT_compl_classicalTautologies :
    PolyTimeManyOneReducible encodeThreeSAT encodeWFormula
      threeSATLanguage (ClassicalTautologies ℕ)ᶜ :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToWFormula, computableInPolyTime_threeSATToWFormula, fun Φ ↦ by
      rw [mem_threeSATLanguage_iff, Set.mem_compl_iff]
      exact (threeSATToWFormula_notMem_iff Φ).symm⟩

/-- `ClassicalTautologies ℕ` is $\mathrm{coNP}$-hard under `encodeWFormula`. -/
theorem classicalTautologies_isCoNPHard :
    IsCoNPHard encodeWFormula (ClassicalTautologies ℕ) :=
  IsCoNPHard.of_compl_threeSAT_reducible
    polyTimeManyOneReducible_threeSAT_compl_classicalTautologies

/-- The conjunctive-implicative fragment `ClassicalTautologies ℕ` is $\mathrm{coNP}$-complete
under `encodeWFormula`. -/
theorem classicalTautologies_isCoNPComplete :
    IsCoNPComplete encodeWFormula (ClassicalTautologies ℕ) :=
  IsCoNPComplete.of_compl_threeSAT_reducible classicalTautologies_inCoNP
    polyTimeManyOneReducible_threeSAT_compl_classicalTautologies

/-- Non-vacuity witness: `(WFormula.var 0).imp (WFormula.var 0)` is a classical tautology,
whereas `WFormula.var 0` is not. -/
theorem classicalTautologies_witness :
    (WFormula.var 0).imp (WFormula.var 0) ∈ ClassicalTautologies ℕ ∧
      WFormula.var 0 ∉ ClassicalTautologies ℕ :=
  ⟨fun v ↦ by simp, var_notMem_classicalTautologies 0⟩

end Papers.arxiv_2607_15664
