module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Method

import all Papers.arxiv_2608_18391.Method
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Counterexample Family and Certified Automaton for `lem:worst-case`

This module constructs the explicit, continuous-density 4-parameter family `cexFamily`, computes
its exact CDF on `[0, 1]` and KL-optimal thresholds on `{1, 2, 3}`, and provides the certified
rational automaton internals used in `Papers/arxiv_2608_18391/WorstCaseCounterexampleProof.lean`
to disprove the literal deterministic-prefix inequality of Lemma `lem:worst-case`
(`ITW_Final_Final.tex:514-522`) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.cexA0`, `Papers.arxiv_2608_18391.cexB0`,
  `Papers.arxiv_2608_18391.cexDensity`, `Papers.arxiv_2608_18391.cexFamily`:
  piecewise-uniform continuous-density parametric family `cexFamily` with exact linear CDF on
  `[0, 1]`.
- `Papers.arxiv_2608_18391.instIsProbabilityMeasureCexFamily`,
  `Papers.arxiv_2608_18391.cdf_cexFamily_of_mem`: probability-measure instance and closed-form
  linear CDF on `[0, 1]`.
- `Papers.arxiv_2608_18391.aquteOptThresh_cexFamily_one`,
  `Papers.arxiv_2608_18391.aquteOptThresh_cexFamily_two`,
  `Papers.arxiv_2608_18391.aquteOptThresh_cexFamily_three`: exact KL-optimal thresholds on
  `[0, 1]` for `θ ∈ {1, 2, 3}`.

See `Papers/arxiv_2608_18391/WorstCaseCounterexampleProof.lean` for `init1`,
`cex_sup_constPrefix_le`, `cex_condDelay_one_gt`, and `worst_case_literal_counterexample`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`): disproved
  literally by `worst_case_literal_counterexample` in `WorstCaseCounterexampleProof.lean`; see
  `Papers/arxiv_2608_18391/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2608_18391/AQuTeBounds.lean` for the repaired bound over general causal policies.
-/

namespace Papers.arxiv_2608_18391

/-! ### 0. Module-Internal Rational Model, Admissible Boxes, and 20-State Automaton -/

def boolToBit (b : Bool) : ℤ := if b then 1 else -1

abbrev QN := ℕ × ℕ

noncomputable def qReal (p : QN) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

def qMul (a b : QN) : QN := (a.1 * b.1, a.2 * b.2)

def qAdd (a b : QN) : QN := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def qDiv (a b : QN) : QN := (a.1 * b.2, a.2 * b.1)

def qLe (a b : QN) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)

def qLt (a b : QN) : Bool := decide (a.1 * b.2 < b.1 * a.2)

def qEq (a b : QN) : Bool := decide (a.1 * b.2 = b.1 * a.2)

def qMax (a b : QN) : QN := if qLe a b then b else a

def qMin (a b : QN) : QN := if qLe a b then a else b

lemma qLe_iff {a b : QN} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLe a b = true ↔ qReal a ≤ qReal b := by
  rw [qLe, decide_eq_true_eq, qReal, qReal]
  have ha' : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

lemma qLt_iff {a b : QN} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLt a b = true ↔ qReal a < qReal b := by
  rw [qLt, decide_eq_true_eq, qReal, qReal]
  have ha' : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

lemma qEq_iff {a b : QN} (ha : 0 < a.2) (hb : 0 < b.2) :
    qEq a b = true ↔ qReal a = qReal b := by
  rw [qEq, decide_eq_true_eq, qReal, qReal]
  have ha' : (0 : ℝ) < a.2 := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b.2 := Nat.cast_pos.mpr hb
  rw [div_eq_div_iff ha'.ne' hb'.ne']
  exact_mod_cast Iff.rfl

lemma qReal_add {a b : QN} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qReal (qAdd a b) = qReal a + qReal b := by
  simp only [qReal, qAdd, Nat.cast_add, Nat.cast_mul]
  have ha' : (a.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  field_simp [ha', hb']

lemma qReal_mul (a b : QN) : qReal (qMul a b) = qReal a * qReal b := by
  simp only [qReal, qMul, Nat.cast_mul]
  ring

lemma qReal_div {a b : QN} (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) :
    qReal (qDiv a b) = qReal a / qReal b := by
  simp only [qReal, qDiv, Nat.cast_mul]
  have h1 : (b.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb1
  have h2 : (b.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb2
  field_simp [h1, h2]

lemma qReal_max {a b : QN} (ha : 0 < a.2) (hb : 0 < b.2) :
    qReal (qMax a b) = max (qReal a) (qReal b) := by
  rw [qMax]
  split_ifs with h
  · exact (max_eq_right ((qLe_iff ha hb).mp h)).symm
  · have hlt : qReal b < qReal a := not_le.mp (fun hle ↦ h ((qLe_iff ha hb).mpr hle))
    exact (max_eq_left hlt.le).symm

lemma qReal_min {a b : QN} (ha : 0 < a.2) (hb : 0 < b.2) :
    qReal (qMin a b) = min (qReal a) (qReal b) := by
  rw [qMin]
  split_ifs with h
  · exact (min_eq_left ((qLe_iff ha hb).mp h)).symm
  · have hlt : qReal b < qReal a := not_le.mp (fun hle ↦ h ((qLe_iff ha hb).mpr hle))
    exact (min_eq_right hlt.le).symm

def a0N : Fin 4 → QN
  | ⟨0, _⟩ => (11, 20)
  | ⟨1, _⟩ => (1, 5)
  | ⟨2, _⟩ => (7, 20)
  | _ => (1, 20)

def b0N : Fin 4 → QN
  | ⟨0, _⟩ => (18, 25)
  | ⟨1, _⟩ => (1, 4)
  | ⟨2, _⟩ => (9, 10)
  | _ => (3, 5)

def qN (k : Fin 4) (t : QN) : QN :=
  -- For `t = u / d` with `u ≤ d`, `(d - u) * a + u * b` over `d * den`.
  let a := a0N k
  let b := b0N k
  ((t.2 - t.1) * a.1 * b.2 + t.1 * b.1 * a.2, t.2 * a.2 * b.2)

def pbN (b : Bool) (k : Fin 4) (t : QN) : QN :=
  let q := qN k t
  if b then q else (q.2 - q.1, q.2)

def modelFin4 (k : Fin 3) : Fin 4 := ⟨k.1 + 1, by omega⟩

def tauStarQ : Fin 3 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | _ => 0

def bitQN (t : Fin 2) : QN := (t.1, 1)

def lrN (k : Fin 3) (b : Bool) : QN :=
  qDiv (pbN b (modelFin4 k) (bitQN (tauStarQ k))) (pbN b 0 (bitQN (tauStarQ k)))

def maxFin3Q (f : Fin 3 → QN) : QN :=
  qMax (f 0) (qMax (f 1) (f 2))

def mlePairValN (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) (k : Fin 3) : QN :=
  qMul (pbN b₀ (modelFin4 k) (bitQN t₀)) (pbN b₁ (modelFin4 k) (bitQN t₁))

def mleTable (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) : Fin 3 :=
  let v0 := mlePairValN t₀ b₀ t₁ b₁ 0
  let v1 := mlePairValN t₀ b₀ t₁ b₁ 1
  let v2 := mlePairValN t₀ b₀ t₁ b₁ 2
  if qLt v1 v0 && qLt v2 v0 then 0 else if qLt v0 v1 && qLt v2 v1 then 1 else 2

lemma mleTable_strictMax :
    ((List.finRange 2).all fun t₀ ↦
      [true, false].all fun b₀ ↦
      (List.finRange 2).all fun t₁ ↦
      [true, false].all fun b₁ ↦
      (List.finRange 3).all fun k' ↦
        if k' == mleTable t₀ b₀ t₁ b₁ then true
        else qLt (mlePairValN t₀ b₀ t₁ b₁ k')
          (mlePairValN t₀ b₀ t₁ b₁ (mleTable t₀ b₀ t₁ b₁))) = true := by
  decide

def pbMinN (b : Bool) (k : Fin 4) (lo hi : QN) : QN :=
  qMin (pbN b k lo) (pbN b k hi)

def pbMaxN (b : Bool) (k : Fin 4) (lo hi : QN) : QN :=
  qMax (pbN b k lo) (pbN b k hi)

def adm2Lo (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) : QN :=
  qMul (pbMinN b₀ (modelFin4 k) (i.1, 10) (i.1 + 1, 10))
    (pbMinN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))

def adm2Hi (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) : QN :=
  qMul (pbMaxN b₀ (modelFin4 k) (i.1, 10) (i.1 + 1, 10))
    (pbMaxN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))

def adm2Bool (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) : Bool :=
  qLe (maxFin3Q (adm2Lo b₀ b₁ i j)) (adm2Hi b₀ b₁ i j k)

def adm3Lo (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) : QN :=
  qMul (pbMinN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))
    (pbN b₂ (modelFin4 k) (bitQN t₂))

def adm3Hi (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) : QN :=
  qMul (pbMaxN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))
    (pbN b₂ (modelFin4 k) (bitQN t₂))

def adm3Bool (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) : Bool :=
  qLe (maxFin3Q (adm3Lo b₁ t₂ b₂ j)) (adm3Hi b₁ t₂ b₂ j k)

def stateSpec : Fin 20 → Fin 2 × Bool × Fin 3 × QN
  | ⟨0, _⟩ => (0, false, 0, (1, 1))
  | ⟨1, _⟩ => (0, false, 0, (19, 9))
  | ⟨2, _⟩ => (0, false, 1, (1, 1))
  | ⟨3, _⟩ => (0, false, 1, (19, 9))
  | ⟨4, _⟩ => (0, false, 2, (1, 1))
  | ⟨5, _⟩ => (0, false, 2, (19, 9))
  | ⟨6, _⟩ => (0, true, 0, (1, 1))
  | ⟨7, _⟩ => (0, true, 1, (1, 1))
  | ⟨8, _⟩ => (0, true, 2, (1, 1))
  | ⟨9, _⟩ => (1, false, 0, (1, 1))
  | ⟨10, _⟩ => (1, false, 1, (1, 1))
  | ⟨11, _⟩ => (1, false, 2, (1, 1))
  | ⟨12, _⟩ => (1, true, 0, (1, 1))
  | ⟨13, _⟩ => (1, true, 1, (1, 1))
  | ⟨14, _⟩ => (1, true, 1, (5, 4))
  | ⟨15, _⟩ => (1, true, 1, (25, 16))
  | ⟨16, _⟩ => (1, true, 1, (125, 64))
  | ⟨17, _⟩ => (1, true, 1, (625, 256))
  | ⟨18, _⟩ => (1, true, 2, (1, 1))
  | _ => (1, true, 2, (5, 4))

def findState? (tp : Fin 2) (bp : Bool) (k : Fin 3) (es : QN) : Option (Fin 20) :=
  (List.finRange 20).find? fun s ↦
    let st := stateSpec s
    st.1 == tp && st.2.1 == bp && st.2.2.1 == k && qEq st.2.2.2 es

def nextState (s : Fin 20) (bnew : Bool) : Option (Fin 20) :=
  let (tp, bp, k, es) := stateSpec s
  let esNew := qMul es (lrN k bnew)
  if qLt esNew (5, 2) then
    findState? (tauStarQ k) bnew (mleTable tp bp (tauStarQ k) bnew) (qMax esNew (1, 1))
  else none

def rUb : Fin 20 → QN
  | ⟨0, _⟩ => (1319, 200)
  | ⟨1, _⟩ => (1319, 200)
  | ⟨2, _⟩ => (301, 40)
  | ⟨3, _⟩ => (281, 125)
  | ⟨4, _⟩ => (269, 100)
  | ⟨5, _⟩ => (69, 50)
  | ⟨6, _⟩ => (1319, 200)
  | ⟨7, _⟩ => (301, 40)
  | ⟨8, _⟩ => (703, 200)
  | ⟨9, _⟩ => (389, 125)
  | ⟨10, _⟩ => (769, 250)
  | ⟨11, _⟩ => (3799, 500)
  | ⟨12, _⟩ => (1319, 200)
  | ⟨13, _⟩ => (233, 25)
  | ⟨14, _⟩ => (2199, 250)
  | ⟨15, _⟩ => (7923, 1000)
  | ⟨16, _⟩ => (1617, 250)
  | ⟨17, _⟩ => (4043, 1000)
  | ⟨18, _⟩ => (703, 200)
  | _ => (69, 50)

def stepSumN (R : Fin 20 → QN) (s : Fin 20) : QN :=
  let k := (stateSpec s).2.2.1
  let tc := bitQN (tauStarQ k)
  let t1 := match nextState s true with
    | some s' => qMul (pbN true 3 tc) (R s')
    | none => (0, 1)
  let t2 := match nextState s false with
    | some s' => qMul (pbN false 3 tc) (R s')
    | none => (0, 1)
  qAdd t1 t2

lemma state_next_sound :
    ((List.finRange 20).all fun s ↦
      [true, false].all fun bnew ↦
      let (tp, bp, k, es) := stateSpec s
      let esNew := qMul es (lrN k bnew)
      if qLt esNew (5, 2) then
        match nextState s bnew with
        | some s' =>
          let st := stateSpec s'
          st.1 == tauStarQ k && st.2.1 == bnew &&
            st.2.2.1 == mleTable tp bp (tauStarQ k) bnew &&
            qEq st.2.2.2 (qMax esNew (1, 1))
        | none => false
      else nextState s bnew == none) = true := by
  decide

lemma state_init3_sound :
    ((List.finRange 10).all fun j ↦
      [true, false].all fun b₁ ↦
      (List.finRange 3).all fun k₂ ↦
      [true, false].all fun b₂ ↦
      (List.finRange 3).all fun k₃ ↦
      if qLt (lrN k₂ b₂) (5, 2) && adm3Bool b₁ (tauStarQ k₂) b₂ j k₃ then
        match findState? (tauStarQ k₂) b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
        | some s₃ =>
          let st := stateSpec s₃
          st.1 == tauStarQ k₂ && st.2.1 == b₂ && st.2.2.1 == k₃ &&
            qEq st.2.2.2 (qMax (lrN k₂ b₂) (1, 1))
        | none => false
      else true) = true := by
  decide

lemma rUb_valid :
    ((List.finRange 20).all fun s ↦
      qLe (qAdd (1, 1) (stepSumN rUb s)) (rUb s)) = true := by
  decide

def valK2N (b₁ : Bool) (j : Fin 10) (k₂ : Fin 3) : QN :=
  let t₂ := tauStarQ k₂
  let branch (b₂ : Bool) : QN :=
    if qLt (lrN k₂ b₂) (5, 2) then
      let m := maxFin3Q fun k₃ ↦
        if adm3Bool b₁ t₂ b₂ j k₃ then
          match findState? t₂ b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
          | some s₃ => rUb s₃
          | none => (0, 1)
        else (0, 1)
      qMul (pbN b₂ 3 (bitQN t₂)) m
    else (0, 1)
  qAdd (1, 1) (qAdd (branch true) (branch false))

def wBoxN (i j : Fin 10) (b₀ b₁ : Bool) : QN :=
  maxFin3Q fun k₂ ↦ if adm2Bool b₀ b₁ i j k₂ then valK2N b₁ j k₂ else (0, 1)

def cornerN (i j : Fin 10) (c₀ c₁ : QN) : QN :=
  let t (b₀ b₁ : Bool) := qMul (qMul (pbN b₀ 3 c₀) (pbN b₁ 3 c₁)) (wBoxN i j b₀ b₁)
  qAdd (2, 1) (qAdd (qAdd (t true true) (t true false)) (qAdd (t false true) (t false false)))

def boxUB (i j : Fin 10) : QN :=
  let lo₀ : QN := (i.1, 10)
  let hi₀ : QN := (i.1 + 1, 10)
  let lo₁ : QN := (j.1, 10)
  let hi₁ : QN := (j.1 + 1, 10)
  qMax (qMax (cornerN i j lo₀ lo₁) (cornerN i j lo₀ hi₁))
    (qMax (cornerN i j hi₀ lo₁) (cornerN i j hi₀ hi₁))

lemma boxUB_le :
    ((List.finRange 10).all fun i ↦
      (List.finRange 10).all fun j ↦
      qLe (boxUB i j) (19, 2)) = true := by
  decide

def rLb : Fin 20 → QN
  | ⟨0, _⟩ => (65746, 10000)
  | ⟨1, _⟩ => (65746, 10000)
  | ⟨2, _⟩ => (75021, 10000)
  | ⟨3, _⟩ => (22408, 10000)
  | ⟨4, _⟩ => (26814, 10000)
  | ⟨5, _⟩ => (13751, 10000)
  | ⟨6, _⟩ => (65746, 10000)
  | ⟨7, _⟩ => (75021, 10000)
  | ⟨8, _⟩ => (35038, 10000)
  | ⟨9, _⟩ => (31022, 10000)
  | ⟨10, _⟩ => (30659, 10000)
  | ⟨11, _⟩ => (75746, 10000)
  | ⟨12, _⟩ => (65746, 10000)
  | ⟨13, _⟩ => (92911, 10000)
  | ⟨14, _⟩ => (87688, 10000)
  | ⟨15, _⟩ => (78984, 10000)
  | ⟨16, _⟩ => (64477, 10000)
  | ⟨17, _⟩ => (40298, 10000)
  | ⟨18, _⟩ => (35038, 10000)
  | _ => (13751, 10000)

lemma rLb_valid :
    ((List.finRange 20).all fun s ↦
      qLe (rLb s) (qAdd (1, 1) (stepSumN rLb s)) && qLe (rUb s) (10, 1) &&
        qLe (rLb s) (10, 1)) = true := by
  decide

def init1Rem2LB (b₁ : Bool) : QN :=
  let k₂ := mleTable 1 true 1 b₁
  let t₂ := tauStarQ k₂
  let branch (b₂ : Bool) : QN :=
    if qLt (lrN k₂ b₂) (5, 2) then
      let m := match findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
        | some s₃ => rLb s₃
        | none => (0, 1)
      qMul (pbN b₂ 3 (bitQN t₂)) m
    else (0, 1)
  qAdd (1, 1) (qAdd (branch true) (branch false))

def init1ValLB : QN :=
  qAdd (1, 1)
    (qAdd (qMul (pbN true 3 (1, 1)) (init1Rem2LB true))
      (qMul (pbN false 3 (1, 1)) (init1Rem2LB false)))

lemma init1ValLB_ge : qLe (1912, 200) init1ValLB = true := by decide

lemma init1_states_exist :
    ([true, false].all fun b₁ ↦
      [true, false].all fun b₂ ↦
      let k₂ := mleTable 1 true 1 b₁
      let t₂ := tauStarQ k₂
      if qLt (lrN k₂ b₂) (5, 2) then
        match findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
        | some s₃ =>
          let st := stateSpec s₃
          st.1 == t₂ && st.2.1 == b₂ && st.2.2.1 == mleTable 1 b₁ t₂ b₂ &&
            qEq st.2.2.2 (qMax (lrN k₂ b₂) (1, 1))
        | none => false
      else true) = true := by
  decide

lemma boolToBit_def (b : Bool) : boolToBit b = if b then 1 else -1 := (rfl)

lemma qReal_def (p : QN) : qReal p = (p.1 : ℝ) / (p.2 : ℝ) := (rfl)

lemma qMul_def (a b : QN) : qMul a b = (a.1 * b.1, a.2 * b.2) := (rfl)

lemma qAdd_def (a b : QN) : qAdd a b = (a.1 * b.2 + b.1 * a.2, a.2 * b.2) := (rfl)

lemma qDiv_def (a b : QN) : qDiv a b = (a.1 * b.2, a.2 * b.1) := (rfl)

lemma qLe_def (a b : QN) : qLe a b = decide (a.1 * b.2 ≤ b.1 * a.2) := (rfl)

lemma qLt_def (a b : QN) : qLt a b = decide (a.1 * b.2 < b.1 * a.2) := (rfl)

lemma qEq_def (a b : QN) : qEq a b = decide (a.1 * b.2 = b.1 * a.2) := (rfl)

lemma qMax_def (a b : QN) : qMax a b = if qLe a b then b else a := (rfl)

lemma qMin_def (a b : QN) : qMin a b = if qLe a b then a else b := (rfl)

lemma a0N_def (k : Fin 4) :
    a0N k = match k.1 with
      | 0 => (11, 20)
      | 1 => (1, 5)
      | 2 => (7, 20)
      | _ => (1, 20) := by
  fin_cases k <;> rfl

lemma b0N_def (k : Fin 4) :
    b0N k = match k.1 with
      | 0 => (18, 25)
      | 1 => (1, 4)
      | 2 => (9, 10)
      | _ => (3, 5) := by
  fin_cases k <;> rfl

lemma qN_def (k : Fin 4) (t : QN) :
    qN k t =
      let a := a0N k
      let b := b0N k
      ((t.2 - t.1) * a.1 * b.2 + t.1 * b.1 * a.2, t.2 * a.2 * b.2) := (rfl)

lemma pbN_def (b : Bool) (k : Fin 4) (t : QN) :
    pbN b k t = let q := qN k t; if b then q else (q.2 - q.1, q.2) := (rfl)

lemma modelFin4_def (k : Fin 3) : modelFin4 k = ⟨k.1 + 1, by omega⟩ := (rfl)

lemma tauStarQ_def (k : Fin 3) :
    tauStarQ k = match k.1 with | 0 => 1 | 1 => 1 | _ => 0 := by
  fin_cases k <;> rfl

lemma bitQN_def (t : Fin 2) : bitQN t = (t.1, 1) := (rfl)

lemma lrN_def (k : Fin 3) (b : Bool) :
    lrN k b =
      qDiv (pbN b (modelFin4 k) (bitQN (tauStarQ k))) (pbN b 0 (bitQN (tauStarQ k))) := (rfl)

lemma maxFin3Q_def (f : Fin 3 → QN) : maxFin3Q f = qMax (f 0) (qMax (f 1) (f 2)) := (rfl)

lemma mlePairValN_def (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) (k : Fin 3) :
    mlePairValN t₀ b₀ t₁ b₁ k =
      qMul (pbN b₀ (modelFin4 k) (bitQN t₀)) (pbN b₁ (modelFin4 k) (bitQN t₁)) := (rfl)

lemma mleTable_def (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) :
    mleTable t₀ b₀ t₁ b₁ =
      let v0 := mlePairValN t₀ b₀ t₁ b₁ 0
      let v1 := mlePairValN t₀ b₀ t₁ b₁ 1
      let v2 := mlePairValN t₀ b₀ t₁ b₁ 2
      if qLt v1 v0 && qLt v2 v0 then 0
      else if qLt v0 v1 && qLt v2 v1 then 1 else 2 := (rfl)

lemma pbMinN_def (b : Bool) (k : Fin 4) (lo hi : QN) :
    pbMinN b k lo hi = qMin (pbN b k lo) (pbN b k hi) := (rfl)

lemma pbMaxN_def (b : Bool) (k : Fin 4) (lo hi : QN) :
    pbMaxN b k lo hi = qMax (pbN b k lo) (pbN b k hi) := (rfl)

lemma adm2Lo_def (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) :
    adm2Lo b₀ b₁ i j k =
      qMul (pbMinN b₀ (modelFin4 k) (i.1, 10) (i.1 + 1, 10))
        (pbMinN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10)) := (rfl)

lemma adm2Hi_def (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) :
    adm2Hi b₀ b₁ i j k =
      qMul (pbMaxN b₀ (modelFin4 k) (i.1, 10) (i.1 + 1, 10))
        (pbMaxN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10)) := (rfl)

lemma adm2Bool_def (b₀ b₁ : Bool) (i j : Fin 10) (k : Fin 3) :
    adm2Bool b₀ b₁ i j k =
      qLe (maxFin3Q (adm2Lo b₀ b₁ i j)) (adm2Hi b₀ b₁ i j k) := (rfl)

lemma adm3Lo_def (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) :
    adm3Lo b₁ t₂ b₂ j k =
      qMul (pbMinN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))
        (pbN b₂ (modelFin4 k) (bitQN t₂)) := (rfl)

lemma adm3Hi_def (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) :
    adm3Hi b₁ t₂ b₂ j k =
      qMul (pbMaxN b₁ (modelFin4 k) (j.1, 10) (j.1 + 1, 10))
        (pbN b₂ (modelFin4 k) (bitQN t₂)) := (rfl)

lemma adm3Bool_def (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) (j : Fin 10) (k : Fin 3) :
    adm3Bool b₁ t₂ b₂ j k =
      qLe (maxFin3Q (adm3Lo b₁ t₂ b₂ j)) (adm3Hi b₁ t₂ b₂ j k) := (rfl)

lemma stateSpec_def (s : Fin 20) :
    stateSpec s = match s.1 with
      | 0 => (0, false, 0, (1, 1))
      | 1 => (0, false, 0, (19, 9))
      | 2 => (0, false, 1, (1, 1))
      | 3 => (0, false, 1, (19, 9))
      | 4 => (0, false, 2, (1, 1))
      | 5 => (0, false, 2, (19, 9))
      | 6 => (0, true, 0, (1, 1))
      | 7 => (0, true, 1, (1, 1))
      | 8 => (0, true, 2, (1, 1))
      | 9 => (1, false, 0, (1, 1))
      | 10 => (1, false, 1, (1, 1))
      | 11 => (1, false, 2, (1, 1))
      | 12 => (1, true, 0, (1, 1))
      | 13 => (1, true, 1, (1, 1))
      | 14 => (1, true, 1, (5, 4))
      | 15 => (1, true, 1, (25, 16))
      | 16 => (1, true, 1, (125, 64))
      | 17 => (1, true, 1, (625, 256))
      | 18 => (1, true, 2, (1, 1))
      | _ => (1, true, 2, (5, 4)) := by
  fin_cases s <;> rfl

lemma findState?_def (tp : Fin 2) (bp : Bool) (k : Fin 3) (es : QN) :
    findState? tp bp k es =
      (List.finRange 20).find? fun s ↦
        let st := stateSpec s
        st.1 == tp && st.2.1 == bp && st.2.2.1 == k && qEq st.2.2.2 es := (rfl)

lemma nextState_def (s : Fin 20) (bnew : Bool) :
    nextState s bnew =
      let (tp, bp, k, es) := stateSpec s
      let esNew := qMul es (lrN k bnew)
      if qLt esNew (5, 2) then
        findState? (tauStarQ k) bnew (mleTable tp bp (tauStarQ k) bnew) (qMax esNew (1, 1))
      else none := (rfl)

lemma rUb_def (s : Fin 20) :
    rUb s = match s.1 with
      | 0 => (1319, 200)
      | 1 => (1319, 200)
      | 2 => (301, 40)
      | 3 => (281, 125)
      | 4 => (269, 100)
      | 5 => (69, 50)
      | 6 => (1319, 200)
      | 7 => (301, 40)
      | 8 => (703, 200)
      | 9 => (389, 125)
      | 10 => (769, 250)
      | 11 => (3799, 500)
      | 12 => (1319, 200)
      | 13 => (233, 25)
      | 14 => (2199, 250)
      | 15 => (7923, 1000)
      | 16 => (1617, 250)
      | 17 => (4043, 1000)
      | 18 => (703, 200)
      | _ => (69, 50) := by
  fin_cases s <;> rfl

lemma stepSumN_def (R : Fin 20 → QN) (s : Fin 20) :
    stepSumN R s =
      let k := (stateSpec s).2.2.1
      let tc := bitQN (tauStarQ k)
      let t1 := match nextState s true with
        | some s' => qMul (pbN true 3 tc) (R s')
        | none => (0, 1)
      let t2 := match nextState s false with
        | some s' => qMul (pbN false 3 tc) (R s')
        | none => (0, 1)
      qAdd t1 t2 := (rfl)

lemma valK2N_def (b₁ : Bool) (j : Fin 10) (k₂ : Fin 3) :
    valK2N b₁ j k₂ =
      let t₂ := tauStarQ k₂
      let branch (b₂ : Bool) : QN :=
        if qLt (lrN k₂ b₂) (5, 2) then
          let m := maxFin3Q fun k₃ ↦
            if adm3Bool b₁ t₂ b₂ j k₃ then
              match findState? t₂ b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
              | some s₃ => rUb s₃
              | none => (0, 1)
            else (0, 1)
          qMul (pbN b₂ 3 (bitQN t₂)) m
        else (0, 1)
      qAdd (1, 1) (qAdd (branch true) (branch false)) := (rfl)

lemma wBoxN_def (i j : Fin 10) (b₀ b₁ : Bool) :
    wBoxN i j b₀ b₁ =
      maxFin3Q fun k₂ ↦ if adm2Bool b₀ b₁ i j k₂ then valK2N b₁ j k₂ else (0, 1) := (rfl)

lemma cornerN_def (i j : Fin 10) (c₀ c₁ : QN) :
    cornerN i j c₀ c₁ =
      let t (b₀ b₁ : Bool) := qMul (qMul (pbN b₀ 3 c₀) (pbN b₁ 3 c₁)) (wBoxN i j b₀ b₁)
      qAdd (2, 1)
        (qAdd (qAdd (t true true) (t true false)) (qAdd (t false true) (t false false))) := (rfl)

lemma boxUB_def (i j : Fin 10) :
    boxUB i j =
      let lo₀ : QN := (i.1, 10)
      let hi₀ : QN := (i.1 + 1, 10)
      let lo₁ : QN := (j.1, 10)
      let hi₁ : QN := (j.1 + 1, 10)
      qMax (qMax (cornerN i j lo₀ lo₁) (cornerN i j lo₀ hi₁))
        (qMax (cornerN i j hi₀ lo₁) (cornerN i j hi₀ hi₁)) := (rfl)

lemma rLb_def (s : Fin 20) :
    rLb s = match s.1 with
      | 0 => (65746, 10000)
      | 1 => (65746, 10000)
      | 2 => (75021, 10000)
      | 3 => (22408, 10000)
      | 4 => (26814, 10000)
      | 5 => (13751, 10000)
      | 6 => (65746, 10000)
      | 7 => (75021, 10000)
      | 8 => (35038, 10000)
      | 9 => (31022, 10000)
      | 10 => (30659, 10000)
      | 11 => (75746, 10000)
      | 12 => (65746, 10000)
      | 13 => (92911, 10000)
      | 14 => (87688, 10000)
      | 15 => (78984, 10000)
      | 16 => (64477, 10000)
      | 17 => (40298, 10000)
      | 18 => (35038, 10000)
      | _ => (13751, 10000) := by
  fin_cases s <;> rfl

lemma init1Rem2LB_def (b₁ : Bool) :
    init1Rem2LB b₁ =
      let k₂ := mleTable 1 true 1 b₁
      let t₂ := tauStarQ k₂
      let branch (b₂ : Bool) : QN :=
        if qLt (lrN k₂ b₂) (5, 2) then
          let m :=
            match findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
            | some s₃ => rLb s₃
            | none => (0, 1)
          qMul (pbN b₂ 3 (bitQN t₂)) m
        else (0, 1)
      qAdd (1, 1) (qAdd (branch true) (branch false)) := (rfl)

lemma init1ValLB_def :
    init1ValLB =
      qAdd (1, 1)
        (qAdd (qMul (pbN true 3 (1, 1)) (init1Rem2LB true))
          (qMul (pbN false 3 (1, 1)) (init1Rem2LB false))) := (rfl)

end Papers.arxiv_2608_18391

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Piecewise-Uniform Continuous-Density Parametric Family `cexFamily` -/

/-- Lower quantile `a₀(θ) = cdf (cexFamily θ) 0` of the counterexample family. -/
noncomputable def cexA0 (θ : ℝ) : ℝ :=
  if θ = 0 then 11 / 20 else if θ = 1 then 1 / 5 else if θ = 2 then 7 / 20 else 1 / 20

/-- Upper quantile `b₀(θ) = cdf (cexFamily θ) 1` of the counterexample family. -/
noncomputable def cexB0 (θ : ℝ) : ℝ :=
  if θ = 0 then 18 / 25 else if θ = 1 then 1 / 4 else if θ = 2 then 9 / 10 else 3 / 5

/-- Definitional formula for `cexA0`. -/
theorem cexA0_def (θ : ℝ) :
    cexA0 θ =
      if θ = 0 then 11 / 20 else if θ = 1 then 1 / 5 else if θ = 2 then 7 / 20 else 1 / 20 :=
  (rfl)

/-- Definitional formula for `cexB0`. -/
theorem cexB0_def (θ : ℝ) :
    cexB0 θ =
      if θ = 0 then 18 / 25 else if θ = 1 then 1 / 4 else if θ = 2 then 9 / 10 else 3 / 5 :=
  (rfl)

/-- Piecewise-uniform probability density on `[-1, 2]` with masses `a₀`, `b₀ - a₀`, `1 - b₀`
on `[-1, 0]`, `(0, 1]`, and `(1, 2]`. -/
noncomputable def cexDensity (θ x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-1 : ℝ) 0 then cexA0 θ
  else if x ∈ Set.Ioc (0 : ℝ) 1 then cexB0 θ - cexA0 θ
  else if x ∈ Set.Ioc (1 : ℝ) 2 then 1 - cexB0 θ
  else 0

/-- Definitional formula for `cexDensity`. -/
theorem cexDensity_def (θ x : ℝ) :
    cexDensity θ x =
      if x ∈ Set.Icc (-1 : ℝ) 0 then cexA0 θ
      else if x ∈ Set.Ioc (0 : ℝ) 1 then cexB0 θ - cexA0 θ
      else if x ∈ Set.Ioc (1 : ℝ) 2 then 1 - cexB0 θ
      else 0 :=
  (rfl)

/-- Parametric continuous-density probability measure family `cexFamily θ`. -/
noncomputable def cexFamily (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (cexDensity θ x))

/-- Definitional formula for `cexFamily`. -/
theorem cexFamily_def (θ : ℝ) :
    cexFamily θ = volume.withDensity (fun x ↦ ENNReal.ofReal (cexDensity θ x)) :=
  (rfl)

private lemma cexA0_pos (θ : ℝ) : 0 < cexA0 θ := by
  rw [cexA0_def]; split_ifs <;> norm_num

private lemma cexA0_lt_cexB0 (θ : ℝ) : cexA0 θ < cexB0 θ := by
  rw [cexA0_def, cexB0_def]; split_ifs <;> norm_num

private lemma cexB0_lt_one (θ : ℝ) : cexB0 θ < 1 := by
  rw [cexB0_def]; split_ifs <;> norm_num

private lemma cexDensity_nonneg (θ x : ℝ) : 0 ≤ cexDensity θ x := by
  rw [cexDensity_def]
  have h1 := cexA0_pos θ
  have h2 := cexA0_lt_cexB0 θ
  have h3 := cexB0_lt_one θ
  split_ifs <;> linarith

private lemma measurable_cexDensity (θ : ℝ) : Measurable (cexDensity θ) := by
  have heq : cexDensity θ = fun x ↦
      if x ∈ Set.Icc (-1 : ℝ) 0 then cexA0 θ
      else if x ∈ Set.Ioc (0 : ℝ) 1 then cexB0 θ - cexA0 θ
      else if x ∈ Set.Ioc (1 : ℝ) 2 then 1 - cexB0 θ
      else 0 := by
    ext x; exact cexDensity_def θ x
  rw [heq]
  exact Measurable.ite measurableSet_Icc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const
      (Measurable.ite measurableSet_Ioc measurable_const measurable_const))

private lemma cexDensity_eq_indicators (θ x : ℝ) :
    cexDensity θ x =
      (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ cexA0 θ) x +
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ cexB0 θ - cexA0 θ) x +
        (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ 1 - cexB0 θ) x := by
  rw [cexDensity_def]
  by_cases h1 : x ∈ Set.Icc (-1 : ℝ) 0
  · have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := fun hx ↦ by linarith [h1.2, hx.1]
    have h3 : x ∉ Set.Ioc (1 : ℝ) 2 := fun hx ↦ by linarith [h1.2, hx.1]
    simp [h1, h2, h3]
  · by_cases h2 : x ∈ Set.Ioc (0 : ℝ) 1
    · have h3 : x ∉ Set.Ioc (1 : ℝ) 2 := fun hx ↦ by linarith [h2.2, hx.1]
      simp [h1, h2, h3]
    · by_cases h3 : x ∈ Set.Ioc (1 : ℝ) 2 <;> simp [h1, h2, h3]

private lemma ofReal_cexDensity_eq (θ x : ℝ) :
    ENNReal.ofReal (cexDensity θ x) =
      (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ ENNReal.ofReal (cexA0 θ)) x +
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (cexB0 θ - cexA0 θ)) x +
        (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (1 - cexB0 θ)) x := by
  rw [cexDensity_eq_indicators]
  have ha := (cexA0_pos θ).le
  have hb := sub_nonneg.mpr (cexA0_lt_cexB0 θ).le
  have hc := sub_nonneg.mpr (cexB0_lt_one θ).le
  have h1 : 0 ≤ (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ cexA0 θ) x :=
    Set.indicator_nonneg (fun _ _ ↦ ha) x
  have h2 : 0 ≤ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ cexB0 θ - cexA0 θ) x :=
    Set.indicator_nonneg (fun _ _ ↦ hb) x
  have h3 : 0 ≤ (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ 1 - cexB0 θ) x :=
    Set.indicator_nonneg (fun _ _ ↦ hc) x
  rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2]
  simp only [Set.indicator_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

/-- Every `cexFamily θ` is a probability measure. -/
instance instIsProbabilityMeasureCexFamily (θ : ℝ) : IsProbabilityMeasure (cexFamily θ) := by
  refine ⟨?_⟩
  rw [cexFamily_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  let f1 : ℝ → ℝ≥0∞ := (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ ENNReal.ofReal (cexA0 θ))
  let f2 : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (cexB0 θ - cexA0 θ))
  let f3 : ℝ → ℝ≥0∞ := (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (1 - cexB0 θ))
  have heq : (fun x ↦ ENNReal.ofReal (cexDensity θ x)) = fun x ↦ f1 x + f2 x + f3 x :=
    funext (ofReal_cexDensity_eq θ)
  have hm1 : Measurable f1 := measurable_const.indicator measurableSet_Icc
  have hm2 : Measurable f2 := measurable_const.indicator measurableSet_Ioc
  have hm3 : Measurable f3 := measurable_const.indicator measurableSet_Ioc
  rw [heq]
  have hadd12 : ∀ x, f1 x + f2 x + f3 x = (f1 + f2) x + f3 x := fun _ ↦ rfl
  have hadd1 : ∀ x, (f1 + f2) x = f1 x + f2 x := fun _ ↦ rfl
  simp_rw [hadd12]
  rw [lintegral_add_left (hm1.add hm2)]
  simp_rw [hadd1]
  rw [lintegral_add_left hm1]
  dsimp only [f1, f2, f3]
  rw [lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioc, setLIntegral_const, setLIntegral_const,
    setLIntegral_const, Real.volume_Icc, Real.volume_Ioc, Real.volume_Ioc]
  norm_num [ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add (cexA0_pos θ).le (sub_nonneg.mpr (cexA0_lt_cexB0 θ).le),
    ← ENNReal.ofReal_add (add_nonneg (cexA0_pos θ).le (sub_nonneg.mpr (cexA0_lt_cexB0 θ).le))
      (sub_nonneg.mpr (cexB0_lt_one θ).le)]
  ring_nf
  exact ENNReal.ofReal_one

private lemma cdf_cexFamily_neg_two (θ : ℝ) : cdf (cexFamily θ) (-2) = 0 := by
  rw [cdf_eq_real, measureReal_def, cexFamily_def,
    withDensity_apply _ (measurableSet_Iic : MeasurableSet (Set.Iic (-2 : ℝ)))]
  have hzero : ∫⁻ x in Set.Iic (-2 : ℝ), ENNReal.ofReal (cexDensity θ x) ∂volume = 0 := by
    refine (setLIntegral_eq_zero_iff (measurableSet_Iic : MeasurableSet (Set.Iic (-2 : ℝ)))
      (measurable_cexDensity θ).ennreal_ofReal).mpr ?_
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Set.mem_Iic] at hx
    rw [cexDensity_def]
    have h1 : x ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ by linarith [hx, h.1]
    have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [hx, h.1]
    have h3 : x ∉ Set.Ioc (1 : ℝ) 2 := fun h ↦ by linarith [hx, h.1]
    simp [h1, h2, h3]
  simp [hzero]

private lemma cdf_cexFamily_zero (θ : ℝ) : cdf (cexFamily θ) 0 = cexA0 θ := by
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    (cexFamily_def θ) (measurable_cexDensity θ).aemeasurable
    (Eventually.of_forall (cexDensity_nonneg θ)) (-2) 0
  rw [cdf_cexFamily_neg_two, sub_zero, intervalIntegral.integral_of_le (by norm_num)] at hsub
  have hcongr : ∫ t in Set.Ioc (-2 : ℝ) 0, cexDensity θ t =
      ∫ t in Set.Ioc (-2 : ℝ) 0, (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ cexA0 θ) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [cexDensity_def]
    have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [ht.2, h.1]
    have h3 : t ∉ Set.Ioc (1 : ℝ) 2 := fun h ↦ by linarith [ht.2, h.1]
    by_cases h1 : t ∈ Set.Icc (-1 : ℝ) 0 <;> simp [h1, h2, h3]
  rw [hsub, hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter' : Set.Ioc (-2 : ℝ) 0 ∩ Set.Icc (-1 : ℝ) 0 = Set.Icc (-1 : ℝ) 0 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, h2⟩
  rw [hinter', setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]
  norm_num

/-- Exact closed-form CDF of `cexFamily θ` on `[0, 1]`. -/
theorem cdf_cexFamily_of_mem {θ τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    cdf (cexFamily θ) τ = (1 - τ) * cexA0 θ + τ * cexB0 θ := by
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    (cexFamily_def θ) (measurable_cexDensity θ).aemeasurable
    (Eventually.of_forall (cexDensity_nonneg θ)) 0 τ
  rw [cdf_cexFamily_zero, intervalIntegral.integral_of_le hτ.1] at hsub
  have hcongr : ∫ t in Set.Ioc 0 τ, cexDensity θ t =
      ∫ _ in Set.Ioc 0 τ, (cexB0 θ - cexA0 θ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [cexDensity_def]
    have h1 : t ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ by linarith [ht.1, h.2]
    have h2 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hτ.2⟩
    simp [h1, h2]
  rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc] at hsub
  have hreal : (ENNReal.ofReal (τ - 0)).toReal = τ := by
    rw [sub_zero, ENNReal.toReal_ofReal hτ.1]
  rw [hreal] at hsub
  linarith

private lemma cdf_cexFamily_mem_Ioo {θ τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    cdf (cexFamily θ) τ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cdf_cexFamily_of_mem hτ]
  have h1 := cexA0_pos θ
  have h2 := cexA0_lt_cexB0 θ
  have h3 := cexB0_lt_one θ
  have hτ0 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  constructor
  · nlinarith [hτ.1]
  · nlinarith [hτ.1]

/-! ### 2. Log-Sum Convexity and Exact `aquteOptThresh` on `{1, 2, 3}` -/

private lemma logSum_convex_two {x₀ x₁ y₀ y₁ t : ℝ} (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) * x₀ + t * x₁) *
        Real.log (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁)) ≤
      (1 - t) * (x₀ * Real.log (x₀ / y₀)) + t * (x₁ * Real.log (x₁ / y₁)) := by
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hx : 0 < (1 - t) * x₀ + t * x₁ := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simpa using hx₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hx₀.le) (mul_pos hpos hx₁)
  have hy : 0 < (1 - t) * y₀ + t * y₁ := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simpa using hy₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hy₀.le) (mul_pos hpos hy₁)
  have hlog0 : (1 - t) * x₀ * (Real.log (x₀ / y₀) - Real.log (((1 - t) * x₀ + t * x₁) /
      ((1 - t) * y₀ + t * y₁))) ≥
      (1 - t) * (x₀ - y₀ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) := by
    have hpos : 0 < y₀ * ((1 - t) * x₀ + t * x₁) / (x₀ * ((1 - t) * y₀ + t * y₁)) :=
      div_pos (mul_pos hy₀ hx) (mul_pos hx₀ hy)
    have hle := Real.log_le_sub_one_of_pos hpos
    have hlog_eq : Real.log (x₀ / y₀) -
        Real.log (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁)) =
        -Real.log (y₀ * ((1 - t) * x₀ + t * x₁) / (x₀ * ((1 - t) * y₀ + t * y₁))) := by
      rw [Real.log_div hx₀.ne' hy₀.ne', Real.log_div hx.ne' hy.ne',
        Real.log_div (mul_pos hy₀ hx).ne' (mul_pos hx₀ hy).ne',
        Real.log_mul hy₀.ne' hx.ne', Real.log_mul hx₀.ne' hy.ne']
      ring
    rw [hlog_eq]
    have h1 : 1 - y₀ * ((1 - t) * x₀ + t * x₁) / (x₀ * ((1 - t) * y₀ + t * y₁)) ≤
        -Real.log (y₀ * ((1 - t) * x₀ + t * x₁) / (x₀ * ((1 - t) * y₀ + t * y₁))) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 hx₀.le)
    have hring : (1 - t) * x₀ *
        (1 - y₀ * ((1 - t) * x₀ + t * x₁) / (x₀ * ((1 - t) * y₀ + t * y₁))) =
        (1 - t) * (x₀ - y₀ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) := by
      field_simp [hx₀.ne', hy.ne']
    linarith [h2, hring]
  have hlog1 : t * x₁ * (Real.log (x₁ / y₁) - Real.log (((1 - t) * x₀ + t * x₁) /
      ((1 - t) * y₀ + t * y₁))) ≥
      t * (x₁ - y₁ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) := by
    have hpos : 0 < y₁ * ((1 - t) * x₀ + t * x₁) / (x₁ * ((1 - t) * y₀ + t * y₁)) :=
      div_pos (mul_pos hy₁ hx) (mul_pos hx₁ hy)
    have hle := Real.log_le_sub_one_of_pos hpos
    have hlog_eq : Real.log (x₁ / y₁) -
        Real.log (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁)) =
        -Real.log (y₁ * ((1 - t) * x₀ + t * x₁) / (x₁ * ((1 - t) * y₀ + t * y₁))) := by
      rw [Real.log_div hx₁.ne' hy₁.ne', Real.log_div hx.ne' hy.ne',
        Real.log_div (mul_pos hy₁ hx).ne' (mul_pos hx₁ hy).ne',
        Real.log_mul hy₁.ne' hx.ne', Real.log_mul hx₁.ne' hy.ne']
      ring
    rw [hlog_eq]
    have h1 : 1 - y₁ * ((1 - t) * x₀ + t * x₁) / (x₁ * ((1 - t) * y₀ + t * y₁)) ≤
        -Real.log (y₁ * ((1 - t) * x₀ + t * x₁) / (x₁ * ((1 - t) * y₀ + t * y₁))) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.1 hx₁.le)
    have hring : t * x₁ *
        (1 - y₁ * ((1 - t) * x₀ + t * x₁) / (x₁ * ((1 - t) * y₀ + t * y₁))) =
        t * (x₁ - y₁ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) := by
      field_simp [hx₁.ne', hy.ne']
    linarith [h2, hring]
  have hsum : (1 - t) * (x₀ - y₀ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) +
      t * (x₁ - y₁ * (((1 - t) * x₀ + t * x₁) / ((1 - t) * y₀ + t * y₁))) = 0 := by
    field_simp [hy.ne']
    ring
  linarith

private lemma binaryKLDiv_linear_le {p₀ p₁ q₀ q₁ t : ℝ}
    (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryKLDiv ((1 - t) * p₀ + t * p₁) ((1 - t) * q₀ + t * q₁) ≤
      (1 - t) * binaryKLDiv p₀ q₀ + t * binaryKLDiv p₁ q₁ := by
  have h1 := logSum_convex_two hp₀.1 hp₁.1 hq₀.1 hq₁.1 ht
  have h2 := logSum_convex_two (sub_pos.mpr hp₀.2) (sub_pos.mpr hp₁.2)
    (sub_pos.mpr hq₀.2) (sub_pos.mpr hq₁.2) ht
  have hp_eq : 1 - ((1 - t) * p₀ + t * p₁) = (1 - t) * (1 - p₀) + t * (1 - p₁) := by ring
  have hq_eq : 1 - ((1 - t) * q₀ + t * q₁) = (1 - t) * (1 - q₀) + t * (1 - q₁) := by ring
  rw [binaryKLDiv_def, binaryKLDiv_def, binaryKLDiv_def, hp_eq, hq_eq]
  linarith

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt (fun t ↦ Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hx2 : 0 < 1 - x := by linarith [hx.2, hu1]
      have hd1 : HasDerivAt (fun t ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hd2 : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have hd : HasDerivAt (fun t ↦ (1 + t) / (1 - t))
          ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
        hd1.div hd2 hx2.ne'
      have hlog := hd.log (div_pos hx1 hx2).ne'
      refine hlog.congr_deriv ?_
      have hxsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hu1]
      field_simp [hx1.ne', hx2.ne', hxsq]
      ring
    have hlow : 2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
      let g : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t
      let g' : ℝ → ℝ := fun x ↦ 2 * x ^ 2 / (1 - x ^ 2)
      have hg_cont : ContinuousOn g (Set.Icc 0 u) := by
        refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
        exact fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
      have hg_diff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt g (g' x) x := by
        intro x hx
        have hd := (hdiff x ⟨hx.1.le, hx.2.le⟩).sub ((hasDerivAt_id x).const_mul 2)
        refine hd.congr_deriv ?_
        have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hu1]
        dsimp only [g']
        field_simp [hx2]
        ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hu_pos hg_cont hg_diff
      have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2, hu1]
      have hnonneg : 0 ≤ g' c := div_nonneg (by positivity) hc2.le
      rw [hslope] at hnonneg
      have hsub : 0 ≤ g u - g 0 := (div_nonneg_iff.mp hnonneg).elim
        (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hu_pos)))
      dsimp only [g] at hsub
      linarith [show Real.log ((1 + (0 : ℝ)) / (1 - 0)) - 2 * 0 = 0 by simp]
    have hupp : Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
      let h : ℝ → ℝ := fun t ↦ 2 * t + 2 * t ^ 3 / (3 * (1 - u ^ 2)) - Real.log ((1 + t) / (1 - t))
      let h' : ℝ → ℝ := fun x ↦ 2 + 2 * x ^ 2 / (1 - u ^ 2) - 2 / (1 - x ^ 2)
      have hh_cont : ContinuousOn h (Set.Icc 0 u) := by
        refine ContinuousOn.sub ?_ (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        exact ((continuous_const.mul continuous_id).add
          ((continuous_const.mul (continuous_pow 3)).div_const _)).continuousOn
      have hh_diff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt h (h' x) x := by
        intro x hx
        have h1 : HasDerivAt (fun t ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
        have h2 : HasDerivAt (fun t ↦ 2 * t ^ 3 / (3 * (1 - u ^ 2)))
            (2 * x ^ 2 / (1 - u ^ 2)) x := by
          have hd := ((hasDerivAt_pow 3 x).const_mul 2).div_const (3 * (1 - u ^ 2))
          refine hd.congr_deriv ?_
          have hu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu0, hu1]
          field_simp [hu2]
          ring
        exact (h1.add h2).sub (hdiff x ⟨hx.1.le, hx.2.le⟩)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hu_pos hh_cont hh_diff
      have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2, hu1]
      have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu1]
      have hnonneg : 0 ≤ h' c := by
        have h_eq : h' c = 2 * c ^ 2 * ((u ^ 2 - c ^ 2) / ((1 - u ^ 2) * (1 - c ^ 2))) := by
          dsimp only [h']
          field_simp [hc2.ne', hu2.ne']
          ring
        rw [h_eq]
        refine mul_nonneg (by positivity) (div_nonneg ?_ (mul_pos hu2 hc2).le)
        nlinarith [hc.1, hc.2]
      rw [hslope] at hnonneg
      have hsub : 0 ≤ h u - h 0 := (div_nonneg_iff.mp hnonneg).elim
        (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hu_pos)))
      dsimp only [h] at hsub
      linarith [show (2 : ℝ) * 0 + 2 * 0 ^ 3 / (3 * (1 - u ^ 2)) -
        Real.log ((1 + 0) / (1 - 0)) = 0 by simp]
    exact ⟨hlow, hupp⟩

private lemma log_ge_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    2 * ((r - 1) / (r + 1)) ≤ Real.log r := by
  set u := (r - 1) / (r + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have heq : (1 + u) / (1 - u) = r := by
    dsimp only [u]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  have h := (log_one_add_div_one_sub_bounds hu0 hu1).1
  rwa [heq] at h

private lemma log_le_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ 2 * ((r - 1) / (r + 1)) +
      2 * ((r - 1) / (r + 1)) ^ 3 / (3 * (1 - ((r - 1) / (r + 1)) ^ 2)) := by
  set u := (r - 1) / (r + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have heq : (1 + u) / (1 - u) = r := by
    dsimp only [u]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  have h := (log_one_add_div_one_sub_bounds hu0 hu1).2
  rwa [heq] at h

private lemma log_le_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log r ≤ -(2 * ((1 - r) / (1 + r))) := by
  have hge : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have h := log_ge_of_one_le hge
  have heq : (r⁻¹ - 1) / (r⁻¹ + 1) = (1 - r) / (1 + r) := by
    field_simp [hr0.ne', show r + 1 ≠ 0 by linarith]
  rw [Real.log_inv, heq] at h
  linarith

private lemma log_ge_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -(2 * ((1 - r) / (1 + r)) +
      2 * ((1 - r) / (1 + r)) ^ 3 / (3 * (1 - ((1 - r) / (1 + r)) ^ 2))) ≤ Real.log r := by
  have hge : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have h := log_le_of_one_le hge
  have heq : (r⁻¹ - 1) / (r⁻¹ + 1) = (1 - r) / (1 + r) := by
    field_simp [hr0.ne', show r + 1 ≠ 0 by linarith]
  rw [Real.log_inv, heq] at h
  linarith

private lemma oneBitKL_cexFamily_one_lt :
    oneBitKL cexFamily 0 1 0 < oneBitKL cexFamily 0 1 1 := by
  simp only [oneBitKL_def, klDistance_def, binaryKLDiv_def,
    cdf_cexFamily_of_mem ⟨le_rfl, zero_le_one⟩,
    cdf_cexFamily_of_mem ⟨zero_le_one, le_rfl⟩]
  have ha0 : cexA0 0 = 11 / 20 := by rw [cexA0_def]; norm_num
  have ha1 : cexA0 1 = 1 / 5 := by rw [cexA0_def]; norm_num
  have hb0 : cexB0 0 = 18 / 25 := by rw [cexB0_def]; norm_num
  have hb1 : cexB0 1 = 1 / 4 := by rw [cexB0_def]; norm_num
  simp only [ha0, ha1, hb0, hb1]
  have h1 := log_le_of_lt_one (r := (1 / 5 : ℝ) / (11 / 20)) (by norm_num) (by norm_num)
  have h2 := log_le_of_one_le (r := (1 - 1 / 5 : ℝ) / (1 - 11 / 20)) (by norm_num)
  have h3 := log_ge_of_lt_one (r := (1 / 4 : ℝ) / (18 / 25)) (by norm_num) (by norm_num)
  have h4 := log_ge_of_one_le (r := (1 - 1 / 4 : ℝ) / (1 - 18 / 25)) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  nlinarith

private lemma oneBitKL_cexFamily_two_lt :
    oneBitKL cexFamily 0 2 0 < oneBitKL cexFamily 0 2 1 := by
  simp only [oneBitKL_def, klDistance_def, binaryKLDiv_def,
    cdf_cexFamily_of_mem ⟨le_rfl, zero_le_one⟩,
    cdf_cexFamily_of_mem ⟨zero_le_one, le_rfl⟩]
  have ha0 : cexA0 0 = 11 / 20 := by rw [cexA0_def]; norm_num
  have ha2 : cexA0 2 = 7 / 20 := by rw [cexA0_def]; norm_num
  have hb0 : cexB0 0 = 18 / 25 := by rw [cexB0_def]; norm_num
  have hb2 : cexB0 2 = 9 / 10 := by rw [cexB0_def]; norm_num
  simp only [ha0, ha2, hb0, hb2]
  have h1 := log_le_of_lt_one (r := (7 / 20 : ℝ) / (11 / 20)) (by norm_num) (by norm_num)
  have h2 := log_le_of_one_le (r := (1 - 7 / 20 : ℝ) / (1 - 11 / 20)) (by norm_num)
  have h3 := log_ge_of_one_le (r := (9 / 10 : ℝ) / (18 / 25)) (by norm_num)
  have h4 := log_ge_of_lt_one (r := (1 - 9 / 10 : ℝ) / (1 - 18 / 25)) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  nlinarith

private lemma oneBitKL_cexFamily_three_lt :
    oneBitKL cexFamily 0 3 1 < oneBitKL cexFamily 0 3 0 := by
  simp only [oneBitKL_def, klDistance_def, binaryKLDiv_def,
    cdf_cexFamily_of_mem ⟨le_rfl, zero_le_one⟩,
    cdf_cexFamily_of_mem ⟨zero_le_one, le_rfl⟩]
  have ha0 : cexA0 0 = 11 / 20 := by rw [cexA0_def]; norm_num
  have ha3 : cexA0 3 = 1 / 20 := by rw [cexA0_def]; norm_num
  have hb0 : cexB0 0 = 18 / 25 := by rw [cexB0_def]; norm_num
  have hb3 : cexB0 3 = 3 / 5 := by rw [cexB0_def]; norm_num
  simp only [ha0, ha3, hb0, hb3]
  have h1 := log_ge_of_lt_one (r := (1 / 20 : ℝ) / (11 / 20)) (by norm_num) (by norm_num)
  have h2 := log_ge_of_one_le (r := (1 - 1 / 20 : ℝ) / (1 - 11 / 20)) (by norm_num)
  have h3 := log_le_of_lt_one (r := (3 / 5 : ℝ) / (18 / 25)) (by norm_num) (by norm_num)
  have h4 := log_le_of_one_le (r := (1 - 3 / 5 : ℝ) / (1 - 18 / 25)) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  nlinarith

private lemma oneBitKL_cexFamily_le_linear (θ τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    oneBitKL cexFamily 0 θ τ ≤
      (1 - τ) * oneBitKL cexFamily 0 θ 0 + τ * oneBitKL cexFamily 0 θ 1 := by
  rw [oneBitKL_def, klDistance_def, oneBitKL_def, klDistance_def, oneBitKL_def, klDistance_def]
  have h0_θ := cdf_cexFamily_mem_Ioo (θ := θ) ⟨le_rfl, zero_le_one⟩
  have h1_θ := cdf_cexFamily_mem_Ioo (θ := θ) ⟨zero_le_one, le_rfl⟩
  have h0_0 := cdf_cexFamily_mem_Ioo (θ := 0) ⟨le_rfl, zero_le_one⟩
  have h1_0 := cdf_cexFamily_mem_Ioo (θ := 0) ⟨zero_le_one, le_rfl⟩
  have hlin_θ : cdf (cexFamily θ) τ =
      (1 - τ) * cdf (cexFamily θ) 0 + τ * cdf (cexFamily θ) 1 := by
    rw [cdf_cexFamily_of_mem hτ, cdf_cexFamily_of_mem ⟨le_rfl, zero_le_one⟩,
      cdf_cexFamily_of_mem ⟨zero_le_one, le_rfl⟩]
    ring
  have hlin_0 : cdf (cexFamily 0) τ =
      (1 - τ) * cdf (cexFamily 0) 0 + τ * cdf (cexFamily 0) 1 := by
    rw [cdf_cexFamily_of_mem hτ, cdf_cexFamily_of_mem ⟨le_rfl, zero_le_one⟩,
      cdf_cexFamily_of_mem ⟨zero_le_one, le_rfl⟩]
    ring
  rw [hlin_θ, hlin_0]
  exact binaryKLDiv_linear_le h0_θ h1_θ h0_0 h1_0 hτ

/-- Optimal threshold for `θ = 1` on `[0, 1]` is `1`. -/
theorem aquteOptThresh_cexFamily_one :
    aquteOptThresh cexFamily 0 0 1 1 = 1 := by
  refine aquteOptThresh_eq_of_strictMax ⟨zero_le_one, le_rfl⟩ fun τ hτ hne ↦ ?_
  have hlt : τ < 1 := lt_of_le_of_ne hτ.2 hne
  have h1 : 0 < 1 - τ := sub_pos.mpr hlt
  calc oneBitKL cexFamily 0 1 τ
      ≤ (1 - τ) * oneBitKL cexFamily 0 1 0 + τ * oneBitKL cexFamily 0 1 1 :=
        oneBitKL_cexFamily_le_linear 1 τ hτ
    _ < (1 - τ) * oneBitKL cexFamily 0 1 1 + τ * oneBitKL cexFamily 0 1 1 := by
        linarith [mul_lt_mul_of_pos_left oneBitKL_cexFamily_one_lt h1]
    _ = oneBitKL cexFamily 0 1 1 := by ring

/-- Optimal threshold for `θ = 2` on `[0, 1]` is `1`. -/
theorem aquteOptThresh_cexFamily_two :
    aquteOptThresh cexFamily 0 0 1 2 = 1 := by
  refine aquteOptThresh_eq_of_strictMax ⟨zero_le_one, le_rfl⟩ fun τ hτ hne ↦ ?_
  have hlt : τ < 1 := lt_of_le_of_ne hτ.2 hne
  have h1 : 0 < 1 - τ := sub_pos.mpr hlt
  calc oneBitKL cexFamily 0 2 τ
      ≤ (1 - τ) * oneBitKL cexFamily 0 2 0 + τ * oneBitKL cexFamily 0 2 1 :=
        oneBitKL_cexFamily_le_linear 2 τ hτ
    _ < (1 - τ) * oneBitKL cexFamily 0 2 1 + τ * oneBitKL cexFamily 0 2 1 := by
        linarith [mul_lt_mul_of_pos_left oneBitKL_cexFamily_two_lt h1]
    _ = oneBitKL cexFamily 0 2 1 := by ring

/-- Optimal threshold for `θ = 3` on `[0, 1]` is `0`. -/
theorem aquteOptThresh_cexFamily_three :
    aquteOptThresh cexFamily 0 0 1 3 = 0 := by
  refine aquteOptThresh_eq_of_strictMax ⟨le_rfl, zero_le_one⟩ fun τ hτ hne ↦ ?_
  have hpos : 0 < τ := lt_of_le_of_ne hτ.1 hne.symm
  calc oneBitKL cexFamily 0 3 τ
      ≤ (1 - τ) * oneBitKL cexFamily 0 3 0 + τ * oneBitKL cexFamily 0 3 1 :=
        oneBitKL_cexFamily_le_linear 3 τ hτ
    _ < (1 - τ) * oneBitKL cexFamily 0 3 0 + τ * oneBitKL cexFamily 0 3 0 := by
        linarith [mul_lt_mul_of_pos_left oneBitKL_cexFamily_three_lt hpos]
    _ = oneBitKL cexFamily 0 3 0 := by ring
end Papers.arxiv_2608_18391
