/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.BQPClosure
public import Papers.arxiv_2606_19545.GaussElim
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Probability.SmallBias.Code
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-!
# Symmetric tensor code reduction for `GapMWC`

This module constructs the deterministic polynomial-time reduction `gapMWCReduction` from
3-CNF formulas to `(9 / 8)-GapMWC` instances (used to prove Theorem 2.4 of Austrin–Khot 2014,
`main.tex:151-154`, in `GapMWCHardness.lean`), together with its polynomial-time computability,
well-formedness, symmetric tensor weight dichotomy, and codeword weight decomposition.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM Finset Matrix

/-! ### Helper algebra on `ZMod 2` -/

theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> simp [boolToZMod2_false, boolToZMod2_true]

/-! ### Explicit reduction definitions -/

/-- Normalize a `CNF` formula by replacing the empty formula with a trivial 3-clause. -/
def normCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.isEmpty then [[(0, true), (0, true), (0, true)]] else φ

theorem normCNF_eq_of_pos {φ : CNF ℕ} (h : 0 < φ.length) : normCNF φ = φ := by
  unfold normCNF
  have : φ.isEmpty = false := by cases φ <;> simp_all
  simp [this]

theorem normCNF_of_isEmpty {φ : CNF ℕ} (h : φ.isEmpty = true) :
    normCNF φ = [[(0, true), (0, true), (0, true)]] := by
  simp [normCNF, h]

theorem length_normCNF_pos (φ : CNF ℕ) : 0 < (normCNF φ).length := by
  unfold normCNF
  cases φ with
  | nil => simp
  | cons c cs => simp

/-- Index of variable `v` inside the variable list `vs` (defaulting to `0`). -/
def varIdx (vs : List ℕ) (v : ℕ) : ℕ :=
  ((vs.zipIdx.filter fun p => p.1 == v).headD (0, 0)).2

theorem varIdx_spec {vs : List ℕ} {v : ℕ} (hv : v ∈ vs) :
    ∃ hlt : varIdx vs v < vs.length, vs[varIdx vs v]'hlt = v := by
  have hne : (vs.zipIdx.filter fun p => p.1 == v) ≠ [] := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    intro hempty
    have hmem : (vs[i], i) ∈ vs.zipIdx.filter (fun p => p.1 == vs[i]) := by
      rw [List.mem_filter]
      exact ⟨by rw [List.mem_zipIdx_iff_getElem?]; simp [hi], by simp⟩
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  cases hf : vs.zipIdx.filter (fun p => p.1 == v) with
  | nil => exact absurd hf hne
  | cons p ps =>
    have hp : p ∈ vs.zipIdx.filter (fun p => p.1 == v) := by rw [hf]; exact List.mem_cons_self
    obtain ⟨hpz, hpeq⟩ := List.mem_filter.mp hp
    rw [List.mem_zipIdx_iff_getElem?] at hpz
    have hlt : p.2 < vs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpz
      exact Option.some_ne_none p.1 hpz.symm
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hpz
    have hv_eq : p.1 = v := beq_iff_eq.mp hpeq
    have hidx : varIdx vs v = p.2 := by simp [varIdx, hf]
    refine ⟨hidx ▸ hlt, ?_⟩
    simpa only [hidx] using hpz.trans hv_eq

/-- Support indices of the affine linear form representing literal `l` over `vs`. -/
def litForm (vs : List ℕ) (l : Literal ℕ) : List ℕ :=
  if l.2 then [0, 1 + varIdx vs l.1] else [1 + varIdx vs l.1]

theorem litForm_apply (vs : List ℕ) (l : Literal ℕ) :
    litForm vs l = if l.2 then [0, 1 + varIdx vs l.1] else [1 + varIdx vs l.1] := by rfl

/-- Ordered list of symmetric basis index pairs `(0, 0)` and `(p, q)` with `p < q < N`. -/
def basisPairs (N : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: (List.range N).flatMap fun p =>
    ((List.range N).filter fun q => decide (p < q)).map fun q => (p, q)

theorem basisPairs_pos (N : ℕ) : 0 < (basisPairs N).length := by
  simp [basisPairs]

theorem basisPairs_getD_zero (N : ℕ) : (basisPairs N).getD 0 (0, 0) = (0, 0) := by
  simp [basisPairs]

theorem basisPairs_nodup (N : ℕ) : (basisPairs N).Nodup := by
  unfold basisPairs
  rw [List.nodup_cons]
  constructor
  · simp [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  · rw [List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
    · refine List.nodup_range.pairwise_of_forall_ne fun p₁ _ p₂ _ hne => ?_
      intro pq h1 h2
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      exact hne (Prod.mk.inj heq).1.symm

theorem mem_basisPairs_iff {N p q : ℕ} :
    (p, q) ∈ basisPairs N ↔ (p = 0 ∧ q = 0) ∨ (p < q ∧ q < N) := by
  simp only [basisPairs, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨p', hp', q', ⟨hq', hpq⟩, h1, h2⟩)
    · exact Or.inl h
    · subst h1; subst h2; exact Or.inr ⟨hpq, hq'⟩
  · rintro (h | ⟨hpq, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, by omega, q, ⟨hq, hpq⟩, rfl, rfl⟩

/-- `(a, b)` entry of the symmetric `𝔽₂` basis matrix indexed by pair `(p, q)`. -/
def basisMatEntry (p q a b : ℕ) : Bool :=
  if p == 0 && q == 0 then
    decide (a = 0 ∧ b = 0)
  else if p == 0 then
    (decide (a = 0 ∧ b = q)) ^^ (decide (a = q ∧ b = 0)) ^^ (decide (a = q ∧ b = q))
  else
    (decide (a = p ∧ b = q)) ^^ (decide (a = q ∧ b = p))

/-- Evaluation of the bilinear form defined by supports `S` and `T` on basis matrix `(p, q)`. -/
def quadFormEval (S T : List ℕ) (p q : ℕ) : Bool :=
  S.foldl (fun acc a => T.foldl (fun acc' b => acc' ^^ basisMatEntry p q a b) acc) false

/-- `(u, v)` entry of the small-bias tensor block for basis matrix `(p, q)`. -/
def tensorEntry (masks : List (List Bool)) (p q u v : ℕ) : Bool :=
  let rowU := masks.getD u []
  let rowV := masks.getD v []
  if p == 0 && q == 0 then
    rowU.getD 0 false && rowV.getD 0 false
  else if p == 0 then
    (rowU.getD 0 false && rowV.getD q false) ^^
      (rowU.getD q false && rowV.getD 0 false) ^^
      (rowU.getD q false && rowV.getD q false)
  else
    (rowU.getD p false && rowV.getD q false) ^^
      (rowU.getD q false && rowV.getD p false)

/-- Pair of quadratic clause-constraint bits for clause `j` evaluated on basis matrix `(p, q)`. -/
def clauseEqBits (vs : List ℕ) (n : ℕ) (p q j : ℕ) (c : Clause ℕ) : List Bool :=
  let l1 := c.getD 0 (0, true)
  let l2 := c.getD 1 (0, true)
  let l3 := c.getD 2 (0, true)
  let wj := 1 + n + j
  [basisMatEntry p q wj wj ^^ quadFormEval (litForm vs l1) (litForm vs l2) p q,
   quadFormEval [wj] (litForm vs l3) p q]

/-- Constant repetition factor balancing tensor and clause block weights in `gapMWCReduction`. -/
def gapRepFactor : ℕ := 3 * 2 ^ 75

theorem gapRepFactor_eq : gapRepFactor = 3 * 2 ^ 75 := by rfl

private def tensorRowBits (masks : List (List Bool)) (p q : ℕ) : List Bool :=
  (List.range masks.length).flatMap fun u =>
    (List.range masks.length).map fun v => tensorEntry masks p q u v

private def clauseRowBits (φ' : CNF ℕ) (p q : ℕ) : List Bool :=
  φ'.zipIdx.flatMap fun cj => clauseEqBits φ'.vars φ'.vars.length p q cj.2 cj.1

private def repeatBits (k : ℕ) (bs : List Bool) : List Bool :=
  (List.range k).flatMap fun _ => bs

/-- The deterministic polynomial-time reduction from `GapExactThreeSAT` to `(9 / 8)-GapMWC`. -/
def gapMWCReduction (φ : CNF ℕ) : GapMWCInstance :=
  let φ' := normCNF φ
  let n := φ'.vars.length
  let m := φ'.length
  let N := 1 + n + m
  let masks := poweringMasks N 16
  let L := masks.length
  let w := smallBiasDegree N 16
  let W2 := gapRepFactor * (L * L)
  let pairs := basisPairs N
  let entries : List (List Bool) :=
    pairs.map fun pq =>
      tensorRowBits masks pq.1 pq.2 ++ repeatBits W2 (clauseRowBits φ' pq.1 pq.2)
  let thresh : ℕ := 289 * 2 ^ (4 * w - 10)
  { rows := pairs.length
    cols := L * L + W2 * (2 * m)
    entries := entries
    threshold := thresh }

theorem gapMWCReduction_rows (φ : CNF ℕ) :
    (gapMWCReduction φ).rows =
      (basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).length := by
  rfl

theorem gapMWCReduction_cols (φ : CNF ℕ) :
    (gapMWCReduction φ).cols =
      let N := 1 + (normCNF φ).vars.length + (normCNF φ).length
      let L := (poweringMasks N 16).length
      L * L + gapRepFactor * (L * L) * (2 * (normCNF φ).length) := by
  rfl

theorem gapMWCReduction_threshold (φ : CNF ℕ) :
    (gapMWCReduction φ).threshold =
      289 *
        2 ^ (4 * smallBiasDegree (1 + (normCNF φ).vars.length + (normCNF φ).length) 16 - 10) := by
  rfl

/-! ### Polynomial-time computability (factored into small lemmas) -/

private theorem polytime_normCNF : ComputableInPolyTime normCNF encCNF encCNF := by
  unfold normCNF
  have hisEmpty : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))).comp
        (ComputableInPolyTime.of_eq fun _ => rfl))
      (fun _ => rfl)
  exact ComputableInPolyTime.ite' hisEmpty
    (ComputableInPolyTime.const [[(0, true), (0, true), (0, true)]])
    ComputableInPolyTime.id'

private theorem polytime_varIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => varIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  have hp1 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1)
      (encPair (encList encNat) encNat) (encList encNat) :=
    ComputableInPolyTime.fst (encList encNat) encNat
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hp1
  have htest : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2)
      (encPair (encPair (encList encNat) encNat) (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter fun q => q.1 == p.2)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip htest
  have hhead : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.zipIdx.filter fun q => q.1 == p.2).headD (0, 0))
      (encPair (encList encNat) encNat) (encPair encNat encUnary) :=
    (ComputableInPolyTime.headD (encL := encList (encPair encNat encUnary)) (0, 0)).comp hfilt
  exact hhead.snd'

private theorem polytime_basisMatEntry {α : Type} {enc : α ↪ List Bool}
    {p q a b : α → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => basisMatEntry (p x) (q x) (a x) (b x)) enc encBool := by
  unfold basisMatEntry
  have hpair (u₁ v₁ u₂ v₂ : α → ℕ)
      (hu₁ : ComputableInPolyTime u₁ enc encUnary) (hv₁ : ComputableInPolyTime v₁ enc encUnary)
      (hu₂ : ComputableInPolyTime u₂ enc encUnary) (hv₂ : ComputableInPolyTime v₂ enc encUnary) :
      ComputableInPolyTime (fun x => decide (u₁ x = v₁ x ∧ u₂ x = v₂ x)) enc encBool :=
    ComputableInPolyTime.decide_and
      (ComputableInPolyTime.decide_eq' hu₁ hv₁) (ComputableInPolyTime.decide_eq' hu₂ hv₂)
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encUnary :=
    ComputableInPolyTime.const 0
  have hc1 : ComputableInPolyTime (fun x => (p x == 0) && (q x == 0)) enc encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hp h0)
      (ComputableInPolyTime.unary_beq hq h0)
  have hc2 : ComputableInPolyTime (fun x => p x == 0) enc encBool :=
    ComputableInPolyTime.unary_beq hp h0
  have hb1 := hpair a (fun _ => 0) b (fun _ => 0) ha h0 hb h0
  have hb2 := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bool_xor.comp
      ((hpair a (fun _ => 0) b q ha h0 hb hq).prod
        (hpair a q b (fun _ => 0) ha hq hb h0))).prod
      (hpair a q b q ha hq hb hq))
  have hb3 := ComputableInPolyTime.bool_xor.comp
    ((hpair a p b q ha hp hb hq).prod (hpair a q b p ha hq hb hp))
  exact ComputableInPolyTime.ite' hc1 hb1 (ComputableInPolyTime.ite' hc2 hb2 hb3)

private theorem quadFormEval_eq_of_len_le_two (S T : List ℕ) (p q : ℕ)
    (hS : S.length ≤ 2) (hT : T.length ≤ 2) :
    quadFormEval S T p q =
      let s0 := S.getD 0 0
      let s1 := S.getD 1 0
      let t0 := T.getD 0 0
      let t1 := T.getD 1 0
      let hasS0 := decide (0 < S.length)
      let hasS1 := decide (1 < S.length)
      let hasT0 := decide (0 < T.length)
      let hasT1 := decide (1 < T.length)
      (hasS0 && hasT0 && basisMatEntry p q s0 t0) ^^
        (hasS0 && hasT1 && basisMatEntry p q s0 t1) ^^
        (hasS1 && hasT0 && basisMatEntry p q s1 t0) ^^
        (hasS1 && hasT1 && basisMatEntry p q s1 t1) := by
  match S, T with
  | [], [] => simp [quadFormEval]
  | [], [_] => simp [quadFormEval]
  | [], [_, _] => simp [quadFormEval]
  | [_], [] => simp [quadFormEval]
  | [_], [_] => simp [quadFormEval]
  | [_], [_, _] => simp [quadFormEval]
  | [_, _], [] => simp [quadFormEval]
  | [_, _], [_] => simp [quadFormEval]
  | [_, _], [_, _] => simp [quadFormEval]
  | _ :: _ :: _ :: _, _ => simp at hS
  | _, _ :: _ :: _ :: _ => simp at hT

private theorem length_litForm_le_two (vs : List ℕ) (l : Literal ℕ) :
    (litForm vs l).length ≤ 2 := by
  unfold litForm; split_ifs <;> simp

private theorem polytime_basisPairs :
    ComputableInPolyTime basisPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold basisPairs
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((List.range p.1).filter fun q => decide (p.2 < q)).map fun q => (p.2, q))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter fun q => decide (p.2 < q))
        (encPair encUnary encUnary) (encList encUnary) := by
      have hlt : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => decide (q.1.2 < q.2))
          (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
      exact ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) hlt
    exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)
  have hfm : ComputableInPolyTime
      (fun N : ℕ => (List.range N).flatMap fun p =>
        ((List.range N).filter fun q => decide (p < q)).map fun q => (p, q))
      encUnary (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range hinner
  exact (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
    ((ComputableInPolyTime.const (0, 0)).prod hfm)

private theorem polytime_tensorEntry {α : Type} {enc : α ↪ List Bool}
    {masks : α → List (List Bool)} {p q u v : α → ℕ}
    (hm : ComputableInPolyTime masks enc (encList encBits))
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => tensorEntry (masks x) (p x) (q x) (u x) (v x)) enc encBool := by
  unfold tensorEntry
  have hrowU := ComputableInPolyTime.listGetDWithInput hm hu []
  have hrowV := ComputableInPolyTime.listGetDWithInput hm hv []
  have hu0 := ComputableInPolyTime.bitsGetDWithInput hrowU (ComputableInPolyTime.const 0) false
  have hv0 := ComputableInPolyTime.bitsGetDWithInput hrowV (ComputableInPolyTime.const 0) false
  have hup := ComputableInPolyTime.bitsGetDWithInput hrowU hp false
  have hvp := ComputableInPolyTime.bitsGetDWithInput hrowV hp false
  have huq := ComputableInPolyTime.bitsGetDWithInput hrowU hq false
  have hvq := ComputableInPolyTime.bitsGetDWithInput hrowV hq false
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encUnary :=
    ComputableInPolyTime.const 0
  have hc1 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_beq hp h0) (ComputableInPolyTime.unary_beq hq h0)
  have hc2 := ComputableInPolyTime.unary_beq hp h0
  have hb1 := ComputableInPolyTime.bool_and' hu0 hv0
  have hb2 := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bool_xor.comp
      ((ComputableInPolyTime.bool_and' hu0 hvq).prod
        (ComputableInPolyTime.bool_and' huq hv0))).prod
      (ComputableInPolyTime.bool_and' huq hvq))
  have hb3 := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bool_and' hup hvq).prod (ComputableInPolyTime.bool_and' huq hvp))
  exact ComputableInPolyTime.ite' hc1 hb1 (ComputableInPolyTime.ite' hc2 hb2 hb3)

private theorem polytime_tensorRowBits :
    ComputableInPolyTime
      (fun mp : List (List Bool) × (ℕ × ℕ) => tensorRowBits mp.1 mp.2.1 mp.2.2)
      (encPair (encList encBits) (encPair encUnary encUnary)) encBits := by
  let encMP := encPair (encList encBits) (encPair encUnary encUnary)
  let encMPU := encPair encMP encUnary
  let encMPUV := encPair encMPU encUnary
  have hm : ComputableInPolyTime (fun mp : List (List Bool) × (ℕ × ℕ) => mp.1)
      encMP (encList encBits) := ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime (fun mp : List (List Bool) × (ℕ × ℕ) => mp.1.length)
      encMP encUnary := (ComputableInPolyTime.length_list encBits).comp hm
  have hentry : ComputableInPolyTime
      (fun x : ((List (List Bool) × (ℕ × ℕ)) × ℕ) × ℕ =>
        tensorEntry x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
      encMPUV encBool :=
    polytime_tensorEntry
      (hm.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hrowBits : ComputableInPolyTime
      (fun y : (List (List Bool) × (ℕ × ℕ)) × ℕ =>
        (List.range y.1.1.length).map fun v => tensorEntry y.1.1 y.1.2.1 y.1.2.2 y.2 v)
      encMPU (encList encBool) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hL.comp (ComputableInPolyTime.fst _ _))) hentry
  unfold tensorRowBits
  exact (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL)
    hrowBits).trans (bits_encList_polyTime encBool).2

private theorem polytime_clauseRowBits :
    ComputableInPolyTime
      (fun fp : CNF ℕ × (ℕ × ℕ) => clauseRowBits fp.1 fp.2.1 fp.2.2)
      (encPair encCNF (encPair encUnary encUnary)) (encList encBool) := by
  let encFP := encPair encCNF (encPair encUnary encUnary)
  let encCl := encList (encPair encNat encBool)
  let encAll := encPair encFP (encPair encCl encUnary)
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) :=
    Cslib.Complexity.SAT.computableInPolyTime_vars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    Cslib.Complexity.SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hzip : ComputableInPolyTime
      (fun fp : CNF ℕ × (ℕ × ℕ) => fp.1.zipIdx)
      encFP (encList (encPair encCl encUnary)) :=
    (ComputableInPolyTime.zipIdx encCl).comp
      ((ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _))
  have hcl : ComputableInPolyTime
      (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) =>
        clauseEqBits x.1.1.vars x.1.1.vars.length x.1.2.1 x.1.2.2 x.2.2 x.2.1)
      encAll (encList encBool) := by
    have hvs' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.1.1.vars)
        encAll (encList encNat) :=
      hvs.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hn' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.1.1.vars.length)
        encAll encUnary :=
      hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hp' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.1.2.1) encAll encUnary := by fun_prop
    have hq' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.1.2.2) encAll encUnary := by fun_prop
    have hc' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.2.1) encAll encCl := by fun_prop
    have hj' : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.2.2) encAll encUnary := by fun_prop
    have hwj : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => 1 + x.1.1.vars.length + x.2.2)
        encAll encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hn') hj'
    have hlit (k : ℕ) : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) =>
          litForm x.1.1.vars (x.2.1.getD k (0, true)))
        encAll (encList encUnary) := by
      have hl : ComputableInPolyTime
          (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => x.2.1.getD k (0, true))
          encAll (encPair encNat encBool) :=
        ComputableInPolyTime.listGetDWithInput hc' (ComputableInPolyTime.const k) (0, true)
      have hvi : ComputableInPolyTime
          (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) =>
            1 + varIdx x.1.1.vars (x.2.1.getD k (0, true)).1)
          encAll encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          (polytime_varIdx.comp (hvs'.prod hl.fst'))
      have hnil : ComputableInPolyTime
          (fun _ : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => ([] : List ℕ))
          encAll (encList encUnary) := ComputableInPolyTime.const []
      have hpos := (ComputableInPolyTime.cons encUnary).comp (hvi.prod hnil)
      have hneg := (ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.const 0).prod hpos)
      unfold litForm
      exact ComputableInPolyTime.ite' hl.snd' hneg hpos
    have hquad {S T : ((CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ)) → List ℕ}
        (hS : ComputableInPolyTime S encAll (encList encUnary))
        (hT : ComputableInPolyTime T encAll (encList encUnary))
        (hSlen : ∀ x, (S x).length ≤ 2) (hTlen : ∀ x, (T x).length ≤ 2) :
        ComputableInPolyTime (fun x => quadFormEval (S x) (T x) x.1.2.1 x.1.2.2)
          encAll encBool := by
      have hs0 := ComputableInPolyTime.listGetDWithInput hS (ComputableInPolyTime.const 0) 0
      have hs1 := ComputableInPolyTime.listGetDWithInput hS (ComputableInPolyTime.const 1) 0
      have ht0 := ComputableInPolyTime.listGetDWithInput hT (ComputableInPolyTime.const 0) 0
      have ht1 := ComputableInPolyTime.listGetDWithInput hT (ComputableInPolyTime.const 1) 0
      have hSL : ComputableInPolyTime (fun x => (S x).length) encAll encUnary :=
        (ComputableInPolyTime.length_list encUnary).comp hS
      have hTL : ComputableInPolyTime (fun x => (T x).length) encAll encUnary :=
        (ComputableInPolyTime.length_list encUnary).comp hT
      have hhasS0 : ComputableInPolyTime (fun x => decide (0 < (S x).length)) encAll encBool := by
        fun_prop
      have hhasS1 : ComputableInPolyTime (fun x => decide (1 < (S x).length)) encAll encBool := by
        fun_prop
      have hhasT0 : ComputableInPolyTime (fun x => decide (0 < (T x).length)) encAll encBool := by
        fun_prop
      have hhasT1 : ComputableInPolyTime (fun x => decide (1 < (T x).length)) encAll encBool := by
        fun_prop
      have hm00 := polytime_basisMatEntry hp' hq' hs0 ht0
      have hm01 := polytime_basisMatEntry hp' hq' hs0 ht1
      have hm10 := polytime_basisMatEntry hp' hq' hs1 ht0
      have hm11 := polytime_basisMatEntry hp' hq' hs1 ht1
      have ht00 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hhasS0 hhasT0) hm00
      have ht01 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hhasS0 hhasT1) hm01
      have ht10 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hhasS1 hhasT0) hm10
      have ht11 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hhasS1 hhasT1) hm11
      have hcomb := ComputableInPolyTime.bool_xor.comp
        ((ComputableInPolyTime.bool_xor.comp
          ((ComputableInPolyTime.bool_xor.comp (ht00.prod ht01)).prod ht10)).prod ht11)
      exact hcomb.of_enc_eq fun x => congrArg encBool
        (quadFormEval_eq_of_len_le_two (S x) (T x) x.1.2.1 x.1.2.2 (hSlen x) (hTlen x))
    have hdiag := polytime_basisMatEntry hp' hq' hwj hwj
    have hq12 := hquad (hlit 0) (hlit 1) (fun x => length_litForm_le_two _ _)
      (fun x => length_litForm_le_two _ _)
    have hsing : ComputableInPolyTime
        (fun x : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => [1 + x.1.1.vars.length + x.2.2])
        encAll (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp (hwj.prod (ComputableInPolyTime.const []))
    have hq3 := hquad hsing (hlit 2) (fun _ => by simp) (fun x => length_litForm_le_two _ _)
    have hb1 := ComputableInPolyTime.bool_xor.comp (hdiag.prod hq12)
    unfold clauseEqBits
    exact (ComputableInPolyTime.cons encBool).comp
      (hb1.prod ((ComputableInPolyTime.cons encBool).comp
        (hq3.prod (ComputableInPolyTime.const []))))
  unfold clauseRowBits
  exact ComputableInPolyTime.flatMapWithInput hzip hcl

private theorem polytime_repeatBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => repeatBits p.1 p.2)
      (encPair encUnary (encList encBool)) encBits := by
  unfold repeatBits
  exact (ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encBool)))
    ((ComputableInPolyTime.snd encUnary (encList encBool)).comp
      (ComputableInPolyTime.fst _ _))).trans (bits_encList_polyTime encBool).2

private theorem polytime_smallBias16 :
    ComputableInPolyTime (fun n : ℕ => smallBiasDegree n 16) encUnary encUnary := by
  unfold smallBiasDegree; fun_prop

private theorem polytime_threshOfDegree :
    ComputableInPolyTime (fun w : ℕ => 289 * 2 ^ (4 * w - 10)) encUnary encNat := by
  have hexp : ComputableInPolyTime (fun w : ℕ => 4 * w - 10) encUnary encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
      (ComputableInPolyTime.const 10)
  exact ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const 289).prod (ComputableInPolyTime.binary_two_pow.comp hexp))

private theorem polytime_mulGapRep :
    ComputableInPolyTime (fun x : ℕ => gapRepFactor * x) encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const gapRepFactor) ComputableInPolyTime.id'

private def gapMWCRow (φ : CNF ℕ) (pq : ℕ × ℕ) : List Bool :=
  let φ' := normCNF φ
  let N := 1 + φ'.vars.length + φ'.length
  let masks := poweringMasks N 16
  let L := masks.length
  let W2 := gapRepFactor * (L * L)
  tensorRowBits masks pq.1 pq.2 ++ repeatBits W2 (clauseRowBits φ' pq.1 pq.2)

private theorem gapMWCReduction_entries_eq (φ : CNF ℕ) :
    (gapMWCReduction φ).entries =
      (basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).map (gapMWCRow φ) := by
  rfl

section GapMWCPolyTime

attribute [local irreducible] encCNF encUnary encNat encBits encPair encList

private theorem polytime_gapMWC_N :
    ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + (normCNF φ).vars.length + (normCNF φ).length)
      encCNF encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (Cslib.Complexity.SAT.computableInPolyTime_vars_length polytime_normCNF))
    (Cslib.Complexity.SAT.computableInPolyTime_length polytime_normCNF)

private theorem polytime_gapMWC_masks :
    ComputableInPolyTime
      (fun φ : CNF ℕ => poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16)
      encCNF (encList encBits) :=
  (polytime_gapMWC_N.prod (ComputableInPolyTime.const 16)).trans poweringMasks_polyTime

private theorem polytime_gapMWC_L :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length)
      encCNF encUnary :=
  polytime_gapMWC_masks.trans (ComputableInPolyTime.length_list encBits)

private theorem polytime_gapMWC_W2 :
    ComputableInPolyTime
      (fun φ : CNF ℕ => gapRepFactor *
        ((poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length *
          (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length))
      encCNF encUnary :=
  (ComputableInPolyTime.unary_mul' polytime_gapMWC_L polytime_gapMWC_L).trans polytime_mulGapRep

private theorem polytime_gapMWC_rows :
    ComputableInPolyTime (fun φ : CNF ℕ => (gapMWCReduction φ).rows) encCNF encUnary :=
  ((polytime_gapMWC_N.trans polytime_basisPairs).trans
    (ComputableInPolyTime.length_list (encPair encUnary encUnary))).of_enc_eq fun φ =>
    congrArg encUnary (gapMWCReduction_rows φ).symm

private theorem polytime_gapMWC_cols :
    ComputableInPolyTime (fun φ : CNF ℕ => (gapMWCReduction φ).cols) encCNF encUnary :=
  (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' polytime_gapMWC_L polytime_gapMWC_L)
    (ComputableInPolyTime.unary_mul' polytime_gapMWC_W2
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (Cslib.Complexity.SAT.computableInPolyTime_length polytime_normCNF)))).of_enc_eq fun φ =>
    congrArg encUnary (gapMWCReduction_cols φ).symm

private theorem polytime_gapMWC_thresh :
    ComputableInPolyTime (fun φ : CNF ℕ => (gapMWCReduction φ).threshold) encCNF encNat :=
  ((polytime_gapMWC_N.trans polytime_smallBias16).trans polytime_threshOfDegree).of_enc_eq fun φ =>
    congrArg encNat (gapMWCReduction_threshold φ).symm

private theorem polytime_gapMWC_entries :
    ComputableInPolyTime (fun φ : CNF ℕ => (gapMWCReduction φ).entries)
      encCNF (encList encBits) := by
  have h1 :=
    (ComputableInPolyTime.fst encCNF (encPair encUnary encUnary)).trans polytime_gapMWC_masks
  have h2 := h1.prod (ComputableInPolyTime.snd encCNF (encPair encUnary encUnary))
  have htBits := h2.trans polytime_tensorRowBits
  have hqBits :=
    (((ComputableInPolyTime.fst encCNF (encPair encUnary encUnary)).trans polytime_normCNF).prod
      (ComputableInPolyTime.snd encCNF (encPair encUnary encUnary))).trans polytime_clauseRowBits
  have hrep :=
    (((ComputableInPolyTime.fst encCNF (encPair encUnary encUnary)).trans polytime_gapMWC_W2).prod
      hqBits).trans polytime_repeatBits
  have hrow : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => gapMWCRow p.1 p.2)
      (encPair encCNF (encPair encUnary encUnary)) encBits :=
    (ComputableInPolyTime.bitsAppend htBits hrep).of_enc_eq fun _ => rfl
  have hpairs := polytime_gapMWC_N.trans polytime_basisPairs
  exact (ComputableInPolyTime.mapWithInput (f := gapMWCRow) hpairs hrow).of_enc_eq fun φ =>
    congrArg (encList encBits) (gapMWCReduction_entries_eq φ).symm

theorem computableInPolyTime_gapMWCReduction :
    ComputableInPolyTime gapMWCReduction encCNF encGapMWCInstance :=
  (computableInPolyTime_GapMWCInstance_mk polytime_gapMWC_rows polytime_gapMWC_cols
    polytime_gapMWC_entries polytime_gapMWC_thresh).of_enc_eq fun φ =>
    congrArg encGapMWCInstance (by cases gapMWCReduction φ; rfl)

end GapMWCPolyTime

/-! ### Structural properties and codeword weight decomposition -/

theorem smallBiasDegree_ge_five {N : ℕ} (hN : 2 ≤ N) :
    5 ≤ smallBiasDegree N 16 := by
  unfold smallBiasDegree
  have h16 : 2 ^ 4 ≤ max 1 (N * 16) := by omega
  have hlog : 4 ≤ Nat.log 2 (max 1 (N * 16)) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h16
  omega

theorem threshold_mul_1024 {N : ℕ} (hN : 2 ≤ N) :
    let w := smallBiasDegree N 16
    let L := (poweringMasks N 16).length
    1024 * (289 * 2 ^ (4 * w - 10)) = 289 * L ^ 2 := by
  dsimp only
  have hw := smallBiasDegree_ge_five hN
  have hL : (poweringMasks N 16).length = (2 ^ smallBiasDegree N 16) ^ 2 :=
    (poweringMasks_size N 16).1
  rw [hL]
  have hpow : 1024 * 2 ^ (4 * smallBiasDegree N 16 - 10) = 2 ^ (4 * smallBiasDegree N 16) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, show 10 + (4 * smallBiasDegree N 16 - 10) =
      4 * smallBiasDegree N 16 by omega]
  calc 1024 * (289 * 2 ^ (4 * smallBiasDegree N 16 - 10))
      = 289 * (1024 * 2 ^ (4 * smallBiasDegree N 16 - 10)) := by ring
    _ = 289 * 2 ^ (4 * smallBiasDegree N 16) := by rw [hpow]
    _ = 289 * ((2 ^ smallBiasDegree N 16) ^ 2) ^ 2 := by
        rw [← pow_mul, ← pow_mul]; congr 2; ring

theorem basisMatEntry_zero_zero (a b : ℕ) :
    basisMatEntry 0 0 a b = decide (a = 0 ∧ b = 0) := by
  simp [basisMatEntry]

theorem basisMatEntry_symm (p q a b : ℕ) :
    basisMatEntry p q a b = basisMatEntry p q b a := by
  unfold basisMatEntry
  by_cases h1 : p = 0 ∧ q = 0
  · simp [h1.1, h1.2, and_comm]
  · by_cases hp0 : p = 0
    · have hq0 : q ≠ 0 := fun h => h1 ⟨hp0, h⟩
      have hq0b : (q == 0) = false := beq_eq_false_iff_ne.mpr hq0
      simp only [hp0, beq_self_eq_true, hq0b, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · rw [Bool.xor_comm]; simp only [and_comm]
      · simp only [and_comm]
    · have hp0b : (p == 0) = false := beq_eq_false_iff_ne.mpr hp0
      simp only [hp0b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.xor_comm]; simp only [and_comm]

theorem basisMatEntry_diag {p q a : ℕ} (hpq : (p = 0 ∧ q = 0) ∨ p < q) :
    basisMatEntry p q a a = basisMatEntry p q a 0 := by
  unfold basisMatEntry
  rcases hpq with ⟨rfl, rfl⟩ | hpq
  · simp
  · by_cases hp0 : p = 0
    · subst hp0
      have hq0 : q ≠ 0 := by omega
      simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq, hq0, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0; simp [hq0.symm]
      · by_cases haq : a = q
        · subst haq; simp [ha0, Ne.symm ha0]
        · simp [ha0, haq]
    · simp only [beq_iff_eq, hp0, ↓reduceIte]
      have hneq : p ≠ q := by omega
      by_cases ha : a = p
      · subst ha; simp [hneq, hp0, show 0 ≠ q by omega]
      · by_cases ha' : a = q
        · subst ha'; simp [hneq.symm, hp0, Ne.symm hp0]
        · simp [ha, ha']

theorem basisMatEntry_at_basis {p q p' q' : ℕ}
    (hpq : (p = 0 ∧ q = 0) ∨ p < q) (hpq' : (p' = 0 ∧ q' = 0) ∨ p' < q') :
    basisMatEntry p q p' q' = decide (p = p' ∧ q = q') := by
  unfold basisMatEntry
  rcases hpq with ⟨rfl, rfl⟩ | hpq <;> rcases hpq' with ⟨rfl, rfl⟩ | hpq'
  · simp
  · have hq'0 : 0 ≠ q' := by omega
    simp [hq'0, hq'0.symm]
  · by_cases hp0 : p = 0
    · subst hp0
      have hq0 : q ≠ 0 := by omega
      simp [hq0, hq0.symm]
    · simp [hp0, Ne.symm hp0, show q ≠ 0 by omega, show 0 ≠ q by omega]
  · by_cases hp0 : p = 0
    · subst hp0
      have hq0 : q ≠ 0 := by omega
      simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq, hq0, ↓reduceIte]
      by_cases hp'0 : p' = 0
      · subst hp'0
        have hq'0 : q' ≠ 0 := by omega
        by_cases hqq' : q = q'
        · subst hqq'; simp [hq'0, hq'0.symm]
        · simp [hq'0, hqq', Ne.symm hqq']
      · have hne : p' ≠ q' := by omega
        have hq'0 : q' ≠ 0 := by omega
        by_cases hqp' : p' = q
        · subst hqp'; simp [hp'0, Ne.symm hp'0, hq'0, hne, Ne.symm hne]
        · simp [hp'0, Ne.symm hp'0, hqp']
    · have hp0b : (p == 0) = false := beq_eq_false_iff_ne.mpr hp0
      simp only [hp0b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hne1 : ¬(p' = q ∧ q' = p) := by omega
      simp [hne1, show (p' = p ∧ q' = q) ↔ (p = p' ∧ q = q') by tauto]

private theorem boolToZMod2_quadFormEval (S T : List ℕ) (p q : ℕ) :
    boolToZMod2 (quadFormEval S T p q) =
      (S.map fun a => (T.map fun b => boolToZMod2 (basisMatEntry p q a b)).sum).sum := by
  have hinner (init : Bool) (a : ℕ) :
      boolToZMod2 (T.foldl (fun acc b => acc ^^ basisMatEntry p q a b) init) =
        boolToZMod2 init + (T.map fun b => boolToZMod2 (basisMatEntry p q a b)).sum := by
    induction T generalizing init with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, boolToZMod2_xor, add_assoc]
  have houter (init : Bool) :
      boolToZMod2 (S.foldl (fun acc a =>
        T.foldl (fun acc' b => acc' ^^ basisMatEntry p q a b) acc) init) =
        boolToZMod2 init +
          (S.map fun a => (T.map fun b => boolToZMod2 (basisMatEntry p q a b)).sum).sum := by
    induction S generalizing init with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, hinner, add_assoc]
  simpa [quadFormEval] using houter false

private theorem boolToZMod2_tensorEntry' {N : ℕ} (hN : 0 < N) (masks : List (List Bool))
    {p q : ℕ} (hpq : (p = 0 ∧ q = 0) ∨ (p < q ∧ q < N)) (u v : ℕ) :
    let E (r : ℕ) (a : Fin N) : ZMod 2 := boolToZMod2 ((masks.getD r []).getD a.val false)
    boolToZMod2 (tensorEntry masks p q u v) =
      ∑ a : Fin N, ∑ b : Fin N, E u a * boolToZMod2 (basisMatEntry p q a.val b.val) * E v b := by
  dsimp only
  have hterm (x y : Fin N) :
      (∑ a : Fin N, ∑ b : Fin N,
        boolToZMod2 ((masks.getD u []).getD a.val false) *
          boolToZMod2 (decide (a.val = x.val ∧ b.val = y.val)) *
          boolToZMod2 ((masks.getD v []).getD b.val false)) =
      boolToZMod2 ((masks.getD u []).getD x.val false) *
        boolToZMod2 ((masks.getD v []).getD y.val false) := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [boolToZMod2_true]
      · intro b _ hb
        have hbv : b.val ≠ y.val := fun h => hb (Fin.ext h)
        simp [hbv, boolToZMod2_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hav : a.val ≠ x.val := fun h => ha (Fin.ext h)
      simp [hav, boolToZMod2_false]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold tensorEntry basisMatEntry
  rcases hpq with ⟨rfl, rfl⟩ | ⟨hpq, hqN⟩
  · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, boolToZMod2_and]
    exact (hterm ⟨0, hN⟩ ⟨0, hN⟩).symm
  · by_cases hp0 : p = 0
    · subst hp0
      have hq0 : q ≠ 0 := by omega
      have hq0b : (q == 0) = false := beq_eq_false_iff_ne.mpr hq0
      simp only [beq_self_eq_true, hq0b, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        boolToZMod2_xor, boolToZMod2_and, mul_add, add_mul, Finset.sum_add_distrib]
      rw [hterm ⟨0, hN⟩ ⟨q, hqN⟩, hterm ⟨q, hqN⟩ ⟨0, hN⟩, hterm ⟨q, hqN⟩ ⟨q, hqN⟩]
    · have hp0b : (p == 0) = false := beq_eq_false_iff_ne.mpr hp0
      simp only [hp0b, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        boolToZMod2_xor, boolToZMod2_and, mul_add, add_mul, Finset.sum_add_distrib]
      rw [hterm ⟨p, by omega⟩ ⟨q, hqN⟩, hterm ⟨q, hqN⟩ ⟨p, by omega⟩]

/-- Small-bias weight bounds for `poweringMasks N 16` over `ZMod 2`. -/
theorem poweringMasks_weight_bounds {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ZMod 2) (hx : x ≠ 0) :
    let masks := poweringMasks N 16
    let L := masks.length
    let E (u : Fin L) (a : Fin N) : ZMod 2 := boolToZMod2 ((masks.getD u.val []).getD a.val false)
    15 * (L / 32) ≤ hammingNorm (fun u : Fin L => ∑ a : Fin N, E u a * x a) ∧
      hammingNorm (fun u : Fin L => ∑ a : Fin N, E u a * x a) ≤ 17 * (L / 32) := by
  dsimp only
  set masks := poweringMasks N 16
  set L := masks.length
  let G : Fin L → Fin N → Bool := fun u => ofList N (masks.getD u.val [])
  have hsb := isSmallBias_poweringMasks N (by decide : 0 < 16)
  have hdist := (isSmallBias_map_iff_hammingDist_sampleCode G (ε := 1 / (16 : ℝ))).mp hsb
  let xB : Fin N → Bool := fun a => zmod2ToBool (x a)
  have hxB : xB ≠ 0 := by
    intro h0
    apply hx
    funext a
    have ha : zmod2ToBool (x a) = false := congrFun h0 a
    rw [← boolToZMod2_zmod2ToBool (x a), ha, boolToZMod2_false]
    rfl
  have hbounds := hdist xB 0 hxB
  simp only [Fintype.card_fin] at hbounds
  have hdot (u : Fin L) :
      boolToZMod2 (sampleCode G xB u) = ∑ a : Fin N,
        boolToZMod2 ((masks.getD u.val []).getD a.val false) * x a := by
    rw [sampleCode_apply, dotProduct]
    have hsum : ∀ (s : Finset (Fin N)),
        boolToZMod2 (∑ a ∈ s, xB a * G u a) =
          ∑ a ∈ s, boolToZMod2 (G u a) * x a := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        change boolToZMod2 false = 0
        exact boolToZMod2_false
      | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change boolToZMod2 ((xB a && G u a) ^^ ∑ b ∈ s, xB b * G u b) = _
        rw [boolToZMod2_xor, boolToZMod2_and, ih, boolToZMod2_zmod2ToBool, mul_comm]
    simpa [G, ofList] using hsum Finset.univ
  have hnorm_eq :
      hammingNorm (fun u : Fin L => ∑ a : Fin N,
        boolToZMod2 ((masks.getD u.val []).getD a.val false) * x a) =
      hammingDist (sampleCode G xB) (sampleCode G 0) := by
    rw [map_zero, hammingDist_zero_right]
    simp only [hammingNorm]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hdot u]
    cases sampleCode G xB u
    · change boolToZMod2 false ≠ 0 ↔ false ≠ false
      simp [boolToZMod2_false]
    · change boolToZMod2 true ≠ 0 ↔ true ≠ false
      simp [boolToZMod2_true]
  have hw := smallBiasDegree_ge_five hN
  have hL_eq : L = (2 ^ smallBiasDegree N 16) ^ 2 := (poweringMasks_size N 16).1
  have h32 : 32 ∣ L := by
    rw [hL_eq, ← pow_mul]
    exact ⟨2 ^ (2 * smallBiasDegree N 16 - 5), by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add,
        show 5 + (2 * smallBiasDegree N 16 - 5) = smallBiasDegree N 16 * 2 by omega]⟩
  obtain ⟨q, hLq⟩ := h32
  have hdiv : L / 32 = q := by rw [hLq, Nat.mul_div_cancel_left q (by decide)]
  rw [hnorm_eq, hdiv]
  have hLreal : (L : ℝ) = 32 * (q : ℝ) := by exact_mod_cast hLq
  rw [hLreal] at hbounds
  constructor
  · have h1 : (15 * q : ℝ) ≤ (hammingDist (sampleCode G xB) (sampleCode G 0) : ℝ) := by
      linarith [hbounds.1]
    exact_mod_cast h1
  · have h2 : (hammingDist (sampleCode G xB) (sampleCode G 0) : ℝ) ≤ (17 * q : ℝ) := by
      linarith [hbounds.2]
    exact_mod_cast h2

theorem gapMWCReduction_wellFormed (φ : CNF ℕ) : (gapMWCReduction φ).WellFormed := by
  rw [GapMWCInstance.wellFormed_iff]
  unfold gapMWCReduction tensorRowBits clauseRowBits repeatBits
  dsimp only
  refine ⟨by simp, ?_, by positivity⟩
  intro row hrow
  obtain ⟨pq, _, rfl⟩ := List.mem_map.mp hrow
  simp only [List.length_append, List.length_flatMap, List.map_const', List.sum_replicate,
    List.length_range, List.length_map, smul_eq_mul]
  have hqlen :
      ((normCNF φ).zipIdx.map fun cj =>
        (clauseEqBits (normCNF φ).vars (normCNF φ).vars.length pq.1 pq.2 cj.2 cj.1).length).sum =
      2 * (normCNF φ).length := by
    have heq :
        ((normCNF φ).zipIdx.map fun cj =>
          (clauseEqBits (normCNF φ).vars (normCNF φ).vars.length pq.1 pq.2 cj.2 cj.1).length) =
        List.replicate (normCNF φ).length 2 := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [clauseEqBits]
    rw [heq, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [hqlen]

private theorem gapMWCReduction_entry_tensor (φ : CNF ℕ) {k u v : ℕ}
    (hk : k < (basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).length)
    (hu : u < (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length)
    (hv : v < (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length) :
    let N := 1 + (normCNF φ).vars.length + (normCNF φ).length
    let masks := poweringMasks N 16
    let L := masks.length
    let pairs := basisPairs N
    ((gapMWCReduction φ).entries.getD k []).getD (u * L + v) false =
      tensorEntry masks (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 u v := by
  dsimp only
  set φ' := normCNF φ
  set vs := φ'.vars
  set n := vs.length
  set m := φ'.length
  set N := 1 + n + m
  set masks := poweringMasks N 16
  set L := masks.length
  set W2 := gapRepFactor * (L * L)
  set pairs := basisPairs N
  have hLpos : 0 < L := by
    have h := (poweringMasks_size N 16).1
    change L = (2 ^ smallBiasDegree N 16) ^ 2 at h
    rw [h]; positivity
  let rowFun (pq : ℕ × ℕ) : List Bool :=
    ((List.range L).flatMap fun u' =>
      (List.range L).map fun v' => tensorEntry masks pq.1 pq.2 u' v') ++
      (List.range W2).flatMap fun _ =>
        φ'.zipIdx.flatMap fun cj => clauseEqBits vs n pq.1 pq.2 cj.2 cj.1
  have htlen (pq : ℕ × ℕ) :
      ((List.range L).flatMap fun u' =>
        (List.range L).map fun v' => tensorEntry masks pq.1 pq.2 u' v').length = L * L := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have hent : (gapMWCReduction φ).entries.getD k [] = rowFun (pairs.getD k (0, 0)) := by
    change (pairs.map rowFun).getD k [] = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hk]
    simp
  rw [hent]
  dsimp only [rowFun]
  have huv : u * L + v < L * L := by nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [htlen]; exact huv)]
  have h1 : ∀ (a : ℕ),
      ((List.range a).flatMap fun u' =>
        (List.range L).map fun v' => tensorEntry masks (pairs.getD k (0, 0)).1
          (pairs.getD k (0, 0)).2 u' v') =
      List.ofFn fun idx : Fin (a * L) =>
        tensorEntry masks (pairs.getD k (0, 0)).1
          (pairs.getD k (0, 0)).2 (idx.val / L) (idx.val % L) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      refine List.ext_getElem (by simp [Nat.add_mul]) fun i hi _ => ?_
      simp only [List.getElem_ofFn]
      by_cases hia : i < a * L
      · rw [List.getElem_append_left (by simp [hia]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
        have hi_len : i < a * L + L := by simpa [List.length_append] using hi
        have hi' : i - a * L < L := by omega
        have hi_eq : i = (i - a * L) + a * L := by omega
        have hdiv : i / L = a := by
          conv_lhs => rw [hi_eq]
          rw [Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hi', zero_add]
        have hmod : i % L = i - a * L := by
          conv_lhs => rw [hi_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
        rw [hdiv, hmod]
  rw [h1 L, List.getElem?_ofFn]
  have hdiv : (u * L + v) / L = u := by
    rw [show u * L + v = v + u * L by omega,
      Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hv, zero_add]
  have hmod : (u * L + v) % L = v := by
    rw [show u * L + v = v + u * L by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  simp [huv, hdiv, hmod]

private theorem gapMWCReduction_entry_eq (φ : CNF ℕ) {k r j s : ℕ}
    (hk : k < (basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).length)
    (hr : r < gapRepFactor *
      ((poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length *
        (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length))
    (hj : j < (normCNF φ).length) (hs : s < 2) :
    let φ' := normCNF φ
    let vs := φ'.vars
    let n := vs.length
    let m := φ'.length
    let N := 1 + n + m
    let L := (poweringMasks N 16).length
    let pairs := basisPairs N
    ((gapMWCReduction φ).entries.getD k []).getD
        (L * L + (r * (2 * m) + (2 * j + s))) false =
      (clauseEqBits vs n (pairs.getD k (0, 0)).1 (pairs.getD k (0, 0)).2 j
        (φ'.getD j [])).getD s false := by
  dsimp only
  set φ' := normCNF φ
  set vs := φ'.vars
  set n := vs.length
  set m := φ'.length
  set N := 1 + n + m
  set masks := poweringMasks N 16
  set L := masks.length
  set W2 := gapRepFactor * (L * L)
  set pairs := basisPairs N
  let rowFun (pq : ℕ × ℕ) : List Bool :=
    ((List.range L).flatMap fun u' =>
      (List.range L).map fun v' => tensorEntry masks pq.1 pq.2 u' v') ++
      (List.range W2).flatMap fun _ =>
        φ'.zipIdx.flatMap fun cj => clauseEqBits vs n pq.1 pq.2 cj.2 cj.1
  have htlen (pq : ℕ × ℕ) :
      ((List.range L).flatMap fun u' =>
        (List.range L).map fun v' => tensorEntry masks pq.1 pq.2 u' v').length = L * L := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have hqlen (pq : ℕ × ℕ) :
      (φ'.zipIdx.flatMap fun cj => clauseEqBits vs n pq.1 pq.2 cj.2 cj.1).length = 2 * m := by
    rw [List.length_flatMap]
    have heq : (φ'.zipIdx.map fun cj => (clauseEqBits vs n pq.1 pq.2 cj.2 cj.1).length) =
        List.replicate m 2 := by
      refine List.ext_getElem (by simp [m]) fun i hi _ => ?_
      simp [clauseEqBits]
    rw [heq, List.sum_replicate, smul_eq_mul, mul_comm]
  have hent : (gapMWCReduction φ).entries.getD k [] = rowFun (pairs.getD k (0, 0)) := by
    change (pairs.map rowFun).getD k [] = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hk]
    simp
  rw [hent]
  dsimp only [rowFun]
  set pq := pairs.getD k (0, 0)
  set qBits := φ'.zipIdx.flatMap fun cj => clauseEqBits vs n pq.1 pq.2 cj.2 cj.1
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [htlen]; omega), htlen,
    show L * L + (r * (2 * m) + (2 * j + s)) - L * L = r * (2 * m) + (2 * j + s) by omega]
  have h1 : ∀ (a idx : ℕ), idx < a * (2 * m) →
      ((List.range a).flatMap fun _ => qBits)[idx]? = qBits[idx % (2 * m)]? := by
    intro a
    induction a with
    | zero => intro idx h; omega
    | succ a ih =>
      intro idx hidx
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen_a : ((List.range a).flatMap fun _ => qBits).length = a * (2 * m) := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate, hqlen pq, qBits]
      by_cases hlt : idx < a * (2 * m)
      · rw [List.getElem?_append_left (by omega)]
        exact ih idx hlt
      · rw [List.getElem?_append_right (by omega), hlen_a]
        have hmpos : 0 < 2 * m := by
          have hmp : 0 < m := length_normCNF_pos φ; omega
        have hrem : idx - a * (2 * m) < 2 * m := by
          rw [Nat.add_mul, Nat.one_mul] at hidx; omega
        have hidx_eq : idx = (idx - a * (2 * m)) + a * (2 * m) := by omega
        have hmod : idx % (2 * m) = idx - a * (2 * m) := by
          conv_lhs => rw [hidx_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        rw [hmod]
  have hidx_lt : r * (2 * m) + (2 * j + s) < W2 * (2 * m) := by
    have hjs : 2 * j + s < 2 * m := by omega
    have hr1 : (r + 1) * (2 * m) ≤ W2 * (2 * m) :=
      Nat.mul_le_mul_right (2 * m) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hr1
    omega
  rw [h1 W2 _ hidx_lt]
  have hjs : 2 * j + s < 2 * m := by omega
  rw [show r * (2 * m) + (2 * j + s) = (2 * j + s) + r * (2 * m) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjs]
  have hgeneral : ∀ (cs : List (Clause ℕ)) (base j' s' : ℕ),
      j' < cs.length → s' < 2 →
      ((cs.zipIdx base).flatMap fun cj => clauseEqBits vs n pq.1 pq.2 cj.2 cj.1)[2 * j' + s']? =
        (clauseEqBits vs n pq.1 pq.2 (base + j') (cs.getD j' []))[s']? := by
    intro cs
    induction cs with
    | nil => intro _ _ _ h _; simp at h
    | cons c cs ih =>
      intro base j' s' hj' hs'
      rw [List.zipIdx_cons, List.flatMap_cons]
      cases j' with
      | zero =>
        rw [List.getElem?_append_left (by simp [clauseEqBits]; omega)]
        simp
      | succ j' =>
        rw [List.getElem?_append_right (by simp [clauseEqBits]; omega)]
        have hcl2 : (clauseEqBits vs n pq.1 pq.2 base c).length = 2 := by simp [clauseEqBits]
        rw [hcl2, show 2 * (j' + 1) + s' - 2 = 2 * j' + s' by omega]
        have := ih (base + 1) j' s' (by simpa using hj') hs'
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
  have hqelem := hgeneral φ' 0 j s hj hs
  simp only [Nat.zero_add] at hqelem
  rw [hqelem, ← List.getD_eq_getElem?_getD]

private theorem gapMWCReduction_tensor_coord (φ : CNF ℕ)
    (α : Fin (gapMWCReduction φ).rows → ZMod 2)
    (u v : Fin (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length)
    (col : Fin (gapMWCReduction φ).cols)
    (hcol : col.val = u.val *
      (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length + v.val) :
    let N := 1 + (normCNF φ).vars.length + (normCNF φ).length
    let masks := poweringMasks N 16
    let pairs := basisPairs N
    (α ᵥ* (gapMWCReduction φ).toMatrix) col =
      ∑ a : Fin N, ∑ b : Fin N,
        boolToZMod2 ((masks.getD u.val []).getD a.val false) *
          (∑ k : Fin pairs.length, α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
            boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
              (pairs.getD k.val (0, 0)).2 a.val b.val)) *
          boolToZMod2 ((masks.getD v.val []).getD b.val false) := by
  dsimp only
  let N := 1 + (normCNF φ).vars.length + (normCNF φ).length
  let masks := poweringMasks N 16
  let pairs := basisPairs N
  have hNpos : 0 < N := by omega
  have hrows : (gapMWCReduction φ).rows = pairs.length := gapMWCReduction_rows φ
  simp only [Matrix.vecMul, dotProduct, GapMWCInstance.toMatrix_apply, hcol]
  have hterm (k : Fin pairs.length) :
      boolToZMod2 (((gapMWCReduction φ).entries.getD k.val []).getD
        (u.val * masks.length + v.val) false) =
      ∑ a : Fin N, ∑ b : Fin N,
        boolToZMod2 ((masks.getD u.val []).getD a.val false) *
          boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
            (pairs.getD k.val (0, 0)).2 a.val b.val) *
          boolToZMod2 ((masks.getD v.val []).getD b.val false) := by
    rw [gapMWCReduction_entry_tensor φ k.isLt u.isLt v.isLt]
    have hmem : pairs.getD k.val (0, 0) ∈ pairs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
      exact List.getElem_mem k.isLt
    exact boolToZMod2_tensorEntry' hNpos masks (mem_basisPairs_iff.mp hmem) u.val v.val
  calc ∑ k : Fin (gapMWCReduction φ).rows,
          α k * boolToZMod2 (((gapMWCReduction φ).entries.getD k.val []).getD
            (u.val * masks.length + v.val) false)
      = ∑ k : Fin pairs.length,
          α ⟨k.val, by rw [hrows]; exact k.isLt⟩ * ∑ a : Fin N, ∑ b : Fin N,
            boolToZMod2 ((masks.getD u.val []).getD a.val false) *
              boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                (pairs.getD k.val (0, 0)).2 a.val b.val) *
              boolToZMod2 ((masks.getD v.val []).getD b.val false) := by
          refine Fintype.sum_equiv (finCongr hrows) _ _ fun k => ?_
          rw [← hterm (finCongr hrows k)]
          rfl
    _ = ∑ a : Fin N, ∑ b : Fin N,
          boolToZMod2 ((masks.getD u.val []).getD a.val false) *
            (∑ k : Fin pairs.length, α ⟨k.val, by rw [hrows]; exact k.isLt⟩ *
              boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                (pairs.getD k.val (0, 0)).2 a.val b.val)) *
            boolToZMod2 ((masks.getD v.val []).getD b.val false) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

private theorem gapMWCReduction_eq_coord (φ : CNF ℕ)
    (α : Fin (gapMWCReduction φ).rows → ZMod 2)
    (r : Fin (gapRepFactor *
      ((poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length *
        (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length)))
    (j : Fin (normCNF φ).length) (s : Fin 2)
    (col : Fin (gapMWCReduction φ).cols)
    (hcol : col.val =
      (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length *
        (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length +
        (r.val * (2 * (normCNF φ).length) + (2 * j.val + s.val))) :
    let φ' := normCNF φ
    let vs := φ'.vars
    let n := vs.length
    let m := φ'.length
    let N := 1 + n + m
    let pairs := basisPairs N
    let c := φ'.getD j.val []
    let l1 := c.getD 0 (0, true)
    let l2 := c.getD 1 (0, true)
    let l3 := c.getD 2 (0, true)
    let wj : Fin N := ⟨1 + n + j.val, Nat.add_lt_add_left j.isLt (1 + n)⟩
    (α ᵥ* (gapMWCReduction φ).toMatrix) col =
      if s.val = 0 then
        (∑ k : Fin pairs.length, α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
          boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
            (pairs.getD k.val (0, 0)).2 wj.val wj.val)) +
          ∑ k : Fin pairs.length, α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
            boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
              (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
      else
        ∑ k : Fin pairs.length, α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
          boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
            (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2) := by
  dsimp only
  have hrows := gapMWCReduction_rows φ
  simp only [Matrix.vecMul, dotProduct, GapMWCInstance.toMatrix_apply, hcol]
  have hsum := Fintype.sum_equiv (finCongr hrows)
    (fun k : Fin (gapMWCReduction φ).rows =>
      α k * boolToZMod2 (((gapMWCReduction φ).entries.getD k.val []).getD
        ((poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length *
          (poweringMasks (1 + (normCNF φ).vars.length + (normCNF φ).length) 16).length +
          (r.val * (2 * (normCNF φ).length) + (2 * j.val + s.val))) false))
    (fun k : Fin (basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).length =>
      α ⟨k.val, by rw [hrows]; exact k.isLt⟩ * boolToZMod2 ((clauseEqBits (normCNF φ).vars
        (normCNF φ).vars.length
        ((basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).getD k.val (0, 0)).1
        ((basisPairs (1 + (normCNF φ).vars.length + (normCNF φ).length)).getD k.val (0, 0)).2 j.val
        ((normCNF φ).getD j.val [])).getD s.val false))
    (fun k => by
      rw [← gapMWCReduction_entry_eq φ (finCongr hrows k).isLt r.isLt j.isLt s.isLt]
      rfl)
  rw [hsum]
  fin_cases s
  · simp only [↓reduceIte, clauseEqBits, List.getD_cons_zero,
      boolToZMod2_xor, mul_add, Finset.sum_add_distrib]
  · simp only [one_ne_zero, ↓reduceIte, clauseEqBits,
      List.getD_cons_succ, List.getD_cons_zero]

private theorem hammingNorm_split_blocks {A L W2 m : ℕ} (hcols : A = L * L + W2 * (2 * m))
    (v : Fin A → ZMod 2) (f1 : Fin L × Fin L → ZMod 2) (f2 : Fin m × Fin 2 → ZMod 2)
    (h1 : ∀ (u v' : Fin L) (col : Fin A), col.val = u.val * L + v'.val → v col = f1 (u, v'))
    (h2 : ∀ (r : Fin W2) (j : Fin m) (s : Fin 2) (col : Fin A),
      col.val = L * L + (r.val * (2 * m) + (2 * j.val + s.val)) → v col = f2 (j, s)) :
    hammingNorm v =
      (univ.filter fun p : Fin L × Fin L => f1 p ≠ 0).card +
      W2 * (univ.filter fun p : Fin m × Fin 2 => f2 p ≠ 0).card := by
  let eCol : Fin A ≃ (Fin L × Fin L) ⊕ (Fin W2 × (Fin m × Fin 2)) :=
    (finCongr hcols).trans <|
      finSumFinEquiv.symm.trans <|
        Equiv.sumCongr finProdFinEquiv.symm <|
          finProdFinEquiv.symm.trans <|
            Equiv.prodCongr (Equiv.refl (Fin W2)) <|
              (finCongr (mul_comm 2 m)).trans finProdFinEquiv.symm
  have heCol_left (u v' : Fin L) : (eCol.symm (Sum.inl (u, v'))).val = u.val * L + v'.val := by
    simp [eCol, finProdFinEquiv]; ring
  have heCol_right (r : Fin W2) (j : Fin m) (s : Fin 2) :
      (eCol.symm (Sum.inr (r, (j, s)))).val = L * L + (r.val * (2 * m) + (2 * j.val + s.val)) := by
    simp [eCol, finProdFinEquiv]; ring
  have hsplit :
      hammingNorm v =
        (univ.filter fun p : Fin L × Fin L => v (eCol.symm (Sum.inl p)) ≠ 0).card +
        (univ.filter fun p : Fin W2 × (Fin m × Fin 2) => v (eCol.symm (Sum.inr p)) ≠ 0).card := by
    have hsum : hammingNorm v = ∑ col : Fin A, if v col ≠ 0 then 1 else 0 := by
      simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum, ← Fintype.sum_equiv eCol.symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsplit]
  congr 1
  · congr 1; ext ⟨u, v'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1 u v' _ (heCol_left u v')]
  · simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    have hr (r : Fin W2) (j : Fin m) (s : Fin 2) := h2 r j s _ (heCol_right r j s)
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem gapMWCReduction_codeword_weight (φ : CNF ℕ)
    (α : Fin (gapMWCReduction φ).rows → ZMod 2) :
    let φ' := normCNF φ
    let vs := φ'.vars
    let n := vs.length
    let m := φ'.length
    let N := 1 + n + m
    let masks := poweringMasks N 16
    let L := masks.length
    let W2 := gapRepFactor * (L * L)
    let pairs := basisPairs N
    let Z (a b : Fin N) : ZMod 2 :=
      ∑ k : Fin pairs.length, α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
        boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2
          a.val b.val)
    let E (u : Fin L) (a : Fin N) : ZMod 2 := boolToZMod2 ((masks.getD u.val []).getD a.val false)
    let qVal (j : Fin m) (s : Fin 2) : ZMod 2 :=
      let c := φ'.getD j.val []
      let l1 := c.getD 0 (0, true)
      let l2 := c.getD 1 (0, true)
      let l3 := c.getD 2 (0, true)
      let wj : Fin N := ⟨1 + n + j.val, by omega⟩
      if s.val = 0 then
        Z wj wj + ∑ k : Fin pairs.length,
          α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
          boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
            (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
      else
        ∑ k : Fin pairs.length,
          α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
          boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
            (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
    hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) =
      (univ.filter fun p : Fin L × Fin L =>
        ∑ a : Fin N, ∑ b : Fin N, E p.1 a * Z a b * E p.2 b ≠ 0).card +
      W2 * (univ.filter fun p : Fin m × Fin 2 => qVal p.1 p.2 ≠ 0).card := by
  exact hammingNorm_split_blocks (gapMWCReduction_cols φ) (α ᵥ* (gapMWCReduction φ).toMatrix)
    _ _
    (fun u v col hcol => gapMWCReduction_tensor_coord φ α u v col hcol)
    (fun r j s col hcol => gapMWCReduction_eq_coord φ α r j s col hcol)

theorem sum_quadFormEval_outer {N : ℕ} {pairs : List (ℕ × ℕ)}
    (α : Fin pairs.length → ZMod 2) (x : Fin N → ZMod 2)
    (hZ : ∀ a b : Fin N,
      (∑ k : Fin pairs.length, α k *
        boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
          (pairs.getD k.val (0, 0)).2 a.val b.val)) = x a * x b)
    (S T : List ℕ) (hS : ∀ a ∈ S, a < N) (hT : ∀ b ∈ T, b < N) :
    (∑ k : Fin pairs.length, α k *
      boolToZMod2 (quadFormEval S T (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)) =
      (S.map fun a => if h : a < N then x ⟨a, h⟩ else 0).sum *
        (T.map fun b => if h : b < N then x ⟨b, h⟩ else 0).sum := by
  simp_rw [boolToZMod2_quadFormEval]
  have hlin (l : List ℕ) (f : Fin pairs.length → ℕ → ZMod 2) :
      (∑ k : Fin pairs.length, α k * (l.map (f k)).sum) =
        (l.map fun a => ∑ k : Fin pairs.length, α k * f k a).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
  rw [hlin]
  have hinner (a : ℕ) (ha : a ∈ S) :
      (∑ k : Fin pairs.length, α k *
        (T.map fun b => boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
          (pairs.getD k.val (0, 0)).2 a b)).sum) =
      (if h : a < N then x ⟨a, h⟩ else 0) *
        (T.map fun b => if h : b < N then x ⟨b, h⟩ else 0).sum := by
    rw [hlin]
    have haN : a < N := hS a ha
    rw [dite_eq_left haN]
    have hmul : ∀ (l : List ℕ), (∀ b ∈ l, b < N) →
        (l.map fun b => ∑ k : Fin pairs.length, α k *
          boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
            (pairs.getD k.val (0, 0)).2 a b)).sum =
        x ⟨a, haN⟩ * (l.map fun b => if h : b < N then x ⟨b, h⟩ else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons b l ih =>
        have hbN : b < N := hl b List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, dite_eq_left hbN, mul_add]
        rw [hZ ⟨a, haN⟩ ⟨b, hbN⟩, ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')]
    exact hmul T hT
  have hSmap :
      (S.map fun a => ∑ k : Fin pairs.length, α k *
        (T.map fun b => boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
          (pairs.getD k.val (0, 0)).2 a b)).sum) =
      S.map fun a => (if h : a < N then x ⟨a, h⟩ else 0) *
        (T.map fun b => if h : b < N then x ⟨b, h⟩ else 0).sum :=
    List.map_congr_left hinner
  rw [hSmap]
  clear hS hinner hSmap
  generalize (T.map fun b => if h : b < N then x ⟨b, h⟩ else 0).sum = tsum
  induction S with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]

end Papers.arxiv_2606_19545
