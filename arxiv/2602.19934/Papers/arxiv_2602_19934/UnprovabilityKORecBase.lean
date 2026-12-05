module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityKOHelper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Advice Packing and Inner-Loop Circuit Reconstruction Helpers

This module implements the polynomial-time advice algorithm `h(x, a)` from the proof of the
unnamed Lemma in Section 5.1 (`unprovability.tex:36-48`), together with:

* Advice packing `packAdvice` and `pvPackAdvice`.
* Nested-loop reconstruction `reconstructEval` (`pvReconstructEval`), gate-list helper
  `computableInO_singleGate`, and its `IsInDTIMEAdvice` certificate in `DTIME[(n + 1)^{3k+2}]`
  with `⌊n^{2/3}⌋` advice bits.
* Exact reconstruction correctness `reconstructEval_eq_evalCircuitBits` and the `PV_1`
  bad-tuple scanner `pvFindBadTuple` witnessing disagreements between `D_m` and `fTilde`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Advice Packing (`frame (encNat i) ++ frame dBits ++ pad`) -/

/-- Pack circuit index `i` and succinct-representation circuit code `dBits` into an advice string
of target length `advLen n = ⌊n^{2/3}⌋`. -/
def packAdvice (n i : ℕ) (dBits : List Bool) : List Bool :=
  let core := frame (encNat i) ++ frame dBits
  core ++ List.replicate (advLen n - core.length) false

theorem length_packAdvice {n i : ℕ} {dBits : List Bool}
    (hfit : (frame (encNat i) ++ frame dBits).length ≤ advLen n) :
    (packAdvice n i dBits).length = advLen n := by
  simp only [packAdvice, List.length_append, List.length_replicate] at hfit ⊢; omega

theorem unframe_packAdvice (n i : ℕ) (dBits : List Bool) :
    unframe (packAdvice n i dBits) = encNat i := by
  simp only [packAdvice, List.append_assoc, unframe_frame_append]

theorem unframe_dropFrame_packAdvice (n i : ℕ) (dBits : List Bool) :
    unframe (dropFrame (packAdvice n i dBits)) = dBits := by
  simp only [packAdvice, List.append_assoc, dropFrame_frame_append, unframe_frame_append]

theorem computableInPolyTime_packAdvice :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => packAdvice p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encBits) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encNat) encBits
  have hnU := (ComputableInPolyTime.fst encUnary encNat).comp hp1
  have hi := (ComputableInPolyTime.snd encUnary encNat).comp hp1
  have hd := ComputableInPolyTime.snd (encPair encUnary encNat) encBits
  have hadv : ComputableInPolyTime (fun n : ℕ => advLen n) encUnary encUnary :=
    ((computableInO_advLen_unary.computableInPolyTime
      ⟨fun n => (n + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
      ⟨fun n => n + 1, by fun_prop, fun _ => le_rfl⟩).comp
      (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl)).of_enc_eq
      fun n => by simp [encUnary_apply]
  have hiBits : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => encNat p.1.2)
      (encPair (encPair encUnary encNat) encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl).comp hi
  have hcore := (ComputableInPolyTime.frame.comp hiBits).bitsAppend
    (ComputableInPolyTime.frame.comp hd)
  have hpadLen := ComputableInPolyTime.unary_sub.comp
    ((hadv.comp hnU).prod (ComputableInPolyTime.length_bits.comp hcore))
  have hpad := (ComputableInPolyTime.bitsReplicate false).comp hpadLen
  exact (hcore.bitsAppend hpad).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pvPackAdvice :
    ComputableInPolyTime
      (fun v : Fin 3 → ℕ => bitsToCode0 (packAdvice (v 0).size (v 1) (codeToBits0 (v 2))))
      (encFinVec encNat 3) encNat := by
  have hu : ComputableInPolyTime (fun v : Fin 3 → ℕ => (v 0).size) (encFinVec encNat 3) encUnary :=
    (ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 0)).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun v : Fin 3 → ℕ => v 1) (encFinVec encNat 3) encNat :=
    computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 1
  have hd : ComputableInPolyTime (fun v : Fin 3 → ℕ => codeToBits0 (v 2))
      (encFinVec encNat 3) encBits :=
    (computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 2)).of_enc_eq fun _ => rfl
  have hpack : ComputableInPolyTime
      (fun v : Fin 3 → ℕ => packAdvice (v 0).size (v 1) (codeToBits0 (v 2)))
      (encFinVec encNat 3) encBits :=
    (computableInPolyTime_packAdvice.comp ((hu.prod hi).prod hd)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_bitsToCode0.comp hpack).of_enc_eq fun _ => rfl

/-- `PV_1` function symbol packing `(u, i, D)` into an advice code of length `advLen |u|`. -/
def pvPackAdvice : PVFunc 0 3 :=
  pvFuncOfPlain (fun v => bitsToCode0 (packAdvice (v 0).size (v 1) (codeToBits0 (v 2))))
    computableInPolyTime_pvPackAdvice

theorem pvPackAdvice_fn (u i D : ℕ) :
    pvPackAdvice.fn ![u, i, D] = bitsToCode0 (packAdvice u.size i (codeToBits0 D)) :=
  pvFuncOfPlain_fn _ _ ![u, i, D]

/-! ### Query Bundle and Single-Query `ComputableInO` Bound -/

/-- Shared read-only parameters `((m, r), (i, n), (dGates, dOut))` for evaluating the unpacked
succinct-representation circuit `D_m` on 6-tuples `(i, Bin(n) 0 1^r, u, v, tag, 1^t)`. -/
abbrev QueryPar := (ℕ × ℕ) × (ℕ × ℕ) × (List (Op × List ℕ) × ℕ)

/-- Canonical encoding of `QueryPar`: `(m, r)` in unary, `(i, n)` in binary, `(dGates, dOut)`. -/
abbrev encQueryPar : QueryPar ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair (encPair encNat encNat) (encPair (encList encGate) encNat))

theorem length_encQueryPar (par : QueryPar) :
    (encQueryPar par).length =
      2 * (2 * par.1.1 + 1 + par.1.2) + 1 +
      (2 * (2 * (encNat par.2.1.1).length + 1 + (encNat par.2.1.2).length) + 1 +
      (2 * (encList encGate par.2.2.1).length + 1 + (encNat par.2.2.2).length)) := by
  simp only [encQueryPar, length_encPair, encUnary_apply, List.length_replicate]

/-- Evaluate the unpacked succinct-representation circuit `D_m` on `(i, n, u, v, tag)`. -/
def reconstructQuery (par : QueryPar) (u v tag : ℕ) : Bool :=
  Boolean.evalOutput (encTuple6Core par.1.1 par.1.2 par.2.1.1 par.2.1.2 u v tag)
    par.2.2.1 par.2.2.2

/-- Clean resource measure for a single `reconstructQuery` call with exponent `e`. -/
def queryTimeBound (e : ℕ) (par : QueryPar) (u v tag : ℕ) : ℕ :=
  let gMax := listMax (fun g => (encGate g).length) par.2.2.1
  let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
    (encNat u).length + (encNat v).length + (encNat tag).length + 1
  (par.2.2.1.length + 1) *
    (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) +
    ((encNat par.2.2.2).length + 1) ^ e

theorem exists_computableInO_reconstructQuery :
    ∃ e ≥ 1,
      ComputableInO (fun q : QueryPar × (ℕ × ℕ × ℕ) =>
          reconstructQuery q.1 q.2.1 q.2.2.1 q.2.2.2)
        (encPair encQueryPar (encPair encNat (encPair encNat encNat))) encBool
        (fun q => queryTimeBound e q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun q => queryTimeBound e q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  obtain ⟨e, he, heval⟩ := exists_computableInO_evalOutput
  refine ⟨e, he, ?_⟩
  let encQ := encPair encQueryPar (encPair encNat (encPair encNat encNat))
  have hpar := ComputableInO.fst encQueryPar (encPair encNat (encPair encNat encNat))
  have huvt := ComputableInO.snd encQueryPar (encPair encNat (encPair encNat encNat))
  have hmr := (ComputableInO.fst (encPair encUnary encUnary) _).comp_linear hpar
  have hr1 := (ComputableInO.snd (encPair encUnary encUnary) _).comp_linear hpar
  have hin := (ComputableInO.fst (encPair encNat encNat) _).comp_linear hr1
  have hdo := (ComputableInO.snd (encPair encNat encNat) _).comp_linear hr1
  have hdg := (ComputableInO.fst (encList encGate) encNat).comp_linear hdo
  have hdout := (ComputableInO.snd (encList encGate) encNat).comp_linear hdo
  have htuple := computableInO_encTuple6Core.comp' ((hmr.prod (hin.prod huvt)))
  have hres := heval.comp' ((htuple.prod hdg).prod hdout)
  refine (hres.of_enc_eq fun _ => rfl).mono 64 (fun q => ?_) (fun q => ?_)
  all_goals
  · dsimp only [Function.comp_apply, queryTimeBound]
    set par := q.1
    set gMax := listMax (fun g => (encGate g).length) par.2.2.1
    set inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
      (encNat q.2.1).length + (encNat q.2.2.1).length + (encNat q.2.2.2).length + 1
    have hpar_len : (encQueryPar par).length =
        2 * (2 * par.1.1 + 1 + par.1.2) + 1 +
        (2 * (2 * (encNat par.2.1.1).length + 1 + (encNat par.2.1.2).length) + 1 +
        (2 * (encList encGate par.2.2.1).length + 1 + (encNat par.2.2.2).length)) := by
      simp only [encQueryPar, length_encPair, encUnary_apply, List.length_replicate]
    have huvt_len : (encPair encNat (encPair encNat encNat) q.2).length =
        2 * (encNat q.2.1).length + 1 + (2 * (encNat q.2.2.1).length + 1 +
        (encNat q.2.2.2).length) := by
      simp only [length_encPair]
    have htup_len : (encTuple6Core par.1.1 par.1.2 par.2.1.1 par.2.1.2
        q.2.1 q.2.2.1 q.2.2.2).length ≤ 6 * inpB + 8 := by
      have h1 := length_encTuple6Core_le par.1.1 par.1.2 par.2.1.1 par.2.1.2 q.2.1 q.2.2.1 q.2.2.2
      rw [length_encTuple6Body] at h1
      omega
    have hprod_ge : inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length ≤
        (par.2.2.1.length + 1) *
          (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hmul_tup : (par.2.2.1.length + 1) *
        ((encTuple6Core par.1.1 par.1.2 par.2.1.1 par.2.1.2 q.2.1 q.2.2.1 q.2.2.2).length +
          par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) ≤
        14 * ((par.2.2.1.length + 1) *
          (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length)) := by
      have h1 : (encTuple6Core par.1.1 par.1.2 par.2.1.1 par.2.1.2 q.2.1 q.2.2.1 q.2.2.2).length +
          par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length ≤
          14 * (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) := by
        omega
      calc _ ≤ (par.2.2.1.length + 1) *
            (14 * (inpB + par.2.2.1.length + (gMax + 1) ^ e +
              (encList encGate par.2.2.1).length)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have hdout_le : (encNat par.2.2.2).length ≤ ((encNat par.2.2.2).length + 1) ^ e := by
      calc (encNat par.2.2.2).length ≤ (encNat par.2.2.2).length + 1 := Nat.le_succ _
        _ = ((encNat par.2.2.2).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((encNat par.2.2.2).length + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos _) he
    dsimp only [par, inpB] at hpar_len huvt_len htup_len hprod_ge hmul_tup hdout_le ⊢
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hdout_le ⊢
    omega

/-! ### Nested-Loop Gate and Output Reconstruction -/

/-- Step function for inner loop 1: search `u = 0 .. V - 1` for the first wire with tag `2`, `3`,
or `5` feeding gate `v`. State is `(u, tag1, u1)`. -/
def reconstructGate1Step (par : QueryPar) (v : ℕ) (st : ℕ × ℕ × ℕ) (_ : Bool) : ℕ × ℕ × ℕ :=
  let u := st.1
  if st.2.1 = 0 then
    if reconstructQuery par u v 2 then (u + 1, 2, u)
    else if reconstructQuery par u v 3 then (u + 1, 3, u)
    else if reconstructQuery par u v 5 then (u + 1, 5, u)
    else (u + 1, 0, 0)
  else
    (u + 1, st.2.1, st.2.2)

/-- Inner loop 1: scan `u = 0 .. V - 1` for tag `2` (`not`), `3` (`and`-left), or `5` (`or`-left).
-/
def reconstructGate1 (par : QueryPar) (V v : ℕ) : ℕ × ℕ × ℕ :=
  (List.replicate V true).foldl (reconstructGate1Step par v) (0, 0, 0)

/-- Step function for inner loop 2 and output loop: search `u = 0 .. V - 1` for a wire matching
`targetTag` at node `v`. State is `(u, foundWire)`. -/
def reconstructGate2Step (par : QueryPar) (v targetTag : ℕ) (st : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if reconstructQuery par st.1 v targetTag then (st.1 + 1, st.1) else (st.1 + 1, st.2)

/-- Inner loop 2 / output loop: scan `u = 0 .. V - 1` for `(u, v, targetTag)`. -/
def reconstructGate2 (par : QueryPar) (V v targetTag : ℕ) : ℕ × ℕ :=
  (List.replicate V true).foldl (reconstructGate2Step par v targetTag) (0, 0)

/-- Reconstruct a single gate at wire `v` from `par` over wire range `0 .. V - 1`. -/
@[expose] def reconstructGate (par : QueryPar) (V v : ℕ) : Op × List ℕ :=
  if reconstructQuery par 0 v 0 then (.const false, [])
  else if reconstructQuery par 0 v 1 then (.const true, [])
  else
    let res := reconstructGate1 par V v
    if res.2.1 = 2 then (.not, [res.2.2])
    else if res.2.1 = 3 then (.and, [res.2.2, (reconstructGate2 par V v 4).2])
    else if res.2.1 = 5 then (.or, [res.2.2, (reconstructGate2 par V v 6).2])
    else (.const false, [])

/-- Outer loop: reconstruct `s₁` gates `v = n, n + 1, ..., n + s₁ - 1`. -/
@[expose] def reconstructGates (par : QueryPar) (s₁ V : ℕ) : List (Op × List ℕ) :=
  ((List.replicate s₁ true).foldl
    (fun (st : ℕ × List (Op × List ℕ)) _ =>
      (st.1 + 1, st.2 ++ [reconstructGate par V (par.2.1.2 + st.1)]))
    (0, [])).2

/-- Reconstruct the output wire index by scanning `u = 0 .. V - 1` for tag `7` at `v = 0`. -/
@[expose] def reconstructOut (par : QueryPar) (V : ℕ) : ℕ :=
  (reconstructGate2 par V 0 7).2

/-- Full advice-based circuit reconstruction and evaluation algorithm `h(x, a)` for
`unprovability.tex:43-48`. -/
@[expose] def reconstructEval (c₁ c₂ k : ℕ) (x a : List Bool) : Bool :=
  let n := x.length
  let m := ceilRoot (2 * k) n
  let r := floorRoot (3 * k) n
  let s₁ := c₁ * n ^ k
  let s₂ := c₂ * m ^ k
  let V := n + s₁
  let W := (m + s₂).size
  let i := decodeNatBits ((unframe a).take m)
  let dCode := dropFrame (unframe (dropFrame a))
  let dGates := decodeGatesCapped s₂ W (unframe dCode)
  let dOut := decodeNatBits ((unframe (dropFrame dCode)).take W)
  let par : QueryPar := ((m, r), (i, n), (dGates, dOut))
  let gates := reconstructGates par s₁ V
  let out := reconstructOut par V
  Boolean.evalOutput x gates out

/-! ### Exact Correctness of Reconstruction -/

private theorem evalCode_append (x : List Bool) (g₁ g₂ : List (Op × List ℕ)) :
    evalCode Boolean.interpretation false x (g₁ ++ g₂) =
      evalCode Boolean.interpretation false (evalCode Boolean.interpretation false x g₁) g₂ :=
  List.foldl_append

private theorem evalCode_prefix (x : List Bool) (gs : List (Op × List ℕ)) :
    ∃ suf : List Bool, evalCode Boolean.interpretation false x gs = x ++ suf := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [evalCode]⟩
  | cons g tl ih =>
    obtain ⟨suf, hsuf⟩ := ih (evalCodeStep Boolean.interpretation false (x, g))
    refine ⟨[Boolean.interpretation g.1 fun a =>
        g.2[a.val]?.elim false (x.getD · false)] ++ suf, ?_⟩
    simp only [evalCode, List.foldl_cons] at hsuf ⊢
    rw [hsuf, evalCodeStep, List.append_assoc]

private theorem evalCode_length (x : List Bool) (gs : List (Op × List ℕ)) :
    (evalCode Boolean.interpretation false x gs).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalCode]
  | cons g tl ih =>
    simp only [evalCode, List.foldl_cons] at ih ⊢
    rw [ih]; simp [evalCodeStep]; omega

private theorem evalOutput_append_of_lt (x : List Bool) (g₁ g₂ : List (Op × List ℕ)) (out : ℕ)
    (hlt : out < x.length + g₁.length) :
    Boolean.evalOutput x (g₁ ++ g₂) out = Boolean.evalOutput x g₁ out := by
  simp only [Boolean.evalOutput, evalCode_append]
  obtain ⟨suf, hsuf⟩ := evalCode_prefix (evalCode Boolean.interpretation false x g₁) g₂
  rw [hsuf]
  have hlen := evalCode_length x g₁
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getElem_append_left (by rw [hlen]; omega)]

theorem reconstructGate1_inv (par : QueryPar) (v : ℕ) :
    ∀ (U : ℕ),
      let res := reconstructGate1 par U v
      res.1 = U ∧
      (res.2.1 = 0 → ∀ u < U,
        reconstructQuery par u v 2 = false ∧
        reconstructQuery par u v 3 = false ∧
        reconstructQuery par u v 5 = false) ∧
      (res.2.1 ≠ 0 → res.2.2 < U ∧
        ((res.2.1 = 2 ∧ reconstructQuery par res.2.2 v 2 = true) ∨
         (res.2.1 = 3 ∧ reconstructQuery par res.2.2 v 3 = true) ∨
         (res.2.1 = 5 ∧ reconstructQuery par res.2.2 v 5 = true))) := by
  intro U
  induction U with
  | zero => simp [reconstructGate1]
  | succ U ih =>
    obtain ⟨h1, h0, hne⟩ := ih
    simp only [reconstructGate1, List.replicate_succ', List.foldl_append, List.foldl_cons,
      List.foldl_nil] at h1 h0 hne ⊢
    change let res := reconstructGate1Step par v (reconstructGate1 par U v) true; _
    dsimp only [reconstructGate1Step]
    rw [h1]
    split_ifs with htag hq2 hq3 hq5
    · refine ⟨rfl, fun h => by simp at h, fun _ => ⟨Nat.lt_succ_self U, Or.inl ⟨rfl, hq2⟩⟩⟩
    · refine ⟨rfl, fun h => by simp at h, fun _ => ⟨Nat.lt_succ_self U, Or.inr (Or.inl ⟨rfl, hq3⟩)⟩⟩
    · refine ⟨rfl, fun h => by simp at h, fun _ => ⟨Nat.lt_succ_self U, Or.inr (Or.inr ⟨rfl, hq5⟩)⟩⟩
    · refine ⟨rfl, fun _ u hu => ?_, fun h => absurd rfl h⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hlt
      · exact ⟨Bool.eq_false_iff.mpr hq2, Bool.eq_false_iff.mpr hq3, Bool.eq_false_iff.mpr hq5⟩
      · exact h0 htag u hlt
    · obtain ⟨hlt, hdisj⟩ := hne htag
      exact ⟨rfl, fun h => absurd h htag, fun _ => ⟨Nat.lt_succ_of_lt hlt, hdisj⟩⟩

theorem reconstructGate2_inv (par : QueryPar) (v targetTag : ℕ) :
    ∀ (U : ℕ),
      let res := reconstructGate2 par U v targetTag
      res.1 = U ∧
      res.2 ≤ U ∧
      (∀ u₀ < U, reconstructQuery par u₀ v targetTag = true →
        (∀ u < U, reconstructQuery par u v targetTag = true → u = u₀) →
        res.2 = u₀) := by
  intro U
  induction U with
  | zero => simp [reconstructGate2]
  | succ U ih =>
    obtain ⟨h1, hle, huniq⟩ := ih
    simp only [reconstructGate2, List.replicate_succ', List.foldl_append, List.foldl_cons,
      List.foldl_nil] at h1 hle huniq ⊢
    dsimp only [reconstructGate2Step]
    rw [h1]
    split_ifs with hq
    · refine ⟨rfl, by omega, fun u₀ hu₀ hqu₀ hall => ?_⟩
      dsimp only
      exact hall U (Nat.lt_succ_self U) hq
    · refine ⟨rfl, by omega, fun u₀ hu₀ hqu₀ hall => ?_⟩
      have hne : u₀ ≠ U := by rintro rfl; exact hq hqu₀
      exact huniq u₀ (by omega) hqu₀ (fun u hu hqu => hall u (Nat.lt_succ_of_lt hu) hqu)

private theorem reconstructGate_eq_of_circuit {n V : ℕ} (C : Circuit Boolean.signature n 1)
    (par : QueryPar) (hV : n + C.code.1.length ≤ V)
    (hagree : ∀ u < V, ∀ v < V, ∀ tag ≤ 7,
      reconstructQuery par u v tag = circuitHasTuple C.code.1 (C.outputs 0).toNat n u v tag)
    {j : ℕ} (hj : j < C.code.1.length) :
    reconstructGate par V (n + j) = C.code.1[j] := by
  have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n) (m := 1)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  obtain ⟨har, hlt⟩ := hvalid.1.getElem j hj
  have hv_lt : n + j < V := by omega
  have h0_lt : 0 < V := by omega
  have hq : ∀ u < V, ∀ tag ≤ 6,
      reconstructQuery par u (n + j) tag =
        match C.code.1[j].1 with
        | .const false => decide (tag = 0) && decide (u = 0)
        | .const true => decide (tag = 1) && decide (u = 0)
        | .not => decide (tag = 2) && decide (u = C.code.1[j].2.getD 0 0)
        | .and =>
            (decide (tag = 3) && decide (u = C.code.1[j].2.getD 0 0)) ||
            (decide (tag = 4) && decide (u = C.code.1[j].2.getD 1 0))
        | .or =>
            (decide (tag = 5) && decide (u = C.code.1[j].2.getD 0 0)) ||
            (decide (tag = 6) && decide (u = C.code.1[j].2.getD 1 0)) := by
    intro u hu tag htag
    rw [hagree u hu (n + j) hv_lt tag (by omega)]
    exact circuitHasTuple_gate (by omega) hj
  unfold reconstructGate
  obtain ⟨_, hg1_0, hg1_ne⟩ := reconstructGate1_inv par (n + j) V
  cases hop : C.code.1[j].1 with
  | const b =>
    have hargs : C.code.1[j].2 = [] := List.eq_nil_of_length_eq_zero (by rw [har, hop])
    cases b
    · have hq0 : reconstructQuery par 0 (n + j) 0 = true := by
        rw [hq 0 h0_lt 0 (by omega), hop]; rfl
      simp only [hq0, ↓reduceIte]
      exact Prod.ext hop.symm hargs.symm
    · have hq0 : reconstructQuery par 0 (n + j) 0 = false := by
        rw [hq 0 h0_lt 0 (by omega), hop]; rfl
      have hq1 : reconstructQuery par 0 (n + j) 1 = true := by
        rw [hq 0 h0_lt 1 (by omega), hop]; rfl
      simp only [hq0, hq1, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext hop.symm hargs.symm
  | not =>
    have hlen1 : C.code.1[j].2.length = 1 := by rw [har, hop]
    obtain ⟨u₁, hu₁_eq⟩ : ∃ u₁, C.code.1[j].2 = [u₁] := by
      cases hl : C.code.1[j].2 with
      | nil => simp [hl] at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp [hl] at hlen1
    have hu₁_lt : u₁ < V := by
      have := hlt u₁ (by rw [hu₁_eq]; simp); omega
    have hq0 : reconstructQuery par 0 (n + j) 0 = false := by
      rw [hq 0 h0_lt 0 (by omega), hop]; rfl
    have hq1 : reconstructQuery par 0 (n + j) 1 = false := by
      rw [hq 0 h0_lt 1 (by omega), hop]; rfl
    simp only [hq0, hq1, Bool.false_eq_true, ↓reduceIte]
    have hne0 : (reconstructGate1 par V (n + j)).2.1 ≠ 0 := by
      intro h0
      have := (hg1_0 h0 u₁ hu₁_lt).1
      rw [hq u₁ hu₁_lt 2 (by omega), hop, hu₁_eq] at this
      simp at this
    obtain ⟨hres_lt, hdisj⟩ := hg1_ne hne0
    rcases hdisj with ⟨ht2, hqt2⟩ | ⟨ht3, hqt3⟩ | ⟨ht5, hqt5⟩
    · rw [hq _ hres_lt 2 (by omega), hop, hu₁_eq] at hqt2
      simp only [decide_true, Bool.true_and, List.getD_cons_zero, decide_eq_true_eq] at hqt2
      simp only [ht2, ↓reduceIte, hqt2]
      exact Prod.ext hop.symm hu₁_eq.symm
    · rw [hq _ hres_lt 3 (by omega), hop] at hqt3; simp at hqt3
    · rw [hq _ hres_lt 5 (by omega), hop] at hqt5; simp at hqt5
  | and =>
    have hlen2 : C.code.1[j].2.length = 2 := by rw [har, hop]
    obtain ⟨u₁, u₂, hu_eq⟩ : ∃ u₁ u₂, C.code.1[j].2 = [u₁, u₂] := by
      cases hl : C.code.1[j].2 with
      | nil => simp [hl] at hlen2
      | cons a tl =>
        cases tl with
        | nil => simp [hl] at hlen2
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [hl] at hlen2
    have hu₁_lt : u₁ < V := by have := hlt u₁ (by rw [hu_eq]; simp); omega
    have hu₂_lt : u₂ < V := by have := hlt u₂ (by rw [hu_eq]; simp); omega
    have hq0 : reconstructQuery par 0 (n + j) 0 = false := by
      rw [hq 0 h0_lt 0 (by omega), hop]; rfl
    have hq1 : reconstructQuery par 0 (n + j) 1 = false := by
      rw [hq 0 h0_lt 1 (by omega), hop]; rfl
    simp only [hq0, hq1, Bool.false_eq_true, ↓reduceIte]
    have hne0 : (reconstructGate1 par V (n + j)).2.1 ≠ 0 := by
      intro h0
      have := (hg1_0 h0 u₁ hu₁_lt).2.1
      rw [hq u₁ hu₁_lt 3 (by omega), hop, hu_eq] at this
      simp at this
    obtain ⟨hres_lt, hdisj⟩ := hg1_ne hne0
    rcases hdisj with ⟨ht2, hqt2⟩ | ⟨ht3, hqt3⟩ | ⟨ht5, hqt5⟩
    · rw [hq _ hres_lt 2 (by omega), hop] at hqt2; simp at hqt2
    · rw [hq _ hres_lt 3 (by omega), hop, hu_eq] at hqt3
      have hu1_rec : (reconstructGate1 par V (n + j)).2.2 = u₁ := by simpa using hqt3
      have hu2_rec : (reconstructGate2 par V (n + j) 4).2 = u₂ := by
        obtain ⟨_, _, huniq⟩ := reconstructGate2_inv par (n + j) 4 V
        refine huniq u₂ hu₂_lt ?_ fun u hu hqu => ?_
        · rw [hq u₂ hu₂_lt 4 (by omega), hop, hu_eq]; simp
        · rw [hq u hu 4 (by omega), hop, hu_eq] at hqu; simpa using hqu
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [ht3, h32, ↓reduceIte, hu1_rec, hu2_rec]
      exact Prod.ext hop.symm hu_eq.symm
    · rw [hq _ hres_lt 5 (by omega), hop] at hqt5; simp at hqt5
  | or =>
    have hlen2 : C.code.1[j].2.length = 2 := by rw [har, hop]
    obtain ⟨u₁, u₂, hu_eq⟩ : ∃ u₁ u₂, C.code.1[j].2 = [u₁, u₂] := by
      cases hl : C.code.1[j].2 with
      | nil => simp [hl] at hlen2
      | cons a tl =>
        cases tl with
        | nil => simp [hl] at hlen2
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [hl] at hlen2
    have hu₁_lt : u₁ < V := by have := hlt u₁ (by rw [hu_eq]; simp); omega
    have hu₂_lt : u₂ < V := by have := hlt u₂ (by rw [hu_eq]; simp); omega
    have hq0 : reconstructQuery par 0 (n + j) 0 = false := by
      rw [hq 0 h0_lt 0 (by omega), hop]; rfl
    have hq1 : reconstructQuery par 0 (n + j) 1 = false := by
      rw [hq 0 h0_lt 1 (by omega), hop]; rfl
    simp only [hq0, hq1, Bool.false_eq_true, ↓reduceIte]
    have hne0 : (reconstructGate1 par V (n + j)).2.1 ≠ 0 := by
      intro h0
      have := (hg1_0 h0 u₁ hu₁_lt).2.2
      rw [hq u₁ hu₁_lt 5 (by omega), hop, hu_eq] at this
      simp at this
    obtain ⟨hres_lt, hdisj⟩ := hg1_ne hne0
    rcases hdisj with ⟨ht2, hqt2⟩ | ⟨ht3, hqt3⟩ | ⟨ht5, hqt5⟩
    · rw [hq _ hres_lt 2 (by omega), hop] at hqt2; simp at hqt2
    · rw [hq _ hres_lt 3 (by omega), hop] at hqt3; simp at hqt3
    · rw [hq _ hres_lt 5 (by omega), hop, hu_eq] at hqt5
      have hu1_rec : (reconstructGate1 par V (n + j)).2.2 = u₁ := by simpa using hqt5
      have hu2_rec : (reconstructGate2 par V (n + j) 6).2 = u₂ := by
        obtain ⟨_, _, huniq⟩ := reconstructGate2_inv par (n + j) 6 V
        refine huniq u₂ hu₂_lt ?_ fun u hu hqu => ?_
        · rw [hq u₂ hu₂_lt 6 (by omega), hop, hu_eq]; simp
        · rw [hq u hu 6 (by omega), hop, hu_eq] at hqu; simpa using hqu
      have h52 : (5 : ℕ) ≠ 2 := by decide
      have h53 : (5 : ℕ) ≠ 3 := by decide
      simp only [ht5, h52, h53, ↓reduceIte, hu1_rec, hu2_rec]
      exact Prod.ext hop.symm hu_eq.symm

theorem reconstructGate_wire_le (par : QueryPar) (V v : ℕ) :
    ∀ w ∈ (reconstructGate par V v).2, w ≤ V := by
  intro w hw
  unfold reconstructGate at hw
  dsimp only at hw
  obtain ⟨_, _, hg1_ne⟩ := reconstructGate1_inv par v V
  obtain ⟨_, hg4_le, _⟩ := reconstructGate2_inv par v 4 V
  obtain ⟨_, hg6_le, _⟩ := reconstructGate2_inv par v 6 V
  split_ifs at hw with h0 h1 h2 h3 h5
  · simp at hw
  · simp at hw
  · simp only [List.mem_singleton] at hw; subst hw
    exact (hg1_ne (by omega)).1.le
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (hg1_ne (by omega)).1.le
    · exact hg4_le
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (hg1_ne (by omega)).1.le
    · exact hg6_le
  · simp at hw

theorem reconstructGate_arity_le (par : QueryPar) (V v : ℕ) :
    (reconstructGate par V v).2.length ≤ 2 := by
  unfold reconstructGate; dsimp only; split_ifs <;> simp

theorem reconstructGates_eq_map (par : QueryPar) (s₁ V : ℕ) :
    reconstructGates par s₁ V =
      (List.range s₁).map fun j => reconstructGate par V (par.2.1.2 + j) := by
  suffices ∀ t : ℕ,
      ((List.replicate t true).foldl
        (fun (st : ℕ × List (Op × List ℕ)) _ =>
          (st.1 + 1, st.2 ++ [reconstructGate par V (par.2.1.2 + st.1)]))
        (0, [])) = (t, (List.range t).map fun j => reconstructGate par V (par.2.1.2 + j)) by
    exact congrArg Prod.snd (this s₁)
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.map_append, List.map_singleton]

/-- **Exact correctness of `reconstructEval`**: whenever `D` of size `≤ c₂ * m^k` agrees with
`C` (of size `≤ c₁ * n^k`) on all 6-tuples with `u, v < n + c₁ * n^k` and `tag ≤ 7`,
`reconstructEval c₁ c₂ k x (packAdvice n i (encCircuit 1 ⟨m, D⟩))` equals `evalCircuitBits` of `C`
on `x`. -/
theorem reconstructEval_eq_evalCircuitBits {c₁ c₂ k n i : ℕ}
    (C : Circuit Boolean.signature n 1) (hC : C.size ≤ c₁ * n ^ k)
    (D : Circuit Boolean.signature (ceilRoot (2 * k) n) 1)
    (hD : D.size ≤ c₂ * (ceilRoot (2 * k) n) ^ k)
    (x : List Bool) (hx : x.length = n)
    (hi_len : (encNat i).length ≤ ceilRoot (2 * k) n)
    (hagree : ∀ u < n + c₁ * n ^ k, ∀ v < n + c₁ * n ^ k, ∀ tag ≤ 7,
      evalCircuitBits (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩) (encTuple6 k i n u v tag) =
        circuitHasTuple C.code.1 (C.outputs 0).toNat n u v tag) :
    reconstructEval c₁ c₂ k x (packAdvice n i (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩)) =
      evalCircuitBits (encCircuit 1 ⟨n, C⟩) x := by
  let m := ceilRoot (2 * k) n
  let r := floorRoot (3 * k) n
  let s₁ := c₁ * n ^ k
  let s₂ := c₂ * m ^ k
  let V := n + s₁
  let W := (m + s₂).size
  have hi_dec : decodeNatBits ((unframe (packAdvice n i (encCircuit 1 ⟨m, D⟩))).take m) = i := by
    rw [unframe_packAdvice, List.take_of_length_le hi_len, decodeNatBits_encNat]
  have hd_code : dropFrame (unframe (dropFrame (packAdvice n i (encCircuit 1 ⟨m, D⟩)))) =
      encCode D.code := by
    rw [unframe_dropFrame_packAdvice]
    exact dropFrame_frame_append (encUnary m) (encCode D.code)
  have hvalidD := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := m) (m := 1)
    (code := D.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have hd_gates : decodeGatesCapped s₂ W (unframe (encCode D.code)) = D.code.1 := by
    simp only [encCode, encPair_apply, unframe_frame_append]
    refine decodeGatesCapped_encList (by rw [Circuit.length_code_fst]; exact hD)
      (fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact (hvalidD.1.getElem j hj).1)
      (fun g hg w hw => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
        have hwlt := (hvalidD.1.getElem j hj).2 w hw
        rw [Circuit.length_code_fst] at hj
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (by dsimp only [m, s₂]; omega))
  have hd_out : decodeNatBits ((unframe (dropFrame (encCode D.code))).take W) =
      (D.outputs 0).toNat := by
    have hcode2 : D.code.2 = [(D.outputs 0).toNat] := by simp [Circuit.code]
    have huf2 : unframe (dropFrame (encCode D.code)) = encNat (D.outputs 0).toNat := by
      simp only [encCode, encPair_apply, dropFrame_frame_append, hcode2, encList_cons, encList_nil,
        List.append_nil, unframe_frame]
    have hlen_out : (encNat (D.outputs 0).toNat).length ≤ W := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hwlt := Wire.toNat_lt (D.outputs 0)
      exact Nat.size_le_size (by dsimp only [m, s₂]; omega)
    rw [huf2, List.take_of_length_le hlen_out, decodeNatBits_encNat]
  let par : QueryPar := ((m, r), (i, n), (D.code.1, (D.outputs 0).toNat))
  have hq_eq : ∀ u v tag : ℕ,
      reconstructQuery par u v tag =
        evalCircuitBits (encCircuit 1 ⟨m, D⟩) (encTuple6 k i n u v tag) := fun u v tag =>
    (evalCircuitBits_encCircuit_evalOutput D (encTuple6 k i n u v tag)).symm
  have hq_agree : ∀ u < V, ∀ v < V, ∀ tag ≤ 7,
      reconstructQuery par u v tag = circuitHasTuple C.code.1 (C.outputs 0).toNat n u v tag := by
    intro u hu v hv tag htag
    rw [hq_eq, hagree u hu v hv tag htag]
  have hC_len : C.code.1.length ≤ s₁ := by rw [Circuit.length_code_fst]; exact hC
  have hgates_split : ∃ extra, reconstructGates par s₁ V = C.code.1 ++ extra := by
    rw [reconstructGates_eq_map]
    refine ⟨(List.range (s₁ - C.code.1.length)).map
        fun j => reconstructGate par V (n + (C.code.1.length + j)), ?_⟩
    have hrange : List.range s₁ =
        List.range C.code.1.length ++
        (List.range (s₁ - C.code.1.length)).map (C.code.1.length + ·) := by
      have hadd : C.code.1.length + (s₁ - C.code.1.length) = s₁ := by omega
      conv_lhs => rw [← hadd, List.range_add]
    rw [hrange, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact reconstructGate_eq_of_circuit C par (by omega) hq_agree hj2
  have hout_eq : reconstructOut par V = (C.outputs 0).toNat := by
    unfold reconstructOut
    obtain ⟨_, _, huniq⟩ := reconstructGate2_inv par 0 7 V
    have hlt_out : (C.outputs 0).toNat < V := by
      have := Wire.toNat_lt (C.outputs 0); have := Circuit.length_code_fst C; omega
    have h0_lt : 0 < V := by omega
    refine huniq (C.outputs 0).toNat hlt_out ?_ fun u hu hqu => ?_
    · rw [hq_agree _ hlt_out 0 h0_lt 7 le_rfl, circuitHasTuple_tag7]; simp
    · rw [hq_agree u hu 0 h0_lt 7 le_rfl, circuitHasTuple_tag7] at hqu; simpa using hqu
  have hrec_unfold :
      reconstructEval c₁ c₂ k x (packAdvice n i (encCircuit 1 ⟨m, D⟩)) =
        Boolean.evalOutput x (reconstructGates par s₁ V) (reconstructOut par V) := by
    simp only [reconstructEval, hx, hi_dec, hd_code, hd_gates, hd_out, m, r, s₁, s₂, V, W, par]
  rw [hrec_unfold, hout_eq]
  obtain ⟨extra, hextra⟩ := hgates_split
  rw [hextra, evalOutput_append_of_lt x C.code.1 extra (C.outputs 0).toNat
    (by have := Wire.toNat_lt (C.outputs 0); have := Circuit.length_code_fst C; omega)]
  rw [evalCircuitBits_encCircuit C x hx, Circuit.eval_ofList_eq_evalOutput]
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
  have hpad : (x ++ List.replicate n false).take n = x := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hcode2, hpad]
  simp only [Fin.val_zero, List.getD_cons_zero]

/-! ### `ComputableInO` Time Bound (`DTIME[(n + 1)^{3k+2}]` with `advLen n` advice) -/

private theorem length_encNat_add_one_sq_le (m : ℕ) :
    ((encNat m).length + 1) ^ 2 ≤ 16 * (m + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  by_cases hm : m < 16
  · interval_cases m <;> decide
  · have hs5 : 5 ≤ m.size := by
      have : (16 : ℕ).size = 5 := by decide
      exact this ▸ Nat.size_le_size (by omega)
    have hpow : ∀ s : ℕ, 5 ≤ s → (s + 1) ^ 2 ≤ 16 * 2 ^ (s - 1) := by
      intro s hs
      induction s with
      | zero => omega
      | succ s ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hgt
        · decide
        · have h1 := ih (by omega)
          have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
            cases s with | zero => omega | succ k => rw [pow_succ']; rfl
          have h3 : (s + 2) ^ 2 ≤ 2 * (s + 1) ^ 2 := by nlinarith
          calc (s + 2) ^ 2 ≤ 2 * (s + 1) ^ 2 := h3
            _ ≤ 2 * (16 * 2 ^ (s - 1)) := Nat.mul_le_mul_left 2 h1
            _ = 16 * (2 * 2 ^ (s - 1)) := by ring
            _ = 16 * 2 ^ s := by rw [h2]
    exact (hpow m.size hs5).trans (Nat.mul_le_mul_left 16
      ((Nat.lt_size.mp (show m.size - 1 < m.size by omega)).trans (Nat.le_succ m)))

theorem computableInO_singleGate :
    ComputableInO (fun g : Op × List ℕ => [g]) encGate (encList encGate)
      (fun g => (encGate g).length) (fun g => (encGate g).length) :=
  ComputableInO.of_linear (.of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil])

private theorem computableInO_singleNat :
    ComputableInO (fun w : ℕ => [w]) encNat (encList encNat)
      (fun w => (encNat w).length) (fun w => (encNat w).length) :=
  ComputableInO.of_linear (.of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil])

/-- Per-query cost expression `Q` for `reconstructGate` at vertex `v`. -/
@[expose] def outerGateQ (eg : ℕ) (par : QueryPar) (V v : ℕ) : ℕ :=
  let gMax := listMax (fun g => (encGate g).length) par.2.2.1
  let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
    (encNat V).length + (encNat v).length + 4
  (par.2.2.1.length + 1) *
    (inpB + par.2.2.1.length + (gMax + 1) ^ eg + (encList encGate par.2.2.1).length) +
    ((encNat par.2.2.2).length + 1) ^ eg

theorem outerGateQ_mono {e₁ e₂ : ℕ} {par : QueryPar} {V v₁ v₂ : ℕ}
    (he : e₁ ≤ e₂) (hv : (encNat v₁).length ≤ (encNat v₂).length) :
    outerGateQ e₁ par V v₁ ≤ outerGateQ e₂ par V v₂ := by
  dsimp only [outerGateQ]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have hpow := Nat.pow_le_pow_right
      (n := listMax (fun g => (encGate g).length) par.2.2.1 + 1) (Nat.succ_pos _) he
    omega
  · exact Nat.pow_le_pow_right (Nat.succ_pos _) he

/-- Clean `ComputableInO` certificate for `reconstructGate1`: given `(par, V, v)` with `V` in
unary and `v` in binary, runs in `O(V * (Q_max + V + |par| + |v| + 1))` time. -/
theorem exists_computableInO_reconstructGate1 :
    ∃ e ≥ 1,
      ComputableInO
        (fun p : (QueryPar × ℕ) × ℕ => reconstructGate1 p.1.1 p.1.2 p.2)
        (encPair (encPair encQueryPar encUnary) encNat)
        (encPair encNat (encPair encNat encNat))
        (fun p =>
          (p.1.2 + 1) * (outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + 1) + ((encNat p.1.2).length + 1) ^ 2)
        (fun p =>
          outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + ((encNat p.1.2).length + 1) ^ 2 + 1) := by
  obtain ⟨e, he, hq⟩ := exists_computableInO_reconstructQuery
  refine ⟨e, he, ?_⟩
  let encP := encPair encQueryPar encNat
  let encB := encPair encNat (encPair encNat encNat)
  have hstep : ComputableInO
      (fun q : ((QueryPar × ℕ) × (ℕ × ℕ × ℕ)) × Bool =>
        reconstructGate1Step q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encP encB) encBool) encB
      (fun q =>
        let par := q.1.1.1; let v := q.1.1.2; let u := q.1.2.1
        queryTimeBound e par u v 5 + (encQueryPar par).length + (encNat v).length +
        ((encNat u).length + 1) ^ 2 + (encNat q.1.2.2.1).length + (encNat q.1.2.2.2).length + 1)
      (fun q =>
        let par := q.1.1.1; let v := q.1.1.2; let u := q.1.2.1
        queryTimeBound e par u v 5 + (encQueryPar par).length + (encNat v).length +
        ((encNat u).length + 1) ^ 2 + (encNat q.1.2.2.1).length +
        (encNat q.1.2.2.2).length + 1) := by
    have hq1 := ComputableInO.fst (encPair encP encB) encBool
    have hp := (ComputableInO.fst encP encB).comp_linear hq1
    have hst := (ComputableInO.snd encP encB).comp_linear hq1
    have hpar := (ComputableInO.fst encQueryPar encNat).comp_linear hp
    have hv := (ComputableInO.snd encQueryPar encNat).comp_linear hp
    have hu := (ComputableInO.fst encNat (encPair encNat encNat)).comp_linear hst
    have htu := (ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hst
    have htag := (ComputableInO.fst encNat encNat).comp_linear htu
    have hu1 := (ComputableInO.snd encNat encNat).comp_linear htu
    have hu_succ := ComputableInO.natSucc.comp' hu
    have hq2 := hq.comp' (hpar.prod (hu.prod (hv.prod (.const (encMid := encNat) 2))))
    have hq3 := hq.comp' (hpar.prod (hu.prod (hv.prod (.const (encMid := encNat) 3))))
    have hq5 := hq.comp' (hpar.prod (hu.prod (hv.prod (.const (encMid := encNat) 5))))
    have hb5 := hq5.ite (hu_succ.prod ((ComputableInO.const (encMid := encNat) 5).prod hu))
      (hu_succ.prod ((ComputableInO.const (encMid := encNat) 0).prod
        (.const (encMid := encNat) 0)))
    have hb3 := hq3.ite (hu_succ.prod ((ComputableInO.const (encMid := encNat) 3).prod hu)) hb5
    have hb2 := hq2.ite (hu_succ.prod ((ComputableInO.const (encMid := encNat) 2).prod hu)) hb3
    have hfull := (ComputableInO.natIsZero' htag).ite hb2
      (hu_succ.prod (htag.prod hu1))
    refine (hfull.of_enc_eq fun q => by
      simp only [reconstructGate1Step, Function.comp_apply, decide_eq_true_eq]
      split_ifs <;> rfl).mono 256 (fun q => ?_) (fun q => ?_)
    all_goals
    · have hq2le : queryTimeBound e q.1.1.1 q.1.2.1 q.1.1.2 2 ≤
          queryTimeBound e q.1.1.1 q.1.2.1 q.1.1.2 5 := by
        simp only [queryTimeBound]
        have hlen25 : (encNat 2).length ≤ (encNat 5).length := by decide
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul_left _ (by omega)
      have hq3le : queryTimeBound e q.1.1.1 q.1.2.1 q.1.1.2 3 ≤
          queryTimeBound e q.1.1.1 q.1.2.1 q.1.1.2 5 := by
        simp only [queryTimeBound]
        have hlen35 : (encNat 3).length ≤ (encNat 5).length := by decide
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul_left _ (by omega)
      have hsucc : (encNat (q.1.2.1 + 1)).length ≤ (encNat q.1.2.1).length + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [Nat.size_le]
        have := Nat.lt_size_self q.1.2.1
        have := Nat.one_le_two_pow (n := q.1.2.1.size)
        rw [pow_succ]; omega
      have hlin_u : (encNat q.1.2.1).length + 1 ≤ ((encNat q.1.2.1).length + 1) ^ 2 := by nlinarith
      have hlen_in : (encPair (encPair encP encB) encBool q).length =
          2 * (2 * (2 * (encQueryPar q.1.1.1).length + 1 + (encNat q.1.1.2).length) + 1 +
            (2 * (encNat q.1.2.1).length + 1 +
              (2 * (encNat q.1.2.2.1).length + 1 + (encNat q.1.2.2.2).length))) + 1 + 1 := by
        have h1 : (encPair (encPair encP encB) encBool q).length =
            2 * (encPair encP encB q.1).length + 1 + (encBool q.2).length := length_encPair q
        have h2 : (encPair encP encB q.1).length =
            2 * (encP q.1.1).length + 1 + (encB q.1.2).length := length_encPair q.1
        have h3 : (encP q.1.1).length =
            2 * (encQueryPar q.1.1.1).length + 1 + (encNat q.1.1.2).length := length_encPair q.1.1
        have h4 : (encB q.1.2).length =
            2 * (encNat q.1.2.1).length + 1 +
              (2 * (encNat q.1.2.2.1).length + 1 + (encNat q.1.2.2.2).length) := by
          rw [length_encPair, length_encPair]
        have h5 : (encBool q.2).length = 1 := by simp [encBool_apply]
        omega
      simp only [Function.comp_apply, hlen_in]
      split_ifs <;> omega
  have hinv : ∀ (par : QueryPar) (v i : ℕ),
      let st := (List.replicate i true).foldl (reconstructGate1Step par v) (0, 0, 0)
      st.1 = i ∧ st.2.1 ≤ 5 ∧ st.2.2 ≤ i := by
    intro par v i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.replicate i true).foldl (reconstructGate1Step par v) (0, 0, 0)
      change (reconstructGate1Step par v st true).1 = i + 1 ∧
        (reconstructGate1Step par v st true).2.1 ≤ 5 ∧
        (reconstructGate1Step par v st true).2.2 ≤ i + 1
      dsimp only [reconstructGate1Step]
      rw [h1]
      split_ifs <;> refine ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> omega
  let encIn := encPair (encPair encQueryPar encUnary) encNat
  have hpar := (ComputableInO.fst encQueryPar encUnary).comp_linear
    (ComputableInO.fst (encPair encQueryPar encUnary) encNat)
  have hV := (ComputableInO.snd encQueryPar encUnary).comp_linear
    (ComputableInO.fst (encPair encQueryPar encUnary) encNat)
  have hv := ComputableInO.snd (encPair encQueryPar encUnary) encNat
  have hlist : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => List.replicate p.1.2 true)
      encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ((ComputableInO.id' (encMid := encUnary)).of_enc_eq
      (g := fun n : ℕ => List.replicate n true) fun _ => rfl).comp_linear hV
  let Qfn : (QueryPar × ℕ) × ℕ → ℕ := fun p => outerGateQ e p.1.1 p.1.2 p.2
  have hstep1_bnd : ∀ (p : (QueryPar × ℕ) × ℕ) (i : ℕ), i < (List.replicate p.1.2 true).length →
      let st := ((List.replicate p.1.2 true).take i).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)
      queryTimeBound e p.1.1 st.1 p.2 5 + (encQueryPar p.1.1).length + (encNat p.2).length +
        ((encNat st.1).length + 1) ^ 2 + (encNat st.2.1).length + (encNat st.2.2).length + 1 ≤
        Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
          ((encNat p.1.2).length + 1) ^ 2 + (encNat p.1.2).length + 10 := by
    intro p i hi
    rw [List.length_replicate] at hi
    rw [List.take_replicate, Nat.min_eq_left hi.le]
    obtain ⟨h1, h2, h3⟩ := hinv p.1.1 p.2 i
    have hle_u : (encNat ((List.replicate i true).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).1).length ≤ (encNat p.1.2).length := by
      rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
    have hle_t : (encNat ((List.replicate i true).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).2.1).length ≤ 3 := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size h2).trans (by decide)
    have hle_u1 : (encNat ((List.replicate i true).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).2.2).length ≤ (encNat p.1.2).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
    have hq_le : queryTimeBound e p.1.1 ((List.replicate i true).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).1 p.2 5 ≤ Qfn p := by
      simp only [queryTimeBound, Qfn, outerGateQ]
      have hlen5 : (encNat 5).length = 3 := by decide
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul_left _ (by omega)
    have hsq_le : ((encNat ((List.replicate i true).foldl
        (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).1).length + 1) ^ 2 ≤
        ((encNat p.1.2).length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    dsimp only; omega
  have hfold := ComputableInO.foldlWith (encIn := encIn) (encP := encP) (encA := encBool)
    (encL := encBits) (encB := encB)
    (par := fun p : (QueryPar × ℕ) × ℕ => (p.1.1, p.2))
    (list := fun p => List.replicate p.1.2 true)
    (init := fun _ => (0, 0, 0))
    (step := fun pv => reconstructGate1Step pv.1 pv.2)
    (hpar.prod hv) hlist (.const (0, 0, 0)) hstep
    (R := fun p => Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
      ((encNat p.1.2).length + 1) ^ 2 + (encNat p.1.2).length + 10)
    (Q := fun p => Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
      ((encNat p.1.2).length + 1) ^ 2 + (encNat p.1.2).length + 10)
    (B := fun p => 6 * (encNat p.1.2).length + 16)
    hstep1_bnd hstep1_bnd
    (fun p i hi => by
      rw [List.length_replicate] at hi
      rw [List.take_replicate, Nat.min_eq_left hi]
      obtain ⟨h1, h2, h3⟩ := hinv p.1.1 p.2 i
      have hle_u : (encNat ((List.replicate i true).foldl
          (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).1).length ≤ (encNat p.1.2).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi
      have hle_t : (encNat ((List.replicate i true).foldl
          (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).2.1).length ≤ 3 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size h2).trans (by decide)
      have hle_u1 : (encNat ((List.replicate i true).foldl
          (reconstructGate1Step p.1.1 p.2) (0, 0, 0)).2.2).length ≤ (encNat p.1.2).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      dsimp only; rw [length_encPair, length_encPair]; omega)
  refine (hfold.of_enc_eq fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_)
  · dsimp only [Qfn]
    have hlen_in : (encIn p).length =
        2 * (2 * (encQueryPar p.1.1).length + 1 + p.1.2) + 1 + (encNat p.2).length := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    have hlen_p : (encP (p.1.1, p.2)).length =
        2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length := length_encPair _
    rw [hlen_in, hlen_p]
    simp only [encBits_apply, List.length_replicate]
    have hVlen : (encNat p.1.2).length ≤ p.1.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hpow2 : ((encNat p.1.2).length + 1) ^ 2 ≤ 16 * (p.1.2 + 1) :=
      length_encNat_add_one_sq_le p.1.2
    have hmul : (p.1.2 + 1) * (Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
        ((encNat p.1.2).length + 1) ^ 2 + (encNat p.1.2).length + 10 +
        (6 * (encNat p.1.2).length + 16) +
        (2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length) + p.1.2) ≤
        48 * ((p.1.2 + 1) * (Qfn p + p.1.2 + (encQueryPar p.1.1).length +
        (encNat p.2).length + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 48, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (p.1.2 + 1) (by omega)
    have hbase : Qfn p + p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1 ≤
        (p.1.2 + 1) * (Qfn p + p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [Qfn] at hmul hbase ⊢
    omega
  · dsimp only [Qfn]
    have hlen_in : (encIn p).length =
        2 * (2 * (encQueryPar p.1.1).length + 1 + p.1.2) + 1 + (encNat p.2).length := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    have hlen_p : (encP (p.1.1, p.2)).length =
        2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length := length_encPair _
    rw [hlen_in, hlen_p]
    simp only [encBits_apply, List.length_replicate]
    have hVlen : (encNat p.1.2).length ≤ p.1.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega

/-- Clean `ComputableInO` certificate for `reconstructGate2` (fixed `targetTag ∈ {4, 6, 7}`):
runs in `O((V + 1) * (Q + V + |par| + |v| + 1))` time. -/
theorem exists_computableInO_reconstructGate2 (targetTag : ℕ) (htag : targetTag ≤ 7) :
    ∃ e ≥ 1,
      ComputableInO
        (fun p : (QueryPar × ℕ) × ℕ => reconstructGate2 p.1.1 p.1.2 p.2 targetTag)
        (encPair (encPair encQueryPar encUnary) encNat)
        (encPair encNat encNat)
        (fun p =>
          (p.1.2 + 1) * (outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + 1))
        (fun p =>
          outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + 1) := by
  obtain ⟨e, he, hq⟩ := exists_computableInO_reconstructQuery
  refine ⟨e, he, ?_⟩
  let encP := encPair encQueryPar encNat
  let encB := encPair encNat encNat
  have hstep : ComputableInO
      (fun q : ((QueryPar × ℕ) × (ℕ × ℕ)) × Bool =>
        reconstructGate2Step q.1.1.1 q.1.1.2 targetTag q.1.2 q.2)
      (encPair (encPair encP encB) encBool) encB
      (fun q =>
        let par := q.1.1.1; let v := q.1.1.2; let u := q.1.2.1
        queryTimeBound e par u v targetTag + (encQueryPar par).length + (encNat v).length +
        ((encNat u).length + 1) ^ 2 + (encNat q.1.2.2).length + 1)
      (fun q =>
        let par := q.1.1.1; let v := q.1.1.2; let u := q.1.2.1
        queryTimeBound e par u v targetTag + (encQueryPar par).length + (encNat v).length +
        ((encNat u).length + 1) ^ 2 + (encNat q.1.2.2).length + 1) := by
    have hq1 := ComputableInO.fst (encPair encP encB) encBool
    have hp := (ComputableInO.fst encP encB).comp_linear hq1
    have hst := (ComputableInO.snd encP encB).comp_linear hq1
    have hpar := (ComputableInO.fst encQueryPar encNat).comp_linear hp
    have hv := (ComputableInO.snd encQueryPar encNat).comp_linear hp
    have hu := (ComputableInO.fst encNat encNat).comp_linear hst
    have hu2 := (ComputableInO.snd encNat encNat).comp_linear hst
    have hu_succ := ComputableInO.natSucc.comp' hu
    have hqt := hq.comp' (hpar.prod (hu.prod (hv.prod (.const (encMid := encNat) targetTag))))
    have hfull := hqt.ite (hu_succ.prod hu) (hu_succ.prod hu2)
    refine (hfull.of_enc_eq fun q => by
      simp only [reconstructGate2Step, Function.comp_apply]; split_ifs <;> rfl).mono 64
      (fun q => ?_) (fun q => ?_)
    all_goals
    · have hsucc : (encNat (q.1.2.1 + 1)).length ≤ (encNat q.1.2.1).length + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [Nat.size_le]
        have := Nat.lt_size_self q.1.2.1
        have := Nat.one_le_two_pow (n := q.1.2.1.size)
        rw [pow_succ]; omega
      have hlin_u : (encNat q.1.2.1).length + 1 ≤ ((encNat q.1.2.1).length + 1) ^ 2 := by nlinarith
      have hlen_in : (encPair (encPair encP encB) encBool q).length =
          2 * (2 * (2 * (encQueryPar q.1.1.1).length + 1 + (encNat q.1.1.2).length) + 1 +
            (2 * (encNat q.1.2.1).length + 1 + (encNat q.1.2.2).length)) + 1 + 1 := by
        have h1 : (encPair (encPair encP encB) encBool q).length =
            2 * (encPair encP encB q.1).length + 1 + (encBool q.2).length := length_encPair q
        have h2 : (encPair encP encB q.1).length =
            2 * (encP q.1.1).length + 1 + (encB q.1.2).length := length_encPair q.1
        have h3 : (encP q.1.1).length =
            2 * (encQueryPar q.1.1.1).length + 1 + (encNat q.1.1.2).length := length_encPair q.1.1
        have h4 : (encB q.1.2).length =
            2 * (encNat q.1.2.1).length + 1 + (encNat q.1.2.2).length := length_encPair q.1.2
        have h5 : (encBool q.2).length = 1 := by simp [encBool_apply]
        omega
      simp only [Function.comp_apply, hlen_in]
      split_ifs <;> omega
  let encIn := encPair (encPair encQueryPar encUnary) encNat
  have hpar := (ComputableInO.fst encQueryPar encUnary).comp_linear
    (ComputableInO.fst (encPair encQueryPar encUnary) encNat)
  have hV := (ComputableInO.snd encQueryPar encUnary).comp_linear
    (ComputableInO.fst (encPair encQueryPar encUnary) encNat)
  have hv := ComputableInO.snd (encPair encQueryPar encUnary) encNat
  have hlist : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => List.replicate p.1.2 true)
      encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ((ComputableInO.id' (encMid := encUnary)).of_enc_eq
      (g := fun n : ℕ => List.replicate n true) fun _ => rfl).comp_linear hV
  let Qfn : (QueryPar × ℕ) × ℕ → ℕ := fun p => outerGateQ e p.1.1 p.1.2 p.2
  have htag_len : (encNat targetTag).length ≤ 3 := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_size htag).trans (by decide)
  have hsz_sq : ∀ m : ℕ, ((encNat m).length + 1) ^ 2 ≤ 16 * (m + 1) :=
    length_encNat_add_one_sq_le
  have hstep2_bnd : ∀ (p : (QueryPar × ℕ) × ℕ) (i : ℕ), i < (List.replicate p.1.2 true).length →
      let st := ((List.replicate p.1.2 true).take i).foldl
        (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)
      queryTimeBound e p.1.1 st.1 p.2 targetTag + (encQueryPar p.1.1).length + (encNat p.2).length +
        ((encNat st.1).length + 1) ^ 2 + (encNat st.2).length + 1 ≤
        Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
          16 * (p.1.2 + 1) + p.1.2 + 10 := by
    intro p i hi
    rw [List.length_replicate] at hi
    rw [List.take_replicate, Nat.min_eq_left hi.le]
    obtain ⟨h1, h2, _⟩ := reconstructGate2_inv p.1.1 p.2 targetTag i
    simp only [reconstructGate2] at h1 h2
    have hle_u : (encNat ((List.replicate i true).foldl
        (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).1).length ≤ (encNat p.1.2).length := by
      rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
    have hle_u2 : (encNat ((List.replicate i true).foldl
        (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).2).length ≤ (encNat p.1.2).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
    have hVlen : (encNat p.1.2).length ≤ p.1.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hq_le : queryTimeBound e p.1.1 ((List.replicate i true).foldl
        (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).1 p.2 targetTag ≤ Qfn p := by
      simp only [queryTimeBound, Qfn, outerGateQ]
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul_left _ (by omega)
    have hsq_le : ((encNat ((List.replicate i true).foldl
        (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).1).length + 1) ^ 2 ≤
        16 * (p.1.2 + 1) := (Nat.pow_le_pow_left (by omega) 2).trans (hsz_sq p.1.2)
    dsimp only; omega
  have hfold := ComputableInO.foldlWith (encIn := encIn) (encP := encP) (encA := encBool)
    (encL := encBits) (encB := encB)
    (par := fun p : (QueryPar × ℕ) × ℕ => (p.1.1, p.2))
    (list := fun p => List.replicate p.1.2 true)
    (init := fun _ => (0, 0))
    (step := fun pv => reconstructGate2Step pv.1 pv.2 targetTag)
    (hpar.prod hv) hlist (.const (0, 0)) hstep
    (R := fun p => Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
      16 * (p.1.2 + 1) + p.1.2 + 10)
    (Q := fun p => Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
      16 * (p.1.2 + 1) + p.1.2 + 10)
    (B := fun p => 4 * (encNat p.1.2).length + 4)
    hstep2_bnd hstep2_bnd
    (fun p i hi => by
      rw [List.length_replicate] at hi
      rw [List.take_replicate, Nat.min_eq_left hi]
      obtain ⟨h1, h2, _⟩ := reconstructGate2_inv p.1.1 p.2 targetTag i
      simp only [reconstructGate2] at h1 h2
      have hle_u : (encNat ((List.replicate i true).foldl
          (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).1).length ≤ (encNat p.1.2).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi
      have hle_u2 : (encNat ((List.replicate i true).foldl
          (reconstructGate2Step p.1.1 p.2 targetTag) (0, 0)).2).length ≤ (encNat p.1.2).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      dsimp only; rw [length_encPair]; omega)
  refine (hfold.of_enc_eq fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_)
  · dsimp only [Qfn]
    have hlen_in : (encIn p).length =
        2 * (2 * (encQueryPar p.1.1).length + 1 + p.1.2) + 1 + (encNat p.2).length := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    have hlen_p : (encP (p.1.1, p.2)).length =
        2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length := length_encPair _
    rw [hlen_in, hlen_p]
    simp only [encBits_apply, List.length_replicate]
    have hVlen : (encNat p.1.2).length ≤ p.1.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hmul : (p.1.2 + 1) * (Qfn p + (encQueryPar p.1.1).length + (encNat p.2).length +
        16 * (p.1.2 + 1) + p.1.2 + 10 + (4 * (encNat p.1.2).length + 4) +
        (2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length) + p.1.2) ≤
        40 * ((p.1.2 + 1) * (Qfn p + p.1.2 + (encQueryPar p.1.1).length +
          (encNat p.2).length + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 40, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (p.1.2 + 1) (by omega)
    have hbase : Qfn p + p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1 ≤
        (p.1.2 + 1) * (Qfn p + p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [Qfn] at hmul hbase ⊢
    omega
  · dsimp only [Qfn]
    have hlen_in : (encIn p).length =
        2 * (2 * (encQueryPar p.1.1).length + 1 + p.1.2) + 1 + (encNat p.2).length := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    have hlen_p : (encP (p.1.1, p.2)).length =
        2 * (encQueryPar p.1.1).length + 1 + (encNat p.2).length := length_encPair _
    rw [hlen_in, hlen_p]
    simp only [encBits_apply, List.length_replicate]
    have hVlen : (encNat p.1.2).length ≤ p.1.2 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega

/-- Clean `ComputableInO` certificate for `reconstructGate` taking `V` in binary (`encNat`) so the
outer loop's captured parameter stays tiny (`O(|par| + log V)`), converting `V` to unary inside. -/
theorem exists_computableInO_reconstructGate :
    ∃ e ≥ 1,
      ComputableInO
        (fun p : (QueryPar × ℕ) × ℕ => reconstructGate p.1.1 p.1.2 p.2)
        (encPair (encPair encQueryPar encNat) encNat) encGate
        (fun p =>
          (p.1.2 + 1) * (outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + 1))
        (fun p =>
          outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
            (encNat p.2).length + 1) := by
  obtain ⟨eq0, heq0, hq⟩ := exists_computableInO_reconstructQuery
  obtain ⟨e1, he1, hg1⟩ := exists_computableInO_reconstructGate1
  obtain ⟨e4, he4, hg4⟩ := exists_computableInO_reconstructGate2 4 (by omega)
  obtain ⟨e6, he6, hg6⟩ := exists_computableInO_reconstructGate2 6 (by omega)
  let e := max (max eq0 e1) (max e4 e6)
  have he : 1 ≤ e := le_trans heq0 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨e, he, ?_⟩
  let encIn := encPair (encPair encQueryPar encNat) encNat
  have hp1 := ComputableInO.fst (encPair encQueryPar encNat) encNat
  have hpar := (ComputableInO.fst encQueryPar encNat).comp_linear hp1
  have hVB := (ComputableInO.snd encQueryPar encNat).comp_linear hp1
  have hVU := ComputableInO.natToUnary.comp' hVB
  have hv := ComputableInO.snd (encPair encQueryPar encNat) encNat
  have hargU := (hpar.prod hVU).prod hv
  have hq0 := hq.comp' (hpar.prod ((ComputableInO.const 0).prod (hv.prod (.const 0))))
  have hq1 := hq.comp' (hpar.prod ((ComputableInO.const 0).prod (hv.prod (.const 1))))
  have hres1 := hg1.comp' hargU
  have htag1 := (ComputableInO.fst encNat encNat).comp_linear
    ((ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hres1)
  have hu1 := (ComputableInO.snd encNat encNat).comp_linear
    ((ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hres1)
  have hu2_4 := (ComputableInO.snd encNat encNat).comp_linear (hg4.comp' hargU)
  have hu2_6 := (ComputableInO.snd encNat encNat).comp_linear (hg6.comp' hargU)
  let Tbig : (QueryPar × ℕ) × ℕ → ℕ := fun p =>
    (p.1.2 + 1) * (outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
      (encNat p.2).length + 1)
  let Sbig : (QueryPar × ℕ) × ℕ → ℕ := fun p =>
    outerGateQ e p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1
  have hS_le_T : ∀ p, Sbig p ≤ Tbig p := fun p => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hS_ge_base : ∀ p : (QueryPar × ℕ) × ℕ,
      p.1.2 + (encQueryPar p.1.1).length + (encNat p.2).length + 1 ≤ Sbig p :=
    fun p => by dsimp only [Sbig]; omega
  have hsz_sq : ∀ m : ℕ, ((encNat m).length + 1) ^ 2 ≤ 16 * (m + 1) :=
    length_encNat_add_one_sq_le
  have hlen_in : ∀ p : (QueryPar × ℕ) × ℕ,
      (encPair (encPair encQueryPar encNat) encNat p).length =
      2 * (2 * (encQueryPar p.1.1).length + 1 + (encNat p.1.2).length) + 1 + (encNat p.2).length :=
    fun p => by
      have h1 : (encPair (encPair encQueryPar encNat) encNat p).length =
          2 * (encPair encQueryPar encNat p.1).length + 1 + (encNat p.2).length := length_encPair p
      have h2 : (encPair encQueryPar encNat p.1).length =
          2 * (encQueryPar p.1.1).length + 1 + (encNat p.1.2).length := length_encPair p.1
      omega
  have hlen_argU : ∀ p : (QueryPar × ℕ) × ℕ,
      (encPair (encPair encQueryPar encUnary) encNat ((p.1.1, p.1.2), p.2)).length =
      2 * (2 * (encQueryPar p.1.1).length + 1 + p.1.2) + 1 + (encNat p.2).length :=
    fun p => by
      have h1 : (encPair (encPair encQueryPar encUnary) encNat ((p.1.1, p.1.2), p.2)).length =
          2 * (encPair encQueryPar encUnary (p.1.1, p.1.2)).length + 1 + (encNat p.2).length :=
        length_encPair _
      have h2 : (encPair encQueryPar encUnary (p.1.1, p.1.2)).length =
          2 * (encQueryPar p.1.1).length + 1 + (encUnary p.1.2).length := length_encPair _
      simp only [encUnary_apply, List.length_replicate] at h2
      omega
  have hVlen : ∀ V : ℕ, (encNat V).length ≤ V := fun V => by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hpow_Q : ∀ (p : (QueryPar × ℕ) × ℕ) (e' : ℕ), e' ≤ e →
      outerGateQ e' p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
        (encNat p.2).length + 1 ≤ Sbig p := fun p e' he' => by
    dsimp only [Sbig]
    have hq_mono := outerGateQ_mono (par := p.1.1) (V := p.1.2) he' (le_refl (encNat p.2).length)
    omega
  have hpow_T : ∀ (p : (QueryPar × ℕ) × ℕ) (e' : ℕ), e' ≤ e →
      (p.1.2 + 1) * (outerGateQ e' p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
        (encNat p.2).length + 1) ≤ Tbig p := fun p e' he' =>
    Nat.mul_le_mul_left (p.1.2 + 1) (hpow_Q p e' he')
  have hQ01 : ∀ (p : (QueryPar × ℕ) × ℕ) (t : ℕ), t ≤ 1 →
      queryTimeBound eq0 p.1.1 0 p.2 t ≤ Sbig p := by
    intro p t ht
    refine le_trans ?_ (hpow_Q p eq0 (le_trans (le_max_left _ _) (le_max_left _ _)))
    dsimp only [queryTimeBound, outerGateQ]
    have h0 : (encNat 0).length = 0 := by decide
    have ht_len : (encNat t).length ≤ 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_size ht).trans (by decide)
    have hmul : (p.1.1.2.2.1.length + 1) *
        (p.1.1.1.1 + p.1.1.1.2 + (encNat p.1.1.2.1.1).length + (encNat p.1.1.2.1.2).length +
          (encNat 0).length + (encNat p.2).length + (encNat t).length + 1 + p.1.1.2.2.1.length +
          (listMax (fun g => (encGate g).length) p.1.1.2.2.1 + 1) ^ eq0 +
          (encList encGate p.1.1.2.2.1).length) ≤
        (p.1.1.2.2.1.length + 1) *
        (p.1.1.1.1 + p.1.1.1.2 + (encNat p.1.1.2.1.1).length + (encNat p.1.1.2.1.2).length +
          (encNat p.1.2).length + (encNat p.2).length + 4 + p.1.1.2.2.1.length +
          (listMax (fun g => (encGate g).length) p.1.1.2.2.1 + 1) ^ eq0 +
          (encList encGate p.1.1.2.2.1).length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hlen_u1 : ∀ p : (QueryPar × ℕ) × ℕ,
      (encNat (reconstructGate1 p.1.1 p.1.2 p.2).2.2).length ≤ (encNat p.1.2).length := by
    intro p
    suffices ∀ U, (reconstructGate1 p.1.1 U p.2).2.2 ≤ U by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (this p.1.2)
    intro U; induction U with
    | zero => simp [reconstructGate1]
    | succ U ih =>
      simp only [reconstructGate1, List.replicate_succ', List.foldl_append, List.foldl_cons,
        List.foldl_nil] at ih ⊢
      dsimp only [reconstructGate1Step]
      have h1 := (reconstructGate1_inv p.1.1 p.2 U).1
      simp only [reconstructGate1] at h1; rw [h1]
      split_ifs <;> dsimp only <;> omega
  have hlen_tag : ∀ p : (QueryPar × ℕ) × ℕ,
      (encNat (reconstructGate1 p.1.1 p.1.2 p.2).2.1).length ≤ 3 := by
    intro p
    have hinv : (reconstructGate1 p.1.1 p.1.2 p.2).2.1 ≤ 5 := by
      obtain ⟨_, _, hne⟩ := reconstructGate1_inv p.1.1 p.2 p.1.2
      by_cases hz : (reconstructGate1 p.1.1 p.1.2 p.2).2.1 = 0
      · omega
      · rcases (hne hz).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_size hinv).trans (by decide)
  have hlen_r1 : ∀ p : (QueryPar × ℕ) × ℕ,
      (encPair encNat (encPair encNat encNat) (reconstructGate1 p.1.1 p.1.2 p.2)).length ≤
        4 * p.1.2 + 10 := by
    intro p
    rw [length_encPair, length_encPair, (reconstructGate1_inv p.1.1 p.2 p.1.2).1]
    have := hVlen p.1.2; have := hlen_tag p; have := hlen_u1 p; omega
  have hlen_r46 : ∀ (p : (QueryPar × ℕ) × ℕ) (t : ℕ),
      (encPair encNat encNat (reconstructGate2 p.1.1 p.1.2 p.2 t)).length ≤ 3 * p.1.2 + 1 ∧
      (encNat (reconstructGate2 p.1.1 p.1.2 p.2 t).2).length ≤ p.1.2 := by
    intro p t
    have h1 := (reconstructGate2_inv p.1.1 p.2 t p.1.2).1
    have h2 : (encNat (reconstructGate2 p.1.1 p.1.2 p.2 t).2).length ≤ p.1.2 := by
      have := hVlen p.1.2
      have hle : (encNat (reconstructGate2 p.1.1 p.1.2 p.2 t).2).length ≤
          (encNat p.1.2).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (reconstructGate2_inv p.1.1 p.2 t p.1.2).2.1
      omega
    have := hVlen p.1.2
    rw [length_encPair, h1]
    omega
  have hq0' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => reconstructQuery p.1.1 0 p.2 0)
      encIn encBool Tbig Sbig := by
    refine hq0.mono 32 (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_in p; have := hVlen p.1.2; have := hQ01 p 0 (by omega)
      have := hS_le_T p; have := hS_ge_base p; simp only [Function.comp_apply]; omega
  have hq1' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => reconstructQuery p.1.1 0 p.2 1)
      encIn encBool Tbig Sbig := by
    refine hq1.mono 32 (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_in p; have := hVlen p.1.2; have := hQ01 p 1 (by omega)
      have := hS_le_T p; have := hS_ge_base p; simp only [Function.comp_apply]; omega
  have hres1' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => reconstructGate1 p.1.1 p.1.2 p.2)
      encIn (encPair encNat (encPair encNat encNat)) Tbig Sbig := by
    refine hres1.mono 64 (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_in p; have := hlen_argU p; have := hVlen p.1.2
      have := hsz_sq p.1.2; have := hS_le_T p; have := hS_ge_base p
      have := hpow_Q p e1 (le_trans (le_max_right _ _) (le_max_left _ _))
      have := hpow_T p e1 (le_trans (le_max_right _ _) (le_max_left _ _))
      simp only [Function.comp_apply]; omega
  have htag1' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => (reconstructGate1 p.1.1 p.1.2 p.2).2.1)
      encIn encNat Tbig Sbig := by
    refine ((ComputableInO.fst encNat encNat).comp_linear
      ((ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hres1')).mono 32
      (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_r1 p; have := hS_le_T p; have := hS_ge_base p; omega
  have hu1' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => (reconstructGate1 p.1.1 p.1.2 p.2).2.2)
      encIn encNat Tbig Sbig := by
    refine ((ComputableInO.snd encNat encNat).comp_linear
      ((ComputableInO.snd encNat (encPair encNat encNat)).comp_linear hres1')).mono 32
      (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_r1 p; have := hS_le_T p; have := hS_ge_base p; omega
  have hu2_4' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => (reconstructGate2 p.1.1 p.1.2 p.2 4).2)
      encIn encNat Tbig Sbig := by
    refine hu2_4.mono 64 (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_in p; have := hlen_argU p; have := hVlen p.1.2
      have := hS_le_T p; have := hS_ge_base p; have := (hlen_r46 p 4).1
      have := hpow_Q p e4 (le_trans (le_max_left _ _) (le_max_right _ _))
      have := hpow_T p e4 (le_trans (le_max_left _ _) (le_max_right _ _))
      simp only [Function.comp_apply]; omega
  have hu2_6' : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => (reconstructGate2 p.1.1 p.1.2 p.2 6).2)
      encIn encNat Tbig Sbig := by
    refine hu2_6.mono 64 (fun p => ?_) (fun p => ?_)
    all_goals
    · have := hlen_in p; have := hlen_argU p; have := hVlen p.1.2
      have := hS_le_T p; have := hS_ge_base p; have := (hlen_r46 p 6).1
      have := hpow_Q p e6 (le_trans (le_max_right _ _) (le_max_right _ _))
      have := hpow_T p e6 (le_trans (le_max_right _ _) (le_max_right _ _))
      simp only [Function.comp_apply]; omega
  have hgateNot' : ComputableInO
      (fun p : (QueryPar × ℕ) × ℕ => (Op.not, [(reconstructGate1 p.1.1 p.1.2 p.2).2.2]))
      encIn encGate Tbig Sbig := by
    refine ((ComputableInO.const (encMid := encOp) Op.not).prod
      (computableInO_singleNat.comp_linear hu1')).mono 32 (fun p => ?_) (fun p => ?_)
    all_goals
    · dsimp only [encIn]; have := hlen_in p; have := hVlen p.1.2; have := hlen_u1 p
      have := hS_le_T p; have := hS_ge_base p; omega
  have hgateBin : ∀ (op : Op) (t : ℕ)
      (hu2 : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => (reconstructGate2 p.1.1 p.1.2 p.2 t).2)
        encIn encNat Tbig Sbig),
      ComputableInO (fun p : (QueryPar × ℕ) × ℕ =>
        (op, [(reconstructGate1 p.1.1 p.1.2 p.2).2.2, (reconstructGate2 p.1.1 p.1.2 p.2 t).2]))
        encIn encGate Tbig Sbig := by
    intro op t hu2
    refine ((ComputableInO.const (encMid := encOp) op).prod
      (ComputableInO.listAppend' (computableInO_singleNat.comp_linear hu1')
        (computableInO_singleNat.comp_linear hu2))).mono 32 (fun p => ?_) (fun p => ?_)
    all_goals
    · dsimp only [encIn]; have := hlen_in p; have := hVlen p.1.2; have := hlen_u1 p
      have := (hlen_r46 p t).2; have := hS_le_T p; have := hS_ge_base p
      have h1 : (encList encNat [(reconstructGate1 p.1.1 p.1.2 p.2).2.2]).length ≤ 2 * p.1.2 + 1 :=
        by rw [encList_cons, encList_nil, List.append_nil, length_frame]; omega
      have h2 : (encList encNat [(reconstructGate2 p.1.1 p.1.2 p.2 t).2]).length ≤ 2 * p.1.2 + 1 :=
        by rw [encList_cons, encList_nil, List.append_nil, length_frame]; omega
      omega
  have hite_mono : ∀ {f₁ f₂ : (QueryPar × ℕ) × ℕ → Op × List ℕ}
      {c : (QueryPar × ℕ) × ℕ → Bool},
      ComputableInO c encIn encBool Tbig Sbig →
      ComputableInO f₁ encIn encGate Tbig Sbig →
      ComputableInO f₂ encIn encGate Tbig Sbig →
      ComputableInO (fun p => if c p then f₁ p else f₂ p) encIn encGate Tbig Sbig := by
    intro f₁ f₂ c hc hf₁ hf₂
    refine (hc.ite hf₁ hf₂).mono 4 (fun p => ?_) (fun p => ?_) <;> · split_ifs <;> omega
  have hcond : ∀ k : ℕ, k ≤ 5 →
      ComputableInO (fun p : (QueryPar × ℕ) × ℕ =>
        decide ((reconstructGate1 p.1.1 p.1.2 p.2).2.1 = k)) encIn encBool Tbig Sbig := by
    intro k hk
    have hk_len : (encNat k).length ≤ 3 := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_size hk).trans (by decide)
    refine (ComputableInO.eq' htag1' (.const (encMid := encNat) k)).mono 64
      (fun p => ?_) (fun p => ?_)
    all_goals
    · dsimp only [encIn]; have := hlen_in p; have := hVlen p.1.2; have := hlen_tag p
      have := hS_le_T p; have := hS_ge_base p
      have hp := length_encPair (enc₁ := encNat) (enc₂ := encNat)
        ((reconstructGate1 p.1.1 p.1.2 p.2).2.1, k)
      dsimp only at hp
      have hmul : ((encNat (reconstructGate1 p.1.1 p.1.2 p.2).2.1).length + 1) *
          ((encNat (reconstructGate1 p.1.1 p.1.2 p.2).2.1).length + (encNat k).length + 1) ≤
          28 := by nlinarith
      omega
  have hconstOp : ∀ b : Bool,
      ComputableInO (fun _ : (QueryPar × ℕ) × ℕ => (Op.const b, ([] : List ℕ)))
        encIn encGate Tbig Sbig := fun b => by
    refine (ComputableInO.const (encIn := encIn) (encMid := encGate) (Op.const b, [])).mono 16
      (fun p => ?_) (fun p => ?_) <;>
      · dsimp only [encIn]; have := hlen_in p; have := hVlen p.1.2
        have := hS_le_T p; have := hS_ge_base p; omega
  have hb5 := hite_mono (hcond 5 le_rfl) (hgateBin Op.or 6 hu2_6') (hconstOp false)
  have hb3 := hite_mono (hcond 3 (by omega)) (hgateBin Op.and 4 hu2_4') hb5
  have hb2 := hite_mono (hcond 2 (by omega)) hgateNot' hb3
  have hb1 := hite_mono hq1' (hconstOp true) hb2
  have hfull := hite_mono hq0' (hconstOp false) hb1
  exact hfull.of_enc_eq fun p => by simp only [reconstructGate, decide_eq_true_eq]

end Papers.arxiv_2602_19934
