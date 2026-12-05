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

public import Papers.arxiv_2602_19934.WitnessingLINDModel
public import Papers.arxiv_2602_19934.StudentTeacherBase
public import Papers.arxiv_2602_19934.WitnessingLINDBounds
import Papers.arxiv_2602_19934.WitnessingLINDCorrect
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Size

/-!
# Sequential `LIND` Student--Teacher Protocol Compilation (`thm_lind_witness`)

This module completes the `LIND(sΣ^b_{i+1}, b)` witnessing theorem (`witnessing.tex:194-205`,
Theorem `thm:lindwitness`) by proving:

* `oracle_iterateWith_of_real_bound`: polynomial-time bounded iteration relative to an oracle when
  the real execution trace satisfies a uniform polynomial encoding-length bound.
* Unconditional bit-size, cache-entry-size, emitted-query-size, and `poly(b)` round-count bounds
  for the dynamic-cursor interpreter `evalStageFunc` / `evalSeqTerm`.
* Polynomial-time computability `seqStudent_computable` relative to `canonicalSigmaPOracle i`.
* `pvSeqTerm_student_witness` and `thm_lind_witness`: every `∀∃∀` consequence of
  `TPV i + LIND(sΣ^b_{i+1}, b)` (with `b` satisfying `IsValidBound` and `HasSquarePolyDoubling`)
  is witnessed in `ST^{Σ^p_i}[poly(b), 1]`, together with concrete instantiations for
  `LIND(sΣ^b_{i+1})` (`b = id`, `ST^{Σ^p_i}[poly(m), 1]`) and `LLIND(sΣ^b_{i+1})`
  (`b = |·|`, `ST^{Σ^p_i}[poly(|m|), 1]`).
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Oracle iteration from real-trace bounds and elementary polytime primitives -/

/-- Bounded oracle iteration when every intermediate state along the actual execution trace
`iterFun (t + 1) (step a) (initial a)` (`t < count a`) has encoding length bounded by a fixed
polynomial `C * ((encA a).length + 1) ^ D`. -/
theorem oracle_iterateWith_of_real_bound {A : Set (List Bool)} {α σ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {count : α → ℕ} {initial : α → σ} {step : α → σ → σ}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hinit : ComputableInPolyTime initial encA encS)
    (hstep : ComputableInPolyTimeWithOracle A (fun p : α × σ => step p.1 p.2)
      (encPair encA encS) encS)
    (C D : ℕ)
    (hreal : ∀ a, ∀ t < count a,
      (encS (iterFun (t + 1) (step a) (initial a))).length ≤ C * ((encA a).length + 1) ^ D) :
    ComputableInPolyTimeWithOracle A
      (fun a => iterFun (count a) (step a) (initial a)) encA encS := by
  let encQ := encPair (encPair encA encS) encS
  let comb : α → σ → σ → σ := fun a s next =>
    if (encS next).length ≤ C * ((encA a).length + 1) ^ D then next else s
  have hcomb : ComputableInPolyTime (fun q : (α × σ) × σ => comb q.1.1 q.1.2 q.2) encQ encS := by
    have hq1 := ComputableInPolyTime.fst (encPair encA encS) encS
    have ha := hq1.fst'
    have hs := hq1.snd'
    have hnxt := ComputableInPolyTime.snd (encPair encA encS) encS
    have hlenA := (ComputableInPolyTime.encoding_length encA).comp ha
    have hlenN := (ComputableInPolyTime.encoding_length encS).comp hnxt
    have hbound : ComputableInPolyTime (fun q : (α × σ) × σ => C * ((encA q.1.1).length + 1) ^ D)
        encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const C).prod
          ((ComputableInPolyTime.unary_pow D).comp
            (ComputableInPolyTime.unary_add.comp (hlenA.prod (.const 1)))))
    have hcond := ComputableInPolyTime.unary_le.comp (hlenN.prod hbound)
    have hite := ComputableInPolyTime.ite' hcond hnxt hs
    convert hite using 1
    funext q; simp only [comb, Function.comp_apply, decide_eq_true_eq]
  have hpoly : PolyBounded (fun a => (encA a).length) (fun a => C * ((encA a).length + 1) ^ D) :=
    PolyBounded.of_forall_le C D (fun _ => le_rfl)
  have hiter := oracle_iterateWith_of_combine_bound (A := A) (encA := encA) (encS := encS)
    (encT := encS) (combine := comb) hcount hinit hstep hcomb hpoly fun a s next => by
    dsimp only [comb]
    split_ifs with hle
    · exact hle.trans (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _
  have heq : ∀ a t, t ≤ count a →
      iterFun t (fun s => comb a s (step a s)) (initial a) = iterFun t (step a) (initial a) := by
    intro a t
    induction t with
    | zero => intro _; rw [iterFun_zero, iterFun_zero]
    | succ t ih =>
      intro ht
      rw [iterFun_succ, iterFun_succ, ih (Nat.le_of_succ_le ht)]
      dsimp only [comb]
      have hle := hreal a t (Nat.lt_of_succ_le ht)
      rw [iterFun_succ] at hle
      simp [hle]
  convert hiter using 1
  funext a
  exact (heq a (count a) le_rfl).symm


private theorem computableInPolyTime_natSize_unary :
    ComputableInPolyTime Nat.size encNat encUnary := by
  convert ComputableInPolyTime.encoding_length encNat using 1
  funext n
  simp [encNat_apply, Nat.size_eq_bits_len]

private theorem computableInPolyTime_boundedNatToUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundedNatToUnary p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
      (encPair encUnary encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary encNat).prod (.const 1)))
  have hcnt := ComputableInPolyTime.countPWithInput hrange (test := fun p k => decide (k + 1 ≤ p.2))
    (by
      have hp := ComputableInPolyTime.fst (encPair encUnary encNat) encUnary
      have hk := ComputableInPolyTime.snd (encPair encUnary encNat) encUnary
      have hk1 := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hk.prod (.const 1)))
      exact ComputableInPolyTime.binary_le.comp (hk1.prod hp.snd'))
  convert hcnt using 1
  funext p
  exact boundedNatToUnary_eq_countP_le _ _

private theorem computableInPolyTime_binary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat) encNat := by
  have hite := ComputableInPolyTime.ite' ComputableInPolyTime.binary_le
    (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)
  convert hite using 1
  funext p
  by_cases h : p.1 ≤ p.2
  · simp [h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]

private theorem computableInPolyTime_encFinVec_elem {m : ℕ} (j : Fin m) :
    ComputableInPolyTime (fun v : Fin m → ℕ => v j) (encFinVec encNat m) encNat := by
  have hlist : ComputableInPolyTime (fun v : Fin m → ℕ => List.ofFn v)
      (encFinVec encNat m) (encList encNat) :=
    (ComputableInPolyTime.id' (encIn := encFinVec encNat m)).of_enc_eq fun v =>
      (encFinVec_apply encNat m v).symm
  have hget := ComputableInPolyTime.listGetDWithInput hlist (.const j.1) 0
  convert hget using 1
  funext v
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]


/-! ### Polynomial-time computability of the sequential Student interpreter -/

/-- Stage-`k` oracle polynomial-time computability invariant. -/
private def StageComputable {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (f : PVSeqFuncStage i k m),
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin m → ℕ) =>
        evalStageFunc b tBound k f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (seqFuncInEnc m) (encPair encNat seqStateEnc)

private theorem evalSeqVecAux_computable {i k : ℕ} {Env : Type} {encEnv : Env ↪ List Bool}
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    {x₀Fn : Env → ℕ} {histFn : Env → List (List (List Bool))} {stFn : Env → SeqEvalState}
    (hx₀ : ComputableInPolyTime x₀Fn encEnv encNat)
    (hhist : ComputableInPolyTime histFn encEnv (encList (encList encBits)))
    (hst : ComputableInPolyTime stFn encEnv seqStateEnc)
    (hes : ∀ j : Fin k, ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (List (List Bool)) × SeqEvalState => es j p.1 p.2.1 p.2.2)
      seqTermInEnc (encPair encNat seqStateEnc)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun e : Env => evalSeqVecAux es (x₀Fn e) (histFn e) (stFn e))
      encEnv (encPair (encFinVec encNat k) seqStateEnc) := by
  have hcore : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (List (List Bool)) × SeqEvalState => evalSeqVecAux es p.1 p.2.1 p.2.2)
      seqTermInEnc (encPair (encFinVec encNat k) seqStateEnc) := by
    induction k with
    | zero =>
      exact ((ComputableInPolyTime.const (Fin.elim0 : Fin 0 → ℕ)).prod
        ((ComputableInPolyTime.snd encNat _).snd')).computableInPolyTimeWithOracle _
    | succ k ih =>
      have h0 := hes 0
      have hrest := ih (es := fun j => es j.succ) (fun j => hes j.succ)
      have hstop : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState => p.2.2.2.2.isSome)
          seqTermInEnc encBool :=
        ComputableInPolyTime.optionIsSome
          ((ComputableInPolyTime.snd encNat _).snd'.snd'.snd')
      have hthen : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState =>
            ((fun _ : Fin (k + 1) => (0 : ℕ)), p.2.2))
          seqTermInEnc (encPair (encFinVec encNat (k + 1)) seqStateEnc) :=
        ((ComputableInPolyTime.const (fun _ : Fin (k + 1) => (0 : ℕ))).prod
          ((ComputableInPolyTime.snd encNat _).snd')).computableInPolyTimeWithOracle _
      have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState) × (ℕ × SeqEvalState) =>
            (q.2.1, evalSeqVecAux (fun j => es j.succ) q.1.1 q.1.2.1 q.2.2))
          (encPair seqTermInEnc (encPair encNat seqStateEnc))
          (encPair encNat (encPair (encFinVec encNat k) seqStateEnc)) := by
        have hq1 := ComputableInPolyTime.fst seqTermInEnc (encPair encNat seqStateEnc)
        have hq2 := ComputableInPolyTime.snd seqTermInEnc (encPair encNat seqStateEnc)
        have harg : ComputableInPolyTime
            (fun q : (ℕ × List (List (List Bool)) × SeqEvalState) × (ℕ × SeqEvalState) =>
              (q.1.1, q.1.2.1, q.2.2))
            (encPair seqTermInEnc (encPair encNat seqStateEnc)) seqTermInEnc :=
          hq1.fst'.prod (hq1.snd'.fst'.prod hq2.snd')
        exact (hq2.fst'.computableInPolyTimeWithOracle _).prod (hrest.preprocess harg)
      have hcons : ComputableInPolyTime
          (fun q : ℕ × (Fin k → ℕ) × SeqEvalState => (Fin.cons q.1 q.2.1, q.2.2))
          (encPair encNat (encPair (encFinVec encNat k) seqStateEnc))
          (encPair (encFinVec encNat (k + 1)) seqStateEnc) := by
        have ha := ComputableInPolyTime.fst encNat (encPair (encFinVec encNat k) seqStateEnc)
        have hvec : ComputableInPolyTime
            (fun q : ℕ × (Fin k → ℕ) × SeqEvalState => List.ofFn q.2.1)
            (encPair encNat (encPair (encFinVec encNat k) seqStateEnc)) (encList encNat) :=
          ((ComputableInPolyTime.snd encNat _).fst').of_enc_eq fun q =>
            (encFinVec_apply encNat k q.2.1).symm
        have hfin : ComputableInPolyTime
            (fun q : ℕ × (Fin k → ℕ) × SeqEvalState => (Fin.cons q.1 q.2.1 : Fin (k + 1) → ℕ))
            (encPair encNat (encPair (encFinVec encNat k) seqStateEnc))
            (encFinVec encNat (k + 1)) :=
          ((ComputableInPolyTime.cons encNat).comp (ha.prod hvec)).of_enc_eq fun q => by
            rw [encFinVec_apply, List.ofFn_succ]; rfl
        exact hfin.prod ((ComputableInPolyTime.snd encNat _).snd')
      have helse := (oracle_bind_with
        (g := fun p r => (r.1, evalSeqVecAux (fun j => es j.succ) p.1 p.2.1 r.2))
        h0 hstep).map hcons
      exact oracle_cond (hstop.computableInPolyTimeWithOracle _) hthen helse
  exact hcore.preprocess (hx₀.prod (hhist.prod hst))

private theorem evalStageTermAux_computable {i k : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    (hk : StageComputable b tBound k) {Env α : Type} {encEnv : Env ↪ List Bool}
    (env : Env → α → ℕ) (henv : ∀ a : α, ComputableInPolyTime (fun e => env e a) encEnv encNat)
    (t : (PVSeqLangStage i k).Term α) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : Env × (ℕ × List (List (List Bool)) × SeqEvalState) =>
        evalStageTermAux (evalStageFunc b tBound k) (env p.1) t p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEnv seqTermInEnc) (encPair encNat seqStateEnc) := by
  let encP := encPair encEnv seqTermInEnc
  induction t with
  | var a =>
    have hp1 := ComputableInPolyTime.fst encEnv seqTermInEnc
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    have hstop := ComputableInPolyTime.optionIsSome hp2.snd'.snd'.snd'.snd'
    have hres := ComputableInPolyTime.ite' hstop
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod hp2.snd'.snd')
      (((henv a).comp hp1).prod hp2.snd'.snd')
    exact hres.computableInPolyTimeWithOracle _
  | func f ts ih =>
    rename_i l
    have hp1 := ComputableInPolyTime.fst encEnv seqTermInEnc
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    have hstop := ComputableInPolyTime.optionIsSome hp2.snd'.snd'.snd'.snd'
    have hthen : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : Env × (ℕ × List (List (List Bool)) × SeqEvalState) => (0, p.2.2.2))
        encP (encPair encNat seqStateEnc) :=
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        hp2.snd'.snd').computableInPolyTimeWithOracle _
    have hvec : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun p : Env × (ℕ × List (List (List Bool)) × SeqEvalState) =>
          evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) (env p.1) (ts j))
            p.2.1 p.2.2.1 p.2.2.2)
        encP (encPair (encFinVec encNat l) seqStateEnc) := by
      clear f
      induction l with
      | zero =>
        exact ((ComputableInPolyTime.const (Fin.elim0 : Fin 0 → ℕ)).prod
          hp2.snd'.snd').computableInPolyTimeWithOracle _
      | succ l ihl =>
        have h0 := ih 0
        have hrest := ihl (fun j => ts j.succ) (fun j => ih j.succ)
        have hthenV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun p : Env × (ℕ × List (List (List Bool)) × SeqEvalState) =>
              ((fun _ : Fin (l + 1) => (0 : ℕ)), p.2.2.2))
            encP (encPair (encFinVec encNat (l + 1)) seqStateEnc) :=
          ((ComputableInPolyTime.const (fun _ : Fin (l + 1) => (0 : ℕ))).prod
            hp2.snd'.snd').computableInPolyTimeWithOracle _
        have hstepV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun q : (Env × (ℕ × List (List (List Bool)) × SeqEvalState)) × (ℕ × SeqEvalState) =>
              (q.2.1, evalSeqVecAux
                (fun j => evalStageTermAux (evalStageFunc b tBound k) (env q.1.1) (ts j.succ))
                q.1.2.1 q.1.2.2.1 q.2.2))
            (encPair encP (encPair encNat seqStateEnc))
            (encPair encNat (encPair (encFinVec encNat l) seqStateEnc)) := by
          have hq1 := ComputableInPolyTime.fst encP (encPair encNat seqStateEnc)
          have hq2 := ComputableInPolyTime.snd encP (encPair encNat seqStateEnc)
          have harg := hq1.fst'.prod (hq1.snd'.fst'.prod (hq1.snd'.snd'.fst'.prod hq2.snd'))
          exact (hq2.fst'.computableInPolyTimeWithOracle _).prod (hrest.preprocess harg)
        have hcons : ComputableInPolyTime
            (fun q : ℕ × (Fin l → ℕ) × SeqEvalState => (Fin.cons q.1 q.2.1, q.2.2))
            (encPair encNat (encPair (encFinVec encNat l) seqStateEnc))
            (encPair (encFinVec encNat (l + 1)) seqStateEnc) := by
          have ha := ComputableInPolyTime.fst encNat (encPair (encFinVec encNat l) seqStateEnc)
          have hvl : ComputableInPolyTime
              (fun q : ℕ × (Fin l → ℕ) × SeqEvalState => List.ofFn q.2.1)
              (encPair encNat (encPair (encFinVec encNat l) seqStateEnc)) (encList encNat) :=
            ((ComputableInPolyTime.snd encNat _).fst').of_enc_eq fun q =>
              (encFinVec_apply encNat l q.2.1).symm
          have hfin : ComputableInPolyTime
              (fun q : ℕ × (Fin l → ℕ) × SeqEvalState => (Fin.cons q.1 q.2.1 : Fin (l + 1) → ℕ))
              (encPair encNat (encPair (encFinVec encNat l) seqStateEnc))
              (encFinVec encNat (l + 1)) :=
            ((ComputableInPolyTime.cons encNat).comp (ha.prod hvl)).of_enc_eq fun q => by
              rw [encFinVec_apply, List.ofFn_succ]; rfl
          exact hfin.prod ((ComputableInPolyTime.snd encNat _).snd')
        have helseV := (oracle_bind_with
          (g := fun p r => (r.1, evalSeqVecAux
            (fun j => evalStageTermAux (evalStageFunc b tBound k) (env p.1) (ts j.succ))
            p.2.1 p.2.2.1 r.2)) h0 hstepV).map hcons
        exact oracle_cond (hstop.computableInPolyTimeWithOracle _) hthenV helseV
    have hcont : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (Env × (ℕ × List (List (List Bool)) × SeqEvalState)) ×
            ((Fin l → ℕ) × SeqEvalState) =>
          if q.2.2.2.2.isSome then (0, q.2.2)
          else evalStageFunc b tBound k f q.1.2.1 q.1.2.2.1 q.2.2 q.2.1)
        (encPair encP (encPair (encFinVec encNat l) seqStateEnc))
        (encPair encNat seqStateEnc) := by
      have hq1 := ComputableInPolyTime.fst encP (encPair (encFinVec encNat l) seqStateEnc)
      have hq2 := ComputableInPolyTime.snd encP (encPair (encFinVec encNat l) seqStateEnc)
      have hcond := ComputableInPolyTime.optionIsSome hq2.snd'.snd'.snd'
      have harg := hq1.snd'.fst'.prod (hq1.snd'.snd'.fst'.prod (hq2.snd'.prod hq2.fst'))
      exact oracle_cond (hcond.computableInPolyTimeWithOracle _)
        (((ComputableInPolyTime.const (encOut := encNat) 0).prod
          hq2.snd').computableInPolyTimeWithOracle _)
        ((hk f).preprocess harg)
    convert oracle_cond (hstop.computableInPolyTimeWithOracle _) hthen
      (oracle_bind_with (g := fun p r =>
        if r.2.2.2.isSome then (0, r.2)
        else evalStageFunc b tBound k f p.2.1 p.2.2.1 r.2 r.1) hvec hcont) using 1
    funext p
    exact evalStageTermAux_func (evalStageFunc b tBound k) (env p.1) f ts p.2.1 p.2.2.1 p.2.2.2

private theorem evalStageQFAux_computable {i k : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    (hk : StageComputable b tBound k) {Env α : Type} {encEnv : Env ↪ List Bool}
    {r : ℕ} (envV : Env → α → ℕ) (envX : Env → Fin r → ℕ)
    (henvV : ∀ a : α, ComputableInPolyTime (fun e => envV e a) encEnv encNat)
    (henvX : ∀ j : Fin r, ComputableInPolyTime (fun e => envX e j) encEnv encNat)
    (φ : (PVSeqLangStage i k).BoundedFormula α r) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : Env × (ℕ × List (List (List Bool)) × SeqEvalState) =>
        evalStageQFAux (evalStageFunc b tBound k) (envV p.1) φ (envX p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEnv seqTermInEnc) (encPair encBool seqStateEnc) := by
  let encP := encPair encEnv seqTermInEnc
  induction φ with
  | falsum =>
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    exact ((ComputableInPolyTime.const false).prod hp2.snd'.snd').computableInPolyTimeWithOracle _
  | equal t₁ t₂ =>
    have henvSum : ∀ u : α ⊕ Fin _,
        ComputableInPolyTime (fun e => Sum.elim (envV e) (envX e) u) encEnv encNat := by
      rintro (a | j)
      · exact henvV a
      · exact henvX j
    have h1 := evalStageTermAux_computable hk (fun e => Sum.elim (envV e) (envX e)) henvSum t₁
    have h2 := evalStageTermAux_computable hk (fun e => Sum.elim (envV e) (envX e)) henvSum t₂
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    have hstop := ComputableInPolyTime.optionIsSome hp2.snd'.snd'.snd'.snd'
    have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (Env × (ℕ × List (List (List Bool)) × SeqEvalState)) × (ℕ × SeqEvalState) =>
          (q.2.1, evalStageTermAux (evalStageFunc b tBound k) (Sum.elim (envV q.1.1) (envX q.1.1))
            t₂ q.1.2.1 q.1.2.2.1 q.2.2))
        (encPair encP (encPair encNat seqStateEnc))
        (encPair encNat (encPair encNat seqStateEnc)) := by
      have hq1 := ComputableInPolyTime.fst encP (encPair encNat seqStateEnc)
      have hq2 := ComputableInPolyTime.snd encP (encPair encNat seqStateEnc)
      have harg := hq1.fst'.prod (hq1.snd'.fst'.prod (hq1.snd'.snd'.fst'.prod hq2.snd'))
      exact (hq2.fst'.computableInPolyTimeWithOracle _).prod (h2.preprocess harg)
    have hpost : ComputableInPolyTime (fun q : ℕ × ℕ × SeqEvalState => (decide (q.1 =
      q.2.1), q.2.2))
        (encPair encNat (encPair encNat seqStateEnc)) (encPair encBool seqStateEnc) :=
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat _)
        ((ComputableInPolyTime.snd encNat _).fst')).prod
        ((ComputableInPolyTime.snd encNat _).snd')
    convert oracle_cond (hstop.computableInPolyTimeWithOracle _)
      (((ComputableInPolyTime.const false).prod hp2.snd'.snd').computableInPolyTimeWithOracle _)
      ((oracle_bind_with (g := fun p r =>
        (r.1, evalStageTermAux (evalStageFunc b tBound k) (Sum.elim (envV p.1) (envX p.1))
          t₂ p.2.1 p.2.2.1 r.2)) h1 hstep).map hpost) using 1
    funext p; simp only [evalStageQFAux_equal]
  | rel R ts =>
    cases R
    have henvSum : ∀ u : α ⊕ Fin _,
        ComputableInPolyTime (fun e => Sum.elim (envV e) (envX e) u) encEnv encNat := by
      rintro (a | j)
      · exact henvV a
      · exact henvX j
    have h1 := evalStageTermAux_computable hk (fun e => Sum.elim (envV e) (envX e)) henvSum (ts 0)
    have h2 := evalStageTermAux_computable hk (fun e => Sum.elim (envV e) (envX e)) henvSum (ts 1)
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    have hstop := ComputableInPolyTime.optionIsSome hp2.snd'.snd'.snd'.snd'
    have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (Env × (ℕ × List (List (List Bool)) × SeqEvalState)) × (ℕ × SeqEvalState) =>
          (q.2.1, evalStageTermAux (evalStageFunc b tBound k) (Sum.elim (envV q.1.1) (envX q.1.1))
            (ts 1) q.1.2.1 q.1.2.2.1 q.2.2))
        (encPair encP (encPair encNat seqStateEnc))
        (encPair encNat (encPair encNat seqStateEnc)) := by
      have hq1 := ComputableInPolyTime.fst encP (encPair encNat seqStateEnc)
      have hq2 := ComputableInPolyTime.snd encP (encPair encNat seqStateEnc)
      have harg := hq1.fst'.prod (hq1.snd'.fst'.prod (hq1.snd'.snd'.fst'.prod hq2.snd'))
      exact (hq2.fst'.computableInPolyTimeWithOracle _).prod (h2.preprocess harg)
    have hpost : ComputableInPolyTime (fun q : ℕ × ℕ × SeqEvalState => (decide (q.1 ≤
      q.2.1), q.2.2))
        (encPair encNat (encPair encNat seqStateEnc)) (encPair encBool seqStateEnc) :=
      (ComputableInPolyTime.binary_le.comp ((ComputableInPolyTime.fst encNat _).prod
        ((ComputableInPolyTime.snd encNat _).fst'))).prod
        ((ComputableInPolyTime.snd encNat _).snd')
    convert oracle_cond (hstop.computableInPolyTimeWithOracle _)
      (((ComputableInPolyTime.const false).prod hp2.snd'.snd').computableInPolyTimeWithOracle _)
      ((oracle_bind_with (g := fun p r =>
        (r.1, evalStageTermAux (evalStageFunc b tBound k) (Sum.elim (envV p.1) (envX p.1))
          (ts 1) p.2.1 p.2.2.1 r.2)) h1 hstep).map hpost) using 1
    funext p; simp only [evalStageQFAux_rel]
  | imp φ₁ φ₂ ih1 ih2 =>
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    have hstop := ComputableInPolyTime.optionIsSome hp2.snd'.snd'.snd'.snd'
    have hstep : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (fun q : (Env × (ℕ × List (List (List Bool)) × SeqEvalState)) × (Bool × SeqEvalState) =>
          (q.2.1, evalStageQFAux (evalStageFunc b tBound k) (envV q.1.1) φ₂ (envX q.1.1)
            q.1.2.1 q.1.2.2.1 q.2.2))
        (encPair encP (encPair encBool seqStateEnc))
        (encPair encBool (encPair encBool seqStateEnc)) := by
      have hq1 := ComputableInPolyTime.fst encP (encPair encBool seqStateEnc)
      have hq2 := ComputableInPolyTime.snd encP (encPair encBool seqStateEnc)
      have harg := hq1.fst'.prod (hq1.snd'.fst'.prod (hq1.snd'.snd'.fst'.prod hq2.snd'))
      exact (hq2.fst'.computableInPolyTimeWithOracle _).prod ((ih2 envX henvX).preprocess harg)
    have hpost : ComputableInPolyTime
        (fun q : Bool × Bool × SeqEvalState => (!q.1 || q.2.1, q.2.2))
        (encPair encBool (encPair encBool seqStateEnc)) (encPair encBool seqStateEnc) :=
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst encBool _))
        ((ComputableInPolyTime.snd encBool _).fst')).prod
        ((ComputableInPolyTime.snd encBool _).snd')
    convert oracle_cond (hstop.computableInPolyTimeWithOracle _)
      (((ComputableInPolyTime.const false).prod hp2.snd'.snd').computableInPolyTimeWithOracle _)
      ((oracle_bind_with (g := fun p r =>
        (r.1, evalStageQFAux (evalStageFunc b tBound k) (envV p.1) φ₂ (envX p.1)
          p.2.1 p.2.2.1 r.2)) (ih1 envX henvX) hstep).map hpost) using 1
    funext p; simp only [evalStageQFAux_imp]
  | all _ _ =>
    have hp2 := ComputableInPolyTime.snd encEnv seqTermInEnc
    exact ((ComputableInPolyTime.const false).prod hp2.snd'.snd').computableInPolyTimeWithOracle _

private theorem stageComputable_all {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (tBound : PVFunc i 2) :
    ∀ k : ℕ, StageComputable b tBound k := by
  intro k
  induction k with
  | zero =>
    intro m f
    cases f with
    | pv g =>
      have hp1 := ComputableInPolyTime.fst encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat m)))
      have hp2 := ComputableInPolyTime.snd encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat m)))
      have hst := hp2.snd'.fst'
      have hargs := hp2.snd'.snd'
      have hstop := ComputableInPolyTime.optionIsSome hst.snd'.snd'
      exact oracle_cond (hstop.computableInPolyTimeWithOracle _)
        (((ComputableInPolyTime.const (encOut :=
          encNat) 0).prod hst).computableInPolyTimeWithOracle _)
        ((g.computable.preprocess hargs).prod (hst.computableInPolyTimeWithOracle _))
    | alpha =>
      let encIn := seqFuncInEnc 2
      have hx₀ := ComputableInPolyTime.fst encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat 2)))
      have hp2 := ComputableInPolyTime.snd encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat 2)))
      have hhist := hp2.fst'
      have hst := hp2.snd'.fst'
      have hargs := hp2.snd'.snd'
      have ha0 := (computableInPolyTime_encFinVec_elem (m := 2) 0).comp hargs
      have ha1 := (computableInPolyTime_encFinVec_elem (m := 2) 1).comp hargs
      have hpairArgs : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin 2 → ℕ) => ![p.1, p.2.2.2 1])
          encIn (encFinVec encNat 2) := by
        have hlist : ComputableInPolyTime
            (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin 2 → ℕ) => [p.1, p.2.2.2 1])
            encIn (encList encNat) :=
          (ComputableInPolyTime.cons encNat).comp
            (hx₀.prod ((ComputableInPolyTime.cons encNat).comp (ha1.prod (.const []))))
        exact hlist.of_enc_eq fun p => by rw [encFinVec_apply]; rfl
      have hbound := tBound.computable.preprocess hpairArgs
      have hpost : ComputableInPolyTime
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin 2 → ℕ)) × ℕ =>
            let p := q.1
            let tb := q.2
            if p.2.2.1.2.2.isSome then (0, p.2.2.1)
            else if p.2.2.2 0 = p.1 then
              if p.2.2.1.1 < p.2.1.length then
                let rawZ := bitsToCode0 ((p.2.1.getD p.2.2.1.1 []).getD 0 [])
                let zVal := min rawZ tb
                let c' := p.2.2.1.2.1 ++ [(p.2.2.2 1, zVal)]
                (min ((cacheLookup c' (p.2.2.2 1)).getD 0) tb, (p.2.2.1.1 + 1, c', none))
              else (0, (p.2.2.1.1 + 1, p.2.2.1.2.1, some (codeToBits0 (p.2.2.2 1))))
            else (0, p.2.2.1))
          (encPair encIn encNat) (encPair encNat seqStateEnc) := by
        have hq1 := ComputableInPolyTime.fst encIn encNat
        have htb := ComputableInPolyTime.snd encIn encNat
        have hx₀' := hx₀.comp hq1
        have hhist' := hhist.comp hq1
        have hst' := hst.comp hq1
        have hrnd := hst'.fst'
        have hcache := hst'.snd'.fst'
        have ha0' := ha0.comp hq1
        have ha1' := ha1.comp hq1
        have hstop := ComputableInPolyTime.optionIsSome hst'.snd'.snd'
        have heqX := ComputableInPolyTime.decide_eq' ha0' hx₀'
        have hlt := ComputableInPolyTime.unary_lt.comp
          (hrnd.prod ((ComputableInPolyTime.length_list (encList encBits)).comp hhist'))
        have hrow := ComputableInPolyTime.listGetDWithInput hhist' hrnd []
        have hrawZ := computableInPolyTime_bitsToCode0.comp
          (ComputableInPolyTime.listGetDWithInput hrow (.const 0) [])
        have hzVal := computableInPolyTime_binary_min.comp (hrawZ.prod htb)
        have hpair := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
          ((ha1'.prod hzVal).prod (.const []))
        have hc' := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
          (hcache.prod hpair)
        have hlook := ComputableInPolyTime.optionGetDWithInput
          (computableInPolyTime_cacheLookup.comp (hc'.prod ha1')) (.const 0)
        have hret := computableInPolyTime_binary_min.comp (hlook.prod htb)
        have hrnd1 := ComputableInPolyTime.unary_add.comp (hrnd.prod (.const 1))
        have hbr1 := hret.prod (hrnd1.prod (hc'.prod
          (.const (encOut := encOption encBits) (none : Option (List Bool)))))
        have hbr2 := (ComputableInPolyTime.const (encOut := encNat) 0).prod
          (hrnd1.prod (hcache.prod ((ComputableInPolyTime.optionSome encBits).comp
            (computableInPolyTime_codeToBits0.comp ha1'))))
        have hinner := ComputableInPolyTime.ite' hlt hbr1 hbr2
        have hmid := ComputableInPolyTime.ite' heqX hinner
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hst')
        have hall := ComputableInPolyTime.ite' hstop
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hst') hmid
        convert hall using 1
        funext q; simp only [Function.comp_apply, decide_eq_true_eq]
      convert oracle_bind_with (g := fun p tb =>
        if p.2.2.1.2.2.isSome then (0, p.2.2.1)
        else if p.2.2.2 0 = p.1 then
          if p.2.2.1.1 < p.2.1.length then
            let rawZ := bitsToCode0 ((p.2.1.getD p.2.2.1.1 []).getD 0 [])
            let zVal := min rawZ tb
            let c' := p.2.2.1.2.1 ++ [(p.2.2.2 1, zVal)]
            (min ((cacheLookup c' (p.2.2.2 1)).getD 0) tb, (p.2.2.1.1 + 1, c', none))
          else (0, (p.2.2.1.1 + 1, p.2.2.1.2.1, some (codeToBits0 (p.2.2.2 1))))
        else (0, p.2.2.1)) hbound (hpost.computableInPolyTimeWithOracle _) using 1
      funext p; simp only [evalStageFunc_alpha]
  | succ k ih =>
    intro m f
    cases f with
    | lift f' => exact ih f'
    | @iter m' stepT bndT =>
      let encIn := seqFuncInEnc (m' + 3)
      let encS := encPair encUnary (encPair encNat seqStateEnc)
      let mkStep : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ)) →
          (ℕ × ℕ × SeqEvalState) → (ℕ × ℕ × SeqEvalState) := fun p s =>
        let a : Fin m' → ℕ := fun j => p.2.2.2 j.castSucc.castSucc.castSucc
        if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
        else
          let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
            stepT p.1 p.2.1 s.2.2
          let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
            bndT p.1 p.2.1 r1.2
          (s.1 + 1, min r1.1 r2.1, r2.2)
      have hx₀ := ComputableInPolyTime.fst encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat (m' + 3))))
      have hp2 := ComputableInPolyTime.snd encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat (m' + 3))))
      have hhist := hp2.fst'
      have hst := hp2.snd'.fst'
      have hargs := hp2.snd'.snd'
      have hx := (computableInPolyTime_encFinVec_elem (Fin.last m').castSucc.castSucc).comp hargs
      have hw₀ := (computableInPolyTime_encFinVec_elem (Fin.last (m' + 1)).castSucc).comp hargs
      have hn := (computableInPolyTime_encFinVec_elem (Fin.last (m' + 2))).comp hargs
      have hxSz := computableInPolyTime_natSize_unary.comp hx
      have hbx : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ) =>
            b.fn ![(p.2.2.2 (Fin.last m').castSucc.castSucc).size])
          encIn encNat := by
        have hvec : ComputableInPolyTime
            (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ) =>
              ![(p.2.2.2 (Fin.last m').castSucc.castSucc).size])
            encIn (encFinVec encNat 1) :=
          ((ComputableInPolyTime.cons encNat).comp
            ((ComputableInPolyTime.unary_to_binary.comp hxSz).prod (.const []))).of_enc_eq
            fun _ => by rw [encFinVec_apply]; rfl
        exact (ComputableInPolyTimeWithOracle.computableInPolyTime
          (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
          b.computable).comp hvec
      have hcnt : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ) =>
            if p.2.2.2 (Fin.last (m' + 2)) ≤ b.fn ![(p.2.2.2 (Fin.last m').castSucc.castSucc).size]
            then boundedNatToUnary (p.2.2.2 (Fin.last m').castSucc.castSucc).size
              (p.2.2.2 (Fin.last (m' + 2)))
            else 0)
          encIn encUnary := by
        have hcond := ComputableInPolyTime.binary_le.comp (hn.prod hbx)
        have hite := ComputableInPolyTime.ite' hcond
          (computableInPolyTime_boundedNatToUnary.comp (hxSz.prod hn)) (.const 0)
        convert hite using 1
        funext p; simp only [Function.comp_apply, decide_eq_true_eq]
      have hstepComp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ)) ×
            (ℕ × ℕ × SeqEvalState) => mkStep q.1 q.2)
          (encPair encIn encS) encS := by
        have hq1 := ComputableInPolyTime.fst encIn encS
        have hq2 := ComputableInPolyTime.snd encIn encS
        have hstop := ComputableInPolyTime.optionIsSome hq2.snd'.snd'.snd'.snd'
        have hc1 := ComputableInPolyTime.unary_add.comp (hq2.fst'.prod (.const 1))
        have hthen := (hc1.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod
          hq2.snd'.snd')).computableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        have hStepT := evalStageTermAux_computable ih
          (encEnv := encPair encIn encS)
          (env := fun q => Sum.elim (fun j : Fin m' => q.1.2.2.2 j.castSucc.castSucc.castSucc)
            ![q.2.1, q.2.2.1])
          (by
            rintro (j | r)
            · exact ((computableInPolyTime_encFinVec_elem j.castSucc.castSucc.castSucc).comp
                (hargs.comp hq1))
            · fin_cases r
              · exact ComputableInPolyTime.unary_to_binary.comp hq2.fst'
              · exact hq2.snd'.fst')
          stepT
        have hBndT := evalStageTermAux_computable ih
          (encEnv := encPair encIn encS)
          (env := fun q => Sum.elim (fun j : Fin m' => q.1.2.2.2 j.castSucc.castSucc.castSucc)
            ![q.2.1 + 1])
          (by
            rintro (j | r)
            · exact ((computableInPolyTime_encFinVec_elem j.castSucc.castSucc.castSucc).comp
                (hargs.comp hq1))
            · fin_cases r
              exact ComputableInPolyTime.unary_to_binary.comp hc1)
          bndT
        have hr1 := hStepT.preprocess (ComputableInPolyTime.id'.prod
          ((hx₀.comp hq1).prod ((hhist.comp hq1).prod hq2.snd'.snd')))
        have hr2 : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun u : ((ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 3) → ℕ)) ×
                (ℕ × ℕ × SeqEvalState)) × (ℕ × SeqEvalState) =>
              (u.1.2.1 + 1, u.2.1,
                evalStageTermAux (evalStageFunc b tBound k)
                  (Sum.elim (fun j : Fin m' => u.1.1.2.2.2 j.castSucc.castSucc.castSucc)
                    ![u.1.2.1 + 1]) bndT u.1.1.1 u.1.1.2.1 u.2.2))
            (encPair (encPair encIn encS) (encPair encNat seqStateEnc))
            (encPair encUnary (encPair encNat (encPair encNat seqStateEnc))) := by
          have hu1 := ComputableInPolyTime.fst (encPair encIn encS) (encPair encNat seqStateEnc)
          have hu2 := ComputableInPolyTime.snd (encPair encIn encS) (encPair encNat seqStateEnc)
          have harg := hu1.prod
            ((hx₀.comp (hq1.comp hu1)).prod ((hhist.comp (hq1.comp hu1)).prod hu2.snd'))
          exact ((hc1.comp hu1).computableInPolyTimeWithOracle _).prod
            ((hu2.fst'.computableInPolyTimeWithOracle _).prod (hBndT.preprocess harg))
        have hfinS : ComputableInPolyTime
            (fun w : ℕ × ℕ × ℕ × SeqEvalState => (w.1, min w.2.1 w.2.2.1, w.2.2.2))
            (encPair encUnary (encPair encNat (encPair encNat seqStateEnc))) encS :=
          (ComputableInPolyTime.fst encUnary _).prod
            ((computableInPolyTime_binary_min.comp
              (((ComputableInPolyTime.snd encUnary _).fst').prod
                ((ComputableInPolyTime.snd encUnary _).snd'.fst'))).prod
              ((ComputableInPolyTime.snd encUnary _).snd'.snd'))
        convert oracle_cond (hstop.computableInPolyTimeWithOracle _) hthen
          ((oracle_bind_with (g := fun q r1 =>
            (q.2.1 + 1, r1.1,
              evalStageTermAux (evalStageFunc b tBound k)
                (Sum.elim (fun j : Fin m' => q.1.2.2.2 j.castSucc.castSucc.castSucc)
                  ![q.2.1 + 1]) bndT q.1.1 q.1.2.1 r1.2)) hr1 hr2).map hfinS) using 1
        funext q; rfl
      obtain ⟨CvB, DvB, CqB, DqB, MB, EB, hB⟩ :=
        evalStageTermAux_bounds hb hsq (stageBounds_all hb hsq tBound k) bndT
      obtain ⟨_, _, CqS, DqS, MS, ES, hS⟩ :=
        evalStageTermAux_bounds hb hsq (stageBounds_all hb hsq tBound k) stepT
      let Cw := CvB + 1
      let Dw := max DvB 1
      obtain ⟨CqS', DqS', MS', ES', hLiftS⟩ :=
        stateBounds_comp_poly hb hsq (Cw + 1) Dw CqS DqS MS ES
      let CqAll := max CqS' CqB
      let DqAll := max DqS' DqB
      let Cbig := 2 * (14 * CqAll + 14) + 2 * Cw + 6
      let Dbig := max (DqAll + 2) (max Dw 1)
      have hreal : ∀ p, ∀ t < (if p.2.2.2 (Fin.last (m' + 2)) ≤
          b.fn ![(p.2.2.2 (Fin.last m').castSucc.castSucc).size]
          then boundedNatToUnary (p.2.2.2 (Fin.last m').castSucc.castSucc).size
            (p.2.2.2 (Fin.last (m' + 2))) else 0),
          (encS (iterFun (t + 1) (mkStep p) (0, p.2.2.2 (Fin.last (m' +
            1)).castSucc, p.2.2.1))).length
            ≤ Cbig * ((encIn p).length + 1) ^ Dbig := by
        intro p t ht
        rcases p with ⟨x₀, hist, st, args⟩
        dsimp only at ht
        split_ifs at ht with hnLe
        · have hcntEq : boundedNatToUnary (args (Fin.last m').castSucc.castSucc).size
              (args (Fin.last (m' + 2))) = args (Fin.last (m' + 2)) :=
            boundedNatToUnary_eq (hnLe.trans (hb.le_id _))
          rw [hcntEq] at ht
          let a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
          let x := args (Fin.last m').castSucc.castSucc
          let w₀ := args (Fin.last (m' + 1)).castSucc
          let n := args (Fin.last (m' + 2))
          let N := x₀.size + ∑ j : Fin (m' + 3), (args j).size
          have hNdecomp : N = x₀.size + (∑ j : Fin m', (a j).size) + x.size + w₀.size + n.size := by
            dsimp only [N, a, x, w₀, n]
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; omega
          have hInLe : (seqStateEnc st).length + (encList (encList encBits) hist).length + N ≤
              (encIn (x₀, hist, st, args)).length := by
            dsimp only [encIn]; rw [length_seqFuncInEnc]; dsimp only
            have h1 := sum_size_le_length_encFinVec args
            omega
          have hTrInd : ∀ c : ℕ, c ≤ n →
              (iterFun c (mkStep (x₀, hist, st, args)) (0, w₀, st)).1 = c ∧
              ((iterFun c (mkStep (x₀, hist, st, args)) (0, w₀, st)).2.1).size ≤ Cw * (N + 1) ^ Dw ∧
              TraceStep tBound x₀ hist st
                (iterFun c (mkStep (x₀, hist, st, args)) (0, w₀, st)).2.2 ∧
              StateBounds b N st (iterFun c (mkStep (x₀, hist, st, args)) (0, w₀, st)).2.2
                CqAll DqAll (c * (MS' + MB)) (max ES' EB) := by
            intro c
            induction c with
            | zero =>
              intro _; rw [iterFun_zero]
              refine ⟨rfl, ?_, traceStep_refl tBound x₀ hist st,
                stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
                  (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
              have hw : w₀.size ≤ (N + 1) ^ Dw :=
                (by omega : w₀.size ≤ N + 1).trans ((pow_one _).symm.le.trans
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
              dsimp only [Cw]; rw [add_mul, one_mul]; omega
            | succ c ihc =>
              intro hc
              obtain ⟨hFst, hVal, hTr, hSt⟩ := ihc (Nat.le_of_succ_le hc)
              rw [iterFun_succ]
              set prev := iterFun c (mkStep (x₀, hist, st, args)) (0, w₀, st)
              dsimp only [mkStep]
              by_cases hstop : prev.2.2.2.2.isSome
              · simp only [hstop, ↓reduceIte]
                refine ⟨by omega, by simp, hTr, stateBounds_mono hb hSt le_rfl le_rfl le_rfl
                  (by rw [Nat.succ_mul]; omega) le_rfl⟩
              · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
                have hcLeX : c + 1 ≤ x.size := hc.trans (hnLe.trans (hb.le_id x.size))
                have hPrevLeX : (prev.1 + 1).size ≤ x.size := (nat_size_le_self _).trans (by omega)
                have hPrev0LeX : prev.1.size ≤ x.size := (nat_size_le_self _).trans (by omega)
                have hStepN : x₀.size + ∑ u : Fin m' ⊕ Fin 2,
                    (Sum.elim a ![prev.1, prev.2.1] u).size ≤ (Cw + 1) * (N + 1) ^ Dw := by
                  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
                  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  have hN1 : N ≤ (N + 1) ^ Dw :=
                    (Nat.le_succ N).trans ((pow_one _).symm.le.trans
                      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
                  rw [add_mul, one_mul]; omega
                have hBndN : x₀.size + ∑ u : Fin m' ⊕ Fin 1, (Sum.elim a ![prev.1 + 1] u).size
                    ≤ N := by
                  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
                  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]; omega
                let r1st := (evalStageTermAux (evalStageFunc b tBound k)
                  (Sum.elim a ![prev.1, prev.2.1]) stepT x₀ hist prev.2.2).2
                have hTr1 := evalStageTermAux_trace hb tBound k
                  (Sum.elim a ![prev.1, prev.2.1]) stepT x₀ hist prev.2.2
                have hTr2 := evalStageTermAux_trace hb tBound k
                  (Sum.elim a ![prev.1 + 1]) bndT x₀ hist r1st
                have hs1L := hLiftS hStepN (hS x₀ hist prev.2.2 (Sum.elim a ![prev.1, prev.2.1])).2
                have hb2 := hB x₀ hist r1st (Sum.elim a ![prev.1 + 1])
                have hb2St := stateBounds_mono hb hb2.2 hBndN le_rfl le_rfl le_rfl le_rfl
                have hAll := stateBounds_trans hSt (stateBounds_trans hs1L hb2St)
                refine ⟨by omega, ?_, traceStep_trans hTr (traceStep_trans hTr1 hTr2), ?_⟩
                · have hmin : (min
                      (evalStageTermAux (evalStageFunc b tBound k)
                        (Sum.elim a ![prev.1, prev.2.1]) stepT x₀ hist prev.2.2).1
                      (evalStageTermAux (evalStageFunc b tBound k)
                        (Sum.elim a ![prev.1 + 1]) bndT x₀ hist r1st).1).size ≤
                      (evalStageTermAux (evalStageFunc b tBound k)
                        (Sum.elim a ![prev.1 + 1]) bndT x₀ hist r1st).1.size :=
                    Nat.size_le_size (Nat.min_le_right _ _)
                  have hbv : (evalStageTermAux (evalStageFunc b tBound k)
                      (Sum.elim a ![prev.1 + 1]) bndT x₀ hist r1st).1.size ≤
                      CvB * (N + 1) ^ DvB :=
                    hb2.1.trans (Nat.mul_le_mul_left CvB
                      (Nat.pow_le_pow_left (Nat.add_le_add_right hBndN 1) DvB))
                  exact (hmin.trans hbv).trans (Nat.mul_le_mul (Nat.le_succ _)
                    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
                · exact stateBounds_mono hb hAll le_rfl (max_le le_rfl le_rfl)
                    (max_le le_rfl le_rfl) (by rw [Nat.succ_mul]) (max_le le_rfl le_rfl)
          obtain ⟨hFst, hVal, hTr, hSt⟩ := hTrInd (t + 1) ht
          have hStLen := length_seqStateEnc_le hTr hSt
          set L0 := (encIn (x₀, hist, st, args)).length
          have hStLen' : (seqStateEnc (iterFun (t + 1) (mkStep (x₀, hist, st, args))
              (0, w₀, st)).2.2).length ≤ (14 * CqAll + 14) * (L0 + 1) ^ Dbig :=
            hStLen.trans (Nat.mul_le_mul_left _
              ((Nat.pow_le_pow_left (by omega) (DqAll + 2)).trans
                (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
          have hVal' : ((iterFun (t + 1) (mkStep (x₀, hist, st, args)) (0, w₀, st)).2.1).size ≤
              Cw * (L0 + 1) ^ Dbig :=
            hVal.trans (Nat.mul_le_mul_left _
              ((Nat.pow_le_pow_left (by omega) Dw).trans
                (Nat.pow_le_pow_right (Nat.succ_pos _)
                  ((le_max_left _ _).trans (le_max_right _ _)))))
          have hFst' : (iterFun (t + 1) (mkStep (x₀, hist, st, args)) (0, w₀, st)).1 ≤
              (L0 + 1) ^ Dbig := by
            have ht1 : t + 1 ≤ N :=
              (Nat.succ_le_of_lt ht).trans (hnLe.trans ((hb.le_id x.size).trans (by omega)))
            calc _ = t + 1 := hFst
              _ ≤ L0 + 1 := by omega
              _ = (L0 + 1) ^ 1 := (pow_one _).symm
              _ ≤ (L0 + 1) ^ Dbig :=
                  Nat.pow_le_pow_right (Nat.succ_pos _)
                    ((le_max_right _ _).trans (le_max_right _ _))
          have hpos : 1 ≤ (L0 + 1) ^ Dbig := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [show encS = encPair encUnary (encPair encNat seqStateEnc) from rfl,
            length_encPair, length_encPair, encUnary_apply, List.length_replicate,
            length_encNat_eq_size]
          dsimp only [Cbig]; nlinarith
        · omega
      have hiter := oracle_iterateWith_of_real_bound (encA := encIn) (encS := encS)
        hcnt ((ComputableInPolyTime.const (encOut := encUnary) 0).prod (hw₀.prod hst))
        hstepComp Cbig Dbig hreal
      have hfinPost : ComputableInPolyTime (fun s : ℕ × ℕ × SeqEvalState =>
          if s.2.2.2.2.isSome then (0, s.2.2) else (s.2.1, s.2.2))
          encS (encPair encNat seqStateEnc) := by
        have hs2 := ComputableInPolyTime.snd encUnary (encPair encNat seqStateEnc)
        have hcond := ComputableInPolyTime.optionIsSome hs2.snd'.snd'.snd'
        exact ComputableInPolyTime.ite' hcond
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hs2.snd') hs2
      have hstop0 := ComputableInPolyTime.optionIsSome hst.snd'.snd'
      have hle0 := ComputableInPolyTime.binary_le.comp (hn.prod hbx)
      have hall := oracle_cond (hstop0.computableInPolyTimeWithOracle _)
        (((ComputableInPolyTime.const (encOut :=
          encNat) 0).prod hst).computableInPolyTimeWithOracle _)
        (oracle_cond (hle0.computableInPolyTimeWithOracle _)
          (hiter.map hfinPost)
          (((ComputableInPolyTime.const (encOut :=
            encNat) 0).prod hst).computableInPolyTimeWithOracle _))
      convert hall using 1
      funext p
      refine (evalStageFunc_iter b tBound stepT bndT p.1 p.2.1 p.2.2.1 p.2.2.2).trans ?_
      by_cases h1 : p.2.2.1.2.2.isSome
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
          decide_eq_true_eq]
        by_cases h2 : p.2.2.2 (Fin.last (m' + 2)) ≤
            b.fn ![(p.2.2.2 (Fin.last m').castSucc.castSucc).size]
        · simp only [h2, ↓reduceIte, mkStep]
        · simp only [h2, ↓reduceIte]
    | @search m' ψ hψ =>
      let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
      have hψ' : ψ'.IsQF := hψ
      let encIn := seqFuncInEnc (m' + 1)
      let encS := encPair encUnary (encPair (encOption encUnary) seqStateEnc)
      let mkStep : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ)) →
          (ℕ × Option ℕ × SeqEvalState) → (ℕ × Option ℕ × SeqEvalState) := fun p s =>
        let a : Fin m' → ℕ := fun j => p.2.2.2 j.castSucc
        if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
        else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
        else
          let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] p.1 p.2.1 s.2.2
          let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] p.1 p.2.1 r0.2
          if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
          else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
      have hx₀ := ComputableInPolyTime.fst encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat (m' + 1))))
      have hp2 := ComputableInPolyTime.snd encNat
        (encPair (encList (encList encBits)) (encPair seqStateEnc (encFinVec encNat (m' + 1))))
      have hhist := hp2.fst'
      have hst := hp2.snd'.fst'
      have hargs := hp2.snd'.snd'
      have hx := (computableInPolyTime_encFinVec_elem (Fin.last m')).comp hargs
      have hxSz := computableInPolyTime_natSize_unary.comp hx
      have hbx : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ) =>
            b.fn ![(p.2.2.2 (Fin.last m')).size])
          encIn encNat := by
        have hvec : ComputableInPolyTime
            (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ) =>
              ![(p.2.2.2 (Fin.last m')).size])
            encIn (encFinVec encNat 1) :=
          ((ComputableInPolyTime.cons encNat).comp
            ((ComputableInPolyTime.unary_to_binary.comp hxSz).prod (.const []))).of_enc_eq
            fun _ => by rw [encFinVec_apply]; rfl
        exact (ComputableInPolyTimeWithOracle.computableInPolyTime
          (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
          b.computable).comp hvec
      have hB : ComputableInPolyTime
          (fun p : ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ) =>
            boundedNatToUnary (p.2.2.2 (Fin.last m')).size
              (b.fn ![(p.2.2.2 (Fin.last m')).size]))
          encIn encUnary :=
        computableInPolyTime_boundedNatToUnary.comp (hxSz.prod hbx)
      have hstepComp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ)) ×
            (ℕ × Option ℕ × SeqEvalState) => mkStep q.1 q.2)
          (encPair encIn encS) encS := by
        have hq1 := ComputableInPolyTime.fst encIn encS
        have hq2 := ComputableInPolyTime.snd encIn encS
        have hstop := ComputableInPolyTime.optionIsSome hq2.snd'.snd'.snd'.snd'
        have hfd := ComputableInPolyTime.optionIsSome hq2.snd'.fst'
        have hc1 := ComputableInPolyTime.unary_add.comp (hq2.fst'.prod (.const 1))
        have hkeep := (hc1.prod hq2.snd').computableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        have hQ0 := evalStageQFAux_computable ih (encEnv := encPair encIn encS)
          (envV := fun q (j : Fin m') => q.1.2.2.2 j.castSucc)
          (envX := fun q => ![q.2.1])
          (fun j : Fin m' => (computableInPolyTime_encFinVec_elem j.castSucc).comp (hargs.comp hq1))
          (fun r => by fin_cases r; exact ComputableInPolyTime.unary_to_binary.comp hq2.fst')
          ψ'
        have hQ1 := evalStageQFAux_computable ih (encEnv := encPair encIn encS)
          (envV := fun q (j : Fin m') => q.1.2.2.2 j.castSucc)
          (envX := fun q => ![q.2.1 + 1])
          (fun j : Fin m' => (computableInPolyTime_encFinVec_elem j.castSucc).comp (hargs.comp hq1))
          (fun r => by fin_cases r; exact ComputableInPolyTime.unary_to_binary.comp hc1)
          ψ'
        have hr0 := hQ0.preprocess (ComputableInPolyTime.id'.prod
          ((hx₀.comp hq1).prod ((hhist.comp hq1).prod hq2.snd'.snd')))
        have hr1 : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
            (fun u : ((ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ)) ×
                (ℕ × Option ℕ × SeqEvalState)) × (Bool × SeqEvalState) =>
              (u.1.2.1, u.2.1,
                evalStageQFAux (evalStageFunc b tBound k) (fun j => u.1.1.2.2.2 j.castSucc) ψ'
                  ![u.1.2.1 + 1] u.1.1.1 u.1.1.2.1 u.2.2))
            (encPair (encPair encIn encS) (encPair encBool seqStateEnc))
            (encPair encUnary (encPair encBool (encPair encBool seqStateEnc))) := by
          have hu1 := ComputableInPolyTime.fst (encPair encIn encS) (encPair encBool seqStateEnc)
          have hu2 := ComputableInPolyTime.snd (encPair encIn encS) (encPair encBool seqStateEnc)
          have harg := hu1.prod
            ((hx₀.comp (hq1.comp hu1)).prod ((hhist.comp (hq1.comp hu1)).prod hu2.snd'))
          exact ((hq2.fst'.comp hu1).computableInPolyTimeWithOracle _).prod
            ((hu2.fst'.computableInPolyTimeWithOracle _).prod (hQ1.preprocess harg))
        have hfinS : ComputableInPolyTime
            (fun w : ℕ × Bool × Bool × SeqEvalState =>
              if w.2.2.2.2.2.isSome then (w.1 + 1, none, w.2.2.2)
              else (w.1 + 1, if w.2.1 && !w.2.2.1 then some w.1 else none, w.2.2.2))
            (encPair encUnary (encPair encBool (encPair encBool seqStateEnc))) encS := by
          have hw1 := ComputableInPolyTime.fst encUnary
            (encPair encBool (encPair encBool seqStateEnc))
          have hw2 := ComputableInPolyTime.snd encUnary
            (encPair encBool (encPair encBool seqStateEnc))
          have hw1p := ComputableInPolyTime.unary_add.comp (hw1.prod (.const 1))
          have hstW := hw2.snd'.snd'
          have hstopW := ComputableInPolyTime.optionIsSome hstW.snd'.snd'
          have htrans := ComputableInPolyTime.bool_and' hw2.fst'
            (ComputableInPolyTime.bool_not.comp hw2.snd'.fst')
          have hopt := ComputableInPolyTime.ite' htrans
            ((ComputableInPolyTime.optionSome encUnary).comp hw1) (.const none)
          exact ComputableInPolyTime.ite' hstopW
            (hw1p.prod ((ComputableInPolyTime.const none).prod hstW))
            (hw1p.prod (hopt.prod hstW))
        convert oracle_cond (hstop.computableInPolyTimeWithOracle _) hkeep
          (oracle_cond (hfd.computableInPolyTimeWithOracle _) hkeep
            ((oracle_bind_with (g := fun q r0 =>
              (q.2.1, r0.1,
                evalStageQFAux (evalStageFunc b tBound k) (fun j : Fin m' => q.1.2.2.2 j.castSucc)
                  ψ' ![q.2.1 + 1] q.1.1 q.1.2.1 r0.2)) hr0 hr1).map hfinS)) using 1
        funext q; rfl
      obtain ⟨CqQ, DqQ, MQ, EQ, hQ⟩ :=
        evalStageQFAux_bounds hb hsq (stageBounds_all hb hsq tBound k) ψ'
      let Cbig := 2 * (14 * CqQ + 14) + 10
      let Dbig := DqQ + 2
      have hreal : ∀ p, ∀ t < boundedNatToUnary (p.2.2.2 (Fin.last m')).size
            (b.fn ![(p.2.2.2 (Fin.last m')).size]),
          (encS (iterFun (t + 1) (mkStep p) (0, none, p.2.2.1))).length ≤
            Cbig * ((encIn p).length + 1) ^ Dbig := by
        intro p t ht
        rcases p with ⟨x₀, hist, st, args⟩
        dsimp only at ht
        let a : Fin m' → ℕ := fun j => args j.castSucc
        let x := args (Fin.last m')
        let B := b.fn ![x.size]
        have hBEq : boundedNatToUnary x.size B = B := boundedNatToUnary_eq (hb.le_id x.size)
        rw [hBEq] at ht
        let N := x₀.size + ∑ j : Fin (m' + 1), (args j).size
        have hNdecomp : N = x₀.size + (∑ j : Fin m', (a j).size) + x.size := by
          dsimp only [N, a, x]; rw [Fin.sum_univ_castSucc]; omega
        have hInLe : (seqStateEnc st).length + (encList (encList encBits) hist).length + N ≤
            (encIn (x₀, hist, st, args)).length := by
          dsimp only [encIn]; rw [length_seqFuncInEnc]; dsimp only
          have h1 := sum_size_le_length_encFinVec args
          omega
        have hTrInd : ∀ c : ℕ, c ≤ B →
            (iterFun c (mkStep (x₀, hist, st, args)) (0, none, st)).1 = c ∧
            (∀ j, (iterFun c (mkStep (x₀, hist, st, args)) (0, none, st)).2.1 = some j → j < c) ∧
            TraceStep tBound x₀ hist st
              (iterFun c (mkStep (x₀, hist, st, args)) (0, none, st)).2.2 ∧
            StateBounds b N st (iterFun c (mkStep (x₀, hist, st, args)) (0, none, st)).2.2
              CqQ DqQ (c * (MQ + MQ)) EQ := by
          intro c
          induction c with
          | zero =>
            intro _; rw [iterFun_zero]
            exact ⟨rfl, (fun _ h => by cases h), traceStep_refl tBound x₀ hist st,
              stateBounds_mono hb (stateBounds_refl b N st) le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
          | succ c ihc =>
            intro hc
            obtain ⟨hFst, hFd, hTr, hSt⟩ := ihc (Nat.le_of_succ_le hc)
            rw [iterFun_succ]
            set prev := iterFun c (mkStep (x₀, hist, st, args)) (0, none, st)
            dsimp only [mkStep]
            by_cases hA : prev.2.2.2.2.isSome
            · simp only [hA, ↓reduceIte]
              exact ⟨by omega, fun j hj => Nat.lt_succ_of_lt (hFd j hj), hTr,
                stateBounds_mono hb hSt le_rfl le_rfl le_rfl (by rw [Nat.succ_mul]; omega) le_rfl⟩
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              by_cases hFdS : prev.2.1.isSome
              · simp only [hFdS, ↓reduceIte]
                exact ⟨by omega, fun j hj => Nat.lt_succ_of_lt (hFd j hj), hTr,
                  stateBounds_mono hb hSt le_rfl le_rfl le_rfl (by rw [Nat.succ_mul]; omega) le_rfl⟩
              · simp only [hFdS, Bool.false_eq_true, ↓reduceIte]
                have hcLeX : c + 1 ≤ x.size := hc.trans (hb.le_id x.size)
                have hN0 : x₀.size + ∑ j : Fin m', (a j).size + ∑ j : Fin 1, (![prev.1] j).size
                    ≤ N := by
                  rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
                  have := (nat_size_le_self prev.1).trans (by omega : prev.1 ≤ x.size); omega
                have hN1 : x₀.size + ∑ j : Fin m', (a j).size +
                    ∑ j : Fin 1, (![prev.1 + 1] j).size ≤ N := by
                  rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
                  have := (nat_size_le_self (prev.1 + 1)).trans (by omega : prev.1 + 1 ≤ x.size)
                  omega
                set r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist prev.2.2
                have hTr0 := evalStageQFAux_trace hb tBound k a ψ' ![prev.1] x₀ hist prev.2.2
                have hTr1 := evalStageQFAux_trace hb tBound k a ψ' ![prev.1 + 1] x₀ hist r0.2
                have h0 := stateBounds_mono hb (hQ x₀ hist prev.2.2 a ![prev.1]) hN0 le_rfl le_rfl
                  le_rfl le_rfl
                have h1' := stateBounds_mono hb (hQ x₀ hist r0.2 a ![prev.1 + 1]) hN1 le_rfl le_rfl
                  le_rfl le_rfl
                have hAll : StateBounds b N st
                    (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist r0.2).2
                    CqQ DqQ ((c + 1) * (MQ + MQ)) EQ :=
                  stateBounds_mono hb (stateBounds_trans hSt (stateBounds_trans h0 h1'))
                    le_rfl (max_le le_rfl (max_le le_rfl le_rfl))
                    (max_le le_rfl (max_le le_rfl le_rfl)) (by rw [Nat.succ_mul])
                    (max_le le_rfl (max_le le_rfl le_rfl))
                have hTrAll := traceStep_trans hTr (traceStep_trans hTr0 hTr1)
                split_ifs
                · exact ⟨by omega, (fun _ h => by cases h), hTrAll, hAll⟩
                · exact ⟨by omega, (fun j hj => by cases hj; omega), hTrAll, hAll⟩
                · exact ⟨by omega, (fun _ h => by cases h), hTrAll, hAll⟩
        obtain ⟨hFst, hFd, hTr, hSt⟩ := hTrInd (t + 1) ht
        have hStLen := length_seqStateEnc_le hTr hSt
        set L0 := (encIn (x₀, hist, st, args)).length
        have hStLen' : (seqStateEnc (iterFun (t + 1) (mkStep (x₀, hist, st, args))
            (0, none, st)).2.2).length ≤ (14 * CqQ + 14) * (L0 + 1) ^ Dbig :=
          hStLen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Dbig))
        have hFst' : (iterFun (t + 1) (mkStep (x₀, hist, st, args)) (0, none, st)).1 ≤ L0 + 1 := by
          have := (Nat.succ_le_of_lt ht).trans ((hb.le_id x.size).trans (by omega : x.size ≤ N))
          omega
        have hOptLen : (encOption encUnary (iterFun (t + 1) (mkStep (x₀, hist, st, args))
            (0, none, st)).2.1).length ≤ L0 + 2 := by
          cases hfd : (iterFun (t + 1) (mkStep (x₀, hist, st, args)) (0, none, st)).2.1 with
          | none => simp [encOption_none]
          | some j =>
            simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
            have := hFd j hfd; omega
        have hL1 : L0 + 1 ≤ (L0 + 1) ^ Dbig :=
          (pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _)
            (by dsimp only [Dbig]; omega))
        have hpos : 1 ≤ (L0 + 1) ^ Dbig := Nat.one_le_pow _ _ (Nat.succ_pos _)
        rw [show encS = encPair encUnary (encPair (encOption encUnary) seqStateEnc) from rfl,
          length_encPair, length_encPair, encUnary_apply, List.length_replicate]
        dsimp only [Cbig]; nlinarith
      have hiter := oracle_iterateWith_of_real_bound (encA := encIn) (encS := encS)
        hB ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
          ((ComputableInPolyTime.const (none : Option ℕ)).prod hst))
        hstepComp Cbig Dbig hreal
      have hfinPost : ComputableInPolyTime
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState × (Fin (m' + 1) → ℕ)) ×
              (ℕ × Option ℕ × SeqEvalState) =>
            let Bval := boundedNatToUnary (q.1.2.2.2 (Fin.last m')).size
              (b.fn ![(q.1.2.2.2 (Fin.last m')).size])
            if q.2.2.2.2.2.isSome then (0, q.2.2.2)
            else (q.2.2.1.getD Bval, q.2.2.2))
          (encPair encIn encS) (encPair encNat seqStateEnc) := by
        have hq1 := ComputableInPolyTime.fst encIn encS
        have hq2 := ComputableInPolyTime.snd encIn encS
        have hstQ := hq2.snd'.snd'
        have hcond := ComputableInPolyTime.optionIsSome hstQ.snd'.snd'
        have hval := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.optionGetDWithInput hq2.snd'.fst' (hB.comp hq1))
        exact ComputableInPolyTime.ite' hcond
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod hstQ) (hval.prod hstQ)
      have hstop0 := ComputableInPolyTime.optionIsSome hst.snd'.snd'
      convert oracle_cond (hstop0.computableInPolyTimeWithOracle _)
        (((ComputableInPolyTime.const (encOut :=
          encNat) 0).prod hst).computableInPolyTimeWithOracle _)
        (oracle_bind_with (g := fun p r =>
          let Bval := boundedNatToUnary (p.2.2.2 (Fin.last m')).size
            (b.fn ![(p.2.2.2 (Fin.last m')).size])
          if r.2.2.2.2.isSome then (0, r.2.2) else (r.2.1.getD Bval, r.2.2))
          hiter (hfinPost.computableInPolyTimeWithOracle _)) using 1
      funext p
      exact evalStageFunc_search b tBound ψ' hψ' p.1 p.2.1 p.2.2.1 p.2.2.2

theorem evalSeqTerm_computable {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
      (fun p : ℕ × List (List (List Bool)) × SeqEvalState =>
        evalSeqTerm b tBound s p.1 p.2.1 p.2.2)
      seqTermInEnc (encPair encNat seqStateEnc) := by
  induction s with
  | var _ =>
    have hx₀ := ComputableInPolyTime.fst encNat (encPair (encList (encList encBits)) seqStateEnc)
    have hst := (ComputableInPolyTime.snd encNat
      (encPair (encList (encList encBits)) seqStateEnc)).snd'
    have hstop := ComputableInPolyTime.optionIsSome hst.snd'.snd'
    exact (ComputableInPolyTime.ite' hstop
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod hst)
      (hx₀.prod hst)).computableInPolyTimeWithOracle _
  | func f ts ih =>
    cases f with
    | mk k g =>
      rename_i l
      have hx₀ := ComputableInPolyTime.fst encNat (encPair (encList (encList encBits)) seqStateEnc)
      have hp2 := ComputableInPolyTime.snd encNat (encPair (encList (encList encBits)) seqStateEnc)
      have hhist := hp2.fst'
      have hst := hp2.snd'
      have hstop := ComputableInPolyTime.optionIsSome hst.snd'.snd'
      have hvec := evalSeqVecAux_computable hx₀ hhist hst ih
      have hcont : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
          (fun q : (ℕ × List (List (List Bool)) × SeqEvalState) × ((Fin l → ℕ) × SeqEvalState) =>
            if q.2.2.2.2.isSome then (0, q.2.2)
            else evalStageFunc b tBound k g q.1.1 q.1.2.1 q.2.2 q.2.1)
          (encPair seqTermInEnc (encPair (encFinVec encNat l) seqStateEnc))
          (encPair encNat seqStateEnc) := by
        have hq1 := ComputableInPolyTime.fst seqTermInEnc (encPair (encFinVec encNat l) seqStateEnc)
        have hq2 := ComputableInPolyTime.snd seqTermInEnc (encPair (encFinVec encNat l) seqStateEnc)
        have hcond := ComputableInPolyTime.optionIsSome hq2.snd'.snd'.snd'
        have harg := hq1.fst'.prod (hq1.snd'.fst'.prod (hq2.snd'.prod hq2.fst'))
        exact oracle_cond (hcond.computableInPolyTimeWithOracle _)
          (((ComputableInPolyTime.const (encOut := encNat) 0).prod
            hq2.snd').computableInPolyTimeWithOracle _)
          ((stageComputable_all hb hsq tBound k g).preprocess harg)
      convert oracle_cond (hstop.computableInPolyTimeWithOracle _)
        (((ComputableInPolyTime.const (encOut :=
          encNat) 0).prod hst).computableInPolyTimeWithOracle _)
        (oracle_bind_with (g := fun p r =>
          if r.2.2.2.isSome then (0, r.2)
          else evalStageFunc b tBound k g p.1 p.2.1 r.2 r.1) hvec hcont) using 1
      funext p; simp only [evalSeqTerm_func]

/-- The compiled sequential Student `seqStudent b tBound s` is computable in polynomial time
relative to `canonicalSigmaPOracle i`. -/
theorem seqStudent_computable {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n])) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) (seqStudent b tBound s)
      studentInputEnc (encList encBits) := by
  have hprep : ComputableInPolyTime
      (fun p : List Bool × ℕ × List (List (List Bool)) =>
        (bitsToCode0 p.1, p.2.2, ((0 : ℕ), ([] : List (ℕ × ℕ)), (none : Option (List Bool)))))
      studentInputEnc seqTermInEnc :=
    (computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.fst encBits _)).prod
      (((ComputableInPolyTime.snd encBits _).snd').prod (.const (0, [], none)))
  have hev := (evalSeqTerm_computable hb hsq tBound s).preprocess hprep
  have hpost : ComputableInPolyTime
      (fun r : ℕ × SeqEvalState =>
        match r.2.2.2 with
        | some q => [q]
        | none => [codeToBits0 r.1])
      (encPair encNat seqStateEnc) (encList encBits) := by
    have hr1 := ComputableInPolyTime.fst encNat seqStateEnc
    have hr2 := ComputableInPolyTime.snd encNat seqStateEnc
    have hnone := (ComputableInPolyTime.cons encBits).comp
      ((computableInPolyTime_codeToBits0.comp hr1).prod (.const []))
    have hsome : ComputableInPolyTime (fun p : (ℕ × SeqEvalState) × List Bool => [p.2])
        (encPair (encPair encNat seqStateEnc) encBits) (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.snd (encPair encNat seqStateEnc) encBits).prod (.const []))
    have helim := ComputableInPolyTime.optionElimWithInput (body := fun _ q => [q])
      hr2.snd'.snd' hnone hsome
    convert helim using 1
    funext r; cases r.2.2.2 <;> rfl
  exact hev.map hpost


theorem pvSeqTerm_student_witness {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n]))
    (tBound : PVFunc i 2) (ψ : (PVLang i).BoundedFormula (Fin 2) 1)
    (s : (PVSeqLang i).Term (Fin 1))
    (hs : ∀ (M : Type) [(PVSeqLang i).Structure M] [M ⊨ PVSeqTheory i b tBound] [Nonempty M]
      (x : M),
      ((pvToSeqHom i).onBoundedFormula ψ).Realize ![x, s.realize ![x] ]
        ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, s.realize ![x] ] ]) :
    ∃ M E : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) (seqStudent b tBound s)
        studentInputEnc (encList encBits) ∧
      ∀ (X : List Bool) (zs : ℕ → List (List Bool)),
        (∀ t < M * (b.fn ![X.length] + 1) ^ E + 1,
          (zs t).length = 1 ∧
          ∀ z ∈ zs t, ∀ v : ℕ, bitsToCode0 z ≤ tBound.fn ![bitsToCode0 X, v]) →
        ∃ t < M * (b.fn ![X.length] + 1) ^ E + 1,
          @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
            ![bitsToCode0 X,
              bitsToCode0 ((seqStudent b tBound s (X, t, (List.range t).map zs)).getD 0 [])]
            ![bitsToCode0 ((zs t).getD 0 [])] := by
  obtain ⟨_, _, _, _, Ms, Es, hBnd⟩ := evalSeqTerm_bounds hb hsq tBound s
  obtain ⟨Mb, Eb, hMb⟩ := hasSquarePolyDoubling_comp_poly (fun u v huv => hb.mono u v huv) hsq 1 1
  refine ⟨Ms * Mb ^ Es, Eb * Es, seqStudent_computable hb hsq tBound s, fun X zs hzs => ?_⟩
  let x₀ := bitsToCode0 X
  let R := Ms * Mb ^ Es * (b.fn ![X.length] + 1) ^ (Eb * Es)
  let fullHist : List (List (List Bool)) := (List.range R).map zs
  have hfullLen : fullHist.length = R := by simp [fullHist]
  have hfullGet : ∀ t < R, fullHist.getD t [] = zs t := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by simp [fullHist, ht]), List.getElem_map, List.getElem_range]
  let res := evalSeqTerm b tBound s x₀ fullHist (0, [], none)
  have hCorr := evalSeqTerm_correct hb tBound s
  have hTr := hCorr.1 x₀ fullHist (0, [], none)
  have hSt := (hBnd x₀ fullHist (0, [], none)).2
  have hResLeR : res.2.1 ≤ R := by
    have h1 : res.2.1 ≤ Ms * (b.fn ![x₀.size] + 1) ^ Es := by
      have := stateBounds_rounds_le hSt; simp only [Nat.sub_zero] at this; exact this
    have hxLe : x₀.size ≤ 1 * (X.length + 1) ^ 1 := by
      simp only [one_mul, pow_one]; exact bitsToCode0_size_le X
    have hbLe : b.fn ![x₀.size] + 1 ≤ Mb * (b.fn ![X.length] + 1) ^ Eb :=
      (Nat.add_le_add_right (hb.mono _ _ hxLe) 1).trans (hMb X.length)
    calc res.2.1 ≤ Ms * (b.fn ![x₀.size] + 1) ^ Es := h1
      _ ≤ Ms * (Mb * (b.fn ![X.length] + 1) ^ Eb) ^ Es :=
          Nat.mul_le_mul_left Ms (Nat.pow_le_pow_left hbLe Es)
      _ = R := by dsimp only [R]; rw [mul_pow, ← pow_mul, mul_assoc]
  have hResNone : res.2.2.2 = none := by
    cases hq : res.2.2.2 with
    | none => rfl
    | some q =>
      have hgt := evalSeqTerm_emitted_gt hb tBound s x₀ fullHist (0, [], none) rfl
        (by simp [res, hq])
      rw [hfullLen] at hgt
      exact absurd hgt (not_lt.mpr hResLeR)
  rcases hTr.2.1 with ⟨suf, hsuf, _, hcbSuf, hrLen⟩
  have hCacheEq : res.2.2.1 = suf := by simpa using hsuf
  have hCacheLen : res.2.2.1.length = res.2.1 := by
    rw [hCacheEq, hrLen rfl hResNone, Nat.zero_add]
  let zFinal := (zs res.2.1).getD 0 []
  have hzFinalMem : zFinal ∈ zs res.2.1 := by
    have hlen : 0 < (zs res.2.1).length := by rw [(hzs res.2.1 (by omega)).1]; exact Nat.one_pos
    dsimp only [zFinal]
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  let finalCache := res.2.2.1 ++ [(res.1, bitsToCode0 zFinal)]
  have hcbFinal : ∀ p ∈ finalCache, p.2 ≤ tBound.fn ![x₀, p.1] := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · rw [hCacheEq] at h1; exact hcbSuf p h1
    · simp only [List.mem_singleton] at h2; subst h2
      exact (hzs res.2.1 (by omega)).2 zFinal hzFinalMem res.1
  let αFn : ℕ → ℕ → ℕ := fun u v =>
    if u = x₀ then (cacheLookup finalCache v).getD 0 else 0
  have hαLe : ∀ u v, αFn u v ≤ tBound.fn ![u, v] := by
    intro u v
    by_cases hu : u = x₀
    · subst hu
      simp only [αFn, ↓reduceIte]
      cases hlook : cacheLookup finalCache v with
      | none => simp
      | some r =>
        simp only [Option.getD_some]
        exact hcbFinal (v, r) (cacheLookup_some_mem hlook)
    · simp [αFn, hu]
  have hMod : @Theory.Model (PVSeqLang i) ℕ (pvSeqNatStructure i b αFn) (PVSeqTheory i b tBound) :=
    pvSeqNatStructure_models hαLe
  have hValEq : res.1 =
      @Term.realize (PVSeqLang i) ℕ (pvSeqNatStructure i b αFn) (Fin 1) ![x₀] s :=
    hCorr.2.1 x₀ fullHist (0, [], none) finalCache αFn rfl hResNone
      ⟨[(res.1, bitsToCode0 zFinal)], rfl⟩ hcbFinal (fun _ _ => rfl)
  obtain ⟨rAns, hrAns⟩ := cacheLookup_isSome_of_mem (c := finalCache) (v := res.1)
    (r := bitsToCode0 zFinal) (by simp [finalCache])
  have hαRes : αFn x₀ res.1 = rAns := by simp [αFn, hrAns]
  have hReal : @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
      ![x₀, res.1] ![rAns] := by
    let _ : (PVSeqLang i).Structure ℕ := pvSeqNatStructure i b αFn
    let _ : (PVLang i).Structure ℕ := (pvToSeqHom i).reduct ℕ
    have hsat := hs ℕ x₀
    rw [(pvToSeqHom i).realize_onBoundedFormula] at hsat
    change @BoundedFormula.Realize (PVLang i) ℕ ((pvToSeqHom i).reduct ℕ) (Fin 2) 1 ψ
      ![x₀, s.realize ![x₀] ] ![αFn x₀ (s.realize ![x₀])] at hsat
    rw [pvSeqNatStructure_reduct_eq, ← hValEq, hαRes] at hsat
    exact hsat
  have hmemAns := cacheLookup_some_mem hrAns
  rcases List.mem_append.mp hmemAns with hEarly | hLast
  · obtain ⟨t, htLen, htEq⟩ := List.mem_iff_getElem.mp hEarly
    have htLtRes : t < res.2.1 := by omega
    have htLtR : t < R := Nat.lt_of_lt_of_le htLtRes hResLeR
    let shortHist := (List.range t).map zs
    have hHp : HistPrefix shortHist fullHist :=
      ⟨by simp [shortHist, fullHist]; omega, fun u hu => by
        simp only [shortHist, List.length_map, List.length_range] at hu
        rw [List.getD_eq_getElem _ _ (by simp [shortHist, hu]), List.getElem_map,
          List.getElem_range, hfullGet u (by omega)]⟩
    have hPr := hCorr.2.2 x₀ shortHist fullHist (0, [], none) hHp rfl rfl (Nat.zero_le _) hResNone
    cases hrS : (evalSeqTerm b tBound s x₀ shortHist (0, [], none)).2.2.2 with
    | none =>
      rw [PrefixResult_of_none hrS] at hPr
      have hshLen : shortHist.length = t := by simp [shortHist]
      have hresEq : (evalSeqTerm b tBound s x₀ fullHist (0, [], none)).2.1 = res.2.1 := rfl
      rw [hshLen, hresEq] at hPr
      omega
    | some q =>
      rw [PrefixResult_of_some hrS] at hPr
      have hshLen : shortHist.length = t := by simp [shortHist]
      rw [hshLen] at hPr
      have hgetT : res.2.2.1.getD t (0, 0) = (res.1, rAns) := by
        rw [List.getD_eq_getElem _ _ htLen]; exact htEq
      rw [hgetT, hfullGet t htLtR] at hPr
      have hztMem : (zs t).getD 0 [] ∈ zs t := by
        have hlen : 0 < (zs t).length := by rw [(hzs t (by omega)).1]; exact Nat.one_pos
        rw [List.getD_eq_getElem _ _ hlen]
        exact List.getElem_mem hlen
      have hminEq : min (bitsToCode0 ((zs t).getD 0 [])) (tBound.fn ![x₀, res.1]) =
          bitsToCode0 ((zs t).getD 0 []) :=
        Nat.min_eq_left ((hzs t (by omega)).2 _ hztMem res.1)
      have hrAnsEq : rAns = bitsToCode0 ((zs t).getD 0 []) := hPr.2.2.trans hminEq
      refine ⟨t, by omega, ?_⟩
      have hstu : seqStudent b tBound s (X, t, shortHist) = [q] := by
        exact seqStudent_of_some b tBound s _ hrS
      rw [hstu, List.getD_cons_zero, ← hPr.2.1, bitsToCode0_codeToBits0, ← hrAnsEq]
      exact hReal
  · simp only [List.mem_singleton, Prod.mk.injEq] at hLast
    let t := res.2.1
    let shortHist := (List.range t).map zs
    have hHp : HistPrefix shortHist fullHist :=
      ⟨by simp only [shortHist, fullHist, List.length_map, List.length_range]; exact hResLeR,
        fun u hu => by
        simp only [shortHist, List.length_map, List.length_range] at hu
        rw [List.getD_eq_getElem _ _ (by simp [shortHist, hu]), List.getElem_map,
          List.getElem_range, hfullGet u (by omega)]⟩
    have hPr := hCorr.2.2 x₀ shortHist fullHist (0, [], none) hHp rfl rfl (Nat.zero_le _) hResNone
    cases hrS : (evalSeqTerm b tBound s x₀ shortHist (0, [], none)).2.2.2 with
    | some q =>
      rw [PrefixResult_of_some hrS] at hPr
      have hshLen : shortHist.length = t := by simp [shortHist]
      rw [hshLen] at hPr
      exact absurd hPr.1 (lt_irrefl _)
    | none =>
      rw [PrefixResult_of_none hrS] at hPr
      refine ⟨t, by omega, ?_⟩
      have hstu : seqStudent b tBound s (X, t, shortHist) = [codeToBits0 res.1] := by
        rw [seqStudent_of_none b tBound s _ hrS, hPr.1]
      rw [hstu, List.getD_cons_zero, bitsToCode0_codeToBits0, ← hLast.2]
      exact hReal

/-- **Theorem (`thm:lindwitness`, `witnessing.tex:194-205`)**: If
`TPV i + LIND(sΣ^b_{i+1}, b) ⊨ ∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` (`ψ` open in `PVLang i`)
and `ψ` soundly verifies a `TFSigmaPProblem i` problem `P` on `ℕ`, with `b` satisfying
`IsValidBound` and `HasSquarePolyDoubling`, then `P ∈ ST^{Σ^p_i}[poly(b), 1]`. -/
theorem thm_lind_witness {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n]))
    (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ M E : ℕ,
      P ∈ StudentTeacherClass i (fun m => M * (b.fn ![m] + 1) ^ E + 1) (fun _ => 1) := by
  obtain ⟨s, hs⟩ := thm_lind_term_witness b tBound ψ hψ hProv
  obtain ⟨M, E, hcomp, hwin⟩ := pvSeqTerm_student_witness hb hsq tBound ψ s hs
  refine ⟨M, E, mem_StudentTeacherClass_iff.mpr ⟨seqStudent b tBound s, hcomp, fun X zs hzs => ?_⟩⟩
  obtain ⟨t, ht, hψReal⟩ := hwin X zs (fun t ht =>
    ⟨(hzs t ht).1, fun z hz v => by
      have hlen := (hzs t ht).2 z hz
      simpa only [bitsToCode0_codeToBits0] using htBound X (codeToBits0 v) z hlen⟩)
  refine ⟨t, ht, 0, Nat.one_pos, hSound X _ _ ?_ hψReal⟩
  have hlen0 : 0 < (zs t).length := by rw [(hzs t ht).1]; exact Nat.one_pos
  rw [List.getD_eq_getElem _ _ hlen0]
  exact (hzs t ht).2 _ (List.getElem_mem hlen0)

/-- Instantiation of `thm_lind_witness` for `TPV i + LIND(sΣ^b_{i+1})` (`b = id`), yielding
`P ∈ ST^{Σ^p_i}[poly(m), 1]`. -/
theorem thm_lind_witness_id {i : ℕ} (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (lindBScheme pvId (pvIdFn 0) (fun {_} χ => IsStrictSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ M E : ℕ, P ∈ StudentTeacherClass i (fun m => M * (m + 1) ^ E + 1) (fun _ => 1) := by
  have hsqId : HasSquarePolyDoubling (fun n => (pvIdFn 0).fn ![n]) := by
    convert standard_bounds_hasSquarePolyDoubling.1 using 1
    funext n; exact pvIdFn_fn 0 ![n]
  obtain ⟨M, E, hmem⟩ :=
    thm_lind_witness isValidBound_pvIdFn hsqId P tBound htBound ψ hψ hSound hProv
  refine ⟨M, E, ?_⟩
  convert hmem using 2
  funext m; simp [pvIdFn_fn]

/-- Instantiation of `thm_lind_witness` for `TPV i + LLIND(sΣ^b_{i+1})` (`b = |·|`), yielding
`P ∈ ST^{Σ^p_i}[poly(|m|), 1]`. -/
theorem thm_llind_witness {i : ℕ} (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (lindBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ M E : ℕ, P ∈ StudentTeacherClass i (fun m => M * (m.size + 1) ^ E + 1) (fun _ => 1) := by
  have hsqLog : HasSquarePolyDoubling (fun n => (pvBitLen 0).fn ![n]) := by
    refine ⟨2, by omega, 4, fun n hn => ?_⟩
    simp only [pvBitLen_fn, Matrix.cons_val_zero]
    have hsz2 : 2 ≤ n.size := by
      have : (4 : ℕ).size = 3 := by decide
      have := Nat.size_le_size hn; omega
    have hlt : n ^ 2 < 2 ^ (2 * n.size) := by
      have h1 := Nat.lt_size_self n
      calc n ^ 2 = n * n := sq n
        _ < 2 ^ n.size * 2 ^ n.size := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ (2 * n.size) := by rw [← pow_add, two_mul]
    have hle : (n ^ 2).size ≤ 2 * n.size := Nat.size_le.mpr hlt
    nlinarith
  obtain ⟨M, E, hmem⟩ :=
    thm_lind_witness isValidBound_pvBitLen hsqLog P tBound htBound ψ hψ hSound hProv
  refine ⟨M, E, ?_⟩
  convert hmem using 2
  funext m; simp [pvBitLen_fn]

end Papers.arxiv_2602_19934
