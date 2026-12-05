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

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Oracle
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Canonical `Σ^p_i` Oracles, `Δ^p_i` / `Δ^p_i/poly`, and Oracle Loop Combinators

This module provides the computational complexity infrastructure underlying the Student--Teacher
framework and bounded arithmetic witnessing theorems in `arXiv:2602.19934`:

* `canonicalSigmaPOracle`: the canonical complete oracle for `Σ^p_i` (`∅` for `i = 0`,
  `encQBF '' SigmaSAT i` for `i ≥ 1`), collapsing `⋃ O ∈ Σ^p_i, P^O` and `⋃ O ∈ Σ^p_i, NP^O`
  to a single oracle.
* `DeltaP` and `DeltaPPoly`: the classes `Δ^p_i` and `Δ^p_i/poly`, proving `DeltaP 1 = P` and
  `DeltaPPoly 1 = P/poly`.
* Compositional combinators (`oracle_bind_with`, `oracle_comp`, `oracle_ite`,
  `oracle_iterateWith_of_combine_bound`, `oracle_anyRange`, `oracle_allRange`,
  `oracle_findFirstRange`, `oracle_mapRange`) for `ComputableInPolyTimeWithOracle`.
* Elementary polynomial-time unary division (`unaryDiv`) and total strict order (`lexLt`) on
  bit strings.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Canonical `Σ^p_i` oracle and `Δ^p_i`, `Δ^p_i/poly` -/

/-- Canonical complete oracle for level `i` of the polynomial hierarchy: `∅` at level `0`
(where `P^∅ = P`), and `encQBF '' SigmaSAT i` for `i ≥ 1`. -/
def canonicalSigmaPOracle : ℕ → Set (List Bool)
  | 0 => ∅
  | k + 1 => encQBF '' SigmaSAT (k + 1)

/-- The empty language is in `P`. -/
theorem empty_mem_P_bits : (∅ : Set (List Bool)) ∈ P encBits :=
  ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩

/-- `canonicalSigmaPOracle i` belongs to `Σ^p_i`. -/
theorem canonicalSigmaPOracle_mem_SigmaP (i : ℕ) :
    canonicalSigmaPOracle i ∈ SigmaP i encBits := by
  cases i with
  | zero =>
    rw [canonicalSigmaPOracle, SigmaP_zero]
    exact empty_mem_P_bits
  | succ k =>
    exact (image_SigmaSAT_sigmaPComplete (Nat.succ_pos k)).1

/-- Any function computable in polynomial time relative to an oracle `O ∈ Σ^p_i` is computable
in polynomial time relative to `canonicalSigmaPOracle i`. -/
theorem computableInPolyTimeWithOracle_canonical_of_mem_SigmaP {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {i : ℕ} {O : Set (List Bool)} {f : α → β}
    (hO : O ∈ SigmaP i encBits)
    (hf : ComputableInPolyTimeWithOracle O f encIn encOut) :
    ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) f encIn encOut := by
  cases i with
  | zero =>
    rw [SigmaP_zero] at hO
    exact (hf.computableInPolyTime hO).computableInPolyTimeWithOracle _
  | succ k =>
    have hcomp := image_SigmaSAT_sigmaPComplete (Nat.succ_pos k)
    exact hf.of_polyTimeReducible (hcomp.2 encBits O hO)

/-- The deterministic level `Δ^p_i` of the polynomial hierarchy: `Δ^p_0 = P`, and
`Δ^p_{i+1} = ⋃ O ∈ Σ^p_i, P^O`. -/
def DeltaP : ℕ → ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)
  | 0, _, enc => P enc
  | k + 1, _, enc => ⋃ O ∈ SigmaP k encBits, PWithOracle O enc

/-- `Δ^p_1 = P`. -/
theorem DeltaP_one_eq_P {α : Type} (enc : α ↪ List Bool) : DeltaP 1 enc = P enc := by
  ext L
  simp only [DeltaP, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨O, hO, hL⟩
    rw [SigmaP_zero] at hO
    rwa [PWithOracle_eq_P hO enc] at hL
  · intro hL
    exact ⟨∅, SigmaP_zero ▸ empty_mem_P_bits, P_subset_PWithOracle ∅ enc hL⟩

/-- For every `i : ℕ`, `Δ^p_{i+1} = P^{canonicalSigmaPOracle i}`. -/
theorem DeltaP_succ_eq_PWithOracle_canonical (i : ℕ) {α : Type} (enc : α ↪ List Bool) :
    DeltaP (i + 1) enc = PWithOracle (canonicalSigmaPOracle i) enc := by
  cases i with
  | zero =>
    rw [DeltaP_one_eq_P, canonicalSigmaPOracle, PWithOracle_eq_P empty_mem_P_bits enc]
  | succ k =>
    exact iUnion_PWithOracle_eq_PWithOracle_SigmaSAT (Nat.succ_pos k) enc

/-- For every `i : ℕ`, `Σ^p_{i+1} = NP^{canonicalSigmaPOracle i}`. -/
theorem SigmaP_succ_eq_NPWithOracle_canonical (i : ℕ) {α : Type} (enc : α ↪ List Bool) :
    SigmaP (i + 1) enc = NPWithOracle (canonicalSigmaPOracle i) enc := by
  cases i with
  | zero =>
    rw [SigmaP_one, canonicalSigmaPOracle, NPWithOracle_eq_NP empty_mem_P_bits enc]
  | succ k =>
    exact SigmaP_succ_eq_NPWithOracle_SigmaSAT (Nat.succ_pos k) enc

/-- Verifier characterization of `Σ^p_{i+1}` relative to `canonicalSigmaPOracle i`. -/
theorem mem_SigmaP_succ_iff_exists_verifier (i : ℕ) (L : Set (List Bool)) :
    L ∈ SigmaP (i + 1) encBits ↔
      ∃ (pL : Polynomial ℕ) (V : List Bool × List Bool → Bool),
        ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
          (encPair encBits encBits) encBool ∧
        ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true := by
  rw [SigmaP_succ_eq_NPWithOracle_canonical]
  rfl

/-- Non-uniform advice class `Δ^p_i/poly`: languages decided in `Δ^p_i` with polynomial-size
advice depending only on input length. -/
def DeltaPPoly (i : ℕ) : Set (Set (List Bool)) :=
  {L | ∃ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) ∧
    ∃ A ∈ DeltaP i (encPair encBits encBits), ∀ x, x ∈ L ↔ (advice x.length, x) ∈ A}

/-- `Δ^p_1/poly = P/poly`. -/
theorem DeltaPPoly_one_eq_PPoly :
    DeltaPPoly 1 = (Cslib.Circuits.Boolean.PPoly : Set (Set (List Bool))) := by
  rw [Cslib.Circuits.Boolean.PPoly_eq_PAdvice]
  ext L
  simp only [DeltaPPoly, DeltaP_one_eq_P, Cslib.Circuits.Boolean.PAdvice, Set.mem_ofPred_eq]
  rfl

/-- Membership in `Δ^p_{i+1}/poly` via a Boolean decider in `FP^{canonicalSigmaPOracle i}`. -/
theorem mem_DeltaPPoly_succ_of_decider {i : ℕ} {L : Set (List Bool)}
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (advice n).length))
    (dec : List Bool × List Bool → Bool)
    (hdec : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) dec
      (encPair encBits encBits) encBool)
    (hL : ∀ x, x ∈ L ↔ dec (advice x.length, x) = true) :
    L ∈ DeltaPPoly (i + 1) := by
  refine ⟨advice, hadv, {p | dec p = true}, ?_, hL⟩
  rw [DeltaP_succ_eq_PWithOracle_canonical]
  exact ⟨dec, hdec, fun _ => Iff.rfl⟩

/-! ### Compositional combinators for `ComputableInPolyTimeWithOracle` -/

section OracleCombinators

variable {α β γ σ τ : Type} {A : Set (List Bool)}
  {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {encS : σ ↪ List Bool} {encT : τ ↪ List Bool}

/-- Sequential composition with captured input for oracle polynomial-time functions. -/
theorem oracle_bind_with {f : α → β} {g : α → β → γ}
    (hf : ComputableInPolyTimeWithOracle A f encA encB)
    (hg : ComputableInPolyTimeWithOracle A (fun p : α × β => g p.1 p.2)
      (encPair encA encB) encC) :
    ComputableInPolyTimeWithOracle A (fun a => g a (f a)) encA encC := by
  obtain ⟨pf, hpf, hf_eq⟩ := hf
  obtain ⟨pg, hpg, hg_eq⟩ := hg
  refine ⟨fun a => pf a >>= fun b => pg (a, b), ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_bind] using hpf.bind_with hpg
  · simp only [OracleComp.interpret_bind, hf_eq, hg_eq]
    rfl

/-- Composition of two oracle polynomial-time functions. -/
theorem oracle_comp {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTimeWithOracle A f encB encC)
    (hg : ComputableInPolyTimeWithOracle A g encA encB) :
    ComputableInPolyTimeWithOracle A (fun a => f (g a)) encA encC :=
  oracle_bind_with hg (hf.preprocess (ComputableInPolyTime.snd encA encB))

/-- Branching on an oracle-computed Boolean guard. -/
theorem oracle_cond {c : α → Bool} {t e : α → β}
    (hc : ComputableInPolyTimeWithOracle A c encA encBool)
    (ht : ComputableInPolyTimeWithOracle A t encA encB)
    (he : ComputableInPolyTimeWithOracle A e encA encB) :
    ComputableInPolyTimeWithOracle A (fun a => if c a then t a else e a) encA encB := by
  obtain ⟨pc, hpc, hc_eq⟩ := hc
  obtain ⟨pt, hpt, ht_eq⟩ := ht
  obtain ⟨pe, hpe, he_eq⟩ := he
  refine ⟨fun a => pc a >>= fun b => if b then pt a else pe a, ?_, fun a => ?_⟩
  · have hbr : IsOraclePPTOn (encPair encA encBool) encB
        (fun p : α × Bool => if p.2 then OracleComp.interpret ProbOracleComp.query (pt p.1)
          else OracleComp.interpret ProbOracleComp.query (pe p.1)) :=
      IsOraclePPTOn.cond (ComputableInPolyTime.snd encA encBool)
        (hpt.preprocess (ComputableInPolyTime.fst encA encBool))
        (hpe.preprocess (ComputableInPolyTime.fst encA encBool))
    have hbind := hpc.bind_with (second := fun a b =>
      if b then OracleComp.interpret ProbOracleComp.query (pt a)
      else OracleComp.interpret ProbOracleComp.query (pe a)) hbr
    convert hbind using 1
    funext a
    rw [OracleComp.interpret_bind]
    congr 1; funext b; cases b <;> rfl
  · rw [OracleComp.interpret_bind, hc_eq]
    change OracleComp.interpret (m := Id) (languageOracle A) (if c a then pt a else pe a) =
      if c a then t a else e a
    cases hc' : c a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact he_eq a
    · simp only [↓reduceIte]; exact ht_eq a

/-- Branching on an oracle-decided proposition. -/
theorem oracle_ite {P : α → Prop} [∀ a, Decidable (P a)] {t e : α → β}
    (hP : ComputableInPolyTimeWithOracle A (fun a => decide (P a)) encA encBool)
    (ht : ComputableInPolyTimeWithOracle A t encA encB)
    (he : ComputableInPolyTimeWithOracle A e encA encB) :
    ComputableInPolyTimeWithOracle A (fun a => if P a then t a else e a) encA encB := by
  have h := oracle_cond hP ht he
  convert h using 1
  funext a
  by_cases ha : P a <;> simp [ha]

/-- Deterministic iteration of a state transition function. -/
def iterFun (n : ℕ) (step : σ → σ) (init : σ) : σ :=
  match n with
  | 0 => init
  | k + 1 => step (iterFun k step init)

theorem iterFun_zero (step : σ → σ) (init : σ) : iterFun 0 step init = init := by rfl

theorem iterFun_succ (n : ℕ) (step : σ → σ) (init : σ) :
    iterFun (n + 1) step init = step (iterFun n step init) := by rfl

private theorem interpret_iterate_id (n : ℕ) (step : σ → WordQueryComp Unit σ)
    (stepFn : σ → σ)
    (hstep : ∀ s, OracleComp.interpret (m := Id) (languageOracle A) (step s) = stepFn s)
    (init : σ) :
    OracleComp.interpret (m := Id) (languageOracle A) (OracleComp.iterate n step init) =
      iterFun n stepFn init := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, ih]
    exact hstep (iterFun k stepFn init)

/-- Bounded iteration of an oracle step formed as deterministic post-processing `combine` of an
oracle computation `inner`, where `combine` unconditionally obeys a polynomial per-step growth
bound regardless of the oracle reply. -/
theorem oracle_iterateWith_of_combine_bound
    {count : α → ℕ} {initial : α → σ}
    {inner : α → σ → τ} {combine : α → σ → τ → σ}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hinit : ComputableInPolyTime initial encA encS)
    (hinner : ComputableInPolyTimeWithOracle A (fun p : α × σ => inner p.1 p.2)
      (encPair encA encS) encT)
    (hcomb : ComputableInPolyTime (fun q : (α × σ) × τ => combine q.1.1 q.1.2 q.2)
      (encPair (encPair encA encS) encT) encS)
    {growth : α → ℕ} (hpoly : PolyBounded (fun a => (encA a).length) growth)
    (hgrowth : ∀ a s r, (encS (combine a s r)).length ≤ (encS s).length + growth a) :
    ComputableInPolyTimeWithOracle A
      (fun a => iterFun (count a) (fun s => combine a s (inner a s)) (initial a)) encA encS := by
  obtain ⟨pin, hpin, hin_eq⟩ := hinner
  let stepProg : α → σ → WordQueryComp Unit σ :=
    fun a s => (fun r => combine a s r) <$> pin (a, s)
  have hstepPPT : IsOraclePPTOn (encPair encA encS) encS
      (fun p => OracleComp.interpret ProbOracleComp.query (stepProg p.1 p.2)) := by
    simpa only [stepProg, OracleComp.interpret_map] using hpin.map_with hcomb
  have hstepGrowth : ∀ a s,
      ∀ next ∈ OracleComp.support
        (OracleComp.interpret ProbOracleComp.query (stepProg a s)),
      (encS next).length ≤ (encS s).length + growth a := by
    intro a s next hnext
    simp only [stepProg, OracleComp.interpret_map, OracleComp.support,
      OracleComp.supportWith_map, Set.mem_image] at hnext
    obtain ⟨r, -, rfl⟩ := hnext
    exact hgrowth a s r
  have hiterPPT : IsOraclePPTOn encA encS
      (fun a => OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate (count a) (stepProg a) (initial a))) := by
    simpa only [OracleComp.interpret_iterate] using
      IsOraclePPTOn.iterateWith_of_bounded_growth hcount hinit hstepPPT hpoly hstepGrowth
  refine ⟨fun a => OracleComp.iterate (count a) (stepProg a) (initial a), hiterPPT, fun a => ?_⟩
  exact interpret_iterate_id (A := A) (count a) (stepProg a) (fun s => combine a s (inner a s))
    (fun s => by
      dsimp only [stepProg]
      rw [OracleComp.interpret_map, hin_eq]
      rfl)
    (initial a)

/-- Existential Boolean scan over `0, …, count a - 1` for an oracle predicate. -/
theorem oracle_anyRange {count : α → ℕ} {pred : α → ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hpred : ComputableInPolyTimeWithOracle A (fun p : α × ℕ => pred p.1 p.2)
      (encPair encA encUnary) encBool) :
    ComputableInPolyTimeWithOracle A
      (fun a => (List.range (count a)).any (pred a)) encA encBool := by
  have hinner : ComputableInPolyTimeWithOracle A
      (fun p : α × (ℕ × Bool) => pred p.1 p.2.1)
      (encPair encA (encPair encUnary encBool)) encBool :=
    hpred.preprocess
      ((ComputableInPolyTime.fst encA (encPair encUnary encBool)).prod
        ((ComputableInPolyTime.fst encUnary encBool).comp
          (ComputableInPolyTime.snd encA (encPair encUnary encBool))))
  have hcomb : ComputableInPolyTime
      (fun q : (α × (ℕ × Bool)) × Bool => (q.1.2.1 + 1, q.1.2.2 || q.2))
      (encPair (encPair encA (encPair encUnary encBool)) encBool)
      (encPair encUnary encBool) := by
    have hst := (ComputableInPolyTime.fst (encPair encA (encPair encUnary encBool)) encBool).snd'
    have hidx := hst.fst'
    have hacc := hst.snd'
    have hbit := ComputableInPolyTime.snd (encPair encA (encPair encUnary encBool)) encBool
    exact (ComputableInPolyTime.unary_add.comp (hidx.prod (.const 1))).prod
      (ComputableInPolyTime.bool_or' hacc hbit)
  have hiter := oracle_iterateWith_of_combine_bound
    (encS := encPair encUnary encBool) (encT := encBool)
    (initial := fun _ => (0, false))
    (inner := fun a (s : ℕ × Bool) => pred a s.1)
    (combine := fun _ (s : ℕ × Bool) (b : Bool) => (s.1 + 1, s.2 || b))
    hcount (.const (0, false)) hinner hcomb (growth := fun _ => 2) (.const 2)
    (fun a s b => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton]
      omega)
  have hres := hiter.map (ComputableInPolyTime.snd encUnary encBool)
  have heq : ∀ a n,
      iterFun n (fun s : ℕ × Bool => (s.1 + 1, s.2 || pred a s.1)) (0, false) =
        (n, (List.range n).any (pred a)) := by
    intro a n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterFun_succ, ih, List.range_succ, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false]
  convert hres using 1
  funext a
  simp only [heq]

/-- Universal Boolean scan over `0, …, count a - 1` for an oracle predicate. -/
theorem oracle_allRange {count : α → ℕ} {pred : α → ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hpred : ComputableInPolyTimeWithOracle A (fun p : α × ℕ => pred p.1 p.2)
      (encPair encA encUnary) encBool) :
    ComputableInPolyTimeWithOracle A
      (fun a => (List.range (count a)).all (pred a)) encA encBool := by
  have hnot : ComputableInPolyTimeWithOracle A (fun p : α × ℕ => !pred p.1 p.2)
      (encPair encA encUnary) encBool :=
    hpred.map ComputableInPolyTime.bool_not
  have h := (oracle_anyRange (pred := fun a i => !pred a i) hcount hnot).map
    ComputableInPolyTime.bool_not
  convert h using 1
  funext a
  rw [List.all_eq_not_any_not]

/-- Find the least index `i < count a` with `pred a i = true`, or return `count a` if none
exists. -/
def findFirstNat (n : ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range n).find? p).getD n

theorem findFirstNat_zero (p : ℕ → Bool) : findFirstNat 0 p = 0 := by rfl

theorem findFirstNat_succ (n : ℕ) (p : ℕ → Bool) :
    findFirstNat (n + 1) p =
      if findFirstNat n p < n then findFirstNat n p
      else if p n then n else n + 1 := by
  unfold findFirstNat
  rw [List.range_succ, List.find?_append]
  cases h : (List.range n).find? p with
  | none =>
    simp only [Option.getD_none, lt_self_iff_false, ↓reduceIte, Option.none_or]
    cases hp : p n <;> simp [hp]
  | some k =>
    have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp [hk]

theorem findFirstNat_le (n : ℕ) (p : ℕ → Bool) : findFirstNat n p ≤ n := by
  unfold findFirstNat
  cases h : (List.range n).find? p with
  | none => simp
  | some k =>
    exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

theorem findFirstNat_lt_iff {n : ℕ} {p : ℕ → Bool} :
    findFirstNat n p < n ↔ ∃ i < n, p i = true := by
  unfold findFirstNat
  cases h : (List.range n).find? p with
  | none =>
    simp only [Option.getD_none, lt_self_iff_false, false_iff, not_exists, not_and]
    intro i hi hpi
    exact (List.find?_eq_none.mp h i (List.mem_range.mpr hi)) hpi
  | some k =>
    have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hpk : p k = true := List.find?_some h
    simp only [Option.getD_some, hk, true_iff]
    exact ⟨k, hk, hpk⟩

theorem findFirstNat_spec {n : ℕ} {p : ℕ → Bool} (h : findFirstNat n p < n) :
    p (findFirstNat n p) = true := by
  unfold findFirstNat at h ⊢
  cases hf : (List.range n).find? p with
  | none => simp [hf] at h
  | some k =>
    simp only [Option.getD_some]
    exact List.find?_some hf

theorem findFirstNat_min {n : ℕ} {p : ℕ → Bool} {j : ℕ}
    (hj : j < findFirstNat n p) : p j = false := by
  unfold findFirstNat at hj
  cases hf : (List.range n).find? p with
  | none =>
    rw [hf, Option.getD_none] at hj
    cases h : p j
    · rfl
    · exfalso; exact List.find?_eq_none.mp hf j (List.mem_range.mpr hj) h
  | some k =>
    rw [hf, Option.getD_some] at hj
    have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    cases h : p j
    · rfl
    · exfalso
      have hidx := List.find?_eq_some_iff_getElem.mp hf
      obtain ⟨_, idx, hidx_lt, hk_eq, hmin⟩ := hidx
      rw [List.length_range] at hidx_lt
      rw [List.getElem_range] at hk_eq
      subst hk_eq
      have hfalse := hmin j hj
      rw [List.getElem_range, h] at hfalse
      cases hfalse

/-- `findFirstNat` is computable in polynomial time relative to `A` when the predicate is. -/
theorem oracle_findFirstRange {count : α → ℕ} {pred : α → ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hpred : ComputableInPolyTimeWithOracle A (fun p : α × ℕ => pred p.1 p.2)
      (encPair encA encUnary) encBool) :
    ComputableInPolyTimeWithOracle A
      (fun a => findFirstNat (count a) (pred a)) encA encUnary := by
  have hinner : ComputableInPolyTimeWithOracle A
      (fun p : α × (ℕ × ℕ) => pred p.1 p.2.1)
      (encPair encA (encPair encUnary encUnary)) encBool :=
    hpred.preprocess
      ((ComputableInPolyTime.fst encA (encPair encUnary encUnary)).prod
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.snd encA (encPair encUnary encUnary))))
  let comb : α → (ℕ × ℕ) → Bool → (ℕ × ℕ) := fun _ s b =>
    (s.1 + 1, if s.2 < s.1 then s.2 else if b then s.1 else s.1 + 1)
  have hcomb : ComputableInPolyTime (fun q : (α × (ℕ × ℕ)) × Bool => comb q.1.1 q.1.2 q.2)
      (encPair (encPair encA (encPair encUnary encUnary)) encBool)
      (encPair encUnary encUnary) := by
    have hst := (ComputableInPolyTime.fst (encPair encA (encPair encUnary encUnary)) encBool).snd'
    have hidx := hst.fst'
    have hans := hst.snd'
    have hbit := ComputableInPolyTime.snd (encPair encA (encPair encUnary encUnary)) encBool
    have hidx1 : ComputableInPolyTime (fun q : (α × (ℕ × ℕ)) × Bool => q.1.2.1 + 1)
        (encPair (encPair encA (encPair encUnary encUnary)) encBool) encUnary :=
      ComputableInPolyTime.unary_add.comp (hidx.prod (.const 1))
    have hlt : ComputableInPolyTime (fun q : (α × (ℕ × ℕ)) × Bool => decide (q.1.2.2 < q.1.2.1))
        (encPair (encPair encA (encPair encUnary encUnary)) encBool) encBool :=
      ComputableInPolyTime.unary_lt.comp (hans.prod hidx)
    have hinnerIte : ComputableInPolyTime
        (fun q : (α × (ℕ × ℕ)) × Bool => if q.2 then q.1.2.1 else q.1.2.1 + 1)
        (encPair (encPair encA (encPair encUnary encUnary)) encBool) encUnary :=
      ComputableInPolyTime.ite' hbit hidx hidx1
    have hnewAns : ComputableInPolyTime
        (fun q : (α × (ℕ × ℕ)) × Bool =>
          if decide (q.1.2.2 < q.1.2.1) then q.1.2.2 else if q.2 then q.1.2.1 else q.1.2.1 + 1)
        (encPair (encPair encA (encPair encUnary encUnary)) encBool) encUnary :=
      ComputableInPolyTime.ite' hlt hans hinnerIte
    convert hidx1.prod hnewAns using 1
    funext q
    simp [comb]
  have hiter := oracle_iterateWith_of_combine_bound
    (encS := encPair encUnary encUnary) (encT := encBool)
    (initial := fun _ => (0, 0))
    (inner := fun a (s : ℕ × ℕ) => pred a s.1)
    (combine := comb)
    hcount (.const (0, 0)) hinner hcomb (growth := fun _ => 3) (.const 3)
    (fun _ s b => by
      simp only [comb, length_encPair, encUnary_apply, List.length_replicate]
      split_ifs <;> omega)
  have hres := hiter.map (ComputableInPolyTime.snd encUnary encUnary)
  have heq : ∀ a n,
      iterFun n (fun s : ℕ × ℕ => comb a s (pred a s.1)) (0, 0) =
        (n, findFirstNat n (pred a)) := by
    intro a n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterFun_succ, ih, findFirstNat_succ]
  convert hres using 1
  funext a
  simp only [heq]

/-- Map a bounded-output oracle computation over `0, …, count a - 1`. -/
theorem oracle_mapRange {count : α → ℕ} {inner : α → ℕ → τ} {post : α → ℕ → τ → β}
    (hcount : ComputableInPolyTime count encA encUnary)
    (hinner : ComputableInPolyTimeWithOracle A (fun p : α × ℕ => inner p.1 p.2)
      (encPair encA encUnary) encT)
    (hpost : ComputableInPolyTime (fun q : (α × ℕ) × τ => post q.1.1 q.1.2 q.2)
      (encPair (encPair encA encUnary) encT) encB)
    {itemBound : α → ℕ} (hpoly : PolyBounded (fun a => (encA a).length) itemBound)
    (hbound : ∀ a i r, (encB (post a i r)).length ≤ itemBound a) :
    ComputableInPolyTimeWithOracle A
      (fun a => (List.range (count a)).map (fun i => post a i (inner a i)))
      encA (encList encB) := by
  have hinner' : ComputableInPolyTimeWithOracle A
      (fun p : α × (ℕ × List β) => inner p.1 p.2.1)
      (encPair encA (encPair encUnary (encList encB))) encT :=
    hinner.preprocess
      ((ComputableInPolyTime.fst encA (encPair encUnary (encList encB))).prod
        ((ComputableInPolyTime.fst encUnary (encList encB)).comp
          (ComputableInPolyTime.snd encA (encPair encUnary (encList encB)))))
  let comb : α → (ℕ × List β) → τ → (ℕ × List β) := fun a s r =>
    (s.1 + 1, s.2 ++ [post a s.1 r])
  have hcomb : ComputableInPolyTime
      (fun q : (α × (ℕ × List β)) × τ => comb q.1.1 q.1.2 q.2)
      (encPair (encPair encA (encPair encUnary (encList encB))) encT)
      (encPair encUnary (encList encB)) := by
    have hq1 := ComputableInPolyTime.fst (encPair encA (encPair encUnary (encList encB))) encT
    have ha := hq1.fst'
    have hst := hq1.snd'
    have hidx := hst.fst'
    have hacc := hst.snd'
    have hr := ComputableInPolyTime.snd (encPair encA (encPair encUnary (encList encB))) encT
    have hidx1 : ComputableInPolyTime
        (fun q : (α × (ℕ × List β)) × τ => q.1.2.1 + 1)
        (encPair (encPair encA (encPair encUnary (encList encB))) encT) encUnary :=
      ComputableInPolyTime.unary_add.comp (hidx.prod (.const 1))
    have hitem : ComputableInPolyTime
        (fun q : (α × (ℕ × List β)) × τ => post q.1.1 q.1.2.1 q.2)
        (encPair (encPair encA (encPair encUnary (encList encB))) encT) encB :=
      hpost.comp ((ha.prod hidx).prod hr)
    have hsing : ComputableInPolyTime
        (fun q : (α × (ℕ × List β)) × τ => [post q.1.1 q.1.2.1 q.2])
        (encPair (encPair encA (encPair encUnary (encList encB))) encT) (encList encB) :=
      (ComputableInPolyTime.cons encB).comp (hitem.prod (.const []))
    have happ : ComputableInPolyTime
        (fun q : (α × (ℕ × List β)) × τ => q.1.2.2 ++ [post q.1.1 q.1.2.1 q.2])
        (encPair (encPair encA (encPair encUnary (encList encB))) encT) (encList encB) :=
      (ComputableInPolyTime.listAppend encB).comp (hacc.prod hsing)
    exact hidx1.prod happ
  have hgrowthPoly : PolyBounded (fun a => (encA a).length) (fun a => 2 * itemBound a + 3) :=
    ((PolyBounded.const 2).mul hpoly).add (.const 3)
  have hiter := oracle_iterateWith_of_combine_bound
    (encS := encPair encUnary (encList encB)) (encT := encT)
    (initial := fun _ => (0, []))
    (inner := fun a (s : ℕ × List β) => inner a s.1)
    (combine := comb)
    hcount (.const (0, [])) hinner' hcomb hgrowthPoly
    (fun a s r => by
      simp only [comb, length_encPair, encUnary_apply, List.length_replicate,
        encList_append, encList_cons, encList_nil, List.length_append, List.append_nil,
        length_frame]
      have hb := hbound a s.1 r
      omega)
  have hres := hiter.map (ComputableInPolyTime.snd encUnary (encList encB))
  have heq : ∀ a n,
      iterFun n (fun s : ℕ × List β => comb a s (inner a s.1)) (0, []) =
        (n, (List.range n).map (fun i => post a i (inner a i))) := by
    intro a n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iterFun_succ, ih, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  convert hres using 1
  funext a
  simp only [heq]

end OracleCombinators

/-! ### Elementary polynomial-time unary division and strict order on bit strings -/

/-- Unary integer division is computable in polynomial time. -/
theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encUnary := by
  have heq : ∀ m k : ℕ,
      m / k = if k = 0 then 0 else (List.range m).countP (fun i => decide ((i + 1) * k ≤ m)) := by
    intro m k
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hcount : ∀ n : ℕ,
          (List.range n).countP (fun i => decide ((i + 1) * k ≤ m)) = min n (m / k) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
          have hpos : 0 < k := Nat.pos_of_ne_zero hk
          have hiff : (n + 1) * k ≤ m ↔ n + 1 ≤ m / k := (Nat.le_div_iff_mul_le hpos).symm
          by_cases h : (n + 1) * k ≤ m
          · have h' : n + 1 ≤ m / k := hiff.mp h
            simp only [h, decide_true, ↓reduceIte, Nat.zero_add]
            omega
          · have h' : ¬ (n + 1 ≤ m / k) := fun hle => h (hiff.mpr hle)
            simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
      rw [hcount m]
      exact (Nat.min_eq_right (Nat.div_le_self m k)).symm
  have hcountPT : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).countP (fun i => decide ((i + 1) * p.2 ≤ p.1)))
      (encPair encUnary encUnary) encUnary := by
    refine ComputableInPolyTime.countPWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
    have hm := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
    have hk := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).snd'
    have hi := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hi1 := ComputableInPolyTime.unary_add.comp (hi.prod (.const 1))
    have hmul := ComputableInPolyTime.unary_mul.comp (hi1.prod hk)
    exact ComputableInPolyTime.unary_le.comp (hmul.prod hm)
  have hzero : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encUnary encUnary) (.const 0)
  have h := ComputableInPolyTime.ite' hzero (.const 0) hcountPT
  convert h using 1
  funext p
  rw [heq p.1 p.2]
  by_cases h0 : p.2 = 0 <;> simp [h0]

/-- Shortlex strict linear order on bit strings: shorter strings come first, and equal-length
strings are compared lexicographically (`false < true`). -/
def lexLt (u v : List Bool) : Bool :=
  if u.length < v.length then true
  else if v.length < u.length then false
  else
    let idx := findFirstNat u.length (fun i => u.getD i false != v.getD i false)
    decide (idx < u.length) && !(u.getD idx false) && v.getD idx false

theorem lexLt_irrefl (u : List Bool) : lexLt u u = false := by
  unfold lexLt
  simp only [lt_self_iff_false, ↓reduceIte]
  have h : findFirstNat u.length (fun i => u.getD i false != u.getD i false) = u.length := by
    apply Nat.le_antisymm (findFirstNat_le _ _)
    by_contra hlt
    push Not at hlt
    have hs := findFirstNat_spec hlt
    simp at hs
  simp only [h, lt_self_iff_false, decide_false, Bool.false_and]

theorem lexLt_asym {u v : List Bool} (h : lexLt u v = true) : lexLt v u = false := by
  unfold lexLt at h ⊢
  by_cases h1 : u.length < v.length
  · have h2 : ¬ v.length < u.length := by omega
    simp [h1, h2]
  · by_cases h2 : v.length < u.length
    · simp [h1, h2] at h
    · have hlen : u.length = v.length := by omega
      simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
      have hsame : findFirstNat v.length (fun i => v.getD i false != u.getD i false) =
          findFirstNat u.length (fun i => u.getD i false != v.getD i false) := by
        rw [← hlen]
        congr 1; funext i
        cases u.getD i false <;> cases v.getD i false <;> rfl
      rw [hsame, ← hlen, h.1.2, h.2]
      simp

theorem lexLt_total {u v : List Bool} (hne : u ≠ v) :
    lexLt u v = true ∨ lexLt v u = true := by
  unfold lexLt
  by_cases h1 : u.length < v.length
  · exact Or.inl (by simp [h1])
  · by_cases h2 : v.length < u.length
    · exact Or.inr (by simp [h2])
    · have hlen : u.length = v.length := by omega
      have hex : ∃ i < u.length, (u.getD i false != v.getD i false) = true := by
        by_contra hall
        push Not at hall
        apply hne
        apply List.ext_getElem hlen
        intro i hi1 hi2
        have hf := hall i hi1
        rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hf
        cases hu : u[i] <;> cases hv : v[i] <;> simp_all
      set idx := findFirstNat u.length (fun i => u.getD i false != v.getD i false)
      have hlt : idx < u.length := findFirstNat_lt_iff.mpr hex
      have hdiff : (u.getD idx false != v.getD idx false) = true := findFirstNat_spec hlt
      have hsame : findFirstNat v.length (fun i => v.getD i false != u.getD i false) = idx := by
        rw [← hlen]
        congr 1; funext i
        cases u.getD i false <;> cases v.getD i false <;> rfl
      cases hu : u.getD idx false <;> cases hv : v.getD idx false
      · rw [hu, hv] at hdiff; cases hdiff
      · left; simp only [h1, h2, ↓reduceIte]; rw [hu, hv]; simp [hlt]
      · right; simp only [h1, h2, ↓reduceIte]; rw [hsame, ← hlen, hu, hv]; simp [hlt]
      · rw [hu, hv] at hdiff; cases hdiff

theorem lexLt_trans {u v w : List Bool} (huv : lexLt u v = true) (hvw : lexLt v w = true) :
    lexLt u w = true := by
  unfold lexLt at huv hvw ⊢
  by_cases h1 : u.length < v.length
  · by_cases h2 : v.length < w.length
    · have : u.length < w.length := by omega
      simp [this]
    · by_cases h3 : w.length < v.length
      · simp [h2, h3] at hvw
      · have : u.length < w.length := by omega
        simp [this]
  · by_cases h2 : v.length < u.length
    · simp [h1, h2] at huv
    · have hlen1 : u.length = v.length := by omega
      by_cases h3 : v.length < w.length
      · have : u.length < w.length := by omega
        simp [this]
      · by_cases h4 : w.length < v.length
        · simp [h3, h4] at hvw
        · have hlen2 : v.length = w.length := by omega
          have hlen3 : u.length = w.length := hlen1.trans hlen2
          simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at huv
          simp only [h3, h4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hvw
          simp only [show ¬ u.length < w.length by omega, show ¬ w.length < u.length by omega,
            ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          set i₁ := findFirstNat u.length (fun i => u.getD i false != v.getD i false)
          set i₂ := findFirstNat v.length (fun i => v.getD i false != w.getD i false)
          set m := min i₁ i₂
          have hm_lt : m < u.length := lt_of_le_of_lt (min_le_left _ _) huv.1.1
          have hmin : ∀ j < m, (u.getD j false != w.getD j false) = false := by
            intro j hj
            have hj1 : (u.getD j false != v.getD j false) = false :=
              findFirstNat_min (lt_of_lt_of_le hj (min_le_left _ _))
            have hj2 : (v.getD j false != w.getD j false) = false :=
              findFirstNat_min (lt_of_lt_of_le hj (min_le_right _ _))
            cases hu : u.getD j false <;> cases hv : v.getD j false <;>
              cases hw : w.getD j false <;> simp_all
          have hm_eq : u.getD m false = false ∧ w.getD m false = true := by
            rcases le_total i₁ i₂ with hle | hle
            · have hm1 : m = i₁ := min_eq_left hle
              rw [hm1]
              refine ⟨huv.1.2, ?_⟩
              rcases lt_or_eq_of_le hle with hlt | heq
              · have hvw_eq := findFirstNat_min hlt
                rw [huv.2] at hvw_eq
                cases hw : w.getD i₁ false <;> simp_all
              · rw [heq]; exact hvw.2
            · have hm2 : m = i₂ := min_eq_right hle
              rw [hm2]
              refine ⟨?_, hvw.2⟩
              rcases lt_or_eq_of_le hle with hlt | heq
              · have huv_eq := findFirstNat_min hlt
                rw [hvw.1.2] at huv_eq
                cases hu : u.getD i₂ false <;> simp_all
              · rw [heq]; exact huv.1.2
          have hm_diff : (u.getD m false != w.getD m false) = true := by
            rw [hm_eq.1, hm_eq.2]; rfl
          have hidx_eq : findFirstNat u.length (fun i => u.getD i false != w.getD i false) = m := by
            apply Nat.le_antisymm
            · by_contra hgt
              push Not at hgt
              have hfalse := findFirstNat_min hgt
              rw [hm_diff] at hfalse
              cases hfalse
            · by_contra hlt
              push Not at hlt
              have htrue := findFirstNat_spec (lt_trans hlt hm_lt)
              have hfalse := hmin _ hlt
              rw [htrue] at hfalse
              cases hfalse
          rw [hidx_eq]
          exact ⟨⟨hm_lt, hm_eq.1⟩, hm_eq.2⟩

/-- `lexLt` is computable in polynomial time. -/
theorem computableInPolyTime_lexLt :
    ComputableInPolyTime (fun p : List Bool × List Bool => lexLt p.1 p.2)
      (encPair encBits encBits) encBool := by
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hl1 := ComputableInPolyTime.length_bits.comp h1
  have hl2 := ComputableInPolyTime.length_bits.comp h2
  have hlt1 := ComputableInPolyTime.unary_lt.comp (hl1.prod hl2)
  have hlt2 := ComputableInPolyTime.unary_lt.comp (hl2.prod hl1)
  have hdiff : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        q.1.1.getD q.2 false != q.1.2.getD q.2 false)
      (encPair (encPair encBits encBits) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
    exact ComputableInPolyTime.bne
      (ComputableInPolyTime.bitsGetDWithInput hq1.fst' hq2 false)
      (ComputableInPolyTime.bitsGetDWithInput hq1.snd' hq2 false)
  have hidx_o := oracle_findFirstRange (A := ∅)
    (pred := fun p i => p.1.getD i false != p.2.getD i false) hl1
    (hdiff.computableInPolyTimeWithOracle ∅)
  have hidx : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        findFirstNat p.1.length (fun i => p.1.getD i false != p.2.getD i false))
      (encPair encBits encBits) encUnary :=
    hidx_o.computableInPolyTime empty_mem_P_bits
  have hidxLt := ComputableInPolyTime.unary_lt.comp (hidx.prod hl1)
  have hu := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput h1 hidx false)
  have hv := ComputableInPolyTime.bitsGetDWithInput h2 hidx false
  have hbody : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let idx := findFirstNat p.1.length (fun i => p.1.getD i false != p.2.getD i false)
        decide (idx < p.1.length) && !(p.1.getD idx false) && p.2.getD idx false)
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hidxLt.prod hu)).prod hv)
  have hall := ComputableInPolyTime.ite' hlt1 (.const true)
    (ComputableInPolyTime.ite' hlt2 (.const false) hbody)
  convert hall using 1
  funext p
  unfold lexLt
  by_cases c1 : p.1.length < p.2.length
  · simp [c1]
  · by_cases c2 : p.2.length < p.1.length <;> simp [c1, c2]

end Papers.arxiv_2602_19934
