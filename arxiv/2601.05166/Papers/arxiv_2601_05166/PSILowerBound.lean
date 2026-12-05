module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import Papers.arxiv_2601_05166.PermPatterns
public import Papers.arxiv_2601_05166.PSICorrectness
import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ETH Lower Bound for Balanced `Partitioned Subgraph Isomorphism` (`PSI`)

Proves the polynomial-time certificate for `satToPSIOfBound`, the padded exponential-time bound
for `satToPSI`, and our self-contained proof (on standard Lean axioms) of the Marx (2010) /
Bringmann–Marx (2016) `f(k) * n^(o(k / log k))` ETH lower bound for balanced `PSI` (`|E_G| = k`).

The master transfer theorem `DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp` accepts any
decider on balanced `PSI` instances running in time `O(f(k) * ((|enc x| + 1)^E + (n + 2)^(g k)))`
for a fixed exponent `E : ℕ` independent of `k` and `g` satisfying `IsLittleOOverLog g`. This
directly powers all four fine-grained hardness theorems in `LeftPPM.lean` and
`Inapproximability.lean` (Theorems 3.1, 3.2, 4.1, and 1.1 of `arXiv:2601.05166`).

## Main results

* `computableInPolyTime_satToPSIOfBound`: polynomial-time computability of `satToPSIOfBound`.
* `exists_computableInO_satToPSI`: universal `2 ^ O(B) * poly` time and space bound for `satToPSI`.
* `DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp`: master unconditional ETH transfer
  from balanced `PSI` deciders with FPT + subexponential `n^(o(k / log k))` runtime.
* `DecidableInSubexpTime.threeSAT_of_PSI_subexp`, `ETH.not_decidableInTimeO_PSI`: standard
  `f(k) * n^(o(k / log k))` lower bound for `PSI`.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Modular polynomial-time certificates for `satToPSIOfBound` -/

private theorem computableInPolyTime_listGetD_dyn' {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encA := by
  have h := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.getElem? hl hidx) hd
  simpa only [List.getD_eq_getElem?_getD] using h

private theorem computableInPolyTime_pow2Cap :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow2Cap p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ => min q.1 (2 * q.2))
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_min' (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.snd _ _)))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 1) encP encUnary :=
    ComputableInPolyTime.unary_min' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have hbound : ∀ (r v : ℕ) (i : ℕ), v ≤ r → (fun x => min r (2 * x))^[i] v ≤ r := by
    intro r v i hv
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact min_le_left _ _
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encP) (encPar := encUnary) (encState := encUnary)
    (par := Prod.snd) (count := Prod.fst) (init := fun p : ℕ × ℕ => min p.2 1)
    (step := fun r v => min r (2 * v))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) hinit hstep
    (bound := fun p => (encP p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by simp)
    (fun p i _ => by
      have hle : (fun v => min p.2 (2 * v))^[i] (min p.2 1) ≤ p.2 :=
        hbound p.2 (min p.2 1) i (min_le_left _ _)
      have hlen : p.2 ≤ (encP p).length := by
        have : (encUnary p.2).length ≤ (encP p).length := by
          simp only [encP, length_encPair]; omega
        simpa only [encUnary_apply, List.length_replicate] using this
      simpa only [encUnary_apply, List.length_replicate] using hle.trans hlen)
  exact hiter.of_enc_eq fun p => rfl

private theorem computableInPolyTime_benesBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => benesBit p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary :=
    ComputableInPolyTime.fst _ _
  have hℓ : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) encP encBool :=
    ComputableInPolyTime.unary_lt' hℓ ht
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1 - p.2) encP encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)) hℓ
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - p.1) encP encUnary :=
    ComputableInPolyTime.unary_sub' hℓ ht
  refine (ComputableInPolyTime.ite hlt h1 h2).of_enc_eq fun p => ?_
  by_cases h : p.2 < p.1
  · simp only [h, decide_true, ↓reduceIte, benesBit_of_lt h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, benesBit_of_le (Nat.le_of_not_lt h)]

private theorem computableInPolyTime_flipBitCap :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => flipBitCap p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pow2Cap p.1.2 p.1.1) encP encUnary :=
    computableInPolyTime_pow2Cap.comp (hb.prod hr)
  have hbit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2 / pow2Cap p.1.2 p.1.1) % 2)
      encP encUnary :=
    ComputableInPolyTime.unary_mod.comp
      ((ComputableInPolyTime.unary_div.comp (hu.prod hp)).prod (ComputableInPolyTime.const 2))
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide ((p.2 / pow2Cap p.1.2 p.1.1) % 2 = 0)) encP encBool :=
    hbit.decide_eq' (ComputableInPolyTime.const 0)
  have hadd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + pow2Cap p.1.2 p.1.1)
      encP encUnary := ComputableInPolyTime.unary_add' hu hp
  have hsub : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 - pow2Cap p.1.2 p.1.1)
      encP encUnary := ComputableInPolyTime.unary_sub' hu hp
  refine (ComputableInPolyTime.ite hcond hadd hsub).of_enc_eq fun p => ?_
  by_cases h : (p.2 / pow2Cap p.1.2 p.1.1) % 2 = 0
  · simp only [h, decide_true, ↓reduceIte, flipBitCap_of_bit_zero h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, flipBitCap_of_bit_one h]

private theorem computableInPolyTime_benesEdgesG_layer :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (List.range p.1.2).flatMap fun u =>
          [(p.2 * p.1.2 + u, (p.2 + 1) * p.1.2 + u),
           (p.2 * p.1.2 + u, (p.2 + 1) * p.1.2 + flipBitCap p.1.2 (benesBit p.1.1 p.2) u)])
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  let encQ := encPair encP encUnary
  have hrP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hrP) ?_
  have hq1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1) encQ encP :=
    ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hq1)
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq1)
  have hℓ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp hq1
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 * q.1.1.2 + q.2)
      encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul.comp (hℓ.prod hr)) hu)
  have hnext : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.1.2 + 1) * q.1.1.2)
      encQ encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_add' hℓ (ComputableInPolyTime.const 1)).prod hr)
  have hb1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.1.2 + 1) * q.1.1.2 + q.2)
      encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hnext hu)
  have hflip : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => flipBitCap q.1.1.2 (benesBit q.1.1.1 q.1.2) q.2)
      encQ encUnary :=
    computableInPolyTime_flipBitCap.comp
      ((hr.prod (computableInPolyTime_benesBit.comp (ht.prod hℓ))).prod hu)
  have hb2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        (q.1.2 + 1) * q.1.1.2 + flipBitCap q.1.1.2 (benesBit q.1.1.1 q.1.2) q.2)
      encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hnext hflip)
  exact ComputableInPolyTime.cons' (ha.prod hb1)
    (ComputableInPolyTime.cons' (ha.prod hb2) (ComputableInPolyTime.const []))

private theorem computableInPolyTime_benesEdgesG :
    ComputableInPolyTime (fun p : ℕ × ℕ => benesEdgesG p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair encUnary encUnary
  have h2t : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1) encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))
  exact (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h2t)
    computableInPolyTime_benesEdgesG_layer).of_enc_eq fun _ => rfl

private abbrev encInc : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBool

private theorem computableInPolyTime_psiIncidences :
    ComputableInPolyTime psiIncidences encCNF (encList encInc) := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  have hcnf : ComputableInPolyTime (fun ψ : CNF ℕ => ψ) encCNF (encList encCl) :=
    (ComputableInPolyTime.id' (encIn := encCNF)).of_enc_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encCl).comp hcnf
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encCNF encUnary
  have hψ : ComputableInPolyTime (fun q : CNF ℕ × ℕ => q.1) encQ (encList encCl) :=
    hcnf.comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun q : CNF ℕ × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hclause : ComputableInPolyTime (fun q : CNF ℕ × ℕ => q.1.getD q.2 []) encQ encCl :=
    (ComputableInPolyTime.listGetD (encA := encCl) (encL := encList encCl) []).comp (hψ.prod hc)
  refine ComputableInPolyTime.mapWithInput hclause ?_
  let encR := encPair encQ encLit
  have hr1 : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hnv : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => r.1.1.numVars)
      encR encUnary :=
    SAT.computableInPolyTime_numVars.comp ((ComputableInPolyTime.fst _ _).comp hr1)
  have hrc : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => r.1.2) encR encUnary :=
    (ComputableInPolyTime.snd _ _).comp hr1
  have hv : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => r.2.1) encR encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hb : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => r.2.2) encR encBool :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hmin : ComputableInPolyTime
      (fun r : (CNF ℕ × ℕ) × (ℕ × Bool) => min r.2.1 r.1.1.numVars) encR encUnary :=
    (ComputableInPolyTime.binary_min_unary' hnv hv).of_enc_eq fun r => by simp [Nat.min_comm]
  exact (hrc.prod hmin).prod hb

private theorem computableInPolyTime_psiDemandMat :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ((ℕ × ℕ) × Bool) => psiDemandMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encInc)) (encList encNat) := by
  let encP := encPair (encPair encUnary encUnary) (encList encInc)
  have hrP : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ((ℕ × ℕ) × Bool) => p.1.1)
      encP encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hrr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ((ℕ × ℕ) × Bool) => p.1.1 * p.1.1)
      encP encUnary := ComputableInPolyTime.unary_mul.comp (hrP.prod hrP)
  refine (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hrr) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encP encUnary
  have hincsQ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × ℕ => q.1.2) encQ (encList encInc) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hfilt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × ℕ =>
        q.1.2.filter fun e => decide (e.1.1 / q.1.1.2 = q.2 / q.1.1.1 ∧
          e.1.2 / q.1.1.2 = q.2 % q.1.1.1))
      encQ (encList encInc) := by
    refine ComputableInPolyTime.filterWithInput hincsQ ?_
    let encR := encPair encQ encInc
    have hr1 : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × ℕ) × ((ℕ × ℕ) × Bool) => x.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hr11 := (ComputableInPolyTime.fst _ _).comp hr1
    have hr111 := (ComputableInPolyTime.fst _ _).comp hr11
    have hr : ComputableInPolyTime _ encR encUnary := (ComputableInPolyTime.fst _ _).comp hr111
    have hB : ComputableInPolyTime _ encR encUnary := (ComputableInPolyTime.snd _ _).comp hr111
    have hidx : ComputableInPolyTime _ encR encUnary := (ComputableInPolyTime.snd _ _).comp hr1
    have he1 : ComputableInPolyTime _ encR (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hec : ComputableInPolyTime _ encR encUnary := (ComputableInPolyTime.fst _ _).comp he1
    have hev : ComputableInPolyTime _ encR encUnary := (ComputableInPolyTime.snd _ _).comp he1
    have h1 := (ComputableInPolyTime.unary_div.comp (hec.prod hB)).decide_eq'
      (ComputableInPolyTime.unary_div.comp (hidx.prod hr))
    have h2 := (ComputableInPolyTime.unary_div.comp (hev.prod hB)).decide_eq'
      (ComputableInPolyTime.unary_mod.comp (hidx.prod hr))
    refine (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun x => ?_
    simp [Bool.decide_and]
  exact ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encInc).comp hfilt)

private theorem computableInPolyTime_psiExpandSlots :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × RoutingEntry) => psiExpandSlots p.1 p.2)
      (encPair encUnary (encList (encPair encNat encRoutingEntry))) (encList encRoutingEntry) := by
  let encP := encPair encUnary (encList (encPair encNat encRoutingEntry))
  let encQ := encPair encP (encPair encNat encRoutingEntry)
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _) ?_).of_enc_eq
    fun _ => rfl
  have hΔ : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcnt : ComputableInPolyTime _ encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hent : ComputableInPolyTime _ encQ encRoutingEntry :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hmin : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × RoutingEntry)) × (ℕ × RoutingEntry) => min q.2.1 q.1.1)
      encQ encUnary :=
    (ComputableInPolyTime.binary_min_unary' hΔ hcnt).of_enc_eq fun q => by simp [Nat.min_comm]
  exact ComputableInPolyTime.replicate hmin hent

private theorem computableInPolyTime_psiAssignSlots :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List RoutingEntry =>
        psiAssignSlots p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encInc)) (encList encRoutingEntry))
      (encList encUnary) := by
  let encA := encPair (encPair encUnary encUnary) (encList encInc)
  let encP := encPair encA (encList encRoutingEntry)
  have hincsP : ComputableInPolyTime _ encP (encList encInc) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  refine (ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encInc).comp hincsP))
    ?_).of_enc_eq fun _ => rfl
  let encQ := encPair encP encUnary
  have hq1 : ComputableInPolyTime _ encQ encP := ComputableInPolyTime.fst _ _
  have hq11 := (ComputableInPolyTime.fst _ _).comp hq1
  have hq111 := (ComputableInPolyTime.fst _ _).comp hq11
  have hr : ComputableInPolyTime _ encQ encUnary := (ComputableInPolyTime.fst _ _).comp hq111
  have hB : ComputableInPolyTime _ encQ encUnary := (ComputableInPolyTime.snd _ _).comp hq111
  have hincs : ComputableInPolyTime _ encQ (encList encInc) :=
    (ComputableInPolyTime.snd _ _).comp hq11
  have hslots : ComputableInPolyTime _ encQ (encList encRoutingEntry) :=
    (ComputableInPolyTime.snd _ _).comp hq1
  have hidx : ComputableInPolyTime _ encQ encUnary := ComputableInPolyTime.snd _ _
  have he : ComputableInPolyTime _ encQ encInc :=
    (ComputableInPolyTime.listGetD (encA := encInc) (encL := encList encInc)
      ((0, 0), false)).comp (hincs.prod hidx)
  have hi : ComputableInPolyTime _ encQ encUnary :=
    ComputableInPolyTime.unary_div.comp
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he)).prod hB)
  have hj : ComputableInPolyTime _ encQ encUnary :=
    ComputableInPolyTime.unary_div.comp
      (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he)).prod hB)
  have htake : ComputableInPolyTime _ encQ (encList encInc) :=
    ComputableInPolyTime.listTakeWithInput hincs hidx
  have hord : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List RoutingEntry) × ℕ =>
        ((q.1.1.2.take q.2).filter fun e' =>
          decide (e'.1.1 / q.1.1.1.2 = (q.1.1.2.getD q.2 ((0, 0), false)).1.1 / q.1.1.1.2 ∧
            e'.1.2 / q.1.1.1.2 = (q.1.1.2.getD q.2 ((0, 0), false)).1.2 / q.1.1.1.2)).length)
      encQ encUnary := by
    have hf : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List RoutingEntry) × ℕ =>
          (q.1.1.2.take q.2).filter fun e' =>
            decide (e'.1.1 / q.1.1.1.2 = (q.1.1.2.getD q.2 ((0, 0), false)).1.1 / q.1.1.1.2 ∧
              e'.1.2 / q.1.1.1.2 = (q.1.1.2.getD q.2 ((0, 0), false)).1.2 / q.1.1.1.2))
        encQ (encList encInc) := by
      refine ComputableInPolyTime.filterWithInput htake ?_
      let encR := encPair encQ encInc
      have hx1 : ComputableInPolyTime _ encR encQ := ComputableInPolyTime.fst _ _
      have he'1 : ComputableInPolyTime _ encR (encPair encUnary encUnary) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hc1 := (ComputableInPolyTime.unary_div.comp
        (((ComputableInPolyTime.fst _ _).comp he'1).prod (hB.comp hx1))).decide_eq' (hi.comp hx1)
      have hc2 := (ComputableInPolyTime.unary_div.comp
        (((ComputableInPolyTime.snd _ _).comp he'1).prod (hB.comp hx1))).decide_eq' (hj.comp hx1)
      exact (ComputableInPolyTime.bool_and' hc1 hc2).of_enc_eq fun x => by simp [Bool.decide_and]
    exact (ComputableInPolyTime.length_list encInc).comp hf
  have hcell : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List RoutingEntry) × ℕ =>
        (List.range q.1.2.length).filter fun s =>
          decide ((q.1.2.getD s ([], [])).1.getD
            ((q.1.1.2.getD q.2 ((0, 0), false)).1.1 / q.1.1.1.2) q.1.1.1.1 =
            (q.1.1.2.getD q.2 ((0, 0), false)).1.2 / q.1.1.1.2))
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encRoutingEntry).comp hslots)) ?_
    let encR := encPair encQ encUnary
    have hx1 : ComputableInPolyTime _ encR encQ := ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime _ encR encUnary := ComputableInPolyTime.snd _ _
    have hent : ComputableInPolyTime _ encR encRoutingEntry :=
      (ComputableInPolyTime.listGetD (encA := encRoutingEntry)
        (encL := encList encRoutingEntry) ([], [])).comp ((hslots.comp hx1).prod hs)
    have hperm : ComputableInPolyTime _ encR (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp hent
    have hval := computableInPolyTime_listGetD_dyn' hperm (hi.comp hx1)
      (ComputableInPolyTime.unary_to_binary.comp (hr.comp hx1))
    exact hval.decide_eq' (ComputableInPolyTime.unary_to_binary.comp (hj.comp hx1))
  exact (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
    (hcell.prod hord)

private abbrev encL0In :
    (((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair
    (encPair (encPair (encPair encUnary encUnary) (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)

private theorem computableInPolyTime_maskValidLayer0 :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ)) =>
        maskValidLayer0 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      encL0In encBool := by
  have hp1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)
  have hp2 := ComputableInPolyTime.snd
    (encPair (encPair (encPair encUnary encUnary) (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)
  have hp11 := (ComputableInPolyTime.fst _ _).comp hp1
  have hp111 := (ComputableInPolyTime.fst _ _).comp hp11
  have hB : ComputableInPolyTime _ encL0In encUnary := (ComputableInPolyTime.fst _ _).comp hp111
  have hnc : ComputableInPolyTime _ encL0In encUnary := (ComputableInPolyTime.snd _ _).comp hp111
  have hincs : ComputableInPolyTime _ encL0In (encList encInc) :=
    (ComputableInPolyTime.snd _ _).comp hp11
  have hincSlots : ComputableInPolyTime _ encL0In (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hi : ComputableInPolyTime _ encL0In encUnary := (ComputableInPolyTime.fst _ _).comp hp2
  have hmask : ComputableInPolyTime _ encL0In encUnary := (ComputableInPolyTime.snd _ _).comp hp2
  have hclauses : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ)) =>
        (List.range p.1.1.1.2).filter fun c => decide (c / p.1.1.1.1 = p.2.1))
      encL0In (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hnc) ?_
    exact (ComputableInPolyTime.unary_div.comp
      ((ComputableInPolyTime.snd encL0In encUnary).prod
        (hB.comp (ComputableInPolyTime.fst encL0In encUnary)))).decide_eq'
      (hi.comp (ComputableInPolyTime.fst encL0In encUnary))
  refine (ComputableInPolyTime.allWithInput hclauses ?_).of_enc_eq fun _ => rfl
  let encQ := encPair encL0In encUnary
  have hq1 := ComputableInPolyTime.fst encL0In encUnary
  have hc := ComputableInPolyTime.snd encL0In encUnary
  have hlen : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.length_list encInc).comp (hincs.comp hq1)
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hlen) ?_
  let encR := encPair encQ encUnary
  have hr1 := ComputableInPolyTime.fst encQ encUnary
  have hidx := ComputableInPolyTime.snd encQ encUnary
  have he : ComputableInPolyTime _ encR encInc :=
    (ComputableInPolyTime.listGetD (encA := encInc) (encL := encList encInc)
      ((0, 0), false)).comp ((hincs.comp (hq1.comp hr1)).prod hidx)
  have hs : ComputableInPolyTime _ encR encUnary :=
    (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((hincSlots.comp (hq1.comp hr1)).prod hidx)
  have hcl_eq :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp he)).decide_eq'
      (hc.comp hr1)
  have hbit := ComputableInPolyTime.unary_testBit' (hmask.comp (hq1.comp hr1)) hs
  have hpol : ComputableInPolyTime _ encR encBool := (ComputableInPolyTime.snd _ _).comp he
  refine (ComputableInPolyTime.bool_and' hcl_eq (hbit.decide_eq' hpol)).of_enc_eq fun x => ?_
  dsimp only [Function.comp_apply]
  congr 2

private abbrev encLLIn :
    ((ℕ × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)

private theorem computableInPolyTime_maskValidLayerLast :
    ComputableInPolyTime
      (fun p : (((ℕ × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ)) =>
        maskValidLayerLast p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      encLLIn encBool := by
  have hp1 := ComputableInPolyTime.fst
    (encPair (encPair encUnary (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)
  have hp2 := ComputableInPolyTime.snd
    (encPair (encPair encUnary (encList encInc)) (encList encUnary))
    (encPair encUnary encUnary)
  have hp11 := (ComputableInPolyTime.fst _ _).comp hp1
  have hB : ComputableInPolyTime _ encLLIn encUnary := (ComputableInPolyTime.fst _ _).comp hp11
  have hincs : ComputableInPolyTime _ encLLIn (encList encInc) :=
    (ComputableInPolyTime.snd _ _).comp hp11
  have hincSlots : ComputableInPolyTime _ encLLIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hj : ComputableInPolyTime _ encLLIn encUnary := (ComputableInPolyTime.fst _ _).comp hp2
  have hmask : ComputableInPolyTime _ encLLIn encUnary := (ComputableInPolyTime.snd _ _).comp hp2
  have hlen := (ComputableInPolyTime.length_list encInc).comp hincs
  refine (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hlen) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encLLIn encUnary
  have hq1 := ComputableInPolyTime.fst encLLIn encUnary
  have hidx1 := ComputableInPolyTime.snd encLLIn encUnary
  have he1 : ComputableInPolyTime _ encQ encInc :=
    (ComputableInPolyTime.listGetD (encA := encInc) (encL := encList encInc)
      ((0, 0), false)).comp ((hincs.comp hq1).prod hidx1)
  have hv1 : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he1)
  have hnotj : ComputableInPolyTime _ encQ encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.unary_div.comp (hv1.prod (hB.comp hq1))).decide_eq' (hj.comp hq1))
  have hinner : ComputableInPolyTime
      (fun q : ((((ℕ × List ((ℕ × ℕ) × Bool)) × List ℕ) × (ℕ × ℕ)) × ℕ) =>
        (List.range q.1.1.1.2.length).all fun idx₂ =>
          !decide ((q.1.1.1.2.getD idx₂ ((0, 0), false)).1.2 =
              (q.1.1.1.2.getD q.2 ((0, 0), false)).1.2) ||
          (q.1.2.2.testBit (q.1.1.2.getD q.2 0) == q.1.2.2.testBit (q.1.1.2.getD idx₂ 0)))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hlen.comp hq1)) ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hidx2 := ComputableInPolyTime.snd encQ encUnary
    have he2 : ComputableInPolyTime _ encR encInc :=
      (ComputableInPolyTime.listGetD (encA := encInc) (encL := encList encInc)
        ((0, 0), false)).comp ((hincs.comp (hq1.comp hr1)).prod hidx2)
    have hv2 : ComputableInPolyTime _ encR encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp he2)
    have hnotv := ComputableInPolyTime.bool_not.comp (hv2.decide_eq' (hv1.comp hr1))
    have hs1 : ComputableInPolyTime _ encR encUnary :=
      (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
        ((hincSlots.comp (hq1.comp hr1)).prod (hidx1.comp hr1))
    have hs2 : ComputableInPolyTime _ encR encUnary :=
      (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
        ((hincSlots.comp (hq1.comp hr1)).prod hidx2)
    have hb1 := ComputableInPolyTime.unary_testBit' (hmask.comp (hq1.comp hr1)) hs1
    have hb2 := ComputableInPolyTime.unary_testBit' (hmask.comp (hq1.comp hr1)) hs2
    refine (ComputableInPolyTime.bool_or' hnotv (hb1.decide_eq' hb2)).of_enc_eq fun x => ?_
    dsimp only [Function.comp_apply]
    congr 2
  exact ComputableInPolyTime.bool_or' hnotj hinner

private abbrev encECIn :
    (ℕ × List RoutingEntry) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary (encList encRoutingEntry))
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary))

private theorem computableInPolyTime_edgeCompat :
    ComputableInPolyTime
      (fun p : (ℕ × List RoutingEntry) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) =>
        edgeCompat p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2)
      encECIn encBool := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary (encList encRoutingEntry))
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary))
  have hp2 := ComputableInPolyTime.snd (encPair encUnary (encList encRoutingEntry))
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary))
  have hr : ComputableInPolyTime _ encECIn encUnary := (ComputableInPolyTime.fst _ _).comp hp1
  have hslots : ComputableInPolyTime _ encECIn (encList encRoutingEntry) :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hp21 := (ComputableInPolyTime.fst _ _).comp hp2
  have hp22 := (ComputableInPolyTime.snd _ _).comp hp2
  have hℓ : ComputableInPolyTime _ encECIn encUnary := (ComputableInPolyTime.fst _ _).comp hp21
  have hu : ComputableInPolyTime _ encECIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp21)
  have hw : ComputableInPolyTime _ encECIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp21)
  have hm1 : ComputableInPolyTime _ encECIn encUnary := (ComputableInPolyTime.fst _ _).comp hp22
  have hm2 : ComputableInPolyTime _ encECIn encUnary := (ComputableInPolyTime.snd _ _).comp hp22
  have hlen := (ComputableInPolyTime.length_list encRoutingEntry).comp hslots
  refine (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hlen) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encECIn encUnary
  have hq1 := ComputableInPolyTime.fst encECIn encUnary
  have hs := ComputableInPolyTime.snd encECIn encUnary
  have hent : ComputableInPolyTime _ encQ encRoutingEntry :=
    (ComputableInPolyTime.listGetD (encA := encRoutingEntry)
      (encL := encList encRoutingEntry) ([], [])).comp ((hslots.comp hq1).prod hs)
  have hroutes : ComputableInPolyTime _ encQ (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp hent
  have hany : ComputableInPolyTime
      (fun q : ((ℕ × List RoutingEntry) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ))) × ℕ =>
        (List.range q.1.1.1).any fun i =>
          decide (((q.1.1.2.getD q.2 ([], [])).2.getD i []).getD q.1.2.1.1 q.1.1.1 =
              q.1.2.1.2.1 ∧
            ((q.1.1.2.getD q.2 ([], [])).2.getD i []).getD (q.1.2.1.1 + 1) q.1.1.1 =
              q.1.2.1.2.2))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp (hr.comp hq1)) ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hi := ComputableInPolyTime.snd encQ encUnary
    have hpath : ComputableInPolyTime _ encR (encList encNat) :=
      (ComputableInPolyTime.listGetD (encA := encList encNat)
        (encL := encList (encList encNat)) []).comp ((hroutes.comp hr1).prod hi)
    have hrb := ComputableInPolyTime.unary_to_binary.comp (hr.comp (hq1.comp hr1))
    have hℓ' := hℓ.comp (hq1.comp hr1)
    have hpos1 := computableInPolyTime_listGetD_dyn' hpath hℓ' hrb
    have hpos2 := computableInPolyTime_listGetD_dyn' hpath
      (ComputableInPolyTime.unary_add' hℓ' (ComputableInPolyTime.const 1)) hrb
    have hc1 := hpos1.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp (hu.comp (hq1.comp hr1)))
    have hc2 := hpos2.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp (hw.comp (hq1.comp hr1)))
    exact (ComputableInPolyTime.bool_and' hc1 hc2).of_enc_eq fun _ => by simp [Bool.decide_and]
  have hb1 := ComputableInPolyTime.unary_testBit' (hm1.comp hq1) hs
  have hb2 := ComputableInPolyTime.unary_testBit' (hm2.comp hq1) hs
  refine (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hany)
    (hb1.decide_eq' hb2)).of_enc_eq fun x => ?_
  dsimp only [Function.comp_apply]
  congr 2

private abbrev HostCtx : Type :=
  (((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × (List ((ℕ × ℕ) × Bool) × (List RoutingEntry × List ℕ)))

private abbrev encHostCtx : HostCtx ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)))
    (encPair (encList encInc) (encPair (encList encRoutingEntry) (encList encUnary)))

private theorem computableInPolyTime_benesHostEdgesStep :
    ComputableInPolyTime
      (fun p : HostCtx × (ℕ × (ℕ × ℕ)) =>
        benesHostEdgesStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
          p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encHostCtx (encPair encUnary (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  let encTri := encPair encUnary (encPair encUnary encUnary)
  let encP := encPair encHostCtx encTri
  have hctx : ComputableInPolyTime (fun p : HostCtx × (ℕ × (ℕ × ℕ)) => p.1) encP encHostCtx :=
    ComputableInPolyTime.fst _ _
  have htri : ComputableInPolyTime (fun p : HostCtx × (ℕ × (ℕ × ℕ)) => p.2) encP encTri :=
    ComputableInPolyTime.snd _ _
  have hboundP : ComputableInPolyTime (fun p : HostCtx × (ℕ × (ℕ × ℕ)) => p.1.1.2.2.2)
      encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx)))
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hboundP)
    ?_).of_enc_eq fun _ => rfl
  let encQ := encPair encP encUnary
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hm1 := ComputableInPolyTime.snd encP encUnary
  have hctxQ := hctx.comp hq1
  have htriQ := htri.comp hq1
  have hnums := (ComputableInPolyTime.fst _ _).comp hctxQ
  have hlists := (ComputableInPolyTime.snd _ _).comp hctxQ
  have ht : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hnums)
  have hr : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hnums)
  have hB : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hnums)
  have hnc : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hnums))
  have hbd : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hnums))
  have hincs : ComputableInPolyTime _ encQ (encList encInc) :=
    (ComputableInPolyTime.fst _ _).comp hlists
  have hslots : ComputableInPolyTime _ encQ (encList encRoutingEntry) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hlists)
  have hincSlots : ComputableInPolyTime _ encQ (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hlists)
  have hℓ : ComputableInPolyTime _ encQ encUnary := (ComputableInPolyTime.fst _ _).comp htriQ
  have hu : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htriQ)
  have hw : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htriQ)
  have hguard : ComputableInPolyTime _ encQ encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (hℓ.decide_eq' (ComputableInPolyTime.const 0)))
      (computableInPolyTime_maskValidLayer0.comp
        ((((hB.prod hnc).prod hincs).prod hincSlots).prod (hu.prod hm1)))
  have hfilt : ComputableInPolyTime
      (fun q : (HostCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        (List.range q.1.1.1.2.2.2).filter fun m₂ =>
          (!decide (q.1.2.1 + 1 = 2 * q.1.1.1.1.1) ||
            maskValidLayerLast q.1.1.1.2.1 q.1.1.2.1 q.1.1.2.2.2 q.1.2.2.2 m₂) &&
          edgeCompat q.1.1.1.1.2 q.1.1.2.2.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 m₂)
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hbd) ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hm2 := ComputableInPolyTime.snd encQ encUnary
    have hℓ1 := ComputableInPolyTime.unary_add' (hℓ.comp hr1) (ComputableInPolyTime.const 1)
    have h2t := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod (ht.comp hr1))
    have hlast := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (hℓ1.decide_eq' h2t))
      (computableInPolyTime_maskValidLayerLast.comp
        ((((hB.comp hr1).prod (hincs.comp hr1)).prod (hincSlots.comp hr1)).prod
          ((hw.comp hr1).prod hm2)))
    have hcomp := computableInPolyTime_edgeCompat.comp
      (((hr.comp hr1).prod (hslots.comp hr1)).prod
        ((htriQ.comp hr1).prod ((hm1.comp hr1).prod hm2)))
    exact ComputableInPolyTime.bool_and' hlast hcomp
  have hmapped : ComputableInPolyTime
      (fun q : (HostCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        ((List.range q.1.1.1.2.2.2).filter fun m₂ =>
          (!decide (q.1.2.1 + 1 = 2 * q.1.1.1.1.1) ||
            maskValidLayerLast q.1.1.1.2.1 q.1.1.2.1 q.1.1.2.2.2 q.1.2.2.2 m₂) &&
          edgeCompat q.1.1.1.1.2 q.1.1.2.2.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 m₂).map fun m₂ =>
          ((q.1.2.1 * q.1.1.1.1.2 + q.1.2.2.1) * q.1.1.1.2.2.2 + q.2,
           ((q.1.2.1 + 1) * q.1.1.1.1.2 + q.1.2.2.2) * q.1.1.1.2.2.2 + m₂))
      encQ (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hm2 := ComputableInPolyTime.snd encQ encUnary
    have hbd' := hbd.comp hr1
    have hr' := hr.comp hr1
    have hℓ' := hℓ.comp hr1
    have hv1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp (hℓ'.prod hr')) (hu.comp hr1)
    have hv2 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add' hℓ' (ComputableInPolyTime.const 1)).prod hr'))
      (hw.comp hr1)
    have ha := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp (hv1.prod hbd')) (hm1.comp hr1))
    have hb := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp (hv2.prod hbd')) hm2)
    exact ha.prod hb
  exact ComputableInPolyTime.ite hguard hmapped (ComputableInPolyTime.const [])

private theorem computableInPolyTime_benesHostEdgesH :
    ComputableInPolyTime
      (fun p : HostCtx =>
        benesHostEdgesH p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      encHostCtx (encList (encPair encNat encNat)) := by
  have htP : ComputableInPolyTime (fun p : HostCtx => p.1.1.1) encHostCtx encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have h2t : ComputableInPolyTime (fun p : HostCtx => 2 * p.1.1.1) encHostCtx encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod htP)
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h2t) ?_).of_enc_eq
    fun _ => rfl
  let encQ := encPair encHostCtx encUnary
  have hq1 := ComputableInPolyTime.fst encHostCtx encUnary
  have hrQ : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hq1))
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hrQ) ?_
  let encR := encPair encQ encUnary
  have hr1 := ComputableInPolyTime.fst encQ encUnary
  have hu := ComputableInPolyTime.snd encQ encUnary
  have hctx := hq1.comp hr1
  have hℓ := (ComputableInPolyTime.snd encHostCtx encUnary).comp hr1
  have ht := htP.comp hctx
  have hr := hrQ.comp hr1
  have hflip := computableInPolyTime_flipBitCap.comp
    ((hr.prod (computableInPolyTime_benesBit.comp (ht.prod hℓ))).prod hu)
  have h1 := computableInPolyTime_benesHostEdgesStep.comp (hctx.prod (hℓ.prod (hu.prod hu)))
  have h2 := computableInPolyTime_benesHostEdgesStep.comp (hctx.prod (hℓ.prod (hu.prod hflip)))
  exact ComputableInPolyTime.listAppend' h1 h2

private theorem computableInPolyTime_benesHostColor :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => benesHostColor p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encNat) := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have h2t : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1) encP encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod ht)
  have h2tp1r : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (2 * p.1.1 + 1) * p.1.2)
      encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_add' h2t (ComputableInPolyTime.const 1)).prod hr)
  have h2tm1r : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (2 * p.1.1 - 1) * p.1.2)
      encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_sub' h2t (ComputableInPolyTime.const 1)).prod hr)
  have hpart1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (List.range ((2 * p.1.1 + 1) * p.1.2 * p.2)).map fun idx => idx / p.2)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul.comp (h2tp1r.prod hbd))) ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_div.comp
        ((ComputableInPolyTime.snd encP encUnary).prod
          (hbd.comp (ComputableInPolyTime.fst encP encUnary))))
  have hpart2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (List.range ((2 * p.1.1 - 1) * p.1.2)).map fun d =>
        (2 * p.1.1 + 1) * p.1.2 + d)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h2tm1r) ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (h2tp1r.comp (ComputableInPolyTime.fst encP encUnary))
        (ComputableInPolyTime.snd encP encUnary))
  exact (ComputableInPolyTime.listAppend' hpart1 hpart2).of_enc_eq fun _ => rfl

/-- Computing `psiBlockSize` is polynomial-time in `(tbl, φ)`. -/
theorem computableInPolyTime_psiBlockSize :
    ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => psiBlockSize p.1 p.2)
      (encPair encRoutingTable encCNF) encUnary := by
  let encP := encPair encRoutingTable encCNF
  have htbl : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => p.1) encP encRoutingTable :=
    ComputableInPolyTime.fst _ _
  have hφ : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => p.2) encP encCNF :=
    ComputableInPolyTime.snd _ _
  have hent : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => p.1.2)
      encP (encList encRoutingEntry) := (ComputableInPolyTime.snd _ _).comp htbl
  have hr : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => (p.1.2.headD ([], [])).1.length)
      encP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.listHeadDWithInput hent (ComputableInPolyTime.const ([], []))))
  have hψ : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => toThreeOccurrenceDense p.2)
      encP encCNF := computableInPolyTime_toThreeOccurrenceDense.comp hφ
  have hψlen : ComputableInPolyTime
      (fun p : RoutingTable × CNF ℕ => (toThreeOccurrenceDense p.2).length) encP encUnary :=
    (ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp
      (hψ.of_enc_eq fun _ => rfl)
  have hψnv : ComputableInPolyTime
      (fun p : RoutingTable × CNF ℕ => (toThreeOccurrenceDense p.2).numVars) encP encUnary :=
    SAT.computableInPolyTime_numVars.comp hψ
  have hd1 := ComputableInPolyTime.unary_div.comp
    ((ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hψlen hr) (ComputableInPolyTime.const 1)).prod hr)
  have hd2 := ComputableInPolyTime.unary_div.comp
    ((ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hψnv hr) (ComputableInPolyTime.const 1)).prod hr)
  have hB := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.unary_max' hd1 hd2)
  refine (ComputableInPolyTime.ite (hr.decide_eq' (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 1) hB).of_enc_eq fun p => ?_
  by_cases h : (p.1.2.headD ([], [])).1.length = 0
  · simp only [h, decide_true, ↓reduceIte, psiBlockSize_of_head_zero h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, psiBlockSize_of_head_pos rfl h]
    rfl

/-- **`satToPSIOfBound` is computable in polynomial time** when `bound` is supplied in unary. -/
theorem computableInPolyTime_satToPSIOfBound :
    ComputableInPolyTime satToPSIOfBound
      (encPair (encPair encRoutingTable encCNF) encUnary) encPSIInstance := by
  let encIn := encPair (encPair encRoutingTable encCNF) encUnary
  have hp1 : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.1) encIn
      (encPair encRoutingTable encCNF) := ComputableInPolyTime.fst _ _
  have htbl : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.1.1) encIn
      encRoutingTable := (ComputableInPolyTime.fst _ _).comp hp1
  have hφ : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.1.2) encIn encCNF :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hbd : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have ht : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp htbl
  have hent : ComputableInPolyTime (fun p : (RoutingTable × CNF ℕ) × ℕ => p.1.1.2) encIn
      (encList encRoutingEntry) := (ComputableInPolyTime.snd _ _).comp htbl
  have hr : ComputableInPolyTime
      (fun p : (RoutingTable × CNF ℕ) × ℕ => (p.1.1.2.headD ([], [])).1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.listHeadDWithInput hent (ComputableInPolyTime.const ([], []))))
  have hk : ComputableInPolyTime
      (fun p : (RoutingTable × CNF ℕ) × ℕ => 4 * p.1.1.1 * (p.1.1.2.headD ([], [])).1.length)
      encIn encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod ht)).prod hr)
  have heG := computableInPolyTime_benesEdgesG.comp (ht.prod hr)
  have hbadInst := computableInPolyTime_psiInstance_mk hk heG (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const []) (ComputableInPolyTime.const [])
  have hcond : ComputableInPolyTime
      (fun p : (RoutingTable × CNF ℕ) × ℕ =>
        !(p.1.2.all fun c => decide (c.length ≤ 3)) ||
          decide (p.1.1.1 = 0) ||
          decide ((p.1.1.2.headD ([], [])).1.length = 0) ||
          decide (p.2 = 0))
      encIn encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_not.comp ((computableInPolyTime_all_length_le 3).comp hφ))
          (ht.decide_eq' (ComputableInPolyTime.const 0)))
        (hr.decide_eq' (ComputableInPolyTime.const 0)))
      (hbd.decide_eq' (ComputableInPolyTime.const 0))
  have hψ := computableInPolyTime_toThreeOccurrenceDense.comp hφ
  have hψlen : ComputableInPolyTime
      (fun p : (RoutingTable × CNF ℕ) × ℕ => (toThreeOccurrenceDense p.1.2).length) encIn
      encUnary :=
    (ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp
      (hψ.of_enc_eq fun _ => rfl)
  have hψnv := SAT.computableInPolyTime_numVars.comp hψ
  have hd1 := ComputableInPolyTime.unary_div.comp
    ((ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hψlen hr) (ComputableInPolyTime.const 1)).prod hr)
  have hd2 := ComputableInPolyTime.unary_div.comp
    ((ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hψnv hr) (ComputableInPolyTime.const 1)).prod hr)
  have hB := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.unary_max' hd1 hd2)
  have hΔ := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hB)
  have hincs := computableInPolyTime_psiIncidences.comp hψ
  have hmat0 := computableInPolyTime_psiDemandMat.comp ((hr.prod hB).prod hincs)
  have hmat := computableInPolyTime_padMatrix.comp
    ((hr.prod (ComputableInPolyTime.unary_to_binary.comp hΔ)).prod hmat0)
  have hdecomp := computableInPolyTime_decompMatrix.comp ((hr.prod hent).prod hmat)
  have hslots := computableInPolyTime_psiExpandSlots.comp (hΔ.prod hdecomp)
  have hincSlots := computableInPolyTime_psiAssignSlots.comp (((hr.prod hB).prod hincs).prod hslots)
  have h2t := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod ht)
  have hn := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add' h2t (ComputableInPolyTime.const 1)).prod hr)).prod hbd))
    (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_sub' h2t (ComputableInPolyTime.const 1)).prod hr))
  have heH := computableInPolyTime_benesHostEdgesH.comp
    (((ht.prod hr).prod (hB.prod (hψlen.prod hbd))).prod (hincs.prod (hslots.prod hincSlots)))
  have hcol := computableInPolyTime_benesHostColor.comp ((ht.prod hr).prod hbd)
  have hgoodInst := computableInPolyTime_psiInstance_mk hk heG hn heH hcol
  exact (ComputableInPolyTime.ite hcond hbadInst hgoodInst).of_enc_eq fun _ => rfl

/-- **Universal padded exponential bound for `satToPSI`**: there exist constants `C, D : ℕ`
independent of `tbl` and `φ` such that `(tbl, φ) ↦ satToPSI tbl φ` is computable in time and
space `O(C * 2 ^ (D * (3 * psiBlockSize tbl φ)) * (|enc (tbl, φ)| + 1) ^ D)`. -/
theorem exists_computableInO_satToPSI :
    ∃ C D : ℕ,
      ComputableInO (fun p : RoutingTable × CNF ℕ => satToPSI p.1 p.2)
        (encPair encRoutingTable encCNF) encPSIInstance
        (fun p => C * 2 ^ (D * (3 * psiBlockSize p.1 p.2)) *
          ((encPair encRoutingTable encCNF p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * (3 * psiBlockSize p.1 p.2)) *
          ((encPair encRoutingTable encCNF p).length + 1) ^ D) := by
  have hν : ComputableInPolyTime (fun p : RoutingTable × CNF ℕ => 3 * psiBlockSize p.1 p.2)
      (encPair encRoutingTable encCNF) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 3).prod computableInPolyTime_psiBlockSize)
  exact ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_satToPSIOfBound hν

/-! ### Master ETH transfer engine from balanced `PSI` -/

/-- For `t ≥ 1`, letting `k = 4 * t * 2 ^ t`, we have `k / log k ≤ (4 / log 2) * 2 ^ t`. -/
private theorem benes_k_div_log_le {t : ℕ} (ht : 1 ≤ t) :
    let k := 4 * t * 2 ^ t
    (k : ℝ) / Real.log (k : ℝ) ≤ (4 / Real.log 2) * (2 : ℝ) ^ t := by
  intro k
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ t ≤ (k : ℝ) := by
    have h1 : 1 * 2 ^ t ≤ (4 * t) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ t ≤ k := by simpa only [one_mul, k] using h1
    exact_mod_cast h2
  have hlog_ge : (t : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (k : ℝ))
    (by positivity : (0 : ℝ) < (t : ℝ) * Real.log 2) hlog_ge
  refine hdiv.trans_eq ?_
  have hk_cast : (k : ℝ) = 4 * (t : ℝ) * (2 : ℝ) ^ t := by
    dsimp [k]; push_cast; ring
  rw [hk_cast]
  have htne : (t : ℝ) ≠ 0 := htpos.ne'
  have hl2ne : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp

/-- **Master unconditional ETH transfer from balanced `PSI`**: if some decider `dec` decides `PSI`
correctly on balanced instances (`x.numEdgesG = x.k`) within time
`O(f x.k * ((|enc x| + 1) ^ E + (x.n + 2) ^ (g x.k)))` for a fixed exponent `E : ℕ` independent of
`k` and `g` satisfying `IsLittleOOverLog g`, then `ThreeSAT` is decidable in subexponential time. -/
theorem DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) (E : ℕ)
    {dec : PSIInstance → Bool}
    (hdec_bal : ∀ x : PSIInstance, x.numEdgesG = x.k → (x ∈ PSI ↔ dec x = true))
    (hdec_time : ComputableInTimeO dec encPSIInstance encBool
      (fun x => f x.k * ((((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E +
        ((x.n + 2 : ℕ) : ℝ) ^ (g x.k)))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  rw [← KSAT_three]
  refine DecidableInSubexpTime.numVars_of_length ?_
  rw [KSAT_three]
  obtain ⟨C₀, D, hred_univ⟩ := exists_computableInO_satToPSI
  obtain ⟨C_len, hlen_univ⟩ := hred_univ.length_le_time
  obtain ⟨t_dec, c_dec, hdecO, ht_dec⟩ := hdec_time.exists_computableInO
  obtain ⟨Tw, Sw, hTw, hSw, hw3O⟩ := (computableInPolyTime_all_length_le 3).exists_computableInO
  obtain ⟨cw, dw, hTw_le⟩ := hTw.exists_le
  intro δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k₀, hk₀⟩ := hg (δ * Real.log 2 / 48) (by positivity)
  -- Pick `t ≥ 1` large enough that both `k = 4*t*2^t ≥ k₀` and `12 * D * (E + 1) / 2^t ≤ δ`.
  let t : ℕ := max 1 (max k₀ ⌈(12 * ((D * (E + 1) : ℕ) : ℝ) + 1) / δ⌉₊)
  have ht : 1 ≤ t := le_max_left _ _
  have ht_k0 : k₀ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_ceil : ⌈(12 * ((D * (E + 1) : ℕ) : ℝ) + 1) / δ⌉₊ ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨tbl, htbl⟩ := exists_validRoutingTable t ht
  have ht_eq : tbl.1 = t := htbl.1
  have htbl_val : ValidRoutingTable tbl := htbl.2
  set k := 4 * t * 2 ^ t
  have hk_ge_k0 : k₀ ≤ k := by
    have h1 : t ≤ 4 * t * 2 ^ t := by
      have : 1 ≤ 4 * 2 ^ t := by have := Nat.one_le_two_pow (n := t); omega
      nlinarith
    exact ht_k0.trans h1
  have hk_ge_2 : 2 ≤ k := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    dsimp [k]; nlinarith
  have hg_bound : max (g k) 0 ≤ (δ / 12) * (2 : ℝ) ^ t := by
    refine max_le ?_ (by positivity)
    have h1 := hk₀ k hk_ge_k0 hk_ge_2
    have h2 := benes_k_div_log_le ht
    calc g k ≤ (δ * Real.log 2 / 48) * ((k : ℝ) / Real.log (k : ℝ)) := h1
      _ ≤ (δ * Real.log 2 / 48) * ((4 / Real.log 2) * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (δ / 12) * (2 : ℝ) ^ t := by
          have hl2ne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp; ring
  have hDE_bound : 12 * ((D * (E + 1) : ℕ) : ℝ) / (2 : ℝ) ^ t ≤ δ := by
    have h1 : (12 * ((D * (E + 1) : ℕ) : ℝ) + 1) / δ ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ht_ceil)
    have h2 : (t : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have h3 : 12 * ((D * (E + 1) : ℕ) : ℝ) / δ ≤ (2 : ℝ) ^ t := by
      have : 12 * ((D * (E + 1) : ℕ) : ℝ) / δ ≤ (12 * ((D * (E + 1) : ℕ) : ℝ) + 1) / δ := by
        gcongr; linarith
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t), mul_comm δ, ← div_le_iff₀ hδ]
    exact h3
  -- Specialize `satToPSI` to fixed `tbl` and guard with the width-`≤ 3` test.
  have hpair : ComputableInPolyTime (fun φ : CNF ℕ => (tbl, φ)) encCNF
      (encPair encRoutingTable encCNF) :=
    (ComputableInPolyTime.const tbl).prod ComputableInPolyTime.id'
  obtain ⟨Tp, Sp, hTp, hSp, hpairO⟩ := hpair.exists_computableInO
  obtain ⟨cp, dp, hTp_le⟩ := hTp.exists_le
  have hred_tbl := hred_univ.comp hpairO
  have hcomp_dec := hdecO.comp hred_tbl
  have halg := ComputableInO.ite hw3O hcomp_dec (ComputableInO.const false)
  -- Correctness of the guarded algorithm for `ThreeSAT`.
  have hcorrect : ∀ φ : CNF ℕ, φ ∈ ThreeSAT ↔
      (if (φ.all fun c => decide (c.length ≤ 3)) then dec (satToPSI tbl φ) else false) = true := by
    intro φ
    by_cases hw : ∀ c ∈ φ, c.length ≤ 3
    · have hwall : (φ.all fun c => decide (c.length ≤ 3)) = true := by
        simpa [List.all_eq_true] using hw
      simp only [hwall, ↓reduceIte]
      have hbal : (satToPSI tbl φ).numEdgesG = (satToPSI tbl φ).k := by
        rw [satToPSI_numEdgesG_eq htbl_val, satToPSI_k_eq htbl_val]
      rw [← hdec_bal (satToPSI tbl φ) hbal, satToPSI_mem_iff htbl_val]
    · have hwall : (φ.all fun c => decide (c.length ≤ 3)) = false := by
        simpa [List.all_eq_true] using hw
      simp only [hwall, Bool.false_eq_true, ↓reduceIte, iff_false]
      intro hφ
      exact hw hφ.1
  -- Bound the running time uniformly by `M_tot * 2 ^ (δ * φ.length) * (L + 1) ^ e_tot`.
  set e_tot : ℕ := max dw (max dp (D * (E + 1))) + 1
  set K_tbl : ℕ := 2 * (encRoutingTable tbl).length + 2
  have hK_tbl_pos : 1 ≤ K_tbl := by omega
  set gplus : ℝ := max (g k) 0
  have hgplus_nn : 0 ≤ gplus := le_max_right _ _
  -- Constant factor absorbing `tbl`, `k`, `f k`, `g k`, `C₀`, `C_len`, `c_dec`.
  set A_red : ℝ := (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D + 1
  set A_enc : ℝ := ((C_len : ℝ) * A_red + 1) ^ E * (2 : ℝ) ^ (3 * D * E)
  set A_n : ℝ := ((k + 2 : ℕ) : ℝ) ^ gplus * (2 : ℝ) ^ (3 * gplus)
  set Fk : ℝ := max (f k) 0
  set M_real : ℝ := (cw : ℝ) + (cp : ℝ) + A_red +
    (c_dec : ℝ) * Fk * (A_enc + A_n) + (c_dec : ℝ) + 2
  let M_nat : ℕ := ⌈M_real⌉₊ + 1
  refine DecidableInExpTime.of_computableInO halg hcorrect M_nat e_tot fun φ => ?_
  set L : ℕ := (encCNF φ).length
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have h2δ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (φ.length : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hpow_le (d : ℕ) (hd : d ≤ e_tot) :
      ((L : ℝ) + 1) ^ d ≤ ((L : ℝ) + 1) ^ e_tot :=
    pow_le_pow_right₀ hL1 hd
  have htw_bound : (Tw φ : ℝ) ≤ (cw : ℝ) * ((L : ℝ) + 1) ^ e_tot := by
    have h1 : (Tw φ : ℝ) ≤ (cw : ℝ) * ((L : ℝ) + 1) ^ dw := by exact_mod_cast hTw_le φ
    exact h1.trans (mul_le_mul_of_nonneg_left (hpow_le dw (by omega)) (by positivity))
  have hA_red_pos : 0 < A_red := by dsimp only [A_red]; positivity
  have hA_enc_nn : 0 ≤ A_enc := by dsimp only [A_enc]; positivity
  have hA_n_nn : 0 ≤ A_n := by dsimp only [A_n]; positivity
  have hFk_nn : 0 ≤ Fk := le_max_right _ _
  have hM_le : M_real ≤ (M_nat : ℝ) := by
    have : M_real ≤ (⌈M_real⌉₊ : ℝ) := Nat.le_ceil M_real
    dsimp [M_nat]; push_cast; linarith
  have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot :=
    one_le_mul_of_one_le_of_one_le h2δ_ge1 (one_le_pow₀ hL1)
  by_cases hw : ∀ c ∈ φ, c.length ≤ 3
  · have hwall : (φ.all fun c => decide (c.length ≤ 3)) = true := by
      simpa [List.all_eq_true] using hw
    simp only [hwall, ↓reduceIte, Function.comp_apply]
    set x := satToPSI tbl φ
    set B := psiBlockSize tbl φ
    have hx_k : x.k = k := by
      dsimp [x, k]; rw [satToPSI_k_eq htbl_val, ht_eq]
    have hB_le : (B : ℝ) ≤ 4 * (φ.length : ℝ) / (2 : ℝ) ^ t + 1 := by
      have h1 : B ≤ 4 * φ.length / 2 ^ t + 1 := by
        simpa only [B, ht_eq] using psiBlockSize_le htbl_val hw
      have h2 : (B : ℝ) ≤ ((4 * φ.length / 2 ^ t : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h3 : ((4 * φ.length / 2 ^ t : ℕ) : ℝ) ≤ ((4 * φ.length : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at h3
      linarith
    have hpair_len : ((encPair encRoutingTable encCNF (tbl, φ)).length + 1 : ℕ) ≤
        K_tbl * (L + 1) := by
      simp only [length_encPair, K_tbl, L]
      nlinarith
    have hExp_DE (m_mul : ℕ) (hm_le : m_mul ≤ E + 1) :
        (2 : ℝ) ^ (D * m_mul * (3 * B)) ≤
          (2 : ℝ) ^ (3 * D * m_mul) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
      have hexp : ((D * m_mul * (3 * B) : ℕ) : ℝ) ≤
          ((3 * D * m_mul : ℕ) : ℝ) + δ * (φ.length : ℝ) := by
        have h1 : ((D * m_mul * (3 * B) : ℕ) : ℝ) =
            3 * ((D * m_mul : ℕ) : ℝ) * (B : ℝ) := by push_cast; ring
        rw [h1]
        have h2 : 3 * ((D * m_mul : ℕ) : ℝ) * (B : ℝ) ≤
            3 * ((D * m_mul : ℕ) : ℝ) * (4 * (φ.length : ℝ) / (2 : ℝ) ^ t + 1) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        have h3 : 12 * ((D * m_mul : ℕ) : ℝ) / (2 : ℝ) ^ t ≤ δ := by
          refine le_trans ?_ hDE_bound
          have hdm : ((D * m_mul : ℕ) : ℝ) ≤ ((D * (E + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left D hm_le
          gcongr
        have h4 : (12 * ((D * m_mul : ℕ) : ℝ) / (2 : ℝ) ^ t) * (φ.length : ℝ) ≤
            δ * (φ.length : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        have h5 : 3 * ((D * m_mul : ℕ) : ℝ) * (4 * (φ.length : ℝ) / (2 : ℝ) ^ t + 1) =
            (12 * ((D * m_mul : ℕ) : ℝ) / (2 : ℝ) ^ t) * (φ.length : ℝ) +
              ((3 * D * m_mul : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      calc (2 : ℝ) ^ (D * m_mul * (3 * B))
          = (2 : ℝ) ^ ((D * m_mul * (3 * B) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (((3 * D * m_mul : ℕ) : ℝ) + δ * (φ.length : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ ((3 * D * m_mul : ℕ) : ℝ) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
        _ = (2 : ℝ) ^ (3 * D * m_mul) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
            rw [Real.rpow_natCast]
    set T_red : ℕ := C₀ * 2 ^ (D * (3 * B)) *
      ((encPair encRoutingTable encCNF (tbl, φ)).length + 1) ^ D
    have hTred_bound : (T_red : ℝ) ≤
        A_red * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ D := by
      have h1 : (T_red : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ (D * (3 * B)) *
          ((K_tbl : ℝ) * ((L : ℝ) + 1)) ^ D := by
        dsimp [T_red]; push_cast
        gcongr
        exact_mod_cast hpair_len
      have h2 := hExp_DE 1 (by omega)
      simp only [mul_one] at h2
      have h3 : (C₀ : ℝ) * (2 : ℝ) ^ (D * (3 * B)) * ((K_tbl : ℝ) * ((L : ℝ) + 1)) ^ D ≤
          ((C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D) *
            (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ D := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (C₀ : ℝ))
        have := mul_le_mul_of_nonneg_right this
          (by positivity : (0 : ℝ) ≤ (K_tbl : ℝ) ^ D * ((L : ℝ) + 1) ^ D)
        linarith
      have h4 : (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D ≤ A_red := by
        dsimp [A_red]; linarith
      refine (h1.trans h3).trans ?_
      gcongr
    have henc_pow : (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E ≤
        A_enc * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ (D * E) := by
      have hlen_x : ((encPSIInstance x).length : ℝ) ≤ (C_len : ℝ) * ((T_red : ℝ) + 1) := by
        exact_mod_cast hlen_univ (tbl, φ)
      have h1 : ((encPSIInstance x).length + 1 : ℝ) ≤
          ((C_len : ℝ) * A_red + 1) * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D := by
        have hTred_raw : (T_red : ℝ) ≤
            A_red * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D := by
          have ha : (T_red : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ (D * (3 * B)) *
              ((K_tbl : ℝ) ^ D * ((L : ℝ) + 1) ^ D) := by
            rw [← mul_pow]; dsimp [T_red]; push_cast; gcongr; exact_mod_cast hpair_len
          have hb : (C₀ : ℝ) * (K_tbl : ℝ) ^ D ≤ A_red := by
            have h23 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * D) := one_le_pow₀ (by norm_num)
            have hmul : (C₀ : ℝ) * (K_tbl : ℝ) ^ D ≤
                (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D := by
              calc (C₀ : ℝ) * (K_tbl : ℝ) ^ D
                  = (C₀ : ℝ) * 1 * (K_tbl : ℝ) ^ D := by ring
                _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D := by gcongr
            dsimp [A_red]; linarith
          have hc : (C₀ : ℝ) * (2 : ℝ) ^ (D * (3 * B)) * ((K_tbl : ℝ) ^ D * ((L : ℝ) + 1) ^ D) =
              ((C₀ : ℝ) * (K_tbl : ℝ) ^ D) * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D := by ring
          rw [hc] at ha
          exact ha.trans (by gcongr)
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL1)
        have hTred_p1 : (T_red : ℝ) + 1 ≤
            A_red * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by
          have ha : (T_red : ℝ) ≤ ((C₀ : ℝ) * (K_tbl : ℝ) ^ D) *
              ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by
            have h0 : (T_red : ℝ) ≤ (C₀ : ℝ) * (2 : ℝ) ^ (D * (3 * B)) *
                ((K_tbl : ℝ) * ((L : ℝ) + 1)) ^ D := by
              dsimp [T_red]; push_cast; gcongr; exact_mod_cast hpair_len
            rw [mul_pow] at h0
            linarith
          have hb2 : (C₀ : ℝ) * (K_tbl : ℝ) ^ D + 1 ≤ A_red := by
            have h23 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * D) := one_le_pow₀ (by norm_num)
            have hmul : (C₀ : ℝ) * (K_tbl : ℝ) ^ D ≤
                (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D := by
              calc (C₀ : ℝ) * (K_tbl : ℝ) ^ D
                  = (C₀ : ℝ) * 1 * (K_tbl : ℝ) ^ D := by ring
                _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ (3 * D) * (K_tbl : ℝ) ^ D := by gcongr
            dsimp only [A_red]; linarith
          calc (T_red : ℝ) + 1
              ≤ ((C₀ : ℝ) * (K_tbl : ℝ) ^ D) * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) +
                  1 * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by linarith
            _ = ((C₀ : ℝ) * (K_tbl : ℝ) ^ D + 1) *
                  ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by ring
            _ ≤ A_red * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by gcongr
        have hcl2 := mul_le_mul_of_nonneg_left hTred_p1 (Nat.cast_nonneg C_len)
        calc ((encPSIInstance x).length + 1 : ℝ)
            ≤ (C_len : ℝ) * ((T_red : ℝ) + 1) + 1 := by linarith
          _ ≤ (C_len : ℝ) * (A_red * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D)) +
                1 * ((2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) := by linarith
          _ = ((C_len : ℝ) * A_red + 1) * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D := by ring
      have hpow : (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E ≤
          (((C_len : ℝ) * A_red + 1) * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) ^ E := by
        push_cast; exact pow_le_pow_left₀ (by positivity) h1 E
      have hexpE : ((2 : ℝ) ^ (D * (3 * B))) ^ E = (2 : ℝ) ^ (D * E * (3 * B)) := by
        rw [← pow_mul]; congr 1; ring
      have hE_le := hExp_DE E (by omega)
      calc (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E
          ≤ (((C_len : ℝ) * A_red + 1) * (2 : ℝ) ^ (D * (3 * B)) * ((L : ℝ) + 1) ^ D) ^ E := hpow
        _ = ((C_len : ℝ) * A_red + 1) ^ E * ((2 : ℝ) ^ (D * (3 * B))) ^ E *
              (((L : ℝ) + 1) ^ D) ^ E := by rw [mul_pow, mul_pow]
        _ = ((C_len : ℝ) * A_red + 1) ^ E * (2 : ℝ) ^ (D * E * (3 * B)) *
              ((L : ℝ) + 1) ^ (D * E) := by rw [hexpE, ← pow_mul]
        _ ≤ ((C_len : ℝ) * A_red + 1) ^ E *
              ((2 : ℝ) ^ (3 * D * E) * (2 : ℝ) ^ (δ * (φ.length : ℝ))) *
              ((L : ℝ) + 1) ^ (D * E) := by gcongr
        _ = A_enc * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ (D * E) := by
            dsimp [A_enc]; ring
    have hn_pow : ((x.n + 2 : ℕ) : ℝ) ^ (g x.k) ≤
        A_n * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
      rw [hx_k]
      have hx_n : x.n ≤ k * 2 ^ (3 * B) := by
        simpa only [x, k, B, ht_eq] using satToPSI_n_le htbl_val φ
      have hxn2 : ((x.n + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * B) := by
        have h1 : x.n + 2 ≤ (k + 2) * 2 ^ (3 * B) := by
          have h2 : 1 ≤ 2 ^ (3 * B) := Nat.one_le_two_pow
          nlinarith
        exact_mod_cast h1
      have hxn_ge1 : (1 : ℝ) ≤ ((x.n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ x.n + 2 by omega)
      have hrp1 : ((x.n + 2 : ℕ) : ℝ) ^ (g k) ≤ ((x.n + 2 : ℕ) : ℝ) ^ gplus :=
        Real.rpow_le_rpow_of_exponent_le hxn_ge1 (le_max_left _ _)
      have hrp2 : ((x.n + 2 : ℕ) : ℝ) ^ gplus ≤
          (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * B)) ^ gplus :=
        Real.rpow_le_rpow (by positivity) hxn2 hgplus_nn
      have hrp3 : (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (3 * B)) ^ gplus =
          ((k + 2 : ℕ) : ℝ) ^ gplus * (2 : ℝ) ^ (3 * gplus * (B : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) (3 * B), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have hexp_g : 3 * gplus * (B : ℝ) ≤ 3 * gplus + δ * (φ.length : ℝ) := by
        have h1 : 3 * gplus * (B : ℝ) ≤
            3 * gplus * (4 * (φ.length : ℝ) / (2 : ℝ) ^ t + 1) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        have h2 : 3 * gplus * (4 * (φ.length : ℝ) / (2 : ℝ) ^ t) ≤ δ * (φ.length : ℝ) := by
          have h2a : 12 * gplus / (2 : ℝ) ^ t ≤ δ := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
            linarith [hg_bound]
          have h2b := mul_le_mul_of_nonneg_right h2a (Nat.cast_nonneg φ.length : (0 : ℝ) ≤ _)
          have h2c : 3 * gplus * (4 * (φ.length : ℝ) / (2 : ℝ) ^ t) =
              (12 * gplus / (2 : ℝ) ^ t) * (φ.length : ℝ) := by ring
          linarith
        linarith
      have hrp4 : (2 : ℝ) ^ (3 * gplus * (B : ℝ)) ≤
          (2 : ℝ) ^ (3 * gplus) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by
        calc (2 : ℝ) ^ (3 * gplus * (B : ℝ))
            ≤ (2 : ℝ) ^ (3 * gplus + δ * (φ.length : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_g
          _ = (2 : ℝ) ^ (3 * gplus) * (2 : ℝ) ^ (δ * (φ.length : ℝ)) :=
              Real.rpow_add (by norm_num) _ _
      calc ((x.n + 2 : ℕ) : ℝ) ^ (g k)
          ≤ ((k + 2 : ℕ) : ℝ) ^ gplus * (2 : ℝ) ^ (3 * gplus * (B : ℝ)) := by
            rw [← hrp3]; exact hrp1.trans hrp2
        _ ≤ ((k + 2 : ℕ) : ℝ) ^ gplus *
              ((2 : ℝ) ^ (3 * gplus) * (2 : ℝ) ^ (δ * (φ.length : ℝ))) :=
            mul_le_mul_of_nonneg_left hrp4 (by positivity)
        _ = A_n * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := by dsimp [A_n]; ring
    have htp_bound : (Tp φ : ℝ) ≤ (cp : ℝ) * ((L : ℝ) + 1) ^ e_tot := by
      have h1 : (Tp φ : ℝ) ≤ (cp : ℝ) * ((L : ℝ) + 1) ^ dp := by exact_mod_cast hTp_le φ
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow_le dp (by omega)) (by positivity))
    have htdec_bound : (t_dec x : ℝ) ≤
        ((c_dec : ℝ) * Fk * (A_enc + A_n) + (c_dec : ℝ)) *
          ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      have h1 := ht_dec x
      have hsum_nn : 0 ≤ (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E +
          ((x.n + 2 : ℕ) : ℝ) ^ (g x.k) := by positivity
      have hfk_le : f x.k ≤ Fk := by rw [hx_k]; exact le_max_left _ _
      have h2 : f x.k * ((((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E +
          ((x.n + 2 : ℕ) : ℝ) ^ (g x.k)) ≤
          Fk * ((A_enc + A_n) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot)) := by
        have hsum_le : (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E +
            ((x.n + 2 : ℕ) : ℝ) ^ (g x.k) ≤
            (A_enc + A_n) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
          have hde_le : ((L : ℝ) + 1) ^ (D * E) ≤ ((L : ℝ) + 1) ^ e_tot := by
            refine hpow_le (D * E) ?_
            have : D * E ≤ D * (E + 1) := Nat.mul_le_mul_left D (Nat.le_succ E)
            omega
          have ha1 : (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E ≤
              A_enc * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
            calc (((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E
                ≤ A_enc * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ (D * E) := henc_pow
              _ ≤ A_enc * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot := by gcongr
              _ = A_enc * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by ring
          have ha2 : ((x.n + 2 : ℕ) : ℝ) ^ (g x.k) ≤
              A_n * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
            have hone_L : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ e_tot := one_le_pow₀ hL1
            calc ((x.n + 2 : ℕ) : ℝ) ^ (g x.k)
                ≤ A_n * (2 : ℝ) ^ (δ * (φ.length : ℝ)) := hn_pow
              _ ≤ A_n * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot :=
                  le_mul_of_one_le_right (by positivity) hone_L
              _ = A_n * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by ring
          linarith
        exact (mul_le_mul_of_nonneg_right hfk_le hsum_nn).trans
          (mul_le_mul_of_nonneg_left hsum_le hFk_nn)
      have hcdec_le : (c_dec : ℝ) ≤
          (c_dec : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) :=
        le_mul_of_one_le_right (Nat.cast_nonneg c_dec) hbase_ge1
      have hmul_c := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_dec)
      calc (t_dec x : ℝ)
          ≤ (c_dec : ℝ) * (f x.k * ((((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ E +
              ((x.n + 2 : ℕ) : ℝ) ^ (g x.k))) + (c_dec : ℝ) := h1
        _ ≤ (c_dec : ℝ) * (Fk * ((A_enc + A_n) *
              ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot))) +
              (c_dec : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) :=
            add_le_add hmul_c hcdec_le
        _ = ((c_dec : ℝ) * Fk * (A_enc + A_n) + (c_dec : ℝ)) *
              ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by ring
    have hD_le_etot : D ≤ e_tot := by
      have : D ≤ D * (E + 1) := Nat.le_mul_of_pos_right D (Nat.succ_pos E)
      omega
    have hTred_fin : (T_red : ℝ) ≤
        A_red * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      calc (T_red : ℝ)
          ≤ A_red * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ D := hTred_bound
        _ ≤ A_red * (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot := by gcongr
        _ = A_red * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by ring
    have htw_fin : (Tw φ : ℝ) ≤
        (cw : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      calc (Tw φ : ℝ) ≤ (cw : ℝ) * ((L : ℝ) + 1) ^ e_tot := htw_bound
        _ = (cw : ℝ) * (1 * ((L : ℝ) + 1) ^ e_tot) := by ring
        _ ≤ (cw : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by gcongr
    have htp_fin : (Tp φ : ℝ) ≤
        (cp : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      calc (Tp φ : ℝ) ≤ (cp : ℝ) * ((L : ℝ) + 1) ^ e_tot := htp_bound
        _ = (cp : ℝ) * (1 * ((L : ℝ) + 1) ^ e_tot) := by ring
        _ ≤ (cp : ℝ) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by gcongr
    have hgoal_sum : ((Tw φ + (Tp φ + T_red + t_dec x) : ℕ) : ℝ) ≤
        M_real * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      set Z : ℝ := (2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot
      have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
      have hsum4 : ((Tw φ + (Tp φ + T_red + t_dec x) : ℕ) : ℝ) ≤
          ((cw : ℝ) + (cp : ℝ) + A_red + ((c_dec : ℝ) * Fk * (A_enc + A_n) + (c_dec : ℝ))) * Z := by
        push_cast
        linarith [htw_fin, htp_fin, hTred_fin, htdec_bound]
      refine hsum4.trans (mul_le_mul_of_nonneg_right ?_ hZ_nn)
      dsimp only [M_real]; linarith
    exact hgoal_sum.trans (mul_le_mul_of_nonneg_right hM_le (by positivity))
  · have hwall : (φ.all fun c => decide (c.length ≤ 3)) = false := by
      simpa [List.all_eq_true] using hw
    simp only [hwall, Bool.false_eq_true, ↓reduceIte]
    have hL_le : (L : ℝ) ≤ ((L : ℝ) + 1) ^ e_tot := by
      have h1 : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 1 := by simp
      exact h1.trans (hpow_le 1 (by omega))
    have h1 : ((Tw φ + L : ℕ) : ℝ) ≤
        ((cw : ℝ) + 1) * ((2 : ℝ) ^ (δ * (φ.length : ℝ)) * ((L : ℝ) + 1) ^ e_tot) := by
      push_cast
      have hsum : (Tw φ : ℝ) + (L : ℝ) ≤ ((cw : ℝ) + 1) * ((L : ℝ) + 1) ^ e_tot := by linarith
      have := le_mul_of_one_le_left
        (by positivity : (0 : ℝ) ≤ ((cw : ℝ) + 1) * ((L : ℝ) + 1) ^ e_tot) h2δ_ge1
      linarith
    have hcw_le : (cw : ℝ) + 1 ≤ (M_nat : ℝ) := by
      have hterm : (0 : ℝ) ≤ (c_dec : ℝ) * Fk * (A_enc + A_n) := by positivity
      have : (cw : ℝ) + 1 ≤ M_real := by
        dsimp only [M_real]
        linarith [(Nat.cast_nonneg cp : (0 : ℝ) ≤ cp),
          (Nat.cast_nonneg c_dec : (0 : ℝ) ≤ c_dec), hA_red_pos, hterm]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcw_le (by positivity))

/-- **Standard `PSI` ETH transfer**: any `O(f(k) * (n + 2)^(g(k)))`-time decider for `PSI` with
`g(k) = o(k / log k)` decides `ThreeSAT` in subexponential time. -/
theorem DecidableInSubexpTime.threeSAT_of_PSI_subexp
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    (hPSI : DecidableInTimeO PSI encPSIInstance
      (fun x => f x.k * ((x.n + 2 : ℕ) : ℝ) ^ (g x.k))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨dec, hdec_iff, hdec_time⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hPSI
  have hdec_time' : ComputableInTimeO dec encPSIInstance encBool
      (fun x => max (f x.k) 0 *
        ((((encPSIInstance x).length + 1 : ℕ) : ℝ) ^ 0 + ((x.n + 2 : ℕ) : ℝ) ^ (g x.k))) := by
    refine hdec_time.mono 1 (fun x => ?_) (fun x => by positivity)
    simp only [Nat.cast_one, one_mul, pow_zero]
    have hnp : 0 ≤ ((x.n + 2 : ℕ) : ℝ) ^ (g x.k) := by positivity
    have hfk : f x.k ≤ max (f x.k) 0 := le_max_left _ _
    have hnn : 0 ≤ max (f x.k) 0 := le_max_right _ _
    nlinarith
  exact DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp (f := fun k => max (f k) 0)
    hg 0 (fun x _ => hdec_iff x) hdec_time'

/-- **ETH lower bound for `PSI`** (Marx 2010 Corollary 6.3 / Bringmann–Marx 2016): assuming `ETH`,
no algorithm decides `PSI` in time `O(f(k) * (n + 2)^(g(k)))` for any `f` and any
`g(k) = o(k / log k)`. -/
theorem ETH.not_decidableInTimeO_PSI (hETH : ETH) {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬DecidableInTimeO PSI encPSIInstance
      (fun x => f x.k * ((x.n + 2 : ℕ) : ℝ) ^ (g x.k)) :=
  fun h => ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_PSI_subexp hg h)

end Papers.arxiv_2601_05166

