module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.ClassicalEstimation
public import Papers.arxiv_2608_19158.OracleHashSubst
public import Papers.arxiv_2608_19158.OraclePrefix

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

/-!
# Classical Estimation of Expected Acceptance Probabilities and Interval Query-Weight Sums

This module formalizes `claim:approx_expectation` (`oracle-implications.tex:54-82`) and
`claim:approx_set_sum` (`oracle-implications.tex:87-101`) of `arXiv:2608.19158`, uniformly
supporting both `PromiseBPP = PromiseBQP` and `PromiseQNC ⊆ PromiseQuasi` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.approxExpSamples`, `approxExpDenom`, `approxExpectProg`:
  random-oracle acceptance-probability expectation estimator (`claim:approx_expectation`).
* `Papers.arxiv_2608_19158.approxSetSumDenom`, `approxSetSumProg`: interval query-weight sum
  estimator (`claim:approx_set_sum`).

## Main results

* `Papers.arxiv_2608_19158.isPPTOn_approxExpectProg`, `approxExpectProg_error_le`,
  `claim_approx_expectation`: formal version of `claim:approx_expectation`.
* `Papers.arxiv_2608_19158.isPPTOn_approxSetSumProg`, `approxSetSumProg_error_le`,
  `claim_approx_set_sum`: formal version of `claim:approx_set_sum`.
-/

public section

open scoped BigOperators ENNReal unitInterval
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 3: Generic Expectation Estimator (`claim:approx_expectation`) -/

/-- Sample count `S = 8 * (conf + 2) * (2 * max invTau 1)^2` for `approxExpectProg`. -/
@[expose] def approxExpSamples (invTau conf : ℕ) : ℕ :=
  8 * (conf + 2) * (2 * max invTau 1) ^ 2

lemma approxExpSamples_eq (invTau conf : ℕ) :
    approxExpSamples invTau conf = 8 * (conf + 2) * (2 * max invTau 1) ^ 2 := rfl

/-- Integer denominator for `approxExpectProg`: `S * estGrid (2 * max invTau 1)`. -/
@[expose] def approxExpDenom (invTau conf : ℕ) : ℕ :=
  approxExpSamples invTau conf * estGrid (2 * max invTau 1)

lemma approxExpDenom_eq (invTau conf : ℕ) :
    approxExpDenom invTau conf = approxExpSamples invTau conf * estGrid (2 * max invTau 1) := rfl

/-- Input type for `approxExpectProg`: `((C, x), (invTau, (conf, budget)))`. -/
abbrev ApproxExpIn := (LayeredOracleCircuit × List Bool) × (ℕ × ℕ × ℕ)

/-- Canonical polynomial-time encoding for `ApproxExpIn`. -/
abbrev encApproxExpIn : ApproxExpIn ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary (encPair encUnary encUnary))

/-- Generic classical estimator for `𝔼 y, (C.toParallelQuantumAlg x).acceptProb y`
(`claim:approx_expectation`): samples `S` independent `2 * d * t`-wise independent trinomial
polynomial hash functions, substitutes each into `C` via `substHashCircuit`, estimates each
resulting pure circuit via `classicalEstimateProg`, and returns the integer sum of estimates
(with implicit denominator `approxExpDenom invTau conf`). -/
noncomputable def approxExpectProg (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : ApproxExpIn) : ProbComp ℕ :=
  let C := p.1.1
  let x := p.1.2
  let invTau := p.2.1
  let conf := p.2.2.1
  let budget := p.2.2.2
  let S := approxExpSamples invTau conf
  let invInner := 2 * max invTau 1
  let confInner := conf + Nat.clog 2 S + 1
  let k := 2 * (C.effectiveRounds * C.effectiveSlots)
  let D := 2 * trinomialLimb C.queryWidth
  do
    let vals ← OracleComp.replicate S (do
      let coeffs ← OracleComp.replicate k (BitString.sampleList D)
      let H := substHashCircuit C (trinomialLimb C.queryWidth) coeffs
      classicalEstimateProg dec ((H, x), (invInner, (confInner, budget))))
    pure vals.sum

private lemma pt_approxExpSamples :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ approxExpSamples p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'
  have hE := pt_estGrid.comp h1
  dsimp only [Function.comp_def] at hE
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.unary_add' h2 (ComputableInPolyTime.const 2)))
    ((ComputableInPolyTime.unary_pow 2).comp hE)

/-- Strict PPT certificate for `approxExpectProg` from any strict PPT decider `dec`. -/
theorem isPPTOn_approxExpectProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsPPTOn encApproxExpIn encUnary (approxExpectProg dec) := by
  have hC : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.1.1) encApproxExpIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'
  have hx : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.1.2) encApproxExpIn encBits :=
    ComputableInPolyTime.id'.fst'.snd'
  have hinv : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.2.1) encApproxExpIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hconf : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.2.2.1) encApproxExpIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hbud : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.2.2.2) encApproxExpIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'
  have hS := pt_approxExpSamples.comp (hinv.prod hconf)
  have hinvIn := pt_estGrid.comp hinv
  have hR := computableInPolyTime_effectiveRounds.comp hC
  have hT := computableInPolyTime_effectiveSlots.comp hC
  have hqw : ComputableInPolyTime (fun p : ApproxExpIn ↦ p.1.1.queryWidth)
      encApproxExpIn encUnary := by
    open scoped LayeredOracleCircuit in
    exact (by fun_prop : ComputableInPolyTime LayeredOracleCircuit.queryWidth
      encLayeredOracleCircuit encUnary).comp hC
  have hlimb := computableInPolyTime_trinomialLimb.comp hqw
  dsimp only [Function.comp_def] at hS hinvIn hR hT hlimb
  have hk : ComputableInPolyTime
      (fun p : ApproxExpIn ↦ 2 * (p.1.1.effectiveRounds * p.1.1.effectiveSlots))
      encApproxExpIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_mul' hR hT)
  have hD : ComputableInPolyTime
      (fun p : ApproxExpIn ↦ 2 * trinomialLimb p.1.1.queryWidth) encApproxExpIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlimb
  have hconfIn : ComputableInPolyTime
      (fun p : ApproxExpIn ↦ p.2.2.1 + Nat.clog 2 (approxExpSamples p.2.1 p.2.2.1) + 1)
      encApproxExpIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hconf (computableInPolyTime_clog2.comp hS))
      (ComputableInPolyTime.const 1)
  have hcoeffs : IsPPTOn encApproxExpIn (encList encBits) (fun p : ApproxExpIn ↦
      OracleComp.replicate (2 * (p.1.1.effectiveRounds * p.1.1.effectiveSlots))
        (BitString.sampleList (2 * trinomialLimb p.1.1.queryWidth))) :=
    hD.sampleList.replicate hk
  let encPairC := encPair encApproxExpIn (encList encBits)
  have hp1 : ComputableInPolyTime (fun q : ApproxExpIn × List (List Bool) ↦ q.1)
      encPairC encApproxExpIn := ComputableInPolyTime.id'.fst'
  have hcs : ComputableInPolyTime (fun q : ApproxExpIn × List (List Bool) ↦ q.2)
      encPairC (encList encBits) := ComputableInPolyTime.id'.snd'
  have hH := computableInPolyTime_substHashCircuit.comp
    ((hC.comp hp1).prod ((hlimb.comp hp1).prod hcs))
  dsimp only [Function.comp_def] at hH
  have hEstArg : ComputableInPolyTime
      (fun q : ApproxExpIn × List (List Bool) ↦
        ((substHashCircuit q.1.1.1 (trinomialLimb q.1.1.1.queryWidth) q.2, q.1.1.2),
         (2 * max q.1.2.1 1,
          (q.1.2.2.1 + Nat.clog 2 (approxExpSamples q.1.2.1 q.1.2.2.1) + 1, q.1.2.2.2))))
      encPairC encEstCircIn :=
    (hH.prod (hx.comp hp1)).prod
      ((hinvIn.comp hp1).prod ((hconfIn.comp hp1).prod (hbud.comp hp1)))
  have hbody : IsPPTOn encApproxExpIn encUnary (fun p : ApproxExpIn ↦ do
      let coeffs ← OracleComp.replicate (2 * (p.1.1.effectiveRounds * p.1.1.effectiveSlots))
        (BitString.sampleList (2 * trinomialLimb p.1.1.queryWidth))
      let H := substHashCircuit p.1.1 (trinomialLimb p.1.1.queryWidth) coeffs
      classicalEstimateProg dec ((H, p.1.2),
        (2 * max p.2.1 1, (p.2.2.1 + Nat.clog 2 (approxExpSamples p.2.1 p.2.2.1) + 1, p.2.2.2)))) :=
    hcoeffs.bind_with ((isPPTOn_classicalEstimateProg hdec).preprocess hEstArg)
  exact ((hbody.replicate hS).map computableInPolyTime_listSum).congr fun p ↦ by
    unfold approxExpectProg
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]; rfl

/-- Every output in the support of `approxExpectProg` is at most `approxExpDenom invTau conf`. -/
lemma approxExpectProg_le_denom
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) (p : ApproxExpIn) {val : ℕ}
    (hval : val ∈ (ProbComp.eval (approxExpectProg dec p)).support) :
    val ≤ approxExpDenom p.2.1 p.2.2.1 := by
  unfold approxExpectProg at hval
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hval
  obtain ⟨vals, hvals, hpure⟩ := hval
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
  subst hpure
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hvals
  have hle_each : ∀ v ∈ vals, v ≤ estGrid (2 * max p.2.1 1) := fun v hv ↦ by
    have hsup := hmem v hv
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsup
    obtain ⟨coeffs, _, hcnt⟩ := hsup
    exact classicalEstimateProg_le_estGrid dec _ hcnt
  have hsum_le : vals.sum ≤ vals.length * estGrid (2 * max p.2.1 1) := by
    calc vals.sum ≤ (vals.map fun _ ↦ estGrid (2 * max p.2.1 1)).sum := by
          simpa using List.sum_le_sum fun v hv ↦ hle_each v hv
      _ = vals.length * estGrid (2 * max p.2.1 1) := by
          simp [List.map_const', List.sum_replicate, smul_eq_mul]
  rw [hlen] at hsum_le
  exact hsum_le

/-- **Core accuracy and failure-probability guarantee for `approxExpectProg`**: whenever `dec`
correctly decides every amplified hash-substituted circuit `qncAmplify (substHashCircuit C r coeffs)
x k ℓ` (for every coefficient vector `coeffs` of length `2 * C.effectiveRounds * C.effectiveSlots`
with `2 * trinomialLimb C.queryWidth`-bit entries) at `budget`, `approxExpectProg` estimates
`𝔼 y, (C.toParallelQuantumAlg x).acceptProb y` within `< 1 / invTau` except with probability
`≤ (1 / 2) ^ conf`. -/
theorem approxExpectProg_error_le
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredOracleCircuit} {x : List Bool} (hC : C.WellFormed x.length)
    {invTau conf budget : ℕ} (hinv : 1 ≤ invTau)
    (hdec_ok : ∀ (words : Fin (2 * (C.effectiveRounds * C.effectiveSlots)) →
        BitString (2 * trinomialLimb C.queryWidth)),
      let H := substHashCircuit C (trinomialLimb C.queryWidth) ((List.ofFn words).map List.ofFn)
      ∀ idx < estGrid (2 * max invTau 1),
        let A := qncAmplify H x (estAmpCopies (2 * max invTau 1))
          ((idx + 1) * (8 * estGrid (2 * max invTau 1)))
        (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
        (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3)) :
    ((ProbComp.eval (approxExpectProg dec ((C, x), (invTau, conf, budget)))).toOuterMeasure
      {val | (1 : ℝ) / invTau ≤
        |(val : ℝ) / approxExpDenom invTau conf -
          𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
            (C.toParallelQuantumAlg x).acceptProb y|}).toReal ≤
      (1 / 2 : ℝ) ^ conf := by
  set S := approxExpSamples invTau conf
  set invInner := 2 * max invTau 1
  set E := estGrid invInner
  set confInner := conf + Nat.clog 2 S + 1
  set k := 2 * (C.effectiveRounds * C.effectiveSlots)
  set D := 2 * trinomialLimb C.queryWidth
  set μ := 𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
    (C.toParallelQuantumAlg x).acceptProb y
  have hinvIn_eq : invInner = 2 * invTau := by simp [invInner, max_eq_left hinv]
  have hS_pos : 0 < S := by
    dsimp only [S, approxExpSamples]
    have : 1 ≤ max invTau 1 := le_max_right _ _
    positivity
  have hE_pos : 0 < E := by simp only [E, estGrid_eq]; omega
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hER : (0 : ℝ) < E := Nat.cast_pos.mpr hE_pos
  have hinvR : (0 : ℝ) < invTau := by exact_mod_cast (by omega : 0 < invTau)
  -- Express `approxExpectProg` as drawing `S` independent hash seeds, then running
  -- `classicalEstimateProg`.
  let sampleSeed : ProbComp (List (List Bool)) := OracleComp.replicate k (BitString.sampleList D)
  let runOne (coeffs : List (List Bool)) : ProbComp ℕ :=
    classicalEstimateProg dec
      ((substHashCircuit C (trinomialLimb C.queryWidth) coeffs, x), (invInner, confInner, budget))
  let oneTrial : ProbComp (List (List Bool) × ℕ) := do
    let coeffs ← sampleSeed
    let v ← runOne coeffs
    pure (coeffs, v)
  have hprog_eq : ProbComp.eval (approxExpectProg dec ((C, x), (invTau, conf, budget))) =
      (ProbComp.eval (OracleComp.replicate S oneTrial)).map (fun ps ↦ (ps.map Prod.snd).sum) := by
    unfold approxExpectProg
    dsimp only
    rw [ProbComp.eval_bind]
    have hmap : (ProbComp.eval (OracleComp.replicate S (do
          let coeffs ← sampleSeed
          runOne coeffs))).bind (fun vals ↦ ProbComp.eval (pure vals.sum)) =
        (ProbComp.eval (OracleComp.replicate S (do
          let coeffs ← sampleSeed
          runOne coeffs))).map List.sum := by
      simp only [ProbComp.eval_pure]; rfl
    change (ProbComp.eval (OracleComp.replicate S (do
        let coeffs ← sampleSeed
        runOne coeffs))).bind (fun vals ↦ ProbComp.eval (pure vals.sum)) = _
    rw [hmap, ← ProbComp.eval_map]
    have heq_inner : ProbComp.eval (Prod.snd <$> oneTrial) =
        ProbComp.eval (do let coeffs ← sampleSeed; runOne coeffs) := by
      simp [oneTrial, ProbComp.eval_bind]
    have hrep_eq : ∀ n, ProbComp.eval (OracleComp.replicate n (Prod.snd <$> oneTrial)) =
        ProbComp.eval (OracleComp.replicate n (do let coeffs ← sampleSeed; runOne coeffs)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map, heq_inner, ih]
    rw [ProbComp.eval_map, ← hrep_eq S, OracleComp.replicate_map, ProbComp.eval_map, PMF.map_comp]
    rfl
  -- Split into (A) Hoeffding concentration of the `S` hash samples and (B) union bound on the
  -- `S` inner estimates.
  let pOf (coeffs : List (List Bool)) : ℝ :=
    (substHashCircuit C (trinomialLimb C.queryWidth) coeffs).acceptProb x
  -- Event (A): empirical mean of `pOf coeffs` deviates from `μ` by `≥ 1 / (2 * invTau)`.
  have hhoeff_bad :
      ((ProbComp.eval (OracleComp.replicate S oneTrial)).toOuterMeasure
        {ps | 1 / (2 * (invTau : ℝ)) ≤ |(ps.map (fun q ↦ pOf q.1)).sum / S - μ|}).toReal ≤
        (1 / 2 : ℝ) ^ (conf + 1) := by
    have hfsts : (ProbComp.eval (OracleComp.replicate S oneTrial)).map (List.map Prod.fst) =
        ProbComp.eval (OracleComp.replicate S sampleSeed) := by
      rw [← ProbComp.eval_map, ← OracleComp.replicate_map]
      have hfst1 : ProbComp.eval (Prod.fst <$> oneTrial) = ProbComp.eval sampleSeed := by
        have h1 : ProbComp.eval (Prod.fst <$> oneTrial) =
            (ProbComp.eval sampleSeed).bind fun a ↦ PMF.map (fun _ : ℕ ↦ a) (runOne a).eval := by
          simp [oneTrial, ProbComp.eval_bind]
        rw [h1]
        have hconst : ∀ a, PMF.map (fun _ : ℕ ↦ a) (runOne a).eval = PMF.pure a := fun a ↦
          PMF.bind_const (runOne a).eval (PMF.pure a)
        simp_rw [hconst]
        exact PMF.bind_pure _
      have hrep : ∀ n, ProbComp.eval (OracleComp.replicate n (Prod.fst <$> oneTrial)) =
          ProbComp.eval (OracleComp.replicate n sampleSeed) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map, hfst1, ih]
      exact hrep S
    have hpre : {ps : List (List (List Bool) × ℕ) |
          1 / (2 * (invTau : ℝ)) ≤ |((ps.map Prod.fst).map pOf).sum / S - μ|} =
        (List.map Prod.fst) ⁻¹' {cs : List (List (List Bool)) |
          1 / (2 * (invTau : ℝ)) ≤ |(cs.map pOf).sum / S - μ|} := rfl
    have hcast_ps : {ps : List (List (List Bool) × ℕ) |
          1 / (2 * (invTau : ℝ)) ≤ |(ps.map (fun q ↦ pOf q.1)).sum / S - μ|} =
        (List.map Prod.fst) ⁻¹' {cs : List (List (List Bool)) |
          1 / (2 * (invTau : ℝ)) ≤ |(cs.map pOf).sum / S - μ|} := by
      ext ps; simp [List.map_map, Function.comp_def]
    change ((ProbComp.eval (OracleComp.replicate S oneTrial)).toOuterMeasure
      {ps | 1 / (2 * (invTau : ℝ)) ≤ |(ps.map (fun q ↦ pOf q.1)).sum / S - μ|}).toReal ≤ _
    rw [hcast_ps, ← PMF.toOuterMeasure_map_apply, hfsts]
    -- Transport `OracleComp.replicate S sampleSeed` to uniform `Fin S → (Fin k → BitString D)`.
    let Seed := Fin k → BitString D
    let encSeed : Seed → List (List Bool) := fun words ↦ (List.ofFn words).map List.ofFn
    have hlaw_seed : ProbComp.eval sampleSeed = (PMF.uniformOfFintype Seed).map encSeed :=
      ProbComp.eval_replicate_sampleList k D
    rw [ProbComp.eval_replicate_of_uniform S sampleSeed encSeed hlaw_seed,
      PMF.toOuterMeasure_map_apply]
    let score : Seed → ℝ := fun words ↦ pOf (encSeed words)
    have hscore_bd : ∀ w : Seed, |score w| ≤ 1 := fun w ↦ by
      rw [abs_of_nonneg (LayeredCircuit.acceptProb_nonneg _ _)]
      exact LayeredCircuit.acceptProb_le_one _ _
    have hexp_eq : 𝔼 w : Seed, score w = μ := expect_acceptProb_substHashCircuit_eq hC
    have hhoeff := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := S)
      score hscore_bd (γ := 1 / (2 * (invTau : ℝ))) (by positivity)
    rw [hexp_eq] at hhoeff
    have htoReal := (ENNReal.le_ofReal_iff_toReal_le
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hhoeff
    have hev_eq : (fun seeds : Fin S → Seed ↦ List.ofFn fun i ↦ encSeed (seeds i)) ⁻¹'
        {cs | 1 / (2 * (invTau : ℝ)) ≤ |(cs.map pOf).sum / S - μ|} =
        {seeds : Fin S → Seed |
          1 / (2 * (invTau : ℝ)) ≤ |(∑ j : Fin S, score (seeds j)) / S - μ|} := by
      ext seeds
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_ofFn, Function.comp_def,
        List.sum_ofFn, score]
    rw [hev_eq]
    refine htoReal.trans ?_
    -- `2 * exp(-(S * (1 / (2 * invTau))^2) / 2) = 2 * exp(-4 * (conf + 2)) ≤ (1 / 2)^(conf + 1)`.
    have hexp_val : -((S : ℝ) * (1 / (2 * (invTau : ℝ))) ^ 2) / 2 = -4 * ((conf : ℝ) + 2) := by
      have hS_eq : (S : ℝ) = 8 * ((conf : ℝ) + 2) * (2 * (invTau : ℝ)) ^ 2 := by
        dsimp only [S, approxExpSamples]
        rw [max_eq_left hinv]; push_cast; ring
      rw [hS_eq]; field_simp [hinvR.ne']; ring
    rw [hexp_val]
    have hexp4 : Real.exp (-4) ≤ 1 / 2 := exp_neg_four_le.trans (by norm_num)
    have hnat_mul : -4 * ((conf : ℝ) + 2) = ((conf + 2 : ℕ) : ℝ) * (-4) := by push_cast; ring
    rw [hnat_mul, Real.exp_nat_mul]
    calc 2 * (Real.exp (-4)) ^ (conf + 2)
        ≤ 2 * (1 / 2 : ℝ) ^ (conf + 2) := by gcongr
      _ = (1 / 2 : ℝ) ^ (conf + 1) := by rw [pow_succ]; ring
  -- Event (B): at least one of the `S` inner calls to `classicalEstimateProg` fails.
  have hinner_bad :
      ((ProbComp.eval (OracleComp.replicate S oneTrial)).toOuterMeasure
        {ps | ¬ ∀ q ∈ ps, |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))}).toReal ≤
        (1 / 2 : ℝ) ^ (conf + 1) := by
    have hone : ((ProbComp.eval oneTrial).toOuterMeasure
        {q | ¬ |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))}).toReal ≤
        (1 / 2 : ℝ) ^ confInner := by
      dsimp only [oneTrial]
      rw [ProbComp.eval_bind]
      have hlaw : ProbComp.eval sampleSeed =
          (PMF.uniformOfFintype (Fin k → BitString D)).map
            (fun words ↦ (List.ofFn words).map List.ofFn) :=
        ProbComp.eval_replicate_sampleList k D
      rw [hlaw, PMF.bind_map]
      have hle_b := Cslib.Probability.PMF.toOuterMeasure_bind_le
        (PMF.uniformOfFintype (Fin k → BitString D))
        (fun words ↦ ProbComp.eval (do
          let v ← runOne ((List.ofFn words).map List.ofFn)
          pure (((List.ofFn words).map List.ofFn), v)))
        {q | ¬ |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))}
        (error := ENNReal.ofReal ((1 / 2 : ℝ) ^ confInner)) (fun words ↦ by
          rw [ENNReal.le_ofReal_iff_toReal_le
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)]
          rw [ProbComp.eval_bind]
          have hmp : (ProbComp.eval (runOne ((List.ofFn words).map List.ofFn))).bind
              (fun v ↦ ProbComp.eval (pure (((List.ofFn words).map List.ofFn), v))) =
              (ProbComp.eval (runOne ((List.ofFn words).map List.ofFn))).map
                (fun v ↦ (((List.ofFn words).map List.ofFn), v)) := by
            simp only [ProbComp.eval_pure]; rfl
          rw [hmp, PMF.toOuterMeasure_map_apply]
          have hHwf : (substHashCircuit C (trinomialLimb C.queryWidth)
              ((List.ofFn words).map List.ofFn)).WellFormed x.length :=
            wellFormed_substHashCircuit hC (trinomialLimb_pos C.queryWidth)
              (le_two_mul_trinomialLimb C.queryWidth) _
          have herr := classicalEstimateProg_error_le hHwf (invEps := invInner) (conf := confInner)
            (budget := budget) (by omega) (hdec_ok words)
          refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun v hv ↦ ?_).trans herr
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt, pOf] at hv ⊢
          have hcast : (invInner : ℝ) = 2 * (invTau : ℝ) := by exact_mod_cast hinvIn_eq
          rwa [hcast])
      exact (ENNReal.le_ofReal_iff_toReal_le
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hle_b
    have hrep := toOuterMeasure_replicate_bad_le oneTrial
      (fun q ↦ |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))) S (by positivity) hone
    exact hrep.trans (by
      have h1 : confInner = (conf + 1) + Nat.clog 2 S := by dsimp only [confInner]; omega
      rw [h1]; exact nat_mul_half_pow_clog_le S (conf + 1))
  -- Combine (A) and (B) by union bound + triangle inequality.
  rw [hprog_eq, PMF.toOuterMeasure_map_apply]
  have hsub : (fun ps : List (List (List Bool) × ℕ) ↦ (ps.map Prod.snd).sum) ⁻¹'
        {val | (1 : ℝ) / invTau ≤ |(val : ℝ) / approxExpDenom invTau conf - μ|} ∩
        (ProbComp.eval (OracleComp.replicate S oneTrial)).support ⊆
      {ps | 1 / (2 * (invTau : ℝ)) ≤ |(ps.map (fun q ↦ pOf q.1)).sum / S - μ|} ∪
      {ps | ¬ ∀ q ∈ ps, |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))} := by
    intro ps ⟨hbad, hsupp⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
    rcases hnot with ⟨hA, hB⟩
    have hlen : ps.length = S := ((ProbComp.mem_support_replicate_iff _ _ _).mp hsupp).1
    have hdenom : (approxExpDenom invTau conf : ℝ) = (S : ℝ) * (E : ℝ) := by
      dsimp only [approxExpDenom, S, E, invInner]; push_cast; ring
    have hdiff_le : |((ps.map Prod.snd).sum : ℝ) / (approxExpDenom invTau conf : ℝ) -
        (ps.map (fun q ↦ pOf q.1)).sum / (S : ℝ)| < 1 / (2 * (invTau : ℝ)) := by
      have hsum_diff : ((ps.map Prod.snd).sum : ℝ) / ((S : ℝ) * (E : ℝ)) -
          (ps.map (fun q ↦ pOf q.1)).sum / (S : ℝ) =
          (ps.map fun q ↦ (q.2 : ℝ) / (E : ℝ) - pOf q.1).sum / (S : ℝ) := by
        have h1 : ((ps.map Prod.snd).sum : ℝ) / (E : ℝ) - (ps.map (fun q ↦ pOf q.1)).sum =
            (ps.map fun q ↦ (q.2 : ℝ) / (E : ℝ) - pOf q.1).sum := by
          clear hbad hsupp hlen hA hB
          induction ps with
          | nil => simp
          | cons q rest ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            rw [add_div]; linarith
        rw [div_mul_eq_div_div, div_right_comm, ← sub_div, h1]
      rw [hdenom, hsum_diff, abs_div, abs_of_pos hSR, div_lt_iff₀ hSR]
      have htri : |(ps.map fun q ↦ (q.2 : ℝ) / (E : ℝ) - pOf q.1).sum| ≤
          (ps.map fun q ↦ |(q.2 : ℝ) / (E : ℝ) - pOf q.1|).sum := by
        clear hbad hsupp hlen hA hB hsum_diff
        induction ps with
        | nil => simp
        | cons q rest ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [abs_add_le ((q.2 : ℝ) / (E : ℝ) - pOf q.1)
            (rest.map fun q ↦ (q.2 : ℝ) / (E : ℝ) - pOf q.1).sum, ih]
      have hlt_sum : (ps.map fun q ↦ |(q.2 : ℝ) / (E : ℝ) - pOf q.1|).sum <
          (ps.length : ℝ) * (1 / (2 * (invTau : ℝ))) := by
        have hpos_len : 0 < ps.length := by omega
        clear hbad hsupp hlen hA hsum_diff htri
        induction ps with
        | nil => simp at hpos_len
        | cons q rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hq := hB q (List.mem_cons_self ..)
          cases rest with
          | nil => simpa using hq
          | cons q2 r2 =>
            have hrest := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)) (Nat.succ_pos _)
            linarith
      rw [hlen] at hlt_sum
      linarith
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad
    have htri := abs_sub_le ((ps.map Prod.snd).sum / (approxExpDenom invTau conf : ℝ))
      ((ps.map (fun q ↦ pOf q.1)).sum / (S : ℝ)) μ
    have hhalf : 1 / (2 * (invTau : ℝ)) + 1 / (2 * (invTau : ℝ)) = 1 / (invTau : ℝ) := by
      field_simp [hinvR.ne']; ring
    linarith
  let pRep := ProbComp.eval (OracleComp.replicate S oneTrial)
  have hinter : pRep.toOuterMeasure
      ((fun ps : List (List (List Bool) × ℕ) ↦ (ps.map Prod.snd).sum) ⁻¹'
        {val | (1 : ℝ) / invTau ≤ |(val : ℝ) / approxExpDenom invTau conf - μ|}) =
      pRep.toOuterMeasure
        (((fun ps : List (List (List Bool) × ℕ) ↦ (ps.map Prod.snd).sum) ⁻¹'
          {val | (1 : ℝ) / invTau ≤ |(val : ℝ) / approxExpDenom invTau conf - μ|}) ∩
          pRep.support) :=
    pRep.toOuterMeasure_apply_eq_of_inter_support_eq (by simp)
  have hle_un : (pRep.toOuterMeasure
        ((fun ps : List (List (List Bool) × ℕ) ↦ (ps.map Prod.snd).sum) ⁻¹'
          {val | (1 : ℝ) / invTau ≤ |(val : ℝ) / approxExpDenom invTau conf - μ|})).toReal ≤
      (pRep.toOuterMeasure
        {ps | 1 / (2 * (invTau : ℝ)) ≤ |(ps.map (fun q ↦ pOf q.1)).sum / S - μ|}).toReal +
      (pRep.toOuterMeasure
        {ps | ¬ ∀ q ∈ ps, |(q.2 : ℝ) / E - pOf q.1| < 1 / (2 * (invTau : ℝ))}).toReal := by
    rw [hinter]
    have h1 := (pRep.toOuterMeasure.mono hsub).trans
      (MeasureTheory.measure_union_le (μ := pRep.toOuterMeasure) _ _)
    exact ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  have hpow : (1 / 2 : ℝ) ^ (conf + 1) + (1 / 2 : ℝ) ^ (conf + 1) = (1 / 2 : ℝ) ^ conf := by
    rw [pow_succ]; ring
  linarith [hle_un, hhoeff_bad, hinner_bad, hpow]

/-- **`claim:approx_expectation` (`oracle-implications.tex:54-82`)**: assuming
`PromiseBPP = PromiseBQP`, there is a strict PPT algorithm taking a layered quantum oracle circuit
`C`, input `x`, inverse accuracy `invTau`, and confidence `conf` in unary, estimating
`𝔼 y, (C.toParallelQuantumAlg x).acceptProb y` within `< 1 / invTau` with probability at least
`1 - (1 / 2) ^ conf`. -/
theorem claim_approx_expectation (hEq : PromiseBPP = PromiseBQP) :
    ∃ est : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) → ProbComp ℕ,
      IsPPTOn (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
        encUnary est ∧
      (∀ C x invTau conf val,
        val ∈ (ProbComp.eval (est ((C, x), (invTau, conf)))).support →
          val ≤ approxExpDenom invTau conf) ∧
      ∀ C x invTau conf, C.WellFormed x.length → 1 ≤ invTau →
        ((ProbComp.eval (est ((C, x), (invTau, conf)))).toOuterMeasure
          {val | (1 : ℝ) / invTau ≤
            |(val : ℝ) / approxExpDenom invTau conf -
              𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                (C.toParallelQuantumAlg x).acceptProb y|}).toReal ≤
          (1 / 2 : ℝ) ^ conf := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  have hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec :=
    hM.preprocess (computableInPolyTime_encodeBQPCircuit.comp ComputableInPolyTime.id'.fst')
  let est : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) → ProbComp ℕ :=
    fun p ↦ approxExpectProg dec (p.1, (p.2.1, p.2.2, 0))
  have hest : IsPPTOn
      (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
      encUnary est :=
    (isPPTOn_approxExpectProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.prod
        (ComputableInPolyTime.id'.snd'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.prod (ComputableInPolyTime.const 0))))
  refine ⟨est, hest, fun C x invTau conf val hval ↦
    approxExpectProg_le_denom dec ((C, x), (invTau, conf, 0)) hval,
    fun C x invTau conf hC hinv ↦ approxExpectProg_error_le hC hinv fun words idx _ ↦ ?_⟩
  set H := substHashCircuit C (trinomialLimb C.queryWidth) ((List.ofFn words).map List.ofFn)
  have hHwf : H.WellFormed x.length :=
    wellFormed_substHashCircuit hC (trinomialLimb_pos C.queryWidth)
      (le_two_mul_trinomialLimb C.queryWidth) _
  set A := qncAmplify H x (estAmpCopies (2 * max invTau 1))
    ((idx + 1) * (8 * estGrid (2 * max invTau 1)))
  have hAwf : A.WellFormed 0 := wellFormed_qncAmplify hHwf _ _
  constructor
  · intro hyes
    exact hMyes (encodeBQPCircuit A [])
      (mem_CircuitAcceptPromise_yes.mpr ⟨A, [], hAwf, rfl, hyes⟩)
  · intro hno
    have hnot := hMno (encodeBQPCircuit A [])
      (mem_CircuitAcceptPromise_no.mpr ⟨A, [], hAwf, rfl, hno⟩)
    rw [ProbComp.probability_not] at hnot
    linarith

/-! ### Part 4: Interval Query-Weight Sum Estimator (`claim:approx_set_sum`) -/

/-- Integer denominator for `approxSetSumProg`: equals `approxExpDenom (P * max invEps 1)
(conf + ⌈log₂ P⌉)` where `P = C.effectiveRounds * C.effectiveSlots`. -/
@[expose] def approxSetSumDenom (C : LayeredOracleCircuit) (invEps conf : ℕ) : ℕ :=
  let P := C.effectiveRounds * C.effectiveSlots
  approxExpDenom (P * max invEps 1) (conf + Nat.clog 2 P)

lemma approxSetSumDenom_eq (C : LayeredOracleCircuit) (invEps conf : ℕ) :
    approxSetSumDenom C invEps conf =
      approxExpDenom (C.effectiveRounds * C.effectiveSlots * max invEps 1)
        (conf + Nat.clog 2 (C.effectiveRounds * C.effectiveSlots)) := rfl

/-- Input type for `approxSetSumProg`: `((C, x), ((aBits, bBits), (invEps, (conf, budget))))`. -/
abbrev ApproxSetSumIn :=
  (LayeredOracleCircuit × List Bool) × ((List Bool × List Bool) × (ℕ × ℕ × ℕ))

/-- Canonical polynomial-time encoding for `ApproxSetSumIn`. -/
abbrev encApproxSetSumIn : ApproxSetSumIn ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits)
    (encPair (encPair encBits encBits) (encPair encUnary (encPair encUnary encUnary)))

/-- Generic classical estimator for interval sums of expected slot-summed query weights
(`claim:approx_set_sum`): sums `approxExpectProg` over `prefixIntervalCircuit C x r j aBits bBits`
for all `(r, j) ∈ [0, C.effectiveRounds) × [0, C.effectiveSlots)`. -/
noncomputable def approxSetSumProg (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : ApproxSetSumIn) : ProbComp ℕ :=
  let C := p.1.1
  let x := p.1.2
  let aBits := p.2.1.1
  let bBits := p.2.1.2
  let invEps := p.2.2.1
  let conf := p.2.2.2.1
  let budget := p.2.2.2.2
  let R := C.effectiveRounds
  let T := C.effectiveSlots
  let P := R * T
  let invTau := P * max invEps 1
  let confEach := conf + Nat.clog 2 P
  let pairs := (List.range R).flatMap fun r ↦ (List.range T).map fun j ↦ (r, j)
  do
    let vals ← pairs.mapM fun rj ↦
      approxExpectProg dec
        ((prefixIntervalCircuit C x rj.1 rj.2 aBits bBits, []), (invTau, (confEach, budget)))
    pure vals.sum

/-- Strict PPT certificate for `approxSetSumProg` from any strict PPT decider `dec`. -/
theorem isPPTOn_approxSetSumProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsPPTOn encApproxSetSumIn encUnary (approxSetSumProg dec) := by
  have hC : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.1.1) encApproxSetSumIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'
  have hx : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.1.2) encApproxSetSumIn encBits :=
    ComputableInPolyTime.id'.fst'.snd'
  have ha : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.2.1.1) encApproxSetSumIn encBits :=
    ComputableInPolyTime.id'.snd'.fst'.fst'
  have hb : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.2.1.2) encApproxSetSumIn encBits :=
    ComputableInPolyTime.id'.snd'.fst'.snd'
  have hinv : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.2.2.1) encApproxSetSumIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hconf : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.2.2.2.1)
      encApproxSetSumIn encUnary := ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have hbud : ComputableInPolyTime (fun p : ApproxSetSumIn ↦ p.2.2.2.2)
      encApproxSetSumIn encUnary := ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hR := computableInPolyTime_effectiveRounds.comp hC
  have hT := computableInPolyTime_effectiveSlots.comp hC
  dsimp only [Function.comp_def] at hR hT
  have hP := ComputableInPolyTime.unary_mul' hR hT
  have hmax := pt_max_unary_one.comp hinv
  dsimp only [Function.comp_def] at hmax
  have hinvTau := ComputableInPolyTime.unary_mul' hP hmax
  have hlogP := computableInPolyTime_clog2.comp hP
  dsimp only [Function.comp_def] at hlogP
  have hconfEach := ComputableInPolyTime.unary_add' hconf hlogP
  have hpairs : ComputableInPolyTime
      (fun p : ApproxSetSumIn ↦
        (List.range p.1.1.effectiveRounds).flatMap fun r ↦
          (List.range p.1.1.effectiveSlots).map fun j ↦ (r, j))
      encApproxSetSumIn (encList (encPair encUnary encUnary)) := by
    let encPR := encPair encApproxSetSumIn encUnary
    have h1 : ComputableInPolyTime (fun q : ApproxSetSumIn × ℕ ↦ q.1) encPR encApproxSetSumIn :=
      ComputableInPolyTime.id'.fst'
    have h2 : ComputableInPolyTime (fun q : ApproxSetSumIn × ℕ ↦ q.2) encPR encUnary :=
      ComputableInPolyTime.id'.snd'
    have hinner : ComputableInPolyTime
        (fun q : ApproxSetSumIn × ℕ ↦ (List.range q.1.1.1.effectiveSlots).map fun j ↦ (q.2, j))
        encPR (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.mapWith
        (ComputableInPolyTime.id'.fst'.snd'.prod ComputableInPolyTime.id'.snd')
        ComputableInPolyTime.id'
        ((hT.comp h1).trans ComputableInPolyTime.range)
    exact ComputableInPolyTime.flatMapWithInput (hR.trans ComputableInPolyTime.range) hinner
  let encQ := encPair encApproxSetSumIn (encPair encUnary encUnary)
  have hq1 : ComputableInPolyTime (fun q : ApproxSetSumIn × (ℕ × ℕ) ↦ q.1)
      encQ encApproxSetSumIn := ComputableInPolyTime.id'.fst'
  have hr : ComputableInPolyTime (fun q : ApproxSetSumIn × (ℕ × ℕ) ↦ q.2.1) encQ encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hj : ComputableInPolyTime (fun q : ApproxSetSumIn × (ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have hpref := computableInPolyTime_prefixIntervalCircuit.comp
    ((hC.comp hq1).prod ((hx.comp hq1).prod
      (hr.prod (hj.prod ((ha.comp hq1).prod (hb.comp hq1))))))
  dsimp only [Function.comp_def] at hpref
  have hcallArg : ComputableInPolyTime
      (fun q : ApproxSetSumIn × (ℕ × ℕ) ↦
        ((prefixIntervalCircuit q.1.1.1 q.1.1.2 q.2.1 q.2.2 q.1.2.1.1 q.1.2.1.2, ([] : List Bool)),
         (q.1.1.1.effectiveRounds * q.1.1.1.effectiveSlots * max q.1.2.2.1 1,
          (q.1.2.2.2.1 + Nat.clog 2 (q.1.1.1.effectiveRounds * q.1.1.1.effectiveSlots),
           q.1.2.2.2.2))))
      encQ encApproxExpIn :=
    (hpref.prod (ComputableInPolyTime.const ([] : List Bool))).prod
      ((hinvTau.comp hq1).prod ((hconfEach.comp hq1).prod (hbud.comp hq1)))
  have hstep : IsPPTOn encQ encUnary (fun q : ApproxSetSumIn × (ℕ × ℕ) ↦
      approxExpectProg dec
        ((prefixIntervalCircuit q.1.1.1 q.1.1.2 q.2.1 q.2.2 q.1.2.1.1 q.1.2.1.2, []),
         (q.1.1.1.effectiveRounds * q.1.1.1.effectiveSlots * max q.1.2.2.1 1,
          (q.1.2.2.2.1 + Nat.clog 2 (q.1.1.1.effectiveRounds * q.1.1.1.effectiveSlots),
           q.1.2.2.2.2)))) :=
    (isPPTOn_approxExpectProg hdec).preprocess hcallArg
  have hmapM := IsPPTOn.mapMWith (input := encApproxSetSumIn)
    (element := encPair encUnary encUnary) (output := encUnary)
    (program := fun p rj ↦
      approxExpectProg dec
        ((prefixIntervalCircuit p.1.1 p.1.2 rj.1 rj.2 p.2.1.1 p.2.1.2, []),
         (p.1.1.effectiveRounds * p.1.1.effectiveSlots * max p.2.2.1 1,
          (p.2.2.2.1 + Nat.clog 2 (p.1.1.effectiveRounds * p.1.1.effectiveSlots),
           p.2.2.2.2))))
    hstep hpairs
  exact (hmapM.map computableInPolyTime_listSum).congr fun p ↦ by
    unfold approxSetSumProg
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]; rfl

/-- **Core accuracy and failure-probability guarantee for `approxSetSumProg`**: estimates
`intervalWeight (fun i ↦ 𝔼 y, (C.toParallelQuantumAlg x).slotTotalIndexWeight y i) a b` within
`< 1 / invEps` except with probability `≤ (1 / 2) ^ conf`. -/
theorem approxSetSumProg_error_le
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredOracleCircuit} {x aBits bBits : List Bool} (hC : C.WellFormed x.length)
    {invEps conf budget : ℕ} (hinv : 1 ≤ invEps)
    (hdec_ok : ∀ (r : Fin C.effectiveRounds) (j : Fin C.effectiveSlots),
      let P := prefixIntervalCircuit C x r.val j.val aBits bBits
      let invTau := C.effectiveRounds * C.effectiveSlots * max invEps 1
      ∀ (words : Fin (2 * (P.effectiveRounds * P.effectiveSlots)) →
          BitString (2 * trinomialLimb P.queryWidth)),
        let H := substHashCircuit P (trinomialLimb P.queryWidth) ((List.ofFn words).map List.ofFn)
        ∀ idx < estGrid (2 * max invTau 1),
          let A := qncAmplify H [] (estAmpCopies (2 * max invTau 1))
            ((idx + 1) * (8 * estGrid (2 * max invTau 1)))
          (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
          (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3)) :
    let a := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ aBits.getD k false)
    let b := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ bBits.getD k false)
    ((ProbComp.eval (approxSetSumProg dec
        ((C, x), ((aBits, bBits), (invEps, conf, budget))))).toOuterMeasure
      {val | (1 : ℝ) / invEps ≤
        |(val : ℝ) / approxSetSumDenom C invEps conf -
          intervalWeight
            (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
              𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                (C.toParallelQuantumAlg x).slotTotalIndexWeight y i) a b|}).toReal ≤
      (1 / 2 : ℝ) ^ conf := by
  intro a b
  set R := C.effectiveRounds
  set T := C.effectiveSlots
  set P := R * T
  set invTau := P * max invEps 1
  set confEach := conf + Nat.clog 2 P
  set denom := approxSetSumDenom C invEps conf
  have hR_pos : 0 < R := by dsimp only [R]; rw [C.effectiveRounds_eq]; omega
  have hT_pos : 0 < T := by dsimp only [T]; rw [C.effectiveSlots_eq]; omega
  have hP_pos : 0 < P := Nat.mul_pos hR_pos hT_pos
  have hinvTau_pos : 1 ≤ invTau := by
    have : 1 ≤ max invEps 1 := le_max_right _ _
    exact Nat.mul_pos hP_pos this
  have hdenom_pos : (0 : ℝ) < denom := by
    simp only [denom, approxSetSumDenom, approxExpDenom, approxExpSamples, estGrid_eq]
    have : 1 ≤ max invTau 1 := le_max_right _ _
    positivity
  let pairs := (List.range R).flatMap fun r ↦ (List.range T).map fun j ↦ (r, j)
  have hpairs_len : pairs.length = P := by
    simp [pairs, P, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  let target (rj : ℕ × ℕ) : ℝ :=
    if h : rj.1 < R ∧ rj.2 < T then
      𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
            a ≤ i.val ∧ i.val < b),
          (C.toParallelQuantumAlg x).slotRoundIndexWeight ⟨rj.1, h.1⟩ ⟨rj.2, h.2⟩ y i
    else 0
  let prog (rj : ℕ × ℕ) : ProbComp ℕ :=
    approxExpectProg dec
      ((prefixIntervalCircuit C x rj.1 rj.2 aBits bBits, []), (invTau, confEach, budget))
  let good (rj : ℕ × ℕ) (v : ℕ) : Prop :=
    |(v : ℝ) / denom - target rj| < 1 / (invTau : ℝ)
  have hstep : ∀ rj ∈ pairs,
      ((ProbComp.eval (prog rj)).toOuterMeasure {v | ¬ good rj v}).toReal ≤
        (1 / 2 : ℝ) ^ confEach := by
    intro rj hrj
    obtain ⟨r, hr, hrj'⟩ := List.mem_flatMap.mp hrj
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrj'
    have hr' : r < R := List.mem_range.mp hr
    have hj' : j < T := List.mem_range.mp hj
    set PC := prefixIntervalCircuit C x r j aBits bBits
    have hPC_wf : PC.WellFormed ([] : List Bool).length :=
      wellFormed_prefixIntervalCircuit hC r j aBits bBits
    have herr := approxExpectProg_error_le (x := []) hPC_wf hinvTau_pos (conf := confEach)
      (budget := budget) (hdec_ok ⟨r, hr'⟩ ⟨j, hj'⟩)
    -- Show `𝔼 y, (PC.toParallelQuantumAlg []).acceptProb y = target (r, j)`.
    have hexp_PC :
        (𝔼 y : Fin (2 ^ (PC.queryWidth + 1) - 1) → Bool,
          (PC.toParallelQuantumAlg []).acceptProb y) = target (r, j) := by
      have hm_le : PC.queryWidth ≤ C.queryWidth :=
        queryWidth_prefixIntervalCircuit_le C x r j aBits bBits
      dsimp only [target]
      rw [dite_eq_left ⟨hr', hj'⟩]
      -- Both sides equal the expectation over `Fin (2 ^ (C.queryWidth + 1) - 1) → Bool` because
      -- `acceptProb_prefixIntervalCircuit` depends only on `oracleOfFinVec`.
      have hpoint : ∀ (O : Oracle),
          (PC.toParallelQuantumAlg []).acceptProb (oracleFinVec PC.queryWidth O) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                a ≤ i.val ∧ i.val < b),
              (C.toParallelQuantumAlg x).slotRoundIndexWeight ⟨r, hr'⟩ ⟨j, hj'⟩
                (oracleFinVec C.queryWidth O) i := fun O ↦ by
        rw [PC.toParallelQuantumAlg_acceptProb hPC_wf]
        exact acceptProb_prefixIntervalCircuit hC O ⟨r, hr'⟩ ⟨j, hj'⟩ aBits bBits
      -- Compare expectations over `y : Fin N_P → Bool` and `y' : Fin N_C → Bool` via restriction.
      let Np := 2 ^ (PC.queryWidth + 1) - 1
      let Nc := 2 ^ (C.queryWidth + 1) - 1
      have hNp_le_Nc : Np ≤ Nc := Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1
      let proj : (Fin Nc → Bool) → (Fin Np → Bool) :=
        fun y i ↦ y ⟨i.val, lt_of_lt_of_le i.isLt hNp_le_Nc⟩
      have hproj_eq : ∀ y : Fin Nc → Bool,
          (PC.toParallelQuantumAlg []).acceptProb (proj y) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin Nc ↦ a ≤ i.val ∧ i.val < b),
              (C.toParallelQuantumAlg x).slotRoundIndexWeight ⟨r, hr'⟩ ⟨j, hj'⟩ y i := fun y ↦ by
        let O : Oracle := fun w ↦
          if hw : 1 ≤ encodeQueryNat w ∧ encodeQueryNat w ≤ Nc then
            y ⟨encodeQueryNat w - 1, by omega⟩
          else false
        have hO := hpoint O
        have hOC : oracleFinVec C.queryWidth O = y := by
          funext i
          rw [oracleFinVec_apply]
          dsimp only [O]
          have h1 : 1 ≤ encodeQueryNat (queryWordOfFin C.queryWidth i) ∧
              encodeQueryNat (queryWordOfFin C.queryWidth i) ≤ Nc := by
            rw [encodeQueryNat_queryWordOfFin]; omega
          rw [dite_eq_left h1]
          congr 1; ext; simp only [encodeQueryNat_queryWordOfFin]; omega
        have hOP : oracleFinVec PC.queryWidth O = proj y := by
          funext i
          rw [oracleFinVec_apply]
          dsimp only [O, proj]
          have h1 : 1 ≤ encodeQueryNat (queryWordOfFin PC.queryWidth i) ∧
              encodeQueryNat (queryWordOfFin PC.queryWidth i) ≤ Nc := by
            rw [encodeQueryNat_queryWordOfFin]; omega
          rw [dite_eq_left h1]
          congr 1; ext; simp only [encodeQueryNat_queryWordOfFin]; omega
        rwa [hOC, hOP] at hO
      change (𝔼 z : Fin Np → Bool, (PC.toParallelQuantumAlg []).acceptProb z) =
        𝔼 y : Fin Nc → Bool,
          ∑ i ∈ Finset.univ.filter (fun i : Fin Nc ↦ a ≤ i.val ∧ i.val < b),
            (C.toParallelQuantumAlg x).slotRoundIndexWeight ⟨r, hr'⟩ ⟨j, hj'⟩ y i
      simp_rw [← hproj_eq]
      -- `proj` is a coordinate projection, so every fiber has equal cardinality `2 ^ (Nc - Np)`.
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
        Finset.card_univ, Finset.card_univ]
      have hfiber : ∀ z : Fin Np → Bool,
          (Finset.univ.filter fun y : Fin Nc → Bool ↦ proj y = z).card = 2 ^ (Nc - Np) := fun z ↦ by
        let e : {y : Fin Nc → Bool // proj y = z} ≃ (Fin (Nc - Np) → Bool) :=
          { toFun := fun ⟨y, _⟩ t ↦ y ⟨Np + t.val, by omega⟩
            invFun := fun tail ↦
              ⟨fun i ↦ if hi : i.val < Np then z ⟨i.val, hi⟩ else tail ⟨i.val - Np, by omega⟩,
               funext fun i ↦ by simp [proj, i.isLt]⟩
            left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun i ↦ by
              dsimp only
              by_cases hi : i.val < Np
              · rw [dite_eq_left hi, ← hy]
              · rw [dite_eq_right hi]; congr 1; ext; dsimp only; omega)
            right_inv := fun tail ↦ funext fun t ↦ by
              dsimp only
              rw [dite_eq_right (by omega : ¬ (Np + t.val < Np))]
              congr 1; ext; dsimp only; omega }
        have hcard1 := Fintype.card_subtype (fun y : Fin Nc → Bool ↦ proj y = z)
        rw [← hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsum_eq : ∑ y : Fin Nc → Bool, (PC.toParallelQuantumAlg []).acceptProb (proj y) =
          (2 ^ (Nc - Np) : ℝ) * ∑ z : Fin Np → Bool, (PC.toParallelQuantumAlg []).acceptProb z := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        calc ∑ y ∈ Finset.univ.filter (fun y ↦ proj y = z),
                (PC.toParallelQuantumAlg []).acceptProb (proj y)
            = ∑ _y ∈ Finset.univ.filter (fun y ↦ proj y = z),
                (PC.toParallelQuantumAlg []).acceptProb z :=
                Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
          _ = ((Finset.univ.filter (fun y ↦ proj y = z)).card : ℝ) *
                (PC.toParallelQuantumAlg []).acceptProb z := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 ^ (Nc - Np) : ℝ) * (PC.toParallelQuantumAlg []).acceptProb z := by
                rw [hfiber z]; push_cast; rfl
      rw [hsum_eq, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin]
      have hpow_split : (2 : ℝ) ^ Nc = (2 : ℝ) ^ (Nc - Np) * (2 : ℝ) ^ Np := by
        rw [← pow_add, Nat.sub_add_cancel hNp_le_Nc]
      push_cast
      rw [hpow_split, mul_div_mul_left _ _ (by positivity)]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun v hv ↦ ?_).trans herr
    simp only [Set.mem_ofPred_eq, good, not_lt] at hv ⊢
    rwa [hexp_PC]
  -- Sum of `target rj` over `pairs` equals
  -- `intervalWeight (fun i ↦ 𝔼 y, slotTotalIndexWeight y i) a b`.
  have hsum_target : (pairs.map target).sum =
      intervalWeight
        (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
          𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
            (C.toParallelQuantumAlg x).slotTotalIndexWeight y i) a b := by
    have hlist_sum : (pairs.map target).sum =
        ∑ r : Fin R, ∑ j : Fin T,
          𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                a ≤ i.val ∧ i.val < b),
              (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i := by
      have hflat_sum : ∀ {α : Type} (l : List α) (g : α → List ℝ),
          (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := fun l g ↦ by
        induction l with
        | nil => simp
        | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
      have hmap_range : ∀ (n : ℕ) (f : ℕ → ℝ),
          ((List.range n).map f).sum = ∑ k : Fin n, f k.val := fun n f ↦ by
        rw [← List.sum_ofFn]; congr 1
        refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
      simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hflat_sum, hmap_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hmap_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [target]
      rw [dite_eq_left ⟨r.isLt, j.isLt⟩]
    rw [hlist_sum, intervalWeight_eq, ← Finset.sum_filter]
    simp_rw [ParallelQuantumAlg.slotTotalIndexWeight_eq, Finset.expect_eq_sum_div_card,
      Finset.card_univ, ← Finset.sum_div]
    congr 1
    calc ∑ r : Fin R, ∑ j : Fin T,
            ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                  a ≤ i.val ∧ i.val < b),
                (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i
        = ∑ r : Fin R, ∑ j : Fin T,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                a ≤ i.val ∧ i.val < b),
              ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
              a ≤ i.val ∧ i.val < b),
            ∑ r : Fin R, ∑ j : Fin T,
              ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i := by
          calc ∑ r : Fin R, ∑ j : Fin T,
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                      a ≤ i.val ∧ i.val < b),
                    ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                      (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i
              = ∑ r : Fin R,
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                      a ≤ i.val ∧ i.val < b),
                    ∑ j : Fin T, ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                      (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i :=
                Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
              a ≤ i.val ∧ i.val < b),
            ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
              ∑ r : Fin R, ∑ j : Fin T,
                (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ r : Fin R, ∑ j : Fin T, ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                  (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i
              = ∑ r : Fin R, ∑ y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool, ∑ j : Fin T,
                  (C.toParallelQuantumAlg x).slotRoundIndexWeight r j y i :=
                Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
  -- Union bound over `pairs` and triangle inequality.
  have hmap_bad := toOuterMeasure_mapM_bad_le prog good pairs (by positivity) hstep
  rw [hpairs_len] at hmap_bad
  have hunion : ((ProbComp.eval (pairs.mapM prog)).toOuterMeasure
      {vals | ¬ List.Forall₂ good pairs vals}).toReal ≤ (1 / 2 : ℝ) ^ conf :=
    hmap_bad.trans (nat_mul_half_pow_clog_le P conf)
  unfold approxSetSumProg
  dsimp only
  rw [ProbComp.eval_bind]
  have hmap : (ProbComp.eval (pairs.mapM prog)).bind (fun vals ↦ ProbComp.eval (pure vals.sum)) =
      (ProbComp.eval (pairs.mapM prog)).map List.sum := by
    simp only [ProbComp.eval_pure]; rfl
  change (((ProbComp.eval (pairs.mapM prog)).bind
      (fun vals ↦ ProbComp.eval (pure vals.sum))).toOuterMeasure _).toReal ≤ _
  rw [hmap, PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun vals hbad ↦ ?_).trans hunion
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
  intro hfa
  rw [← hsum_target] at hbad
  have hdiff_lt : |(vals.sum : ℝ) / (denom : ℝ) - (pairs.map target).sum| <
      (pairs.length : ℝ) * (1 / (invTau : ℝ)) := by
    have hgen : ∀ (ps : List (ℕ × ℕ)) (vs : List ℕ), List.Forall₂ good ps vs → 0 < ps.length →
        |(vs.sum : ℝ) / (denom : ℝ) - (ps.map target).sum| <
          (ps.length : ℝ) * (1 / (invTau : ℝ)) := fun ps vs hfa' ↦ by
      induction hfa' with
      | nil => intro hpos; simp at hpos
      | cons h1 hrest ih =>
        rename_i rj v l vs'
        intro _
        simp only [List.sum_cons, List.map_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
        rw [add_div]
        have htri : |((v : ℝ) / denom + (vs'.sum : ℝ) / denom) -
            (target rj + (l.map target).sum)| ≤
            |(v : ℝ) / denom - target rj| + |(vs'.sum : ℝ) / denom - (l.map target).sum| := by
          rw [show ((v : ℝ) / denom + (vs'.sum : ℝ) / denom) - (target rj + (l.map target).sum) =
              ((v : ℝ) / denom - target rj) + ((vs'.sum : ℝ) / denom - (l.map target).sum) by ring]
          exact abs_add_le _ _
        cases hrest with
        | nil =>
          simp only [List.sum_nil, List.map_nil, Nat.cast_zero, zero_div, sub_zero, add_zero,
            List.length_nil] at htri ⊢
          linarith [h1]
        | cons h2 h3 =>
          have hih := ih (Nat.succ_pos _)
          linarith [h1, hih, htri]
    exact hgen pairs vals hfa (by omega)
  have hinvTau_eq : (invTau : ℝ) = (P : ℝ) * (invEps : ℝ) := by
    dsimp only [invTau]; rw [max_eq_left hinv]; push_cast; ring
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
  have hinvR : (0 : ℝ) < invEps := by exact_mod_cast (by omega : 0 < invEps)
  rw [hpairs_len, hinvTau_eq] at hdiff_lt
  have hsimp : (P : ℝ) * (1 / ((P : ℝ) * (invEps : ℝ))) = 1 / (invEps : ℝ) := by
    field_simp [hPR.ne', hinvR.ne']
  linarith

/-- **`claim:approx_set_sum` (`oracle-implications.tex:87-101`)**: assuming
`PromiseBPP = PromiseBQP`, there is a strict PPT algorithm taking `(C, x)`, interval endpoints
`(aBits, bBits)`, inverse accuracy `invEps`, and confidence `conf`, estimating the interval sum
of expected slot-summed query weights within `< 1 / invEps` with probability at least
`1 - (1 / 2) ^ conf`. -/
theorem claim_approx_set_sum (hEq : PromiseBPP = PromiseBQP) :
    ∃ est : (LayeredOracleCircuit × List Bool) × ((List Bool × List Bool) × (ℕ × ℕ)) → ProbComp ℕ,
      IsPPTOn
        (encPair (encPair encLayeredOracleCircuit encBits)
          (encPair (encPair encBits encBits) (encPair encUnary encUnary)))
        encUnary est ∧
      ∀ C x aBits bBits invEps conf, C.WellFormed x.length → 1 ≤ invEps →
        let a := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ aBits.getD k false)
        let b := lsbValue ((List.range (C.queryWidth + 1)).map fun k ↦ bBits.getD k false)
        ((ProbComp.eval (est ((C, x), ((aBits, bBits), (invEps, conf))))).toOuterMeasure
          {val | (1 : ℝ) / invEps ≤
            |(val : ℝ) / approxSetSumDenom C invEps conf -
              intervalWeight
                (fun i : Fin (2 ^ (C.queryWidth + 1) - 1) ↦
                  𝔼 y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                    (C.toParallelQuantumAlg x).slotTotalIndexWeight y i) a b|}).toReal ≤
          (1 / 2 : ℝ) ^ conf := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  have hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec :=
    hM.preprocess (computableInPolyTime_encodeBQPCircuit.comp ComputableInPolyTime.id'.fst')
  let est : (LayeredOracleCircuit × List Bool) × ((List Bool × List Bool) × (ℕ × ℕ)) →
      ProbComp ℕ :=
    fun p ↦ approxSetSumProg dec (p.1, (p.2.1, (p.2.2.1, p.2.2.2, 0)))
  have hest : IsPPTOn
      (encPair (encPair encLayeredOracleCircuit encBits)
        (encPair (encPair encBits encBits) (encPair encUnary encUnary)))
      encUnary est :=
    (isPPTOn_approxSetSumProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.prod
        (ComputableInPolyTime.id'.snd'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.fst'.prod
            (ComputableInPolyTime.id'.snd'.snd'.snd'.prod (ComputableInPolyTime.const 0)))))
  have hdec_all : ∀ (A : LayeredCircuit), A.WellFormed 0 →
      (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), 0)]) ∧
      (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), 0)] ≤ 1 / 3) := fun A hAwf ↦ by
    constructor
    · intro hyes
      exact hMyes (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_yes.mpr ⟨A, [], hAwf, rfl, hyes⟩)
    · intro hno
      have hnot := hMno (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_no.mpr ⟨A, [], hAwf, rfl, hno⟩)
      rw [ProbComp.probability_not] at hnot
      linarith
  refine ⟨est, hest, fun C x aBits bBits invEps conf hC hinv ↦
    approxSetSumProg_error_le hC hinv fun r j words idx _ ↦ ?_⟩
  have hPwf : (prefixIntervalCircuit C x r.val j.val aBits bBits).WellFormed 0 :=
    wellFormed_prefixIntervalCircuit hC r.val j.val aBits bBits
  have hHwf : (substHashCircuit (prefixIntervalCircuit C x r.val j.val aBits bBits)
      (trinomialLimb (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth)
      ((List.ofFn words).map List.ofFn)).WellFormed ([] : List Bool).length :=
    wellFormed_substHashCircuit hPwf
      (trinomialLimb_pos (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth)
      (le_two_mul_trinomialLimb (prefixIntervalCircuit C x r.val j.val aBits bBits).queryWidth) _
  exact hdec_all _ (wellFormed_qncAmplify (x := []) hHwf _ _)

end Papers.arxiv_2608_19158
