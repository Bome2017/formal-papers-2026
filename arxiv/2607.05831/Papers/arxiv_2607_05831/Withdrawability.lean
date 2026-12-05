module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05831.Unforgeability

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical Withdrawability of the Publicly-Verifiable Core (Section 3.1)

This module proves Theorem 3 (`thm:withdraw`, L510–540) of *Withdrawability in Fiat–Shamir
with aborts constructions* (`arXiv:2607.05831`) under standard Lean axioms, together with its
collision-free / fresh-challenge specialization used in Proposition 1.

## Main definitions

* `Papers.arxiv_2607_05831.withdrawOverwriteGame`,
  `Papers.arxiv_2607_05831.withdrawOverwriteAdv`: the fresh-challenge withdrawability game
  and advantage where signing queries use `wSignOverwrite` (no `H_M` cache collisions).

## Main results

* `Papers.arxiv_2607_05831.publicCore_withdraw_le`: Theorem 3 (`thm:withdraw`), proving
  `Adv^{Withdraw}_{WS}(A) ≤ 1/2 + (qW + 1) * ε_zk + (qW + 1) * (qHM + qW + 1) / 2^α`
  against any computationally unbounded adversary (including one holding `sk_v`).
* `Papers.arxiv_2607_05831.publicCore_withdraw_overwrite_le`: collision-free specialization
  giving `≤ 1/2 + (qW + 1) * ε_zk` (exact `1/2` when `ε_zk = 0`).
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

section Theorem3

variable {PP SigPK SigSK EK DK Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}

/-- Combined oracle specification for Stage 1 + Challenge + Stage 2 of the withdrawability game:
`.inl (μ, isChallenge)` invokes `WSign` (recording `μ ∈ M` iff `isChallenge = false`), and
`.inr q` invokes `H_M`. -/
private abbrev WithdrawCombinedSpec (Msg Comm PK CoreSig Digest : Type) :
    OracleSpec ((Msg × Bool) ⊕ CoreHashQuery Msg Comm PK) :=
  (fun _ : Msg × Bool => CoreSig) ⊕ₒ (fun _ : CoreHashQuery Msg Comm PK => Digest)

private def liftWithdrawStage {Msg Comm PK CoreSig Digest α : Type}
    (prog : ProbOracleComp (WithdrawSpec Msg Comm PK CoreSig Digest) α) :
    ProbOracleComp (WithdrawCombinedSpec Msg Comm PK CoreSig Digest) α :=
  OracleComp.substitute
    (fun
      | .inl n => OracleComp.query (Sum.inl n)
      | .inr (.inl μ) => ProbOracleComp.query (Sum.inl (μ, false))
      | .inr (.inr q) => ProbOracleComp.query (Sum.inr q))
    prog

private def withdrawCombinedProg
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    (pp : PP) (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux) :
    ProbOracleComp (WithdrawCombinedSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) (Bool × Msg) :=
  do
    let res1 ← liftWithdrawStage (A.stage1 pp π aux)
    let σb ← ProbOracleComp.query (Sum.inl (res1.1, true))
    let b' ← liftWithdrawStage (A.stage2 res1.2 σb)
    return (b', res1.1)

private noncomputable def withdrawCombinedHandler
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (distHM : PMF Digest)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) :
    (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK)) →
    StateT (List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) PMF
      (WithdrawCombinedSpec Msg Comm (FullPK SigPK EK) CoreSig Digest q)
  | .inl (μ, isChal) => fun (cacheHM, M) =>
      (wSignStep μ cacheHM).map fun (σ, cacheHM') =>
        (σ, (cacheHM', if isChal then M else μ :: M))
  | .inr q => fun (cacheHM, M) =>
      (memoize (fun _ => distHM) q cacheHM).map fun (d, cacheHM') => (d, (cacheHM', M))

private theorem runWith_liftWithdrawStage
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (distHM : PMF Digest)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)))
    {α : Type}
    (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) α)
    (st : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) :
    ProbOracleComp.runWith (withdrawCombinedHandler distHM wSignStep) (liftWithdrawStage prog) st =
      ProbOracleComp.runWith (withdrawHandler distHM wSignStep) prog st := by
  induction prog using OracleComp.induction generalizing st with
  | pure a => simp [liftWithdrawStage, ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      simp only [liftWithdrawStage, OracleComp.substitute_bind, OracleComp.substitute_query]
      let H₁ := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
        (withdrawCombinedHandler distHM wSignStep)
      let H₂ := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
        (withdrawHandler distHM wSignStep)
      change OracleComp.runWith H₁ (OracleComp.query (Sum.inl n) >>= _) st =
        OracleComp.runWith H₂ (OracleComp.query (Sum.inl n) >>= _) st
      rw [OracleComp.runWith_eq_run_interpret, OracleComp.runWith_eq_run_interpret,
        OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_bind]
      simp only [H₁, H₂, OracleComp.sumHandler]
      change ((ProbComp.unifOracle n).map (·, st)).bind _ =
        ((ProbComp.unifOracle n).map (·, st)).bind _
      rw [PMF.bind_map, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      change (OracleComp.interpret H₁ _).run st = (OracleComp.interpret H₂ _).run st
      rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
      exact ih a st
    | inr q =>
      rcases st with ⟨cacheHM, M⟩
      cases q with
      | inl μ =>
        simp only [liftWithdrawStage, OracleComp.substitute_bind, OracleComp.substitute_query]
        let H₂ := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
          (withdrawHandler distHM wSignStep)
        change ProbOracleComp.runWith _ (ProbOracleComp.query _ >>= _) (cacheHM, M) =
          OracleComp.runWith H₂ (OracleComp.query (Sum.inr (Sum.inl μ)) >>= _) (cacheHM, M)
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          OracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
        simp only [H₂, StateT.run, withdrawCombinedHandler,
          withdrawHandler_inl, Bool.false_eq_true, ↓reduceIte]
        refine congrArg (PMF.bind _) (funext fun p : CoreSig ×
            (List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) => ?_)
        change _ = (OracleComp.interpret H₂ (cont p.1)).run p.2
        rw [← OracleComp.runWith_eq_run_interpret]
        exact ih p.1 p.2
      | inr qM =>
        simp only [liftWithdrawStage, OracleComp.substitute_bind, OracleComp.substitute_query]
        let H₂ := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
          (withdrawHandler distHM wSignStep)
        change ProbOracleComp.runWith _ (ProbOracleComp.query _ >>= _) (cacheHM, M) =
          OracleComp.runWith H₂ (OracleComp.query (Sum.inr (Sum.inr qM)) >>= _) (cacheHM, M)
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          OracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
        simp only [H₂, StateT.run, withdrawCombinedHandler,
          withdrawHandler_inr]
        refine congrArg (PMF.bind _) (funext fun p : Digest ×
            (List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) => ?_)
        change _ = (OracleComp.interpret H₂ (cont p.1)).run p.2
        rw [← OracleComp.runWith_eq_run_interpret]
        exact ih p.1 p.2

private theorem withdrawRunConditional_eq_combined
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (distHM : PMF Digest)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    (pp : PP) (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux)
    (wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) :
    withdrawRunConditional distHM A pp π aux wSignStep =
      (ProbOracleComp.runWith (withdrawCombinedHandler distHM wSignStep)
        (withdrawCombinedProg A pp π aux) ([], [])).map
        fun ((b', μstar), (_, M₂)) => (b', decide (μstar ∉ M₂)) := by
  rw [withdrawRunConditional_eq]
  unfold withdrawCombinedProg
  rw [ProbOracleComp.runWith_bind, runWith_liftWithdrawStage]
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨μstar, st⟩, ⟨cache₁, M₁⟩⟩ => ?_)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [withdrawCombinedHandler, ↓reduceIte, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨σb, cache₂⟩ => ?_)
  rw [ProbOracleComp.runWith_bind, runWith_liftWithdrawStage, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨b', ⟨cache₃, M₂⟩⟩ => ?_)
  rw [ProbOracleComp.runWith_pure]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def]

private theorem isCostBounded_liftWithdrawStage
    {Msg Comm PK CoreSig Digest α : Type}
    (costW costH : ℕ)
    (prog : ProbOracleComp (WithdrawSpec Msg Comm PK CoreSig Digest) α) {d : ℕ}
    (hd : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => costW) (fun _ => costH))) prog d) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => costW) (fun _ => costH)))
      (liftWithdrawStage prog) d := by
  induction hd with
  | pure a n =>
    simp only [liftWithdrawStage, OracleComp.substitute_pure]
    exact OracleComp.IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    simp only [liftWithdrawStage]
    erw [OracleComp.substitute_bind, OracleComp.substitute_query]
    cases q with
    | inl k =>
      refine ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (WithdrawCombinedSpec Msg Comm PK CoreSig Digest))
        (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ : Msg × Bool => costW) (fun _ => costH)))
        (Sum.inl k)).bind fun a => ih a).mono ?_
      simp
    | inr q =>
      cases q with
      | inl μ =>
        refine ((ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => costW) (fun _ => costH))
          (Sum.inl (μ, false))).bind fun a => ih a).mono ?_
        simp [Nat.add_comm]
      | inr qM =>
        refine ((ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => costW) (fun _ => costH))
          (Sum.inr qM)).bind fun a => ih a).mono ?_
        simp [Nat.add_comm]

private theorem withdrawCombinedProg_bounds
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    (pp : PP) (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (withdrawCombinedProg A pp π aux) (qW₁ + qW₂ + 1) ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (withdrawCombinedProg A pp π aux) (qHM₁ + qHM₂) := by
  unfold withdrawCombinedProg
  constructor
  · have h1 := isCostBounded_liftWithdrawStage 1 0 (A.stage1 pp π aux) (hA.stage1WSign pp π aux)
    have hc : ∀ μstar, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (ProbOracleComp.query (spec := WithdrawCombinedSpec Msg Comm (FullPK SigPK EK)
          CoreSig Digest) (Sum.inl (μstar, true))) 1 :=
      fun μstar => ProbOracleComp.isCostBounded_query _ (Sum.inl (μstar, true))
    have h2 : ∀ st σb, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (liftWithdrawStage (A.stage2 st σb)) qW₂ :=
      fun st σb => isCostBounded_liftWithdrawStage 1 0 (A.stage2 st σb) (hA.stage2WSign st σb)
    have hres := h1.bind fun res1 =>
      (hc res1.1).bind fun σb =>
        (h2 res1.2 σb).bind fun b' => OracleComp.IsCostBounded.pure (b', res1.1) 0
    exact hres.mono (by omega)
  · have h1 := isCostBounded_liftWithdrawStage 0 1 (A.stage1 pp π aux) (hA.stage1HM pp π aux)
    have hc : ∀ μstar, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (ProbOracleComp.query (spec := WithdrawCombinedSpec Msg Comm (FullPK SigPK EK)
          CoreSig Digest) (Sum.inl (μstar, true))) 0 :=
      fun μstar => ProbOracleComp.isCostBounded_query _ (Sum.inl (μstar, true))
    have h2 : ∀ st σb, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (liftWithdrawStage (A.stage2 st σb)) qHM₂ :=
      fun st σb => isCostBounded_liftWithdrawStage 0 1 (A.stage2 st σb) (hA.stage2HM st σb)
    have hres := h1.bind fun res1 =>
      (hc res1.1).bind fun σb =>
        (h2 res1.2 σb).bind fun b' => OracleComp.IsCostBounded.pure (b', res1.1) 0
    exact hres.mono (by omega)

private noncomputable def withdrawStepLazy
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK))
    (st : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) :
    PMF (WithdrawCombinedSpec Msg Comm (FullPK SigPK EK) CoreSig Digest q ×
      ((List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) × Bool)) :=
  match q with
  | .inl (μ, isChal) =>
      (S.realCommit b sk π μ).bind fun w =>
        let qM : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
        let M' := if isChal then st.2 else μ :: st.2
        match st.1.lookup qM with
        | none =>
            (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) =>
              (σ, (((qM, g) :: st.1, M'), false))
        | some g₀ =>
            (S.realClash b sk π μ w g₀).map fun σ =>
              (σ, ((st.1, M'), true))
  | .inr qM =>
      (memoize (fun _ => S.distHMLaw) qM st.1).map fun (d, cache') =>
        (d, ((cache', st.2), false))

private noncomputable def withdrawStepOverwrite
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK))
    (st : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) :
    PMF (WithdrawCombinedSpec Msg Comm (FullPK SigPK EK) CoreSig Digest q ×
      ((List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) × Bool)) :=
  match q with
  | .inl (μ, isChal) =>
      (S.realCommit b sk π μ).bind fun w =>
        let qM : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
        let M' := if isChal then st.2 else μ :: st.2
        (S.realFreshGivenCommit b sk π μ w).map fun (σ, g) =>
          (σ, (((qM, g) :: st.1, M'), (st.1.lookup qM).isSome))
  | .inr qM =>
      (memoize (fun _ => S.distHMLaw) qM st.1).map fun (d, cache') =>
        (d, ((cache', st.2), false))

private theorem withdrawStepLazy_map_fst
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK) (π : FullPK SigPK EK × FullPK SigPK EK) (q st) :
    (withdrawStepLazy S b sk π q st).map (Prod.map id Prod.fst) =
      withdrawCombinedHandler S.distHMLaw (S.wSignLazy b sk π) q st := by
  cases q with
  | inl p =>
    rcases p with ⟨μ, isChal⟩
    simp only [withdrawStepLazy, withdrawCombinedHandler, PublicCoreScheme.wSignLazy_eq]
    rw [PMF.map_bind, PMF.map_bind]
    congr 1 with w
    cases st.1.lookup ⟨μ, w.1, w.2, π⟩ <;> simp [PMF.map_comp, Function.comp_def]
  | inr qM =>
    simp [withdrawStepLazy, withdrawCombinedHandler, PMF.map_comp, Function.comp_def]

private theorem withdrawStepOverwrite_map_fst
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK) (π : FullPK SigPK EK × FullPK SigPK EK) (q st) :
    (withdrawStepOverwrite S b sk π q st).map (Prod.map id Prod.fst) =
      withdrawCombinedHandler S.distHMLaw (S.wSignOverwrite b sk π) q st := by
  cases q with
  | inl p =>
    rcases p with ⟨μ, isChal⟩
    simp only [withdrawStepOverwrite, withdrawCombinedHandler, PublicCoreScheme.wSignOverwrite_eq,
      PublicCoreScheme.realFresh_eq_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def, Prod.map]
    rfl
  | inr qM =>
    simp [withdrawStepOverwrite, withdrawCombinedHandler, PMF.map_comp, Function.comp_def]

private theorem withdrawStep_agree
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (b : Bool) (sk : FullSK SigPK SigSK EK DK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (q st a st') :
    withdrawStepLazy S b sk π q st (a, (st', false)) =
      withdrawStepOverwrite S b sk π q st (a, (st', false)) := by
  cases q with
  | inl p =>
    rcases p with ⟨μ, isChal⟩
    simp only [withdrawStepLazy, withdrawStepOverwrite, PMF.bind_apply]
    congr 1 with w
    cases hlook : st.1.lookup ⟨μ, w.1, w.2, π⟩ with
    | none => simp only [Option.isSome_none]
    | some g₀ =>
      simp only [Option.isSome_some]
      have h0 : ∀ {β γ : Type} (p : PMF β) (f : β → γ ×
          ((List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg) × Bool)) (a₀ : γ),
          (∀ x, (f x).2.2 = true) →
          p.map f (a₀, (st', false)) = 0 := by
        intro β γ p f a₀ hf
        classical
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun x => ?_
        have hne : (a₀, (st', false)) ≠ f x := fun h =>
          Bool.false_ne_true (hf x ▸ congrArg (fun z => z.2.2) h)
        simp [hne]
      rw [h0 (S.realClash _ _ _ _ _ _) _ a (fun _ => rfl),
        h0 (S.realFreshGivenCommit _ _ _ _ _) _ a (fun _ => rfl)]
  | inr qM => rfl

private theorem closeTo_withdraw_lazy_overwrite
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    (pp : PP) (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux)
    {α qW₁ qW₂ qHM₁ qHM₂ : ℕ}
    (hminEnt : ∀ μ w, S.realCommit b sk π μ w ≤ ((2 : ℝ≥0∞) ^ α)⁻¹)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let qW := qW₁ + qW₂
    let qHM := qHM₁ + qHM₂
    CloseTo
      (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignLazy b sk π))
      (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignOverwrite b sk π))
      (((qW + 1) * (qHM + qW + 1) : ℕ) * ((2 : ℝ≥0∞) ^ α)⁻¹) := by
  intro qW qHM
  rw [withdrawRunConditional_eq_combined, withdrawRunConditional_eq_combined]
  refine CloseTo.map ?_ _
  let prog := withdrawCombinedProg A pp π aux
  have hiub := ProbOracleComp.identicalUntilBad_withBadFlag
    (withdrawStepLazy S b sk π) (withdrawStepOverwrite S b sk π) (withdrawStep_agree S b sk π)
  have hl := ProbOracleComp.runWith_withBadFlag_map_fst
    (withdrawStepLazy S b sk π) (withdrawCombinedHandler S.distHMLaw (S.wSignLazy b sk π))
    (withdrawStepLazy_map_fst S b sk π) prog ([], []) false
  have hr := ProbOracleComp.runWith_withBadFlag_map_fst
    (withdrawStepOverwrite S b sk π) (withdrawCombinedHandler S.distHMLaw (S.wSignOverwrite b sk π))
    (withdrawStepOverwrite_map_fst S b sk π) prog ([], []) false
  rw [← hl, ← hr]
  refine ((hiub.closeTo_run prog (([], []), false)).map (Prod.map id Prod.fst)).mono ?_
  have hbounds := withdrawCombinedProg_bounds A pp π aux hA
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (withdrawStepLazy S b sk π))
    (bad := OracleComp.FlagBad)
    (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 1))
    (fun st => st.1.1.length) (((2 : ℝ≥0∞) ^ α)⁻¹)
    (fun q ⟨st, fl⟩ hb => by
      have hbf : fl = false := Bool.eq_false_iff.mpr hb
      subst hbf
      rw [OracleComp.withBadFlag_false]
      cases q with
      | inl p =>
        rcases p with ⟨μ, isChal⟩
        simp only [Sum.elim_inl, one_mul]
        let badW : Set (Comm × Comm) :=
          {w | ∃ e ∈ st.1, e.1 = (⟨μ, w.1, w.2, π⟩ :
            CoreHashQuery Msg Comm (FullPK SigPK EK))}
        have hsub :
            (withdrawStepLazy S b sk π (.inl (μ, isChal)) st).toOuterMeasure
              {x | OracleComp.FlagBad x.2} ≤
            (S.realCommit b sk π μ).toOuterMeasure badW := by
          unfold withdrawStepLazy
          rw [PMF.toOuterMeasure_bind_apply,
            Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_le_tsum fun w => ?_
          by_cases hmem : w ∈ badW
          · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
            exact mul_le_of_le_one_right zero_le
              (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
          · simp only [Set.indicator_of_notMem hmem, mul_zero]
            have hnone : st.1.lookup (⟨μ, w.1, w.2, π⟩ :
                CoreHashQuery Msg Comm (FullPK SigPK EK)) = none := by
              cases hl : st.1.lookup ⟨μ, w.1, w.2, π⟩ with
              | none => rfl
              | some g₀ =>
                exfalso
                have hmem' : ∀ {K V : Type} [BEq K] [LawfulBEq K] (k : K) (v : V)
                    (l : List (K × V)), l.lookup k = some v → ∃ e ∈ l, e.1 = k := by
                  intro K V _ _ k v l
                  induction l with
                  | nil => intro h; simp at h
                  | cons hd tl ih =>
                    intro h
                    simp only [List.lookup] at h
                    cases hbeq : (k == hd.1)
                    · rw [hbeq] at h
                      obtain ⟨e, he, hke⟩ := ih h
                      exact ⟨e, List.mem_cons_of_mem _ he, hke⟩
                    · exact ⟨hd, List.mem_cons_self .., (eq_of_beq hbeq).symm⟩
                exact hmem (hmem' _ g₀ st.1 hl)
            rw [hnone, PMF.toOuterMeasure_map_apply]
            have hempty : (fun x : CoreSig × Digest =>
                (x.1, (((⟨μ, w.1, w.2, π⟩, x.2) :: st.1,
                  if isChal then st.2 else μ :: st.2), false))) ⁻¹'
                {x | OracleComp.FlagBad x.2} = ∅ := by
              ext x; simp [OracleComp.FlagBad]
            rw [hempty]; simp
        have hinj : Function.Injective (fun w : Comm × Comm =>
            (⟨μ, w.1, w.2, π⟩ : CoreHashQuery Msg Comm (FullPK SigPK EK))) := fun w₁ w₂ h => by
          cases w₁; cases w₂; cases h; rfl
        have hbound : ∀ q,
            ((S.realCommit b sk π μ).map
              (fun w => (⟨μ, w.1, w.2, π⟩ : CoreHashQuery Msg Comm (FullPK SigPK EK)))) q ≤
              ((2 : ℝ≥0∞) ^ α)⁻¹ := by
          intro q
          exact Cslib.RandomOracle.map_comp_apply_le_of_injective (g := id) hinj
            (fun w => by rw [PMF.map_id]; exact hminEnt μ w) q
        exact hsub.trans (Cslib.RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hbound st.1)
      | inr qM =>
        simp only [withdrawStepLazy, Sum.elim_inr, zero_mul, zero_add]
        rw [PMF.toOuterMeasure_map_apply]
        have hempty : (fun x : Digest × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) =>
            (x.1, ((x.2, st.2), false))) ⁻¹' {x | OracleComp.FlagBad x.2} = ∅ := by
          ext x; simp [OracleComp.FlagBad]
        rw [hempty]; simp)
    (fun q ⟨st, fl⟩ hb x hx _ => by
      have hbf : fl = false := Bool.eq_false_iff.mpr hb
      subst hbf
      rw [OracleComp.withBadFlag_false] at hx
      cases q with
      | inl p =>
        rcases p with ⟨μ, isChal⟩
        dsimp only [WithdrawCombinedSpec] at x hx
        simp only [withdrawStepLazy, Sum.elim_inl, add_zero] at hx ⊢
        rw [PMF.mem_support_bind_iff] at hx
        obtain ⟨w, _, hw⟩ := hx
        cases hlook : st.1.lookup ⟨μ, w.1, w.2, π⟩ with
        | none =>
          rw [hlook, PMF.mem_support_map_iff] at hw
          obtain ⟨_, _, rfl⟩ := hw
          simp
        | some g₀ =>
          rw [hlook, PMF.mem_support_map_iff] at hw
          obtain ⟨_, _, rfl⟩ := hw
          simp
      | inr qM =>
        dsimp only [WithdrawCombinedSpec] at x hx
        simp only [withdrawStepLazy, Sum.elim_inr, PMF.mem_support_map_iff] at hx ⊢
        obtain ⟨⟨d, c'⟩, hc', rfl⟩ := hx
        rcases (Cslib.RandomOracle.mem_support_memoize_iff _ _ _ _).mp hc' with
          ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; simp))
    hbounds.1 hbounds.2 (s := (([], []), false)) Bool.false_ne_true
  refine hbad.trans ?_
  simp only [List.length_nil, mul_zero, zero_add]
  gcongr
  have hle := choose_two_add_le (qW + 1) qHM
  have hrew : qW₁ + qW₂ + 1 = qW + 1 := rfl
  have hrew2 : qHM₁ + qHM₂ = qHM := rfl
  rw [hrew, hrew2]
  exact_mod_cast hle.trans_eq (by ring)

private theorem closeTo_withdraw_overwrite_sim
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    (pp : PP) (b : Bool) (sk : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux)
    {ε_zk : ℝ≥0} {qW₁ qW₂ qHM₁ qHM₂ : ℕ}
    (hsim : ∀ μ, CloseTo (S.realFresh b sk π μ) (S.simLaw π μ) ε_zk)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    CloseTo
      (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignOverwrite b sk π))
      (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignSimOverwrite π))
      ((qW₁ + qW₂ + 1 : ℕ) * (ε_zk : ℝ≥0∞)) := by
  rw [withdrawRunConditional_eq_combined, withdrawRunConditional_eq_combined]
  refine CloseTo.map ?_ _
  have hbounds := withdrawCombinedProg_bounds A pp π aux hA
  refine closeTo_runWith_of_step (Sum.elim (fun _ => 1) (fun _ => 0)) _ _ ε_zk (fun q st => ?_)
    (withdrawCombinedProg A pp π aux) hbounds.1 ([], [])
  cases q with
  | inl p =>
    rcases p with ⟨μ, isChal⟩
    simp only [withdrawCombinedHandler, Sum.elim_inl, Nat.cast_one, one_mul,
      PublicCoreScheme.wSignOverwrite_eq, PublicCoreScheme.wSignSimOverwrite_eq]
    exact ((hsim μ).map _).map _
  | inr qM =>
    simp only [withdrawCombinedHandler, Sum.elim_inr, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _

/-- Fresh-challenge withdrawability game where every signing call uses `wSignOverwrite`
(no `H_M` cache collisions). Used for the exact collision-free bound in Proposition 1. -/
noncomputable def withdrawOverwriteGame
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) : Game :=
  S.setup.bind fun pp =>
  (S.keyGen pp).bind fun kp₀ =>
  (S.keyGen pp).bind fun kp₁ =>
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  (PMF.uniformOfFintype Bool).bind fun b =>
    let sk := if b then kp₁.2 else kp₀.2
    (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignOverwrite b sk π)).map
      fun (b', fresh) => decide (b' = b) && fresh

/-- Expansion lemma for `withdrawOverwriteGame`. -/
theorem withdrawOverwriteGame_eq
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) :
    withdrawOverwriteGame S auxOf A =
      S.setup.bind fun pp =>
      (S.keyGen pp).bind fun kp₀ =>
      (S.keyGen pp).bind fun kp₁ =>
      let π := (kp₀.1, kp₁.1)
      let aux := auxOf kp₀ kp₁
      (PMF.uniformOfFintype Bool).bind fun b =>
        let sk := if b then kp₁.2 else kp₀.2
        (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignOverwrite b sk π)).map
          fun (b', fresh) => decide (b' = b) && fresh := by rfl

/-- Advantage in the fresh-challenge withdrawability game `withdrawOverwriteGame`. -/
noncomputable def withdrawOverwriteAdv
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) : ℝ≥0 :=
  Game.succProbability (withdrawOverwriteGame S auxOf A)

/-- Expansion lemma for `withdrawOverwriteAdv`. -/
theorem withdrawOverwriteAdv_eq
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St) :
    withdrawOverwriteAdv S auxOf A =
      Game.succProbability (withdrawOverwriteGame S auxOf A) := by rfl

private theorem withdraw_bit_bound (p₀ p₁ pS : Game) {δ : ℝ}
    (h0 : |(Game.succProbability p₀ : ℝ) - (Game.succProbability pS : ℝ)| ≤ δ)
    (h1 : |(Game.succProbability p₁ : ℝ) - (Game.succProbability pS : ℝ)| ≤ δ) :
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
      (if b then p₁ else p₀).map fun b' => decide (b' = b)) : ℝ) ≤ 1 / 2 + δ := by
  have hbeq := Game.succProbability_uniform_bool_beq (fun b => if b then p₁ else p₀)
  have hconv : ((PMF.uniformOfFintype Bool).bind fun b =>
      (if b then p₁ else p₀).map fun b' => decide (b' = b)) =
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then p₁ else p₀).map fun b' => b' == b) :=
    congrArg (PMF.bind _) (funext fun b => congrArg (fun f => PMF.map f _)
      (funext fun b' => by cases b <;> cases b' <;> rfl))
  rw [hconv, hbeq]
  simp only [↓reduceIte, Bool.false_eq_true]
  have htri : (Game.succProbability p₁ : ℝ) - (Game.succProbability p₀ : ℝ) ≤ 2 * δ := by
    have h0' := abs_sub_le_iff.mp h0
    have h1' := abs_sub_le_iff.mp h1
    linarith
  linarith

private theorem drop_fresh_le (p₀ p₁ : PMF (Bool × Bool)) :
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
      (if b then p₁ else p₀).map fun (b', fresh) => decide (b' = b) && fresh) : ℝ) ≤
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b =>
      (if b then p₁.map Prod.fst else p₀.map Prod.fst).map fun b' => decide (b' = b)) : ℝ) := by
  rw [Game.coe_succProbability, Game.coe_succProbability]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun b => by
    gcongr
    cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [PMF.map_comp]
        simp only [PMF.map_apply]
        refine tsum_le_tsum fun ⟨b', fresh⟩ => by
          cases b' <;> cases fresh <;> simp

/-- **Theorem 3 (`thm:withdraw`, L510–540)**: Statistical withdrawability of the publicly-
verifiable core of Algorithms 8–12 against any computationally unbounded adversary making at
most `qW = qW₁ + qW₂` signing-oracle queries and `qHM = qHM₁ + qHM₂` random-oracle queries
(holding even with arbitrary honest-key auxiliary input `auxOf`, including the full verifier
secret key `sk_v`):
`Adv^{Withdraw}_{WS}(A) ≤ 1/2 + (qW + 1) * ε_zk + (qW + 1) * (qHM + qW + 1) / 2^α`. -/
theorem publicCore_withdraw_le
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    {α qW₁ qW₂ qHM₁ qHM₂ : ℕ} {ε_zk : ℝ≥0}
    (hEnt : S.HasCommitmentMinEntropy α)
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let qW := qW₁ + qW₂
    let qHM := qHM₁ + qHM₂
    (withdrawAdv S auxOf A : ℝ) ≤
      1 / 2 + ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ) +
      (((qW + 1) * (qHM + qW + 1) : ℕ) : ℝ) / (2 : ℝ) ^ α := by
  intro qW qHM
  let δ : ℝ := ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ) +
    (((qW + 1) * (qHM + qW + 1) : ℕ) : ℝ) / (2 : ℝ) ^ α
  let B : ℝ≥0∞ :=
    (((qW + 1) * (qHM + qW + 1) : ℕ) * ((2 : ℝ≥0∞) ^ α)⁻¹) + ((qW + 1 : ℕ) * (ε_zk : ℝ≥0∞))
  have hBne1 : (((qW + 1) * (qHM + qW + 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ α)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero α (by norm_num)))
  have hBne2 : ((qW + 1 : ℕ) : ℝ≥0∞) * (ε_zk : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hBne : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hBne1, hBne2⟩
  have hBtoReal : B.toReal = δ := by
    dsimp only [B, δ]
    rw [ENNReal.toReal_add hBne1 hBne2, toReal_mul_inv_two_pow, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.coe_toReal, add_comm]
  rw [withdrawAdv_eq, withdrawGame_eq]
  refine succProb_bind_le_const S.setup _ fun pp hpp => ?_
  refine succProb_bind_le_const (S.keyGen pp) _ fun kp₀ hkp₀ => ?_
  refine succProb_bind_le_const (S.keyGen pp) _ fun kp₁ hkp₁ => ?_
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  let r (b : Bool) : PMF (Bool × Bool) :=
    withdrawRunConditional S.distHMLaw A pp π aux
      (S.wSignLazy b (if b then kp₁.2 else kp₀.2) π)
  let g_S : Game :=
    (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignSimOverwrite π)).map Prod.fst
  have hclose : ∀ b : Bool, CloseTo ((r b).map Prod.fst) g_S B := fun b =>
    ((closeTo_withdraw_lazy_overwrite S A pp b (if b then kp₁.2 else kp₀.2) π aux
      (fun μ w => hEnt.bound pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ w) hA).trans
      (closeTo_withdraw_overwrite_sim S A pp b (if b then kp₁.2 else kp₀.2) π aux
        (fun μ => hSim.closeTo pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ) hA)).map Prod.fst
  have h0 := hBtoReal ▸ abs_succProb_sub_le_of_closeTo hBne (hclose false)
  have h1 := hBtoReal ▸ abs_succProb_sub_le_of_closeTo hBne (hclose true)
  have hcond_eq :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        let sk := if b then kp₁.2 else kp₀.2
        (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignLazy b sk π)).map
          fun (b', fresh) => decide (b' = b) && fresh) =
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then r true else r false).map fun (b', fresh) => decide (b' = b) && fresh) := by
    congr 1 with b
    cases b <;> rfl
  rw [hcond_eq]
  have hres := (drop_fresh_le (r false) (r true)).trans
    (withdraw_bit_bound ((r false).map Prod.fst) ((r true).map Prod.fst) g_S h0 h1)
  linarith

/-- **Fresh-challenge withdrawability bound**: in the collision-free / fresh-challenge model
`withdrawOverwriteGame` (no `H_M` cache hits), the `2^(-α)` term vanishes and
`Adv^{Withdraw, fresh}_{WS}(A) ≤ 1/2 + (qW + 1) * ε_zk` (equals `1/2` when `ε_zk = 0`). -/
theorem publicCore_withdraw_overwrite_le
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} {ε_zk : ℝ≥0}
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let qW := qW₁ + qW₂
    (withdrawOverwriteAdv S auxOf A : ℝ) ≤ 1 / 2 + ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ) := by
  intro qW
  let δ : ℝ := ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ)
  let B : ℝ≥0∞ := ((qW + 1 : ℕ) : ℝ≥0∞) * (ε_zk : ℝ≥0∞)
  have hBne : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hBtoReal : B.toReal = δ := by
    simp only [B, δ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  unfold withdrawOverwriteAdv withdrawOverwriteGame
  refine succProb_bind_le_const S.setup _ fun pp hpp => ?_
  refine succProb_bind_le_const (S.keyGen pp) _ fun kp₀ hkp₀ => ?_
  refine succProb_bind_le_const (S.keyGen pp) _ fun kp₁ hkp₁ => ?_
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  let r (b : Bool) : PMF (Bool × Bool) :=
    withdrawRunConditional S.distHMLaw A pp π aux
      (S.wSignOverwrite b (if b then kp₁.2 else kp₀.2) π)
  let g_S : Game :=
    (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignSimOverwrite π)).map Prod.fst
  have hclose : ∀ b : Bool, CloseTo ((r b).map Prod.fst) g_S B := fun b =>
    (closeTo_withdraw_overwrite_sim S A pp b (if b then kp₁.2 else kp₀.2) π aux
      (fun μ => hSim.closeTo pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ) hA).map Prod.fst
  have h0 := hBtoReal ▸ abs_succProb_sub_le_of_closeTo hBne (hclose false)
  have h1 := hBtoReal ▸ abs_succProb_sub_le_of_closeTo hBne (hclose true)
  have hcond_eq :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        let sk := if b then kp₁.2 else kp₀.2
        (withdrawRunConditional S.distHMLaw A pp π aux (S.wSignOverwrite b sk π)).map
          fun (b', fresh) => decide (b' = b) && fresh) =
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then r true else r false).map fun (b', fresh) => decide (b' = b) && fresh) := by
    congr 1 with b
    cases b <;> rfl
  rw [hcond_eq]
  exact (drop_fresh_le (r false) (r true)).trans
    (withdraw_bit_bound ((r false).map Prod.fst) ((r true).map Prod.fst) g_S h0 h1)

end Theorem3

end Papers.arxiv_2607_05831
