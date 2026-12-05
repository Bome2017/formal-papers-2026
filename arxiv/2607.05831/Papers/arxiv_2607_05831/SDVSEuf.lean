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


public import Papers.arxiv_2607_05831.SDVS

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SDVS Designated-Verifier Withdrawability and Insider-Corruption Unforgeability

This module completes Proposition 1 (`prop:sdvs`, Section 3.3 of `arXiv:2607.05831`) by proving:

* **Bullet 2b (Designated-verifier withdrawability holding `sk_v`, repaired & fresh-RO)**:
  `sdvs_withdraw_designated_verifier_repaired` proves the exact lazy-ROM bound
  `Adv^{Withdraw}_{SDVS}(A) ≤ 1/2 + (qW + 1) * ε_zk + (qW + 1) * (qHM + qW + 1) / 2^α` against
  any unbounded adversary holding arbitrary auxiliary key material `auxOf kp₀ kp₁` (including
  `sk_v`); `sdvs_withdraw_designated_verifier_fresh` proves the exact `1/2 + (qW + 1) * ε_zk`
  bound in the fresh-challenge model.
* **Bullet 3 (Insider-corruption unforgeability, L740 & L766–770)**:
  `sdvs_eufCmaIc_le` reduces insider-corruption EUF-CMA of the SDVS scheme (Algorithms 19–22,
  with literal Algorithm 21 decryption under `dk_s`) directly to EUF-CMA of the base signature
  scheme `DS` via `sdvsPublicCore` and Theorem 2 (`publicCore_eufCmaIc_le`), incurring zero
  PKE/PRG error when `E.Correct`.

## Main definitions

* `Papers.arxiv_2607_05831.sdvsCoreWithdrawGame`,
  `Papers.arxiv_2607_05831.sdvsCoreWithdrawOverwriteGame`,
  `Papers.arxiv_2607_05831.dvWithdrawToCore`: designated-verifier SDVS withdrawability games
  and core reduction.
* `Papers.arxiv_2607_05831.SDVSOpenedSig`, `Papers.arxiv_2607_05831.sdvsPublicCore`,
  `Papers.arxiv_2607_05831.sdvsEufCmaIcGame`, `Papers.arxiv_2607_05831.sdvsEufCmaIcAdv`,
  `Papers.arxiv_2607_05831.sdvsEufToCore`: SDVS insider-corruption EUF-CMA game and lift.

## Main results

* `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_repaired`
* `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_fresh`
* `Papers.arxiv_2607_05831.sdvs_eufCmaIc_le`
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-- Helper: congruence in the continuation of `PMF.bind`. -/
private theorem pmf_bind_congr_right {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a, f a = g a) : p.bind f = p.bind g :=
  congrArg (PMF.bind p) (funext h)

/-- Helper: pointwise monotonicity of `PMF.bind` at a fixed output `b`. -/
private theorem pmf_bind_apply_le_of_le {α β : Type} (p : PMF α) {f g : α → PMF β} {b : β}
    (h : ∀ a, f a b ≤ g a b) : (p.bind f) b ≤ (p.bind g) b := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun a => mul_le_mul_right (h a) (p a)

/-- Helper: pointwise monotonicity of `PMF.bind` restricted to `p.support`. -/
private theorem pmf_bind_apply_le_of_support {α β : Type} (p : PMF α) {f g : α → PMF β} {b : β}
    (h : ∀ a ∈ p.support, f a b ≤ g a b) : (p.bind f) b ≤ (p.bind g) b := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) (p a)
  · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-! ### Proposition 1, Part 3b: Designated-verifier withdrawability (`sk_v`, repaired & fresh-RO) -/

/-- SDVS withdrawability game over a `PublicCoreScheme` wrapped by `sdvsEncryptCore`, with
arbitrary auxiliary input `auxOf` (e.g. `fun _ kp₁ => kp₁.2` giving the full verifier secret key
`sk_v`). -/
noncomputable def sdvsCoreWithdrawGame
    {PP SigPK SigSK EK DK CT Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St) : Game :=
  S.setup.bind fun pp =>
  (S.keyGen pp).bind fun kp₀ =>
  (S.keyGen pp).bind fun kp₁ =>
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  (PMF.uniformOfFintype Bool).bind fun b =>
    let sk := if b then kp₁.2 else kp₀.2
    (withdrawRunConditional S.distHMLaw A pp π aux
      (sdvsWSignStep E G encCore π.1.ek π.2.ek (S.wSignLazy b sk π))).map
      fun (b', fresh) => decide (b' = b) && fresh

/-- Fresh-challenge (overwrite) SDVS withdrawability game for a `PublicCoreScheme`. -/
noncomputable def sdvsCoreWithdrawOverwriteGame
    {PP SigPK SigSK EK DK CT Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St) : Game :=
  S.setup.bind fun pp =>
  (S.keyGen pp).bind fun kp₀ =>
  (S.keyGen pp).bind fun kp₁ =>
  let π := (kp₀.1, kp₁.1)
  let aux := auxOf kp₀ kp₁
  (PMF.uniformOfFintype Bool).bind fun b =>
    let sk := if b then kp₁.2 else kp₀.2
    (withdrawRunConditional S.distHMLaw A pp π aux
      (sdvsWSignStep E G encCore π.1.ek π.2.ek (S.wSignOverwrite b sk π))).map
      fun (b', fresh) => decide (b' = b) && fresh

/-- Translates an SDVS withdrawability oracle program into a public-core withdrawability oracle
program by locally applying Algorithm 19's encryption layer `(ek_s, ek_v)`. -/
private noncomputable def liftDVStage
    {SigPK EK DK CT Msg Comm CoreSig Digest α : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK)
    (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest) α) :
    ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) α :=
  OracleComp.substitute
    (fun
      | Sum.inl n => OracleComp.query (Sum.inl n)
      | Sum.inr (Sum.inl μ) => do
          let ρ ← ProbOracleComp.query
            (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) (Sum.inl μ)
          ProbOracleComp.sample
            (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest)
            (sdvsEncryptCore E G encCore ek_s ek_v ρ)
      | Sum.inr (Sum.inr q) => ProbOracleComp.query
          (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) (Sum.inr q))
    prog

/-- Adapter converting an SDVS `WithdrawAdversary` into a public-core `WithdrawAdversary` by
simulating Algorithm 19's encryption layer locally using public `(ek_s, ek_v)`. -/
noncomputable def dvWithdrawToCore
    {PP SigPK EK DK CT Aux Msg Comm CoreSig Digest St : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St) :
    WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm CoreSig Digest
      (St × FullPK SigPK EK × FullPK SigPK EK) where
  stage1 pp π aux := do
    let (μstar, st) ← liftDVStage E G encCore π.1.ek π.2.ek (A.stage1 pp π aux)
    return (μstar, (st, π))
  stage2 stπ ρ := do
    let (st, π) := stπ
    let σ ← ProbOracleComp.sample
      (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest)
      (sdvsEncryptCore E G encCore π.1.ek π.2.ek ρ)
    liftDVStage E G encCore π.1.ek π.2.ek (A.stage2 st σ)

/-- Helper: `dvWithdrawToCore` preserves exact execution distributions for any core signing step. -/
private theorem withdrawRunConditional_dvWithdrawToCore
    {PP SigPK EK DK CT Aux Msg Comm CoreSig Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St)
    (pp : PP) (π : FullPK SigPK EK × FullPK SigPK EK) (aux : Aux)
    (coreStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))) :
    withdrawRunConditional distHM A pp π aux (sdvsWSignStep E G encCore π.1.ek π.2.ek coreStep) =
      withdrawRunConditional distHM (dvWithdrawToCore E G encCore A) pp π aux coreStep := by
  have hlift : ∀ {α : Type}
      (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest) α)
      (st : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) × List Msg),
      ProbOracleComp.runWith
        (withdrawHandler distHM (sdvsWSignStep E G encCore π.1.ek π.2.ek coreStep)) prog st =
      ProbOracleComp.runWith (withdrawHandler distHM coreStep)
        (liftDVStage E G encCore π.1.ek π.2.ek prog) st := by
    intro α prog
    induction prog using ProbOracleComp.induction with
    | pure a => intro st; simp [liftDVStage, ProbOracleComp.runWith_pure]
    | sample_bind n cont ih =>
      intro st
      have hsub : liftDVStage E G encCore π.1.ek π.2.ek
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
            liftDVStage E G encCore π.1.ek π.2.ek (cont i) := by
        unfold liftDVStage
        rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.substitute_bind]
        simp only [ProbOracleComp.sample_unifFin, OracleComp.substitute_query]
        rfl
      rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
      simp only [PMF.bind_map, Function.comp_def]
      exact pmf_bind_congr_right _ fun i => ih i st
    | query_bind q cont ih =>
      intro ⟨c, M⟩
      cases q with
      | inl μ =>
        have hsub : liftDVStage E G encCore π.1.ek π.2.ek
            (ProbOracleComp.query
              (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest)
              (Sum.inl μ) >>= cont) =
            (ProbOracleComp.query
              (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) (Sum.inl μ) >>=
              fun ρ => ProbOracleComp.sample
                (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest)
                (sdvsEncryptCore E G encCore π.1.ek π.2.ek ρ)) >>=
            fun σ => liftDVStage E G encCore π.1.ek π.2.ek (cont σ) := by
          unfold liftDVStage
          rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.substitute_bind]
          simp only [ProbOracleComp.query, OracleComp.substitute_query]
          rfl
        rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp only [withdrawHandler_inl, sdvsWSignStep_eq, ProbOracleComp.runWith_sample,
          PMF.bind_bind, PMF.bind_map, Function.comp_def]
        exact pmf_bind_congr_right _ fun x => pmf_bind_congr_right _ fun σ => ih σ (x.2, μ :: M)
      | inr hq =>
        have hsub : liftDVStage E G encCore π.1.ek π.2.ek
            (ProbOracleComp.query
              (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest)
              (Sum.inr hq) >>= cont) =
            ProbOracleComp.query
              (spec := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest) (Sum.inr hq) >>=
            fun d => liftDVStage E G encCore π.1.ek π.2.ek (cont d) := by
          unfold liftDVStage
          rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.substitute_bind]
          simp only [ProbOracleComp.query, OracleComp.substitute_query]
          rfl
        rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp only [withdrawHandler_inr, PMF.bind_map, Function.comp_def]
        exact pmf_bind_congr_right _ fun x => ih x.1 (x.2, M)
  rw [withdrawRunConditional_eq, withdrawRunConditional_eq]
  unfold dvWithdrawToCore
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_sample, sdvsWSignStep_eq, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
    Function.comp_def]
  rw [hlift (A.stage1 pp π aux) ([], [])]
  refine pmf_bind_congr_right _ fun x1 => pmf_bind_congr_right _ fun x2 => ?_
  rw [PMF.map_bind]
  refine pmf_bind_congr_right _ fun σ => ?_
  rw [hlift (A.stage2 x1.1.2 σ) (x2.2, x1.2.2)]

/-- `dvWithdrawToCore` preserves exact query budgets `(qW₁, qW₂, qHM₁, qHM₂)`. -/
private theorem dvWithdrawToCore_queryBounded
    {PP SigPK EK DK CT Aux Msg Comm CoreSig Digest St : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    (dvWithdrawToCore E G encCore A).QueryBounded qW₁ qW₂ qHM₁ qHM₂ := by
  let SCore := WithdrawSpec Msg Comm (FullPK SigPK EK) CoreSig Digest
  have hsample0 : ∀ {β : Type} (c : (Msg ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK)) → ℕ)
      (p : ProbComp β),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
        (ProbOracleComp.sample (spec := SCore) p) 0 := by
    intro β c p
    induction p using OracleComp.induction with
    | pure a =>
      simp only [ProbOracleComp.sample, OracleComp.substitute_pure]
      exact OracleComp.IsCostBounded.pure a 0
    | query_bind n cont ih =>
      simp only [ProbOracleComp.sample]
      erw [OracleComp.substitute_bind, OracleComp.substitute_query]
      refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec SCore)
        (cost := Sum.elim (fun _ => 0) c) (Sum.inl n)).bind fun a => ih a).mono ?_
      simp
  have hliftCost : ∀ {α : Type} (c : (Msg ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK)) → ℕ)
      (ek_s ek_v : EK) {N : ℕ}
      (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest) α),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) prog N →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
        (liftDVStage E G encCore ek_s ek_v prog) N := by
    intro α c ek_s ek_v N prog hB
    induction hB with
    | pure a n =>
      simp only [liftDVStage, OracleComp.substitute_pure]
      exact OracleComp.IsCostBounded.pure a n
    | liftBind q cont n _ ih =>
      simp only [liftDVStage]
      erw [OracleComp.substitute_bind, OracleComp.substitute_query]
      cases q with
      | inl k =>
        refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec SCore)
          (cost := Sum.elim (fun _ => 0) c) (Sum.inl k)).bind fun a => ih a).mono ?_
        simp
      | inr q =>
        cases q with
        | inl μ =>
          have hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
              (do let ρ ← ProbOracleComp.query (spec := SCore) (Sum.inl μ)
                  ProbOracleComp.sample (spec := SCore)
                    (sdvsEncryptCore E G encCore ek_s ek_v ρ)) (c (Sum.inl μ)) := by
            refine ((ProbOracleComp.isCostBounded_query (spec := SCore) c (Sum.inl μ)).bind
              fun ρ => hsample0 c (sdvsEncryptCore E G encCore ek_s ek_v ρ)).mono ?_
            simp
          exact (hq.bind fun σ => ih σ).mono (by simp [Nat.add_comm])
        | inr hq =>
          refine ((ProbOracleComp.isCostBounded_query (spec := SCore) c (Sum.inr hq)).bind
            fun d => ih d).mono ?_
          simp [Nat.add_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pp π aux
    exact ((hliftCost _ π.1.ek π.2.ek _ (hA.stage1WSign pp π aux)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · intro pp π aux
    exact ((hliftCost _ π.1.ek π.2.ek _ (hA.stage1HM pp π aux)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · intro ⟨st, π⟩ ρ
    exact ((hsample0 _ (sdvsEncryptCore E G encCore π.1.ek π.2.ek ρ)).bind fun σ =>
      hliftCost _ π.1.ek π.2.ek _ (hA.stage2WSign st σ)).mono (by simp)
  · intro ⟨st, π⟩ ρ
    exact ((hsample0 _ (sdvsEncryptCore E G encCore π.1.ek π.2.ek ρ)).bind fun σ =>
      hliftCost _ π.1.ek π.2.ek _ (hA.stage2HM st σ)).mono (by simp)

/-- **Proposition 1 (`prop:sdvs`), Bullet 2b (Repaired Designated-Verifier Withdrawability in the
Lazy ROM, holding full `sk_v`)**:
against any computationally unbounded adversary `A` holding arbitrary auxiliary key material
`auxOf kp₀ kp₁` (in particular the full verifier secret key `sk_v = kp₁.2`),
`Pr[Exp^{Withdraw}_{SDVS}(A) = 1] ≤ 1/2 + (qW + 1) * ε_zk + (qW + 1) * (qHM + qW + 1) / 2^α`.
(The `2^(-α)` term is strictly necessary in the honest ROM; see `Counterexample.lean` for a
concrete valid no-hint Dilithium counterexample achieving `61/120 > 1/2` with `ε_zk = 0`.) -/
theorem sdvs_withdraw_designated_verifier_repaired
    {PP SigPK SigSK EK DK CT Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St)
    {α qW₁ qW₂ qHM₁ qHM₂ : ℕ} {ε_zk : ℝ≥0}
    (hEnt : S.HasCommitmentMinEntropy α)
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let qW := qW₁ + qW₂
    let qHM := qHM₁ + qHM₂
    (Game.succProbability (sdvsCoreWithdrawGame S E G encCore auxOf A) : ℝ) ≤
      1 / 2 + ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ) +
      (((qW + 1) * (qHM + qW + 1) : ℕ) : ℝ) / (2 : ℝ) ^ α := by
  have hEq : sdvsCoreWithdrawGame S E G encCore auxOf A =
      withdrawGame S auxOf (dvWithdrawToCore E G encCore A) := by
    unfold sdvsCoreWithdrawGame
    rw [withdrawGame_eq]
    refine pmf_bind_congr_right _ fun pp => pmf_bind_congr_right _ fun kp₀ =>
      pmf_bind_congr_right _ fun kp₁ => pmf_bind_congr_right _ fun b => ?_
    dsimp only
    rw [withdrawRunConditional_dvWithdrawToCore]
  rw [hEq, ← withdrawAdv_eq]
  exact publicCore_withdraw_le S auxOf (dvWithdrawToCore E G encCore A) hEnt hSim
    (dvWithdrawToCore_queryBounded E G encCore A hA)

/-- **Proposition 1 (`prop:sdvs`), Bullet 2b (Exact Fresh-Challenge Designated-Verifier
Withdrawability)**: in the collision-free / fresh-challenge model (`sdvsCoreWithdrawOverwriteGame`),
even against an adversary holding the full verifier secret key `sk_v`, the exact bound
`≤ 1/2 + (qW + 1) * ε_zk` holds (`≤ 1/2` for no-hint Dilithium where `ε_zk = 0`). -/
theorem sdvs_withdraw_designated_verifier_fresh
    {PP SigPK SigSK EK DK CT Aux Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (auxOf : (FullPK SigPK EK × FullSK SigPK SigSK EK DK) →
      (FullPK SigPK EK × FullSK SigPK SigSK EK DK) → Aux)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Aux Msg Comm (SDVSSig CT L) Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} {ε_zk : ℝ≥0}
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let qW := qW₁ + qW₂
    (Game.succProbability (sdvsCoreWithdrawOverwriteGame S E G encCore auxOf A) : ℝ) ≤
      1 / 2 + ((qW + 1 : ℕ) : ℝ) * (ε_zk : ℝ) := by
  have hEq : sdvsCoreWithdrawOverwriteGame S E G encCore auxOf A =
      withdrawOverwriteGame S auxOf (dvWithdrawToCore E G encCore A) := by
    unfold sdvsCoreWithdrawOverwriteGame
    rw [withdrawOverwriteGame_eq]
    refine pmf_bind_congr_right _ fun pp => pmf_bind_congr_right _ fun kp₀ =>
      pmf_bind_congr_right _ fun kp₁ => pmf_bind_congr_right _ fun b => ?_
    dsimp only
    rw [withdrawRunConditional_dvWithdrawToCore]
  rw [hEq, ← withdrawOverwriteAdv_eq]
  exact publicCore_withdraw_overwrite_le S auxOf (dvWithdrawToCore E G encCore A) hSim
    (dvWithdrawToCore_queryBounded E G encCore A hA)

/-! ### Proposition 1, Part 4: Insider-corruption unforgeability (L740 & L766–770) -/

/-- Extended SDVS core signature `(σ, ρ, K)` bundling the ciphertext tuple with its opening,
used to lift the SDVS construction into `PublicCoreScheme` for Theorem 2. -/
@[ext] structure SDVSOpenedSig (CT CoreSig : Type) (κ L : ℕ) : Type where
  /-- Outer SDVS signature `σ = (ct_s, ct_v, C)`. -/
  outer : SDVSSig CT L
  /-- Underlying public core signature `ρ`. -/
  coreSig : CoreSig
  /-- Ephemeral pad key `K ∈ {0, 1}^κ`. -/
  key : Fin κ → Bool

/-- Decidable equality on `SDVSOpenedSig`. -/
instance instDecidableEqSDVSOpenedSig {CT CoreSig : Type} {κ L : ℕ}
    [DecidableEq CT] [DecidableEq CoreSig] : DecidableEq (SDVSOpenedSig CT CoreSig κ L) :=
  fun a b =>
    decidable_of_iff (a.outer = b.outer ∧ a.coreSig = b.coreSig ∧ a.key = b.key)
      (SDVSOpenedSig.ext_iff.symm)

/-- Sampler producing an opened SDVS signature `(⟨ct_s, ct_v, C⟩, ρ, K)`. -/
noncomputable def sdvsEncryptCoreOpened {EK DK CT CoreSig : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK) (ρ : CoreSig) : ProbComp (SDVSOpenedSig CT CoreSig κ L) := do
  let K ← ProbComp.uniform (Fin κ → Bool)
  let ct_s ← E.encrypt ek_s K
  let ct_v ← E.encrypt ek_v K
  return ⟨⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩, ρ, K⟩

/-- Lifting a `PublicCoreScheme` wrapped by `(E, G, encCore, encodeOuterConfirm)` into a
`PublicCoreScheme` over `SDVSOpenedSig CT CoreSig κ L` whose `cVerifyPub` coincides with
Algorithm 22 (`sdvsCVerify`). -/
noncomputable def sdvsPublicCore
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (hInj : ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeOuterConfirm μ₁ π₁ σ₁ = encodeOuterConfirm μ₂ π₂ σ₂ → μ₁ = μ₂) :
    PublicCoreScheme PP SigPK SigSK EK DK Msg Comm (SDVSOpenedSig CT CoreSig κ L)
      BaseMsg BaseSig QDS RDS Digest where
  setup := S.setup
  baseSig := S.baseSig
  encKeyGen := S.encKeyGen
  distHM := S.distHM
  distHDS := S.distHDS
  realCommit := S.realCommit
  realFreshGivenCommit b sk π μ w :=
    (S.realFreshGivenCommit b sk π μ w).bind fun (ρ, g) =>
      (ProbComp.eval (sdvsEncryptCoreOpened E G encCore π.1.ek π.2.ek ρ)).map fun op => (op, g)
  realClash b sk π μ w g :=
    (S.realClash b sk π μ w g).bind fun ρ =>
      ProbComp.eval (sdvsEncryptCoreOpened E G encCore π.1.ek π.2.ek ρ)
  sim π μ := do
    let t ← S.sim π μ
    let op ← sdvsEncryptCoreOpened E G encCore π.1.ek π.2.ek t.sig
    return ⟨op, t.comm0, t.comm1, t.digest⟩
  wsVerifyPub μ π op := do
    let bPad : Bool := decide (op.outer.pad = xorBits (encCore.encode op.coreSig) (G op.key))
    let bW ← S.wsVerifyPub μ π op.coreSig
    return bPad && bW
  encodeConfirmMsg μ π op := encodeOuterConfirm μ π op.outer
  encodeConfirmMsg_injective_msg h := hInj h

/-- `sdvsPublicCore` has the same `keyGen` distribution as `S`. -/
private theorem sdvsPublicCore_keyGen_eq
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (hInj : ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeOuterConfirm μ₁ π₁ σ₁ = encodeOuterConfirm μ₂ π₂ σ₂ → μ₁ = μ₂)
    (pp : PP) :
    (sdvsPublicCore S E G encCore encodeOuterConfirm hInj).keyGen pp = S.keyGen pp := by
  rw [PublicCoreScheme.keyGen_eq_bind, PublicCoreScheme.keyGen_eq_bind]
  rfl

/-- `sdvsPublicCore` preserves commitment min-entropy `α` identically. -/
theorem sdvsPublicCore_hasCommitmentMinEntropy
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (hInj : ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeOuterConfirm μ₁ π₁ σ₁ = encodeOuterConfirm μ₂ π₂ σ₂ → μ₁ = μ₂)
    {α : ℕ} (hEnt : S.HasCommitmentMinEntropy α) :
    (sdvsPublicCore S E G encCore encodeOuterConfirm hInj).HasCommitmentMinEntropy α := by
  refine ⟨fun pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ w => ?_⟩
  rw [sdvsPublicCore_keyGen_eq] at hkp₀ hkp₁
  exact hEnt.bound pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ w

/-- `sdvsPublicCore` preserves witness-free simulatability `ε_zk` identically
(by data processing). -/
theorem sdvsPublicCore_hasWitnessFreeSim
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (hInj : ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeOuterConfirm μ₁ π₁ σ₁ = encodeOuterConfirm μ₂ π₂ σ₂ → μ₁ = μ₂)
    {ε_zk : ℝ≥0} (hSim : S.HasWitnessFreeSim ε_zk) :
    (sdvsPublicCore S E G encCore encodeOuterConfirm hInj).HasWitnessFreeSim ε_zk := by
  refine ⟨fun pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ => ?_⟩
  rw [sdvsPublicCore_keyGen_eq] at hkp₀ hkp₁
  have hcore := hSim.closeTo pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ
  dsimp only at hcore ⊢
  rw [PublicCoreScheme.realFresh_eq_bind, ← PublicCoreScheme.eval_sim]
  have hRF :
      ((sdvsPublicCore S E G encCore encodeOuterConfirm hInj).realCommit b
        (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) μ).bind (fun w =>
        ((sdvsPublicCore S E G encCore encodeOuterConfirm hInj).realFreshGivenCommit b
          (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) μ w).map fun (op, g) =>
            CoreTranscript.mk op w.1 w.2 g) =
      (S.realFresh b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) μ).bind fun t =>
        (ProbComp.eval (sdvsEncryptCoreOpened E G encCore kp₀.1.ek kp₁.1.ek t.sig)).map
          fun op => CoreTranscript.mk op t.comm0 t.comm1 t.digest := by
    rw [PublicCoreScheme.realFresh_eq_bind]
    simp only [sdvsPublicCore, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  have hSimEq :
      ProbComp.eval ((sdvsPublicCore S E G encCore encodeOuterConfirm hInj).sim (kp₀.1, kp₁.1) μ) =
      (S.simLaw (kp₀.1, kp₁.1) μ).bind fun t =>
        (ProbComp.eval (sdvsEncryptCoreOpened E G encCore kp₀.1.ek kp₁.1.ek t.sig)).map
          fun op => CoreTranscript.mk op t.comm0 t.comm1 t.digest := by
    simp only [sdvsPublicCore, ProbComp.eval_bind, ProbComp.eval_pure, PublicCoreScheme.eval_sim,
      PMF.map, Function.comp_def]
  rw [hRF, hSimEq]
  exact hcore.bind_left _

/-- Insider-corruption EUF-CMA state for the SDVS scheme (Algorithms 1–4 & 19–22). -/
structure SDVSEufState (m : ℕ) (Msg Comm PK CT Digest QDS RDS : Type) (L : ℕ) : Type where
  /-- Corrupted party indices `CO`. -/
  corrupted : List (Fin m)
  /-- Issued outer SDVS signatures `Σ` from `O^WSign`. -/
  issued : List (SDVSSig CT L)
  /-- Confirmed messages `M`. -/
  confirmed : List Msg
  /-- Lazy `H_M` cache. -/
  cacheHM : List (CoreHashQuery Msg Comm PK × Digest)
  /-- Lazy `H_DS` cache. -/
  cacheDS : List (QDS × RDS)

/-- Oracle handler for the SDVS insider-corruption EUF-CMA experiment (Algorithms 1–3 & 19, 21),
using literal Algorithm 21 decryption (`sdvsConfirm`) under `dk_s`. -/
noncomputable def sdvsEufHandler
    {m : ℕ} {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CT] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m) :
    (q : EufCoreReq m Msg (SDVSSig CT L) ⊕
      (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS)) →
    StateT (SDVSEufState m Msg Comm (FullPK SigPK EK) CT Digest QDS RDS L) PMF
      (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) (SDVSSig CT L)
        (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS q)
  | .inl (.corrupt i) => fun st =>
      if i ≠ s then PMF.pure (some (keys i).2, { st with corrupted := i :: st.corrupted })
      else PMF.pure (none, st)
  | .inl (.wSign μ) => fun st =>
      if s ∉ st.corrupted then
        let π := ((keys s).1, (keys v).1)
        (sdvsWSignStep E G encCore π.1.ek π.2.ek
          (S.wSignLazy false (keys s).2 π) μ st.cacheHM).map fun (σ, cacheHM') =>
            (some σ, { st with
                       issued := σ :: st.issued
                       cacheHM := cacheHM' })
      else PMF.pure (none, st)
  | .inl (.confirm μ σ) => fun st =>
      if σ ∈ st.issued then
        let π := ((keys s).1, (keys v).1)
        (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
          (sdvsConfirm S E G encCore encodeOuterConfirm μ (keys s).2 π σ) st.cacheDS).map
          fun (tok, cacheDS') =>
            (some tok, { st with
                         confirmed := μ :: st.confirmed
                         cacheDS := cacheDS' })
      else
        PMF.pure (none, st)
  | .inr (.inl q) => fun st =>
      (memoize (fun _ => S.distHMLaw) q st.cacheHM).map fun (d, cacheHM') =>
        (d, { st with cacheHM := cacheHM' })
  | .inr (.inr q) => fun st =>
      (memoize (fun _ => S.distHDS) q st.cacheDS).map fun (r, cacheDS') =>
        (r, { st with cacheDS := cacheDS' })

/-- Real SDVS insider-corruption EUF-CMA game `Exp^{EUF-CMA-ic}_{SDVS, A}` (Proposition 1 Bullet 3,
L740 & L766–770, matching Algorithm 4 L225–229). -/
noncomputable def sdvsEufCmaIcGame
    {m : ℕ} {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CT] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS)
    (s v : Fin m) : Game :=
  S.setup.bind fun pp =>
  (PMF.iid (S.keyGen pp) m).bind fun keys =>
  let π := ((keys s).1, (keys v).1)
  (ProbOracleComp.runWith (sdvsEufHandler S E G encCore encodeOuterConfirm keys s v)
    (A.run pp π) ⟨[], [], [], [], []⟩).bind fun ((μstar, σstar, σtilde), st) =>
  if v ∈ st.corrupted ∧ μstar ∉ st.confirmed then
    ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
      (sdvsCVerify S G encCore encodeOuterConfirm μstar π σstar σtilde)).run
        (st.cacheHM, st.cacheDS)).map Prod.fst
  else
    PMF.pure false

/-- SDVS insider-corruption EUF-CMA advantage `Adv^{EUF-CMA-ic}_{SDVS}(A)`. -/
noncomputable def sdvsEufCmaIcAdv
    {m : ℕ} {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CT] [DecidableEq Msg] {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS)
    (s v : Fin m) : ℝ≥0 :=
  Game.succProbability (sdvsEufCmaIcGame S E G encCore encodeOuterConfirm A s v)

/-- Pure recursive translator converting an SDVS `EufIcAdversary` into a `PublicCoreScheme`
`EufIcAdversary` for `sdvsPublicCore` (storing issued `(σ, ρ, K)` openings to answer `Confirm`
without `dk_s`, matching `main.tex` L766). -/
def translateSDVSEufProg
    {m : ℕ} {SigPK SigSK EK DK CT Msg Comm CoreSig BaseSig QDS RDS Digest : Type}
    [DecidableEq CT] [DecidableEq Msg] {κ L : ℕ}
    (defaultCore : CoreSig) (defaultBase : BaseSig) :
    ProbOracleComp (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS)
      (Msg × SDVSSig CT L × Option (SDVSConfirmToken BaseSig CoreSig κ)) →
    List (SDVSOpenedSig CT CoreSig κ L) →
    ProbOracleComp (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
      (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
      (Msg × SDVSOpenedSig CT CoreSig κ L × BaseSig)
  | PFunctor.FreeM.pure (μstar, σstar, some tok), _ =>
      pure (μstar, ⟨σstar, tok.coreSig, tok.key⟩, tok.baseSig)
  | PFunctor.FreeM.pure (μstar, σstar, none), _ =>
      pure (μstar, ⟨σstar, defaultCore, fun _ => false⟩, defaultBase)
  | PFunctor.FreeM.liftBind (.inl n) cont, tbl =>
      ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
        translateSDVSEufProg defaultCore defaultBase (cont i) tbl
  | PFunctor.FreeM.liftBind (.inr (.inl (.corrupt i))) cont, tbl =>
      ProbOracleComp.query
        (spec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
          (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
        (.inl (.corrupt i)) >>= fun r =>
        translateSDVSEufProg defaultCore defaultBase (cont r) tbl
  | PFunctor.FreeM.liftBind (.inr (.inl (.wSign μ))) cont, tbl =>
      ProbOracleComp.query
        (spec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
          (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
        (.inl (.wSign μ)) >>= fun
        | none => translateSDVSEufProg defaultCore defaultBase (cont none) tbl
        | some op => translateSDVSEufProg defaultCore defaultBase (cont (some op.outer)) (op :: tbl)
  | PFunctor.FreeM.liftBind (.inr (.inl (.confirm μ σ))) cont, tbl =>
      match tbl.find? (fun op => decide (op.outer = σ)) with
      | none => translateSDVSEufProg defaultCore defaultBase (cont none) tbl
      | some op =>
          ProbOracleComp.query
            (spec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
              (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
            (.inl (.confirm μ op)) >>= fun
            | none => translateSDVSEufProg defaultCore defaultBase (cont none) tbl
            | some σbar =>
                translateSDVSEufProg defaultCore defaultBase
                  (cont (some (some ⟨σbar, op.coreSig, op.key⟩))) tbl
  | PFunctor.FreeM.liftBind (.inr (.inr (.inl q))) cont, tbl =>
      ProbOracleComp.query
        (spec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
          (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
        (.inr (.inl q)) >>= fun d =>
        translateSDVSEufProg defaultCore defaultBase (cont d) tbl
  | PFunctor.FreeM.liftBind (.inr (.inr (.inr q))) cont, tbl =>
      ProbOracleComp.query
        (spec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
          (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS)
        (.inr (.inr q)) >>= fun r =>
        translateSDVSEufProg defaultCore defaultBase (cont r) tbl

/-- Adapter turning an SDVS EUF-CMA-ic adversary into a `sdvsPublicCore` EUF-CMA-ic adversary. -/
def sdvsEufToCore
    {m : ℕ} {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseSig QDS RDS Digest : Type}
    [DecidableEq CT] [DecidableEq Msg] {κ L : ℕ}
    (defaultCore : CoreSig) (defaultBase : BaseSig)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS) :
    EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm
      (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS where
  run pp π := translateSDVSEufProg defaultCore defaultBase (A.run pp π) []

/-- Query-bound preservation of `translateSDVSEufProg` for any matching oracle cost function. -/
private theorem translateSDVSEufProg_cost
    {m : ℕ} {SigPK SigSK EK DK CT Msg Comm CoreSig BaseSig QDS RDS Digest : Type}
    [DecidableEq CT] [DecidableEq Msg] {κ L : ℕ}
    (defaultCore : CoreSig) (defaultBase : BaseSig)
    (c₁ : EufCoreReq m Msg (SDVSSig CT L) ⊕ (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS) → ℕ)
    (c₂ : EufCoreReq m Msg (SDVSOpenedSig CT CoreSig κ L) ⊕
      (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS) → ℕ)
    (hcorrupt : ∀ i, c₂ (.inl (.corrupt i)) = c₁ (.inl (.corrupt i)))
    (hwsign : ∀ μ, c₂ (.inl (.wSign μ)) = c₁ (.inl (.wSign μ)))
    (hconfirm : ∀ μ σ op, c₂ (.inl (.confirm μ op)) = c₁ (.inl (.confirm μ σ)))
    (hhm : ∀ q, c₂ (.inr (.inl q)) = c₁ (.inr (.inl q)))
    (hhds : ∀ q, c₂ (.inr (.inr q)) = c₁ (.inr (.inr q)))
    (prog : ProbOracleComp (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS)
      (Msg × SDVSSig CT L × Option (SDVSConfirmToken BaseSig CoreSig κ)))
    {N : ℕ}
    (hB : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₁) prog N)
    (tbl : List (SDVSOpenedSig CT CoreSig κ L)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
      (translateSDVSEufProg defaultCore defaultBase prog tbl) N := by
  let SOpen := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
    (SDVSOpenedSig CT CoreSig κ L) BaseSig Digest QDS RDS
  induction hB generalizing tbl with
  | pure out n =>
    rcases out with ⟨μstar, σstar, tok⟩
    cases tok with
    | none =>
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
        (translateSDVSEufProg defaultCore defaultBase (PFunctor.FreeM.pure _) tbl) n
      exact OracleComp.IsCostBounded.pure _ n
    | some tok =>
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
        (translateSDVSEufProg defaultCore defaultBase (PFunctor.FreeM.pure _) tbl) n
      exact OracleComp.IsCostBounded.pure _ n
  | liftBind q cont n _ ih =>
    cases q with
    | inl k =>
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
        (translateSDVSEufProg defaultCore defaultBase
          (PFunctor.FreeM.liftBind (Sum.inl k) cont) tbl) _
      rw [translateSDVSEufProg]
      refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec SOpen)
        (cost := Sum.elim (fun _ => 0) c₂) (Sum.inl k)).bind fun i => ih i tbl).mono ?_
      simp
    | inr q =>
      cases q with
      | inl req =>
        cases req with
        | corrupt i =>
          change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
            (translateSDVSEufProg defaultCore defaultBase
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (.corrupt i))) cont) tbl) _
          rw [translateSDVSEufProg]
          refine ((ProbOracleComp.isCostBounded_query (spec := SOpen) c₂
            (Sum.inl (.corrupt i))).bind fun r => ih r tbl).mono ?_
          simp [hcorrupt, Nat.add_comm]
        | wSign μ =>
          change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
            (translateSDVSEufProg defaultCore defaultBase
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (.wSign μ))) cont) tbl) _
          rw [translateSDVSEufProg]
          have hcont : ∀ r : SOpen (Sum.inl (.wSign μ)),
              OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
                (match r with
                | none => translateSDVSEufProg defaultCore defaultBase (cont none) tbl
                | some op =>
                    translateSDVSEufProg defaultCore defaultBase (cont (some op.outer)) (op :: tbl))
                n := fun r => by
            cases r with
            | none => exact ih none tbl
            | some op => exact ih (some op.outer) (op :: tbl)
          apply OracleComp.IsCostBounded.mono
          · exact (ProbOracleComp.isCostBounded_query (spec := SOpen) c₂
              (Sum.inl (.wSign μ))).bind hcont
          · simp [hwsign, Nat.add_comm]
        | confirm μ σ =>
          change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
            (translateSDVSEufProg defaultCore defaultBase
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (.confirm μ σ))) cont) tbl) _
          rw [translateSDVSEufProg]
          cases tbl.find? (fun op => decide (op.outer = σ)) with
          | none =>
            exact (ih none tbl).mono (by simp)
          | some op =>
            dsimp only
            have hcont : ∀ r : SOpen (Sum.inl (.confirm μ op)),
                OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
                  (match r with
                  | none => translateSDVSEufProg defaultCore defaultBase (cont none) tbl
                  | some σbar =>
                      translateSDVSEufProg defaultCore defaultBase
                        (cont (some (some ⟨σbar, op.coreSig, op.key⟩))) tbl) n := fun r => by
              cases r with
              | none => exact ih none tbl
              | some σbar => exact ih (some (some ⟨σbar, op.coreSig, op.key⟩)) tbl
            apply OracleComp.IsCostBounded.mono
            · exact (ProbOracleComp.isCostBounded_query (spec := SOpen) c₂
                (Sum.inl (.confirm μ op))).bind hcont
            · simp [hconfirm μ σ op, Nat.add_comm]
      | inr hq =>
        cases hq with
        | inl qm =>
          change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
            (translateSDVSEufProg defaultCore defaultBase
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr (Sum.inl qm))) cont) tbl) _
          rw [translateSDVSEufProg]
          refine ((ProbOracleComp.isCostBounded_query (spec := SOpen) c₂
            (Sum.inr (Sum.inl qm))).bind fun d => ih d tbl).mono ?_
          simp [hhm, Nat.add_comm]
        | inr qd =>
          change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
            (translateSDVSEufProg defaultCore defaultBase
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr (Sum.inr qd))) cont) tbl) _
          rw [translateSDVSEufProg]
          refine ((ProbOracleComp.isCostBounded_query (spec := SOpen) c₂
            (Sum.inr (Sum.inr qd))).bind fun r => ih r tbl).mono ?_
          simp [hhds, Nat.add_comm]

/-- **Proposition 1 (`prop:sdvs`), Bullet 3 (Insider-Corruption Unforgeability, L740 &
L766–770)**:
assuming `E.Correct` (`δ_PKE = 0`) and `S.encKeyGen = E.keyGen`, insider-corruption
unforgeability of the SDVS scheme (with literal Algorithm 21 decryption in `Confirm` and
Algorithm 22 in `CVerify`) reduces directly to EUF-CMA of `DS` via `unforgeReduction` on
`sdvsPublicCore`:
`Adv^{EUF-CMA-ic}_{SDVS}(A) ≤ Adv^{EUF-CMA}_{DS}(B) + qW * ε_zk + qW * (qHM + qW) / 2^α`,
with zero PKE/PRG error contribution. -/
theorem sdvs_eufCmaIc_le
    {m : ℕ} {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [BEq QDS] [DecidableEq CT] [DecidableEq CoreSig] [DecidableEq Msg] [DecidableEq BaseMsg]
    {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT) (hEnc : S.encKeyGen = E.keyGen) (hCorr : E.Correct)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (hInj : ∀ {μ₁ μ₂ π₁ π₂ σ₁ σ₂},
      encodeOuterConfirm μ₁ π₁ σ₁ = encodeOuterConfirm μ₂ π₂ σ₂ → μ₁ = μ₂)
    (defaultCore : CoreSig) (defaultBase : BaseSig)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm
      (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS)
    (s v : Fin m) (hsv : s ≠ v) {α qW qC qHM : ℕ} {ε_zk : ℝ≥0}
    (hEnt : S.HasCommitmentMinEntropy α)
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW qC qHM) :
    let S' := sdvsPublicCore S E G encCore encodeOuterConfirm hInj
    let B := unforgeReduction S' (sdvsEufToCore defaultCore defaultBase A) s v
    (sdvsEufCmaIcAdv S E G encCore encodeOuterConfirm A s v : ℝ) ≤
      (baseEufCmaAdv S.setup S.baseSig S.distHDS B : ℝ) +
      (qW : ℝ) * (ε_zk : ℝ) +
      ((qW * (qHM + qW) : ℕ) : ℝ) / (2 : ℝ) ^ α := by
  let S' := sdvsPublicCore S E G encCore encodeOuterConfirm hInj
  let A' := sdvsEufToCore defaultCore defaultBase A
  have hA' : A'.QueryBounded qW qC qHM :=
    ⟨fun pp π => translateSDVSEufProg_cost defaultCore defaultBase eufWSignCost eufWSignCost
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        _ (hA.wSignBound pp π) [],
     fun pp π => translateSDVSEufProg_cost defaultCore defaultBase eufConfirmCost eufConfirmCost
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        _ (hA.confirmBound pp π) [],
     fun pp π => translateSDVSEufProg_cost defaultCore defaultBase eufHMCost eufHMCost
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        _ (hA.hmBound pp π) []⟩
  have hCoreThm := publicCore_eufCmaIc_le S' A' s v hsv
    (sdvsPublicCore_hasCommitmentMinEntropy S E G encCore encodeOuterConfirm hInj hEnt)
    (sdvsPublicCore_hasWitnessFreeSim S E G encCore encodeOuterConfirm hInj hSim) hA'
  suffices hle : (sdvsEufCmaIcAdv S E G encCore encodeOuterConfirm A s v : ℝ) ≤
      (eufCmaIcAdv S' A' s v : ℝ) by
    exact hle.trans hCoreThm
  suffices hpmf : sdvsEufCmaIcGame S E G encCore encodeOuterConfirm A s v true ≤
      eufCmaIcGame S' A' s v true by
    rw [eufCmaIcAdv_eq]
    unfold sdvsEufCmaIcAdv Game.succProbability
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hpmf
  have hHM_eq : S'.distHMLaw = S.distHMLaw := by
    rw [← PublicCoreScheme.eval_distHM, ← PublicCoreScheme.eval_distHM]
    rfl
  -- Helper lemmas for `sdvsDualROHandler` splitting on `Sum.inl` and `Sum.inr`
  have hdualL : ∀ {α : Type}
      (prog : OracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) α)
      (cH : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) (cD : List (QDS × RDS)),
      (OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
        (OracleComp.interpret (fun q => OracleComp.query (Sum.inl q)) prog)).run (cH, cD) =
      ((OracleComp.interpret (memoize fun _ => S.distHMLaw) prog).run cH).map
        fun (r, cH') => (r, (cH', cD)) := by
    intro α prog
    induction prog using OracleComp.induction with
    | pure a => intro cH cD; simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
    | query_bind q cont ih =>
      intro cH cD
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind]
      dsimp only [StateT.run]
      simp only [sdvsDualROHandler_inl, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact pmf_bind_congr_right _
        fun (x : Digest × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) =>
          ih x.1 x.2 cD
  have hdualR : ∀ {α : Type} (prog : OracleComp (fun _ : QDS => RDS) α)
      (cH : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) (cD : List (QDS × RDS)),
      ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
        (OracleComp.interpret (fun q => OracleComp.query (Sum.inr q)) prog)).run (cH, cD)).map
        Prod.fst =
      ((OracleComp.interpret (memoize fun _ => S.distHDS) prog).run cD).map Prod.fst := by
    intro α prog
    induction prog using OracleComp.induction with
    | pure a => intro cH cD; simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
    | query_bind q cont ih =>
      intro cH cD
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind]
      dsimp only [StateT.run]
      simp only [sdvsDualROHandler_inr, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact pmf_bind_congr_right _ fun (x : RDS × List (QDS × RDS)) => ih x.1 cH x.2
  -- Coupling invariant between `SDVSEufState` and `(EufIcState, tbl)` under `E.Correct`
  let inv (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK)
      (st : SDVSEufState m Msg Comm (FullPK SigPK EK) CT Digest QDS RDS L)
      (st' : EufIcState m Msg Comm (FullPK SigPK EK) (SDVSOpenedSig CT CoreSig κ L) Digest QDS RDS)
      (tbl : List (SDVSOpenedSig CT CoreSig κ L)) : Prop :=
    st.corrupted = st'.corrupted ∧
    st.confirmed = st'.confirmed ∧
    st.cacheHM = st'.cacheHM ∧
    st.cacheDS = st'.cacheDS ∧
    tbl = st'.issued ∧
    st.issued = tbl.map SDVSOpenedSig.outer ∧
    ∀ op ∈ tbl,
      E.decrypt (keys s).2.dk op.outer.ct_s = some op.key ∧
      op.outer.pad = xorBits (encCore.encode op.coreSig) (G op.key)
  let SDVSSpec := EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK)
    (SDVSSig CT L) (Option (SDVSConfirmToken BaseSig CoreSig κ)) Digest QDS RDS
  have hCoupling : ∀ (pp : PP) (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK),
      (keys s) ∈ (S.keyGen pp).support →
      ∀ (prog : ProbOracleComp SDVSSpec
          (Msg × SDVSSig CT L × Option (SDVSConfirmToken BaseSig CoreSig κ)))
        (st : SDVSEufState m Msg Comm (FullPK SigPK EK) CT Digest QDS RDS L)
        (st' : EufIcState m Msg Comm (FullPK SigPK EK) (SDVSOpenedSig CT CoreSig κ L)
          Digest QDS RDS)
        (tbl : List (SDVSOpenedSig CT CoreSig κ L)),
      inv keys st st' tbl →
      ((ProbOracleComp.runWith (sdvsEufHandler S E G encCore encodeOuterConfirm keys s v) prog
          st).bind fun ((μstar, σstar, σtilde), stf) =>
        if v ∈ stf.corrupted ∧ μstar ∉ stf.confirmed then
          ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
            (sdvsCVerify S G encCore encodeOuterConfirm μstar
              ((keys s).1, (keys v).1) σstar σtilde)).run (stf.cacheHM, stf.cacheDS)).map Prod.fst
        else PMF.pure false)
        true ≤
      ((ProbOracleComp.runWith (eufIcHandler S' keys s v
          (S'.wSignLazy false (keys s).2 ((keys s).1, (keys v).1)))
          (translateSDVSEufProg defaultCore defaultBase prog tbl) st').bind fun (out', stf') =>
        eufIcFinish S' v ((keys s).1, (keys v).1) out' stf') true := by
    intro pp keys hks prog
    have hksE : ((keys s).1.ek, (keys s).2.dk) ∈ (ProbComp.eval E.keyGen).support := by
      rw [PublicCoreScheme.keyGen_eq_bind, hEnc] at hks
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hks
      obtain ⟨_, _, ⟨ek, dk⟩, hek, hEq⟩ := hks
      have h1 : (keys s).1.ek = ek := by rw [← hEq]
      have h2 : (keys s).2.dk = dk := by rw [← hEq]
      rw [h1, h2]
      exact hek
    induction prog with
    | pure out =>
      intro st st' tbl hinv
      obtain ⟨hcorr, hconf, hHM, hDS, _, _, _⟩ := hinv
      rcases out with ⟨μstar, σstar, tok⟩
      cases tok with
      | none =>
        change ((ProbOracleComp.runWith _ (pure (μstar, σstar, none)) _).bind _) true ≤ _
        simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, sdvsCVerify_none,
          OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
        split_ifs <;> simp
      | some tok =>
        change ((ProbOracleComp.runWith _ (pure (μstar, σstar, some tok)) _).bind _) true ≤ _
        simp only [translateSDVSEufProg, ProbOracleComp.runWith_pure, PMF.pure_bind,
          eufIcFinish_eq, hcorr, hconf, hHM, hDS, hHM_eq]
        by_cases hwin : v ∈ st'.corrupted ∧ μstar ∉ st'.confirmed
        · rcases hwin with ⟨hv, hμ⟩
          simp only [hv, hμ, not_false_eq_true, and_self, ↓reduceIte]
          apply le_of_eq
          congr 1
          rw [sdvsCVerify_some]
          dsimp only [S', sdvsPublicCore]
          simp only [OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_pure,
            StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
            PMF.pure_map, hdualL, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
          refine pmf_bind_congr_right _ fun x => ?_
          have hR := hdualR (S.baseSig.verify (keys s).1.sigPK
            (encodeOuterConfirm μstar ((keys s).1, (keys v).1) σstar) tok.baseSig) x.2 st'.cacheDS
          have hmap := congrArg
            (PMF.map fun bD =>
              (decide (σstar.pad = xorBits (encCore.encode tok.coreSig) (G tok.key)) &&
                x.1) && bD) hR
          simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def] using hmap
        · simp [hwin]
    | liftBind q cont ih =>
      intro st st' tbl hinv
      cases q with
      | inl n =>
        change ((ProbOracleComp.runWith _
          (ProbOracleComp.sample (spec := SDVSSpec) (ProbComp.unifFin n) >>= cont) _).bind _)
          true ≤ _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [translateSDVSEufProg, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        exact pmf_bind_apply_le_of_le _ fun i => ih i st st' tbl hinv
      | inr q =>
        cases q with
        | inr hq =>
          cases hq with
          | inl qm =>
            change ((ProbOracleComp.runWith _
              (ProbOracleComp.query (spec := SDVSSpec) (Sum.inr (Sum.inl qm)) >>= cont) _).bind _)
              true ≤ _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [translateSDVSEufProg, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, sdvsEufHandler, eufIcHandler_hashM, hinv.2.2.1,
              hHM_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def]
            exact pmf_bind_apply_le_of_le _ fun x =>
              ih x.1 { st with cacheHM := x.2 } { st' with cacheHM := x.2 } tbl
                ⟨hinv.1, hinv.2.1, rfl, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
                  hinv.2.2.2.2.2.2⟩
          | inr qd =>
            change ((ProbOracleComp.runWith _
              (ProbOracleComp.query (spec := SDVSSpec) (Sum.inr (Sum.inr qd)) >>= cont) _).bind _)
              true ≤ _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [translateSDVSEufProg, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, sdvsEufHandler, eufIcHandler_hashD, hinv.2.2.2.1,
              S', sdvsPublicCore, PMF.bind_bind, PMF.bind_map, Function.comp_def]
            exact pmf_bind_apply_le_of_le _ fun (x : RDS × List (QDS × RDS)) =>
              ih x.1 { st with cacheDS := x.2 } { st' with cacheDS := x.2 } tbl
                ⟨hinv.1, hinv.2.1, hinv.2.2.1, rfl, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
                  hinv.2.2.2.2.2.2⟩
        | inl req =>
          cases req with
          | corrupt i =>
            change ((ProbOracleComp.runWith _
              (ProbOracleComp.query (spec := SDVSSpec) (Sum.inl (.corrupt i)) >>= cont) _).bind _)
              true ≤ _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [translateSDVSEufProg, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, sdvsEufHandler, eufIcHandler_corrupt]
            by_cases his : i = s
            · simp only [his, ne_eq, not_true_eq_false, ↓reduceIte]
              rw [PMF.pure_bind]
              erw [PMF.pure_bind]
              exact ih none st st' tbl hinv
            · simp only [his, ne_eq, not_false_eq_true, ↓reduceIte]
              rw [PMF.pure_bind]
              erw [PMF.pure_bind]
              exact ih (some (keys i).2) { st with corrupted := i :: st.corrupted }
                { st' with corrupted := i :: st'.corrupted } tbl
                ⟨by simp [hinv.1], hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
                  hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2⟩
          | wSign μ =>
            change ((ProbOracleComp.runWith _
              (ProbOracleComp.query (spec := SDVSSpec) (Sum.inl (.wSign μ)) >>= cont) _).bind _)
              true ≤ _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [translateSDVSEufProg, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, sdvsEufHandler, eufIcHandler_wSign, hinv.1, hinv.2.2.1]
            by_cases hsc : s ∈ st'.corrupted
            · simp only [hsc, not_true_eq_false, ↓reduceIte]
              rw [PMF.pure_bind]
              erw [PMF.pure_bind]
              exact ih none st st' tbl hinv
            · simp only [hsc, not_false_eq_true, ↓reduceIte]
              have hstep :
                  S'.wSignLazy false (keys s).2 ((keys s).1, (keys v).1) μ st'.cacheHM =
                  (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1) μ st'.cacheHM).bind
                    fun (ρ, cH') =>
                    (ProbComp.eval (sdvsEncryptCoreOpened E G encCore
                      (keys s).1.ek (keys v).1.ek ρ)).map fun op => (op, cH') := by
                rw [PublicCoreScheme.wSignLazy_eq, PublicCoreScheme.wSignLazy_eq]
                simp only [S', sdvsPublicCore, PMF.bind_bind]
                refine pmf_bind_congr_right _ fun w => ?_
                cases st'.cacheHM.lookup ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ with
                | none =>
                  simp [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
                | some g =>
                  simp [PMF.bind_map, PMF.map_bind, Function.comp_def]
              rw [hstep, sdvsWSignStep_eq]
              unfold sdvsEncryptCoreOpened
              rw [PMF.bind_map]
              erw [PMF.bind_map]
              simp only [eval_sdvsEncryptCore, ProbComp.eval_bind, ProbComp.eval_pure,
                ProbComp.eval_uniform, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
                Function.comp_def]
              refine pmf_bind_apply_le_of_le _ fun x => pmf_bind_apply_le_of_le _ fun K =>
                pmf_bind_apply_le_of_support _ fun ct_s hcts =>
                pmf_bind_apply_le_of_le _ fun ct_v => ?_
              let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode x.1) (G K)⟩
              let op : SDVSOpenedSig CT CoreSig κ L := ⟨σ, x.1, K⟩
              have hdec : E.decrypt (keys s).2.dk ct_s = some K := hCorr _ hksE K ct_s hcts
              have hres := ih (some σ)
                { st with issued := σ :: st.issued, cacheHM := x.2 }
                { st' with issued := op :: st'.issued, cacheHM := x.2 }
                (op :: tbl)
                ⟨hinv.1, hinv.2.1, rfl, hinv.2.2.2.1, by simp [hinv.2.2.2.2.1],
                  by simp [hinv.2.2.2.2.2.1, op],
                  fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨hdec, rfl⟩
                    · exact hinv.2.2.2.2.2.2 p hp'⟩
              rw [hinv.1] at hres
              exact hres
          | confirm μ σ =>
            change ((ProbOracleComp.runWith _
              (ProbOracleComp.query (spec := SDVSSpec) (Sum.inl (.confirm μ σ)) >>= cont) _).bind _)
              true ≤ _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [translateSDVSEufProg, sdvsEufHandler]
            cases hfind : tbl.find? (fun op => decide (op.outer = σ)) with
            | none =>
              have hnotmem : σ ∉ st.issued := by
                rw [hinv.2.2.2.2.2.1]
                intro hmem
                obtain ⟨op, hop, hEq⟩ := List.mem_map.mp hmem
                have htrue : decide (op.outer = σ) = true := by simp [hEq]
                have hne : (tbl.find? (fun op => decide (op.outer = σ))).isSome :=
                  List.find?_isSome.mpr ⟨op, hop, htrue⟩
                simp [hfind] at hne
              simp only [hnotmem, ↓reduceIte, PMF.pure_bind]
              exact ih none st st' tbl hinv
            | some op =>
              have hop_mem : op ∈ tbl := List.mem_of_find?_eq_some hfind
              have hop_eq : op.outer = σ := by simpa using List.find?_some hfind
              have hmem : σ ∈ st.issued := by
                rw [hinv.2.2.2.2.2.1]
                exact List.mem_map.mpr ⟨op, hop_mem, hop_eq⟩
              have hmem' : op ∈ st'.issued := by
                rw [← hinv.2.2.2.2.1]
                exact hop_mem
              have ⟨hdec, hpad⟩ := hinv.2.2.2.2.2.2 op hop_mem
              rw [hop_eq] at hdec hpad
              have hcore : encCore.decode (xorBits σ.pad (G op.key)) = some op.coreSig := by
                rw [hpad, xorBits_involutive, encCore.decode_encode]
              simp only [hmem, ↓reduceIte, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query, eufIcHandler_confirm, hmem', hinv.2.2.2.1,
                sdvsConfirm_of_some S E G encCore encodeOuterConfirm μ (keys s).2
                  ((keys s).1, (keys v).1) σ hdec hcore,
                PublicCoreScheme.confirmPub_eq, S', sdvsPublicCore, hop_eq,
                ProbOracleComp.runWith_pure]
              rw [PMF.bind_map]
              erw [PMF.bind_map]
              erw [PMF.bind_map]
              simp only [PMF.bind_bind, Function.comp_def]
              exact pmf_bind_apply_le_of_le _ fun (x : BaseSig × List (QDS × RDS)) =>
                ih (some (some ⟨x.1, op.coreSig, op.key⟩))
                  { st with confirmed := μ :: st.confirmed, cacheDS := x.2 }
                  { st' with confirmed := μ :: st'.confirmed, cacheDS := x.2 } tbl
                  ⟨hinv.1, by simp [hinv.2.1], hinv.2.2.1, rfl, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
                    hinv.2.2.2.2.2.2⟩
  unfold sdvsEufCmaIcGame
  rw [eufCmaIcGame_eq, eufIcGameWith_eq]
  refine pmf_bind_apply_le_of_le _ fun pp => ?_
  rw [sdvsPublicCore_keyGen_eq]
  refine pmf_bind_apply_le_of_support _ fun keys hkeys => ?_
  have hks : keys s ∈ (S.keyGen pp).support := (PMF.mem_support_iid_iff _ _).mp hkeys s
  exact hCoupling pp keys hks (A.run pp ((keys s).1, (keys v).1))
    ⟨[], [], [], [], []⟩ (EufIcState.empty m Msg Comm (FullPK SigPK EK)
      (SDVSOpenedSig CT CoreSig κ L) Digest QDS RDS) []
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩

end Papers.arxiv_2607_05831
