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
# Strong Designated-Verifier Third-Party Withdrawability (Section 3.3, Proposition 1 Bullet 2a)

This module proves third-party withdrawability for the strong designated-verifier withdrawable
signature (SDVS) scheme of Section 3.3 (`arXiv:2607.05831`, Proposition 1 Bullet 2, L739 &
L759–762): against any third-party adversary lacking `dk_s` and `dk_v` making `qW = qW₁ + qW₂`
signing queries, an `N = qW + 1` adaptive hybrid combined with lazy-RO discard invariance
(`runWith_memoize_discard_right`) yields
`Adv^{Withdraw}_{SDVS}(A) ≤ 1/2 + (qW + 1) * (2 * ε_pr + ε_prg)` with zero `2^(-α)` term.

## Main definitions

* `Papers.arxiv_2607_05831.sdvsThirdPartyWithdrawGame`,
  `Papers.arxiv_2607_05831.sdvsThirdPartyWithdrawAdv`: third-party SDVS withdrawability game
  and advantage.
* `Papers.arxiv_2607_05831.sdvsWithdrawPkeLeftRed`,
  `Papers.arxiv_2607_05831.sdvsWithdrawPkeRightRed`,
  `Papers.arxiv_2607_05831.sdvsWithdrawPrgRed`: explicit black-box PKE-PR and PRG reductions.

## Main results

* `Papers.arxiv_2607_05831.sdvs_withdraw_third_party_concrete`: concrete hybrid bound in terms
  of the explicit PKE-PR and PRG reductions.
* `Papers.arxiv_2607_05831.sdvs_withdraw_third_party`: Proposition 1 Bullet 2a
  (`≤ 1/2 + (qW + 1) * (2 * ε_pr + ε_prg)` with zero `2^(-α)` term).
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-- Helper: congruence in the continuation of `PMF.bind`. -/
private theorem pmf_bind_congr_right {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a, f a = g a) : p.bind f = p.bind g :=
  congrArg (PMF.bind p) (funext h)

/-- Helper: congruence in the continuation of `PMF.bind` restricted to `p.support`. -/
private theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-! ### Proposition 1, Part 3a: Third-party withdrawability (zero `2^(-α)` term, L739 & L759–762) -/

/-- Honest-RO combined withdrawability specification:
`.inl (μ, record)` invokes `WSign(μ)` (recording `μ ∈ M` iff `record = true`),
`.inr q` invokes `H_M(q)`. -/
abbrev SDVSCombSpec (Msg Comm PK CT : Type) (L : ℕ) (Digest : Type) :
    OracleSpec ((Msg × Bool) ⊕ CoreHashQuery Msg Comm PK) :=
  (fun _ : Msg × Bool => SDVSSig CT L) ⊕ₒ (fun _ : CoreHashQuery Msg Comm PK => Digest)

/-- Embeds a `WithdrawSpec` stage program into `SDVSCombSpec` with `record = true`. -/
def liftWithdrawStage {Msg Comm PK CT Digest α : Type} {L : ℕ} :
    ProbOracleComp (WithdrawSpec Msg Comm PK (SDVSSig CT L) Digest) α →
    ProbOracleComp (SDVSCombSpec Msg Comm PK CT L Digest) α :=
  OracleComp.substitute fun
    | Sum.inl n => OracleComp.query (Sum.inl n)
    | Sum.inr (Sum.inl μ) => OracleComp.query (Sum.inr (Sum.inl (μ, true)))
    | Sum.inr (Sum.inr q) => OracleComp.query (Sum.inr (Sum.inr q))

/-- Combines Stage 1, the Challenge query (`record = false`), and Stage 2 of a
`WithdrawAdversary` into a single `ProbOracleComp` returning `(b', μ*)`. -/
def combinedWithdrawComp {PP PK Aux Msg Comm CT Digest St : Type} {L : ℕ}
    (A : WithdrawAdversary PP PK Aux Msg Comm (SDVSSig CT L) Digest St)
    (pp : PP) (π : PK × PK) (aux : Aux) :
    ProbOracleComp (SDVSCombSpec Msg Comm PK CT L Digest) (Bool × Msg) := do
  let (μstar, st) ← liftWithdrawStage (A.stage1 pp π aux)
  let σb ← ProbOracleComp.query (.inl (μstar, false))
  let b' ← liftWithdrawStage (A.stage2 st σb)
  return (b', μstar)

/-- Hybrid handler state `(cacheHM, queriedMsgs, signQueryCount)` for the `N = qW + 1`
third-party withdrawability hybrid (L759–762). -/
abbrev SDVSHybState (Msg Comm PK Digest : Type) : Type :=
  List (CoreHashQuery Msg Comm PK × Digest) × List Msg × ℕ

/-- Single-signature encryption distribution for hybrid sub-step `sub : Fin 3`:
- `0`: real `⟨Enc(ek_s, K), Enc(ek_v, K), encCore ρ ⊕ G(K)⟩` (`H₀`)
- `1`: `⟨U_{CT}, Enc(ek_v, K), encCore ρ ⊕ G(K)⟩` (`H₁`)
- `2`: `⟨U_{CT}, U_{CT}, encCore ρ ⊕ G(K)⟩` (`H₂`). -/
noncomputable def sdvsSubSig {EK DK CT CoreSig : Type} [Fintype CT] [Nonempty CT] {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK) (ρ : CoreSig) : Fin 3 → PMF (SDVSSig CT L)
  | ⟨0, _⟩ => ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ)
  | ⟨1, _⟩ =>
      (PMF.uniformOfFintype (Fin κ → Bool)).bind fun K =>
      (PMF.uniformOfFintype CT).bind fun ct_s =>
      (ProbComp.eval (E.encrypt ek_v K)).map fun ct_v =>
        ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
  | ⟨2, _⟩ =>
      (PMF.uniformOfFintype (Fin κ → Bool)).bind fun K =>
      (PMF.uniformOfFintype CT).bind fun ct_s =>
      (PMF.uniformOfFintype CT).map fun ct_v =>
        ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩

/-- Hybrid oracle handler at threshold `(idx, sub)` for an honest-RO core signing procedure
`wSignOracle`: queries with index `< idx` return uniform signatures (still executing `wSignOracle`
and discarding `ρ`), query `idx` uses `sdvsSubSig ... sub`, and queries `> idx` use real
`sdvsEncryptCore`. -/
noncomputable def sdvsHybHandler
    {SigPK SigSK EK DK CT Msg Comm CoreSig Digest : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (b : Bool) (ssk_b : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (idx : ℕ) (sub : Fin 3) :
    (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK)) →
    StateT (SDVSHybState Msg Comm (FullPK SigPK EK) Digest) PMF
      (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest q)
  | .inl (μ, record) => fun (cache, M, cnt) =>
      let M' := if record then μ :: M else M
      (ProbOracleComp.runWith (memoize fun _ => distHM) (wSignOracle b ssk_b π μ) cache).bind
        fun (ρ, cache') =>
        let sigDist : PMF (SDVSSig CT L) :=
          if cnt < idx then sdvsUniformSig CT L
          else if cnt = idx then sdvsSubSig E G encCore π.1.ek π.2.ek ρ sub
          else ProbComp.eval (sdvsEncryptCore E G encCore π.1.ek π.2.ek ρ)
        sigDist.map fun σ => (σ, (cache', M', cnt + 1))
  | .inr q => fun (cache, M, cnt) =>
      (memoize (fun _ => distHM) q cache).map fun (d, cache') => (d, (cache', M, cnt))

/-- Fully-uniform oracle handler that answers all signing queries with `sdvsUniformSig CT L`
without calling `wSignOracle` (manifestly independent of `b` and `ssk_b`). -/
noncomputable def sdvsAllUnifHandler
    {PK CT Msg Comm Digest : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm PK)] {L : ℕ}
    (distHM : PMF Digest) :
    (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm PK) →
    StateT (SDVSHybState Msg Comm PK Digest) PMF (SDVSCombSpec Msg Comm PK CT L Digest q)
  | .inl (μ, record) => fun (cache, M, cnt) =>
      let M' := if record then μ :: M else M
      (sdvsUniformSig CT L).map fun σ => (σ, (cache, M', cnt + 1))
  | .inr q => fun (cache, M, cnt) =>
      (memoize (fun _ => distHM) q cache).map fun (d, cache') => (d, (cache', M, cnt))

/-- Third-party SDVS withdrawability game `Exp^{Withdraw}_{SDVS, A}` (Proposition 1 Bullet 2,
L739 & L759–762): adversary holds NO secret keys (`Aux = Unit`), core signing is an honest-RO
`ProbOracleComp` `wSignOracle` (receiving only `ssk_b` and `π`), and signatures are wrapped by
Algorithm 19 (`sdvsEncryptCore`). -/
noncomputable def sdvsThirdPartyWithdrawGame
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP)
    (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St) : Game :=
  setup.bind fun pp =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, ssk₀) =>
  (ProbComp.eval E.keyGen).bind fun (ek₀, _dk₀) =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, ssk₁) =>
  (ProbComp.eval E.keyGen).bind fun (ek₁, _dk₁) =>
  let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
  (PMF.uniformOfFintype Bool).bind fun b =>
    let ssk := if b then ssk₁ else ssk₀
    let wSignStep : Msg → List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest) →
        PMF (SDVSSig CT L × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) :=
      sdvsWSignStep E G encCore ek₀ ek₁ fun μ cache =>
        ProbOracleComp.runWith (memoize fun _ => distHM) (wSignOracle b ssk π μ) cache
    (withdrawRunConditional distHM A pp π () wSignStep).map
      fun (b', fresh) => decide (b' = b) && fresh

/-- Third-party SDVS withdrawability advantage `Pr[Exp^{Withdraw}_{SDVS, A} = 1]`. -/
noncomputable def sdvsThirdPartyWithdrawAdv
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP)
    (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St) : ℝ≥0 :=
  Game.succProbability
    (sdvsThirdPartyWithdrawGame setup baseKeyGen E G encCore distHM wSignOracle A)

/-- Structural splitter that runs `prog` up to its `idx`-th signing query (answering earlier
signing queries with `sdvsUniformSig` after discarding `wSignOracle`), and pauses right before
answering the `idx`-th signing query. -/
noncomputable def runUntilNthSign
    {SigPK SigSK EK CT Msg Comm CoreSig Digest α : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] {L : ℕ}
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (b : Bool) (ssk_b : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (idx : ℕ) :
    ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α →
    SDVSHybState Msg Comm (FullPK SigPK EK) Digest →
    PMF (Sum (α × SDVSHybState Msg Comm (FullPK SigPK EK) Digest)
      (Msg × Bool ×
        (SDVSSig CT L → ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α) ×
        SDVSHybState Msg Comm (FullPK SigPK EK) Digest))
  | PFunctor.FreeM.pure a, st => PMF.pure (Sum.inl (a, st))
  | PFunctor.FreeM.liftBind (.inl n) cont, st =>
      (ProbComp.unifOracle n).bind fun i =>
        runUntilNthSign distHM wSignOracle b ssk_b π idx (cont i) st
  | PFunctor.FreeM.liftBind (.inr (.inr q)) cont, (cache, M, cnt) =>
      (memoize (fun _ => distHM) q cache).bind fun (d, cache') =>
        runUntilNthSign distHM wSignOracle b ssk_b π idx (cont d) (cache', M, cnt)
  | PFunctor.FreeM.liftBind (.inr (.inl (μ, record))) cont, (cache, M, cnt) =>
      if cnt < idx then
        let M' := if record then μ :: M else M
        (ProbOracleComp.runWith (memoize fun _ => distHM) (wSignOracle b ssk_b π μ) cache).bind
          fun (_, cache') =>
          (sdvsUniformSig CT L).bind fun σ =>
            runUntilNthSign distHM wSignOracle b ssk_b π idx (cont σ) (cache', M', cnt + 1)
      else
        PMF.pure (Sum.inr (μ, record, cont, (cache, M, cnt)))

/-- Exact decomposition of `runWith (sdvsHybHandler ... idx sub)` at the `idx`-th signing query
for any starting state with `cnt ≤ idx`. -/
private theorem runWith_sdvsHybHandler_split
    {SigPK SigSK EK DK CT Msg Comm CoreSig Digest α : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (b : Bool) (ssk_b : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (idx : ℕ) (sub : Fin 3)
    (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α) :
    ∀ st : SDVSHybState Msg Comm (FullPK SigPK EK) Digest, st.2.2 ≤ idx →
      ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
        prog st =
      (runUntilNthSign distHM wSignOracle b ssk_b π idx prog st).bind fun
        | Sum.inl res => PMF.pure res
        | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
            let M' := if record then μ :: M else M
            (ProbOracleComp.runWith (memoize fun _ => distHM)
              (wSignOracle b ssk_b π μ) cache).bind fun (ρ, cache') =>
            (sdvsSubSig E G encCore π.1.ek π.2.ek ρ sub).bind fun σ =>
              ProbOracleComp.runWith
                (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
                (cont σ) (cache', M', cnt + 1) := by
  induction prog with
  | pure a =>
    intro st _
    simp [runUntilNthSign, ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    intro ⟨cache, M, cnt⟩ hle
    dsimp only at hle
    cases q with
    | inl n =>
      have hrw :
          ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
            (PFunctor.FreeM.liftBind (Sum.inl n) cont) (cache, M, cnt) =
          (ProbComp.unifOracle n).bind fun i =>
            ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
              (cont i) (cache, M, cnt) := by
        change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) _ = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [PMF.bind_map, Function.comp_def, ProbComp.eval_unifFin]
        rfl
      rw [hrw]
      simp only [runUntilNthSign, PMF.bind_bind]
      exact pmf_bind_congr_right _ fun i => ih i (cache, M, cnt) hle
    | inr q =>
      cases q with
      | inr hq =>
        have hrw :
            ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr hq)) cont) (cache, M, cnt) =
            (memoize (fun _ => distHM) hq cache).bind fun (d, cache') =>
              ProbOracleComp.runWith
                (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
                (cont d) (cache', M, cnt) := by
          change ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inr hq) >>= cont) _ = _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [sdvsHybHandler, PMF.bind_map, Function.comp_def]
        rw [hrw]
        simp only [runUntilNthSign, PMF.bind_bind]
        exact pmf_bind_congr_right _ fun x => ih x.1 (x.2, M, cnt) hle
      | inl mr =>
        rcases mr with ⟨μ, record⟩
        have hrw :
            ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (μ, record))) cont) (cache, M, cnt) =
            (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub
              (.inl (μ, record)) (cache, M, cnt)).bind fun (σ, st') =>
              ProbOracleComp.runWith
                (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx sub)
                (cont σ) st' := by
          change ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inl (μ, record)) >>= cont) _ = _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rw [hrw]
        simp only [runUntilNthSign, sdvsHybHandler]
        by_cases hlt : cnt < idx
        · simp only [hlt, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine pmf_bind_congr_right _ fun x => pmf_bind_congr_right _ fun σ => ?_
          exact ih σ (x.2, if record then μ :: M else M, cnt + 1) hlt
        · have heq : cnt = idx := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
            Function.comp_def]

/-- Once `cnt > idx`, `sdvsHybHandler ... idx sub` no longer depends on `sub` or `idx`: every
subsequent signing query executes real `sdvsEncryptCore`. -/
private theorem runWith_sdvsHybHandler_after_idx
    {SigPK SigSK EK DK CT Msg Comm CoreSig Digest α : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (b : Bool) (ssk_b : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
    (idx₁ idx₂ : ℕ) (sub₁ sub₂ : Fin 3)
    (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α) :
    ∀ st : SDVSHybState Msg Comm (FullPK SigPK EK) Digest,
      idx₁ < st.2.2 → idx₂ < st.2.2 →
      ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx₁ sub₁)
        prog st =
      ProbOracleComp.runWith (sdvsHybHandler E G encCore distHM wSignOracle b ssk_b π idx₂ sub₂)
        prog st := by
  induction prog using ProbOracleComp.induction with
  | pure a => intro st _ _; simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    intro st h1 h2
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
    simp only [PMF.bind_map, Function.comp_def]
    exact pmf_bind_congr_right _ fun i => ih i st h1 h2
  | query_bind q cont ih =>
    intro ⟨cache, M, cnt⟩ h1 h2
    dsimp only at h1 h2
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
    cases q with
    | inr hq =>
      simp only [sdvsHybHandler, PMF.bind_map, Function.comp_def]
      exact pmf_bind_congr_right _ fun x => ih x.1 (x.2, M, cnt) h1 h2
    | inl mr =>
      rcases mr with ⟨μ, record⟩
      have h1a : ¬cnt < idx₁ := by omega
      have h1b : cnt ≠ idx₁ := by omega
      have h2a : ¬cnt < idx₂ := by omega
      have h2b : cnt ≠ idx₂ := by omega
      simp only [sdvsHybHandler, h1a, h1b, h2a, h2b, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
      refine pmf_bind_congr_right _ fun x => pmf_bind_congr_right _ fun σ => ?_
      exact ih σ (x.2, if record then μ :: M else M, cnt + 1)
        (by dsimp only; omega) (by dsimp only; omega)

/-- Hybrid value `Pr[b' = b ∧ μ* ∉ M₂]` at hybrid position `(idx, sub)` for fixed bit `b`. -/
noncomputable def sdvsHybProb
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    (b : Bool) (idx : ℕ) (sub : Fin 3) : PMF Bool :=
  setup.bind fun pp =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, ssk₀) =>
  (ProbComp.eval E.keyGen).bind fun (ek₀, _dk₀) =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, ssk₁) =>
  (ProbComp.eval E.keyGen).bind fun (ek₁, _dk₁) =>
  let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
  let ssk := if b then ssk₁ else ssk₀
  (ProbOracleComp.runWith
    (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx sub)
    (combinedWithdrawComp A pp π ()) ([], [], 0)).map fun ((b', μstar), (_, M₂, _)) =>
      decide (b' = b) && decide (μstar ∉ M₂)

/-- Explicit PKE-PR reduction for the `idx`-th signing query, replacing `ct_s` (`sub 0 → 1`). -/
noncomputable def sdvsWithdrawPkeLeftRed
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    (b : Bool) (idx : ℕ) :
    PkePrAdversary EK (Fin κ → Bool) CT
      (Sum Bool
        (SigSK × (FullPK SigPK EK × FullPK SigPK EK) × CoreSig × (Fin κ → Bool) ×
          (SDVSSig CT L → ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
            (Bool × Msg)) ×
          SDVSHybState Msg Comm (FullPK SigPK EK) Digest)) where
  choose ek₀ :=
    setup.bind fun pp =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, ssk₀) =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, ssk₁) =>
    (ProbComp.eval E.keyGen).bind fun (ek₁, _dk₁) =>
    let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
    let ssk := if b then ssk₁ else ssk₀
    (runUntilNthSign distHM wSignOracle b ssk π idx
      (combinedWithdrawComp A pp π ()) ([], [], 0)).bind fun
      | Sum.inl ((b', μstar), (_, M₂, _)) =>
          PMF.pure (fun _ => false, Sum.inl (decide (b' = b) && decide (μstar ∉ M₂)))
      | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
          let M' := if record then μ :: M else M
          (ProbOracleComp.runWith (memoize fun _ => distHM)
            (wSignOracle b ssk π μ) cache).bind fun (ρ, cache') =>
          (PMF.uniformOfFintype (Fin κ → Bool)).map fun K =>
            (K, Sum.inr (ssk, π, ρ, K, cont, (cache', M', cnt + 1)))
  guess st ct_s :=
    match st with
    | Sum.inl res => PMF.pure res
    | Sum.inr (ssk, π, ρ, K, cont, st') =>
        (ProbComp.eval (E.encrypt π.2.ek K)).bind fun ct_v =>
        let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
        (ProbOracleComp.runWith
          (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
          (cont σ) st').map fun ((b', μstar), (_, M₂, _)) =>
            decide (b' = b) && decide (μstar ∉ M₂)

/-- Explicit PKE-PR reduction for the `idx`-th signing query, replacing `ct_v` (`sub 1 → 2`). -/
noncomputable def sdvsWithdrawPkeRightRed
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    (b : Bool) (idx : ℕ) :
    PkePrAdversary EK (Fin κ → Bool) CT
      (Sum Bool
        (SigSK × (FullPK SigPK EK × FullPK SigPK EK) × CT × CoreSig × (Fin κ → Bool) ×
          (SDVSSig CT L → ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
            (Bool × Msg)) ×
          SDVSHybState Msg Comm (FullPK SigPK EK) Digest)) where
  choose ek₁ :=
    setup.bind fun pp =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, ssk₀) =>
    (ProbComp.eval E.keyGen).bind fun (ek₀, _dk₀) =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, ssk₁) =>
    let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
    let ssk := if b then ssk₁ else ssk₀
    (runUntilNthSign distHM wSignOracle b ssk π idx
      (combinedWithdrawComp A pp π ()) ([], [], 0)).bind fun
      | Sum.inl ((b', μstar), (_, M₂, _)) =>
          PMF.pure (fun _ => false, Sum.inl (decide (b' = b) && decide (μstar ∉ M₂)))
      | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
          let M' := if record then μ :: M else M
          (ProbOracleComp.runWith (memoize fun _ => distHM)
            (wSignOracle b ssk π μ) cache).bind fun (ρ, cache') =>
          (PMF.uniformOfFintype (Fin κ → Bool)).bind fun K =>
          (PMF.uniformOfFintype CT).map fun ct_s =>
            (K, Sum.inr (ssk, π, ct_s, ρ, K, cont, (cache', M', cnt + 1)))
  guess st ct_v :=
    match st with
    | Sum.inl res => PMF.pure res
    | Sum.inr (ssk, π, ct_s, ρ, K, cont, st') =>
        let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
        (ProbOracleComp.runWith
          (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
          (cont σ) st').map fun ((b', μstar), (_, M₂, _)) =>
            decide (b' = b) && decide (μstar ∉ M₂)

/-- Explicit PRG distinguisher for the `idx`-th signing query, replacing `G(K)` by uniform `R`
(`(idx, 2) → (idx + 1, 0)`). -/
noncomputable def sdvsWithdrawPrgRed
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    (b : Bool) (idx : ℕ) : PRG.Adversary (Fin L → Bool) := fun R =>
  setup.bind fun pp =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, ssk₀) =>
  (ProbComp.eval E.keyGen).bind fun (ek₀, _dk₀) =>
  (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, ssk₁) =>
  (ProbComp.eval E.keyGen).bind fun (ek₁, _dk₁) =>
  let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
  let ssk := if b then ssk₁ else ssk₀
  (runUntilNthSign distHM wSignOracle b ssk π idx
    (combinedWithdrawComp A pp π ()) ([], [], 0)).bind fun
    | Sum.inl ((b', μstar), (_, M₂, _)) =>
        PMF.pure (decide (b' = b) && decide (μstar ∉ M₂))
    | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
        let M' := if record then μ :: M else M
        (ProbOracleComp.runWith (memoize fun _ => distHM)
          (wSignOracle b ssk π μ) cache).bind fun (ρ, cache') =>
        (PMF.uniformOfFintype CT).bind fun ct_s =>
        (PMF.uniformOfFintype CT).bind fun ct_v =>
        let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) R⟩
        (ProbOracleComp.runWith
          (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
          (cont σ) (cache', M', cnt + 1)).map fun ((b', μstar), (_, M₂, _)) =>
            decide (b' = b) && decide (μstar ∉ M₂)

/-- Advancing the hybrid counter by 1 (`(idx, 0) → (idx + 1, 0)`) costs at most
`pkePrAdv E D_s + pkePrAdv E D_v + G.advantage D_prg`. -/
private theorem sdvsHybProb_step_le
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    (b : Bool) (idx : ℕ) :
    |(sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨0, by decide⟩
        true).toReal -
      (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b (idx + 1) ⟨0, by decide⟩
        true).toReal| ≤
      pkePrAdv E (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
      pkePrAdv E (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
      G.advantage (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) := by
  have hcnt_eq : ∀ {SigPK' SigSK' EK' : Type} [BEq (CoreHashQuery Msg Comm (FullPK SigPK' EK'))]
      (wo : Bool → SigSK' → FullPK SigPK' EK' × FullPK SigPK' EK' → Msg →
        ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK' EK') => Digest) CoreSig)
      (ssk : SigSK') (π : FullPK SigPK' EK' × FullPK SigPK' EK')
      (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK' EK') CT L Digest) (Bool × Msg))
      (st : SDVSHybState Msg Comm (FullPK SigPK' EK') Digest),
      st.2.2 ≤ idx →
      ∀ μ record cont cache M cnt,
        Sum.inr (μ, record, cont, (cache, M, cnt)) ∈
          (runUntilNthSign distHM wo b ssk π idx prog st).support →
        cnt = idx := by
    intro SigPK' SigSK' EK' _ wo ssk π prog
    induction prog with
    | pure a =>
      intro st _ μ record cont cache M cnt hmem
      simp [runUntilNthSign] at hmem
    | liftBind q cont' ih =>
      intro ⟨c, M0, n0⟩ hle μ record cont cache M cnt hmem
      dsimp only at hle
      cases q with
      | inl n =>
        simp only [runUntilNthSign, PMF.mem_support_bind_iff] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        exact ih i (c, M0, n0) hle μ record cont cache M cnt hi
      | inr q =>
        cases q with
        | inr hq =>
          simp only [runUntilNthSign, PMF.mem_support_bind_iff] at hmem
          obtain ⟨⟨d, c'⟩, _, hi⟩ := hmem
          exact ih d (c', M0, n0) hle μ record cont cache M cnt hi
        | inl mr =>
          rcases mr with ⟨μ', rec'⟩
          simp only [runUntilNthSign] at hmem
          by_cases hlt : n0 < idx
          · simp only [hlt, ↓reduceIte, PMF.mem_support_bind_iff] at hmem
            obtain ⟨⟨_, c'⟩, _, σ, _, hi⟩ := hmem
            exact ih σ (c', if rec' then μ' :: M0 else M0, n0 + 1) hlt μ record cont cache M cnt hi
          · simp only [hlt, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff, Sum.inr.injEq,
              Prod.mk.injEq] at hmem
            obtain ⟨_, _, _, _, _, rfl⟩ := hmem
            omega
  have hsub0 :
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨0, by decide⟩ =
      pkePrReal E (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b
        idx) := by
    rw [pkePrReal_eq]
    unfold sdvsHybProb sdvsWithdrawPkeLeftRed
    simp only [PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => pmf_bind_congr_right _ fun e0 =>
      pmf_bind_congr_right _ fun k1 => pmf_bind_congr_right _ fun e1 => ?_
    rw [runWith_sdvsHybHandler_split E G encCore distHM wSignOracle b _ _ idx ⟨0, by decide⟩ _
      ([], [], 0) (Nat.zero_le _), PMF.map_bind]
    refine pmf_bind_congr_support _ fun x _ => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.pure_bind, PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      simp only [sdvsSubSig, eval_sdvsEncryptCore, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
  have hsub1L :
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨1, by decide⟩ =
      pkePrIdeal E (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b
        idx) := by
    rw [pkePrIdeal_eq]
    unfold sdvsHybProb sdvsWithdrawPkeLeftRed
    simp only [PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => pmf_bind_congr_right _ fun e0 =>
      pmf_bind_congr_right _ fun k1 => pmf_bind_congr_right _ fun e1 => ?_
    rw [runWith_sdvsHybHandler_split E G encCore distHM wSignOracle b _ _ idx ⟨1, by decide⟩ _
      ([], [], 0) (Nat.zero_le _), PMF.map_bind]
    refine pmf_bind_congr_support _ fun x hx => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.pure_bind, PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      have hcnt : cnt = idx := hcnt_eq wSignOracle _ _ _ ([], [], 0) (Nat.zero_le _)
        μ record cont cache M cnt hx
      simp only [sdvsSubSig, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine pmf_bind_congr_right _ fun r => pmf_bind_congr_right _ fun K =>
        pmf_bind_congr_right _ fun ct_s => pmf_bind_congr_right _ fun ct_v => ?_
      rw [runWith_sdvsHybHandler_after_idx E G encCore distHM wSignOracle b _ _ idx idx
        ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ (by dsimp only; omega) (by dsimp only; omega)]
  have hsub1R :
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨1, by decide⟩ =
      pkePrReal E (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b
        idx) := by
    rw [pkePrReal_eq]
    unfold sdvsHybProb sdvsWithdrawPkeRightRed
    simp only [PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e0 => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k1 => pmf_bind_congr_right _ fun e1 => ?_
    rw [runWith_sdvsHybHandler_split E G encCore distHM wSignOracle b _ _ idx ⟨1, by decide⟩ _
      ([], [], 0) (Nat.zero_le _), PMF.map_bind]
    refine pmf_bind_congr_support _ fun x hx => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.pure_bind, PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      have hcnt : cnt = idx := hcnt_eq wSignOracle _ _ _ ([], [], 0) (Nat.zero_le _)
        μ record cont cache M cnt hx
      simp only [sdvsSubSig, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine pmf_bind_congr_right _ fun r => pmf_bind_congr_right _ fun K =>
        pmf_bind_congr_right _ fun ct_s => pmf_bind_congr_right _ fun ct_v => ?_
      rw [runWith_sdvsHybHandler_after_idx E G encCore distHM wSignOracle b _ _ idx idx
        ⟨1, by decide⟩ ⟨0, by decide⟩ _ _ (by dsimp only; omega) (by dsimp only; omega)]
  have hsub2 :
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨2, by decide⟩ =
      pkePrIdeal E (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b
        idx) := by
    rw [pkePrIdeal_eq]
    unfold sdvsHybProb sdvsWithdrawPkeRightRed
    simp only [PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e0 => ?_
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k1 => pmf_bind_congr_right _ fun e1 => ?_
    rw [runWith_sdvsHybHandler_split E G encCore distHM wSignOracle b _ _ idx ⟨2, by decide⟩ _
      ([], [], 0) (Nat.zero_le _), PMF.map_bind]
    refine pmf_bind_congr_support _ fun x hx => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.pure_bind, PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      have hcnt : cnt = idx := hcnt_eq wSignOracle _ _ _ ([], [], 0) (Nat.zero_le _)
        μ record cont cache M cnt hx
      simp only [sdvsSubSig, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine pmf_bind_congr_right _ fun r => pmf_bind_congr_right _ fun K =>
        pmf_bind_congr_right _ fun ct_s => pmf_bind_congr_right _ fun ct_v => ?_
      rw [runWith_sdvsHybHandler_after_idx E G encCore distHM wSignOracle b _ _ idx idx
        ⟨2, by decide⟩ ⟨0, by decide⟩ _ _ (by dsimp only; omega) (by dsimp only; omega)]
  have hsub2P :
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx ⟨2, by decide⟩ =
      G.realExperiment
        (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) := by
    rw [prg_realExperiment_eq]
    unfold sdvsHybProb sdvsWithdrawPrgRed
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e0 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k1 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e1 => ?_
    dsimp only
    rw [runWith_sdvsHybHandler_split E G encCore distHM wSignOracle b _ _ idx ⟨2, by decide⟩ _
      ([], [], 0) (Nat.zero_le _), PMF.map_bind,
      PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
    refine pmf_bind_congr_support _ fun x hx => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      have hcnt : cnt = idx := hcnt_eq wSignOracle _ _ _ ([], [], 0) (Nat.zero_le _)
        μ record cont cache M cnt hx
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
      dsimp only
      rw [PMF.map_bind]
      refine pmf_bind_congr_right _ fun r => ?_
      simp only [sdvsSubSig, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine pmf_bind_congr_right _ fun K => pmf_bind_congr_right _ fun ct_s =>
        pmf_bind_congr_right _ fun ct_v => ?_
      rw [runWith_sdvsHybHandler_after_idx E G encCore distHM wSignOracle b _ _ idx idx
        ⟨2, by decide⟩ ⟨0, by decide⟩ _ _ (by dsimp only; omega) (by dsimp only; omega)]
  have hsub3 :
      PRG.Generator.idealExperiment
        (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) =
      sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b (idx + 1) ⟨0, by decide⟩ := by
    rw [prg_idealExperiment_eq]
    unfold sdvsWithdrawPrgRed sdvsHybProb
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) setup]
    refine pmf_bind_congr_right _ fun pp => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k0 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e0 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval (baseKeyGen pp))]
    refine pmf_bind_congr_right _ fun k1 => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun e1 => ?_
    let ssk : SigSK := if b then k1.2 else k0.2
    let π : FullPK SigPK EK × FullPK SigPK EK := (⟨k0.1, e0.1⟩, ⟨k1.1, e1.1⟩)
    have hsplitNext :
        ProbOracleComp.runWith
          (sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩)
          (combinedWithdrawComp A pp π ()) ([], [], 0) =
        (runUntilNthSign distHM wSignOracle b ssk π idx
          (combinedWithdrawComp A pp π ()) ([], [], 0)).bind fun
          | Sum.inl res => PMF.pure res
          | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
              let M' := if record then μ :: M else M
              (ProbOracleComp.runWith (memoize fun _ => distHM)
                (wSignOracle b ssk π μ) cache).bind fun (_, cache') =>
              (sdvsUniformSig CT L).bind fun σ =>
                ProbOracleComp.runWith
                  (sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩)
                  (cont σ) (cache', M', cnt + 1) := by
      have hgen : ∀ (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
            (Bool × Msg)) (st : SDVSHybState Msg Comm (FullPK SigPK EK) Digest), st.2.2 ≤ idx →
          ProbOracleComp.runWith
            (sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩)
            prog st =
          (runUntilNthSign distHM wSignOracle b ssk π idx prog st).bind fun
            | Sum.inl res => PMF.pure res
            | Sum.inr (μ, record, cont, (cache, M, cnt)) =>
                let M' := if record then μ :: M else M
                (ProbOracleComp.runWith (memoize fun _ => distHM)
                  (wSignOracle b ssk π μ) cache).bind fun (_, cache') =>
                (sdvsUniformSig CT L).bind fun σ =>
                  ProbOracleComp.runWith
                    (sdvsHybHandler E G encCore distHM wSignOracle b ssk π
                      (idx + 1) ⟨0, by decide⟩)
                    (cont σ) (cache', M', cnt + 1) := by
        intro prog
        induction prog with
        | pure a => intro st _; simp [runUntilNthSign, ProbOracleComp.runWith_pure]
        | liftBind q cont ih =>
          intro ⟨cache, M, cnt⟩ hle
          dsimp only at hle
          cases q with
          | inl n =>
            change ProbOracleComp.runWith _
              (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) _ = _
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
            simp only [runUntilNthSign, PMF.bind_bind, PMF.bind_map, Function.comp_def,
              ProbComp.eval_unifFin]
            exact pmf_bind_congr_right _ fun i => ih i (cache, M, cnt) hle
          | inr q =>
            cases q with
            | inr hq =>
              change ProbOracleComp.runWith _
                (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
                  (Sum.inr hq) >>= cont) _ = _
              rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
              simp only [runUntilNthSign, sdvsHybHandler, PMF.bind_bind, PMF.bind_map,
                Function.comp_def]
              exact pmf_bind_congr_right _ fun x => ih x.1 (x.2, M, cnt) hle
            | inl mr =>
              rcases mr with ⟨μ, record⟩
              change ProbOracleComp.runWith _
                (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
                  (Sum.inl (μ, record)) >>= cont) _ = _
              rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
              simp only [runUntilNthSign, sdvsHybHandler]
              have hlt1 : cnt < idx + 1 := by omega
              by_cases hlt : cnt < idx
              · simp only [hlt, hlt1, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
                refine pmf_bind_congr_right _ fun x => pmf_bind_congr_right _ fun σ => ?_
                exact ih σ (x.2, if record then μ :: M else M, cnt + 1) hlt
              · simp only [hlt, hlt1, ↓reduceIte, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
                  Function.comp_def]
      exact hgen _ ([], [], 0) (Nat.zero_le _)
    dsimp only
    rw [hsplitNext, PMF.map_bind, PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
    refine pmf_bind_congr_support _ fun x hx => ?_
    cases x with
    | inl res =>
      rcases res with ⟨⟨b', μstar⟩, ⟨c', M₂, n'⟩⟩
      simp [PMF.bind_const]
    | inr p =>
      rcases p with ⟨μ, record, cont, ⟨cache, M, cnt⟩⟩
      have hcnt : cnt = idx := hcnt_eq wSignOracle _ _ _ ([], [], 0) (Nat.zero_le _)
        μ record cont cache M cnt hx
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
      dsimp only
      rw [PMF.map_bind]
      refine pmf_bind_congr_right _ fun r => ?_
      rw [sdvsUniformSig_eq]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (PMF.uniformOfFintype CT)]
      refine pmf_bind_congr_right _ fun ct_s => ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (PMF.uniformOfFintype CT)]
      refine pmf_bind_congr_right _ fun ct_v => ?_
      have hxor := xorBits_uniform (encCore.encode r.1)
      have hafter : ∀ pad : Fin L → Bool,
          ProbOracleComp.runWith
            (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
            (cont ⟨ct_s, ct_v, pad⟩) (r.2, if record then μ :: M else M, cnt + 1) =
          ProbOracleComp.runWith
            (sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩)
            (cont ⟨ct_s, ct_v, pad⟩) (r.2, if record then μ :: M else M, cnt + 1) := by
        intro pad
        have hstepEq : ∀ (q : (Msg × Bool) ⊕ CoreHashQuery Msg Comm (FullPK SigPK EK))
            (st : SDVSHybState Msg Comm (FullPK SigPK EK) Digest), idx < st.2.2 →
            sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩ q st =
            sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩ q
              st := by
          intro q ⟨c', M', n'⟩ hn'
          dsimp only at hn'
          cases q with
          | inr _ => rfl
          | inl mr =>
            rcases mr with ⟨μ', rec'⟩
            have h1 : ¬n' < idx := by omega
            have h2 : n' ≠ idx := by omega
            have h3 : ¬n' < idx + 1 := by omega
            by_cases h4 : n' = idx + 1
            · simp [sdvsHybHandler, sdvsSubSig, h4]
            · simp [sdvsHybHandler, h1, h2, h3, h4]
        have hprogEq : ∀ (pr : ProbOracleComp
            (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) (Bool × Msg))
            (st : SDVSHybState Msg Comm (FullPK SigPK EK) Digest), idx < st.2.2 →
            ProbOracleComp.runWith
              (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩) pr st =
            ProbOracleComp.runWith
              (sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩)
              pr st := by
          intro pr
          induction pr using ProbOracleComp.induction with
          | pure a => intro st _; simp [ProbOracleComp.runWith_pure]
          | sample_bind n c ih =>
            intro st hst
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
            simp only [PMF.bind_map, Function.comp_def]
            exact pmf_bind_congr_right _ fun i => ih i st hst
          | query_bind q c ih =>
            intro ⟨c', M', n'⟩ hst
            dsimp only at hst
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_query,
              hstepEq q (c', M', n') hst]
            refine pmf_bind_congr_support _ fun y hy => ?_
            have hst' : idx < y.2.2.2 := by
              cases q with
              | inr _ =>
                simp only [sdvsHybHandler, PMF.mem_support_map_iff] at hy
                obtain ⟨_, _, hEq⟩ := hy; cases hEq; exact hst
              | inl _ =>
                simp only [sdvsHybHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
                obtain ⟨_, _, _, _, hEq⟩ := hy; cases hEq; dsimp only; omega
            exact ih y.1 y.2 hst'
        exact hprogEq _ _ (by dsimp only; omega)
      let hIdx1 := sdvsHybHandler E G encCore distHM wSignOracle b ssk π (idx + 1) ⟨0, by decide⟩
      let stNext : SDVSHybState Msg Comm (FullPK SigPK EK) Digest :=
        (r.2, if record then μ :: M else M, cnt + 1)
      let fOut : (Bool × Msg) × SDVSHybState Msg Comm (FullPK SigPK EK) Digest → Bool :=
        fun x => decide (x.1.1 = b) && decide (x.1.2 ∉ x.2.2.1)
      calc (PMF.uniformOfFintype (Fin L → Bool)).bind (fun R =>
              (ProbOracleComp.runWith
                (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
                (cont ⟨ct_s, ct_v, xorBits (encCore.encode r.1) R⟩) stNext).map fOut)
          = (PMF.uniformOfFintype (Fin L → Bool)).bind (fun R =>
              (ProbOracleComp.runWith hIdx1 (cont ⟨ct_s, ct_v, xorBits (encCore.encode r.1) R⟩)
                stNext).map fOut) :=
            pmf_bind_congr_right _ fun R =>
              congrArg (PMF.map fOut) (hafter (xorBits (encCore.encode r.1) R))
        _ = ((PMF.uniformOfFintype (Fin L → Bool)).map (xorBits (encCore.encode r.1))).bind
              (fun pad =>
              (ProbOracleComp.runWith hIdx1 (cont ⟨ct_s, ct_v, pad⟩) stNext).map fOut) := by
            rw [PMF.bind_map]; rfl
        _ = (PMF.uniformOfFintype (Fin L → Bool)).bind (fun pad =>
              (ProbOracleComp.runWith hIdx1 (cont ⟨ct_s, ct_v, pad⟩) stNext).map fOut) := by
            rw [hxor]
  rw [pkePrAdv_eq, pkePrAdv_eq, prg_advantage_eq]
  set p0 := (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx
    ⟨0, by decide⟩ true).toReal
  set p1 := (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx
    ⟨1, by decide⟩ true).toReal
  set p2 := (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b idx
    ⟨2, by decide⟩ true).toReal
  set p3 := (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b (idx + 1)
    ⟨0, by decide⟩ true).toReal
  rw [← hsub0, ← hsub1L, ← hsub1R, ← hsub2, ← hsub2P, hsub3]
  calc |p0 - p3| = |(p0 - p1) + (p1 - p2) + (p2 - p3)| := by ring_nf
    _ ≤ |(p0 - p1) + (p1 - p2)| + |p2 - p3| := abs_add_le _ _
    _ ≤ |p0 - p1| + |p1 - p2| + |p2 - p3| := by linarith [abs_add_le (p0 - p1) (p1 - p2)]

/-- Relating `sdvsHybProb ... 0 ⟨0, _⟩` to the real game `sdvsThirdPartyWithdrawGame`. -/
private theorem sdvsHybProb_zero_eq
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St) :
    sdvsThirdPartyWithdrawGame setup baseKeyGen E G encCore distHM wSignOracle A =
      (PMF.uniformOfFintype Bool).bind fun b =>
        sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b 0 ⟨0, by decide⟩ := by
  have hlift : ∀ {α : Type} (b : Bool) (ssk : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
      (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest) α)
      (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) (M : List Msg) (cnt : ℕ),
      (ProbOracleComp.runWith
        (sdvsHybHandler E G encCore distHM wSignOracle b ssk π 0 ⟨0, by decide⟩)
        (liftWithdrawStage prog) (cache, M, cnt)).map (fun (a, (c, m, _)) => (a, (c, m))) =
      ProbOracleComp.runWith
        (withdrawHandler distHM (sdvsWSignStep E G encCore π.1.ek π.2.ek fun μ c =>
          ProbOracleComp.runWith (memoize fun _ => distHM) (wSignOracle b ssk π μ) c))
        prog (cache, M) := by
    intro α b ssk π prog
    induction prog using ProbOracleComp.induction with
    | pure a =>
      intro cache M cnt
      simp [liftWithdrawStage, ProbOracleComp.runWith_pure]
    | sample_bind n cont ih =>
      intro cache M cnt
      have hsub : liftWithdrawStage (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => liftWithdrawStage (cont i) := by
        rw [← PFunctor.FreeM.bind_eq_bind, liftWithdrawStage, ProbOracleComp.sample_unifFin,
          OracleComp.substitute_bind, OracleComp.substitute_query]
        rfl
      rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
      simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact pmf_bind_congr_right _ fun i => ih i cache M cnt
    | query_bind q cont ih =>
      intro cache M cnt
      cases q with
      | inl μ =>
        have hsub : liftWithdrawStage (ProbOracleComp.query (Sum.inl μ) >>= cont) =
            ProbOracleComp.query (Sum.inl (μ, true)) >>= fun σ => liftWithdrawStage (cont σ) := by
          rw [← PFunctor.FreeM.bind_eq_bind, liftWithdrawStage, ProbOracleComp.query,
            OracleComp.substitute_bind, OracleComp.substitute_query]
          rfl
        rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
        simp only [sdvsHybHandler, withdrawHandler_inl, sdvsWSignStep_eq, Nat.not_lt_zero,
          ↓reduceIte, PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        refine pmf_bind_congr_right _ fun x => ?_
        have hsd : (if cnt = 0 then sdvsSubSig E G encCore π.1.ek π.2.ek x.1 ⟨0, by decide⟩
            else ProbComp.eval (sdvsEncryptCore E G encCore π.1.ek π.2.ek x.1)) =
            ProbComp.eval (sdvsEncryptCore E G encCore π.1.ek π.2.ek x.1) := by
          split_ifs <;> rfl
        rw [hsd]
        exact pmf_bind_congr_right _ fun σ => ih σ x.2 (μ :: M) (cnt + 1)
      | inr hq =>
        have hsub : liftWithdrawStage (ProbOracleComp.query (Sum.inr hq) >>= cont) =
            ProbOracleComp.query (Sum.inr hq) >>= fun d => liftWithdrawStage (cont d) := by
          rw [← PFunctor.FreeM.bind_eq_bind, liftWithdrawStage, ProbOracleComp.query,
            OracleComp.substitute_bind, OracleComp.substitute_query]
          rfl
        rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
        simp only [sdvsHybHandler, withdrawHandler_inr, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        exact pmf_bind_congr_right _ fun x => ih x.1 x.2 M cnt
  unfold sdvsThirdPartyWithdrawGame sdvsHybProb
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) setup]
  refine pmf_bind_congr_right _ fun pp => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval (baseKeyGen pp))]
  refine pmf_bind_congr_right _ fun k0 => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval E.keyGen)]
  refine pmf_bind_congr_right _ fun e0 => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval (baseKeyGen pp))]
  refine pmf_bind_congr_right _ fun k1 => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval E.keyGen)]
  refine pmf_bind_congr_right _ fun e1 => pmf_bind_congr_right _ fun b => ?_
  dsimp only
  rw [withdrawRunConditional_eq]
  unfold combinedWithdrawComp
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_bind]
  have h1 := hlift b (if b then k1.2 else k0.2) (⟨k0.1, e0.1⟩, ⟨k1.1, e1.1⟩)
    (A.stage1 pp (⟨k0.1, e0.1⟩, ⟨k1.1, e1.1⟩) ()) [] [] 0
  rw [← h1, PMF.bind_map]
  refine pmf_bind_congr_right _ fun x1 => ?_
  rcases x1 with ⟨⟨μstar, st⟩, ⟨cache₁, M₁, cnt₁⟩⟩
  simp only [Function.comp_def, sdvsHybHandler, sdvsWSignStep_eq, Nat.not_lt_zero,
    Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map]
  refine pmf_bind_congr_right _ fun y => ?_
  have hsd : (if cnt₁ = 0 then sdvsSubSig E G encCore e0.1 e1.1 y.1 ⟨0, by decide⟩
      else ProbComp.eval (sdvsEncryptCore E G encCore e0.1 e1.1 y.1)) =
      ProbComp.eval (sdvsEncryptCore E G encCore e0.1 e1.1 y.1) := by
    split_ifs <;> rfl
  rw [hsd]
  refine pmf_bind_congr_right _ fun σb => ?_
  have h2 := hlift b (if b then k1.2 else k0.2) (⟨k0.1, e0.1⟩, ⟨k1.1, e1.1⟩)
    (A.stage2 st σb) y.2 M₁ (cnt₁ + 1)
  rw [← h2, PMF.map_comp, PMF.map_comp]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def]

/-- Translates a `SDVSCombSpec` program under `sdvsAllUnifHandler` into a pure
`ProbOracleComp (fun _ : CoreHashQuery ... => Digest)` tracking `M : List Msg`. -/
private noncomputable def sdvsToRO {Msg Comm PK CT Digest α : Type}
    [Fintype CT] [Nonempty CT] {L : ℕ} :
    ProbOracleComp (SDVSCombSpec Msg Comm PK CT L Digest) α →
    List Msg →
    ProbOracleComp (fun _ : CoreHashQuery Msg Comm PK => Digest) (α × List Msg)
  | PFunctor.FreeM.pure a, M => pure (a, M)
  | PFunctor.FreeM.liftBind (.inl n) cont, M =>
      ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => sdvsToRO (cont i) M
  | PFunctor.FreeM.liftBind (.inr (.inr hq)) cont, M =>
      ProbOracleComp.query hq >>= fun d => sdvsToRO (cont d) M
  | PFunctor.FreeM.liftBind (.inr (.inl (μ, record))) cont, M =>
      ProbOracleComp.sample (do
        let ct_s ← ProbComp.uniform CT
        let ct_v ← ProbComp.uniform CT
        let pad ← ProbComp.uniform (Fin L → Bool)
        return (⟨ct_s, ct_v, pad⟩ : SDVSSig CT L)) >>= fun σ =>
        sdvsToRO (cont σ) (if record then μ :: M else M)

/-- At `idx = qW₁ + 1 + qW₂`, every signing query of `combinedWithdrawComp` has `cnt < idx`, so
by lazy-RO discard invariance (`runWith_memoize_discard_right`) the final outcome distribution is
identically equal to `sdvsAllUnifHandler` (independent of `b`). -/
private theorem sdvsHybProb_allUnif_eq
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) (b : Bool) :
    sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b (qW₁ + 1 + qW₂) ⟨0, by decide⟩ =
    setup.bind fun pp =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, _) =>
    (ProbComp.eval E.keyGen).bind fun (ek₀, _) =>
    (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, _) =>
    (ProbComp.eval E.keyGen).bind fun (ek₁, _) =>
    let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
    (ProbOracleComp.runWith (sdvsAllUnifHandler (CT := CT) (L := L) distHM)
      (combinedWithdrawComp A pp π ()) ([], [], 0)).map fun ((b', μstar), (_, M₂, _)) =>
        decide (b' = b) && decide (μstar ∉ M₂) := by
  have hUnifEval :
      ProbComp.eval (do
        let ct_s ← ProbComp.uniform CT
        let ct_v ← ProbComp.uniform CT
        let pad ← ProbComp.uniform (Fin L → Bool)
        return (⟨ct_s, ct_v, pad⟩ : SDVSSig CT L)) = sdvsUniformSig CT L := by
    rw [sdvsUniformSig_eq]
    simp [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map]
  have hAllUnif_toRO : ∀ {α : Type}
      (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α)
      (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) (M : List Msg) (cnt : ℕ),
      (ProbOracleComp.runWith (sdvsAllUnifHandler (CT := CT) (L := L) distHM) prog
        (cache, M, cnt)).map (fun (a, (_, M', _)) => (a, M')) =
      (ProbOracleComp.runWith (memoize fun _ => distHM) (sdvsToRO prog M) cache).map Prod.fst := by
    intro α prog
    induction prog with
    | pure a =>
      intro cache M cnt
      simp [sdvsToRO, ProbOracleComp.runWith_pure]
    | liftBind q cont ih =>
      intro cache M cnt
      cases q with
      | inl n =>
        change (ProbOracleComp.runWith _
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) _).map _ = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [sdvsToRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        exact pmf_bind_congr_right _ fun i => ih i cache M cnt
      | inr q =>
        cases q with
        | inr hq =>
          change (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inr hq) >>= cont) _).map _ = _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [sdvsToRO, sdvsAllUnifHandler, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_map, Function.comp_def]
          exact pmf_bind_congr_right _ fun x => ih x.1 x.2 M cnt
        | inl mr =>
          rcases mr with ⟨μ, record⟩
          change (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inl (μ, record)) >>= cont) _).map _ = _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [sdvsToRO, sdvsAllUnifHandler, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, hUnifEval, PMF.map_bind, PMF.bind_map,
            Function.comp_def]
          exact pmf_bind_congr_right _ fun σ => ih σ cache (if record then μ :: M else M) (cnt + 1)
  have hHyb_toRO : ∀ {α : Type} (ssk : SigSK) (π : FullPK SigPK EK × FullPK SigPK EK)
      (prog : ProbOracleComp (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest) α)
      (N : ℕ)
      (hB : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog N)
      (cache : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)) (M : List Msg)
      (cnt idx : ℕ), cnt + N ≤ idx →
      (ProbOracleComp.runWith
        (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩) prog
        (cache, M, cnt)).map (fun (a, (_, M', _)) => (a, M')) =
      (ProbOracleComp.runWith (memoize fun _ => distHM) (sdvsToRO prog M) cache).map Prod.fst := by
    intro α ssk π prog N hB
    induction hB with
    | pure a n =>
      intro cache M cnt idx _
      change _ = (ProbOracleComp.runWith (memoize fun _ => distHM)
        (sdvsToRO (PFunctor.FreeM.pure a) M) cache).map Prod.fst
      simp [sdvsToRO, ProbOracleComp.runWith_pure]
    | liftBind q cont n _ ih =>
      intro cache M cnt idx hle
      cases q with
      | inl k =>
        change (ProbOracleComp.runWith _
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) _).map _ =
          (ProbOracleComp.runWith _
            (sdvsToRO (PFunctor.FreeM.liftBind (Sum.inl k) cont) M) _).map _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [sdvsToRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        exact pmf_bind_congr_right _ fun i => ih i cache M cnt idx (by simpa using hle)
      | inr q =>
        cases q with
        | inr hq =>
          change (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inr hq) >>= cont) _).map _ =
            (ProbOracleComp.runWith _
              (sdvsToRO (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr hq)) cont) M) _).map _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [sdvsToRO, sdvsHybHandler, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_map, Function.comp_def]
          exact pmf_bind_congr_right _ fun x => ih x.1 x.2 M cnt idx (by simpa using hle)
        | inl mr =>
          rcases mr with ⟨μ, record⟩
          change (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
              (Sum.inl (μ, record)) >>= cont) _).map _ =
            (ProbOracleComp.runWith _
              (sdvsToRO (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (μ, record))) cont) M) _).map _
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          dsimp only [Sum.elim] at hle
          have hlt : cnt < idx := by omega
          simp only [sdvsHybHandler, hlt, ↓reduceIte, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
            Function.comp_def]
          have hinner : ∀ x : CoreSig × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest),
              ((sdvsUniformSig CT L).bind fun σ =>
                (ProbOracleComp.runWith
                  (sdvsHybHandler E G encCore distHM wSignOracle b ssk π idx ⟨0, by decide⟩)
                  (cont σ) (x.2, if record then μ :: M else M, cnt + 1)).map
                    fun (a, (_, M', _)) => (a, M')) =
              (ProbOracleComp.runWith (memoize fun _ => distHM)
                (sdvsToRO (PFunctor.FreeM.liftBind (.inr (.inl (μ, record))) cont) M) x.2).map
                  Prod.fst := by
            intro x
            simp only [sdvsToRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              hUnifEval, PMF.map_bind, PMF.bind_map, Function.comp_def]
            exact pmf_bind_congr_right _ fun σ =>
              ih σ x.2 (if record then μ :: M else M) (cnt + 1) idx (by omega)
          simp only [hinner]
          exact runWith_memoize_discard_right (fun _ => distHM) (wSignOracle b ssk π μ)
            (sdvsToRO (PFunctor.FreeM.liftBind (.inr (.inl (μ, record))) cont) M) cache
  have hliftCost : ∀ {α : Type} {N : ℕ}
      (prog : ProbOracleComp (WithdrawSpec Msg Comm (FullPK SigPK EK) (SDVSSig CT L) Digest) α),
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog N →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (liftWithdrawStage prog) N := by
    intro α N prog hB
    induction hB with
    | pure a n =>
      simp only [liftWithdrawStage, OracleComp.substitute_pure]
      exact OracleComp.IsCostBounded.pure a n
    | liftBind q cont n _ ih =>
      simp only [liftWithdrawStage]
      erw [OracleComp.substitute_bind, OracleComp.substitute_query]
      cases q with
      | inl k =>
        refine ((OracleComp.IsCostBounded.query
          (spec := probOracleSpec (SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest))
          (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ : Msg × Bool => 1) (fun _ => 0)))
          (Sum.inl k)).bind fun a => ih a).mono ?_
        simp
      | inr q =>
        cases q with
        | inl μ =>
          refine ((ProbOracleComp.isCostBounded_query
            (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
            (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inl (μ, true))).bind fun a => ih a).mono ?_
          simp [Nat.add_comm]
        | inr hq =>
          refine ((ProbOracleComp.isCostBounded_query
            (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
            (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr hq)).bind fun a => ih a).mono ?_
          simp
  unfold sdvsHybProb
  refine pmf_bind_congr_right _ fun pp => pmf_bind_congr_right _ fun k0 =>
    pmf_bind_congr_right _ fun e0 => pmf_bind_congr_right _ fun k1 =>
    pmf_bind_congr_right _ fun e1 => ?_
  let π : FullPK SigPK EK × FullPK SigPK EK := (⟨k0.1, e0.1⟩, ⟨k1.1, e1.1⟩)
  have hcombB :
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (combinedWithdrawComp A pp π ()) (qW₁ + 1 + qW₂) := by
    unfold combinedWithdrawComp
    have h1 := hliftCost (A.stage1 pp π ()) (hA.stage1WSign pp π ())
    have hc : ∀ μstar, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (ProbOracleComp.query (spec := SDVSCombSpec Msg Comm (FullPK SigPK EK) CT L Digest)
          (Sum.inl (μstar, false))) 1 :=
      fun μstar => ProbOracleComp.isCostBounded_query _ (Sum.inl (μstar, false))
    have h2 : ∀ st σb, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (liftWithdrawStage (A.stage2 st σb)) qW₂ :=
      fun st σb => hliftCost (A.stage2 st σb) (hA.stage2WSign st σb)
    have hres := h1.bind fun res1 =>
      (hc res1.1).bind fun σb =>
        (h2 res1.2 σb).bind fun b' => OracleComp.IsCostBounded.pure (b', res1.1) 0
    exact hres.mono (by omega)
  have hEq1 := hHyb_toRO (if b then k1.2 else k0.2) π (combinedWithdrawComp A pp π ())
    (qW₁ + 1 + qW₂) hcombB [] [] 0 (qW₁ + 1 + qW₂) (by omega)
  have hEq2 := hAllUnif_toRO (combinedWithdrawComp A pp π ()) [] [] 0
  have hEq := hEq1.trans hEq2.symm
  have hmap := congrArg
    (PMF.map fun ((b', μstar), M₂) => decide (b' = b) && decide (μstar ∉ M₂)) hEq
  simpa only [PMF.map_comp, Function.comp_def] using hmap

/-- **Proposition 1 (`prop:sdvs`), Bullet 2a (Concrete Third-Party Withdrawability, L739 &
L759–762)**: against any third-party adversary `A` (holding no secret keys) making `qW = qW₁ + qW₂`
signing queries, with zero `2^(-α)` reprogramming term:
`Adv^{Withdraw}_{SDVS}(A) ≤ 1/2 + (1/2) * ∑_{b, idx} (Adv^{pr}(D_s)+Adv^{pr}(D_v)+Adv^{prg})`. -/
theorem sdvs_withdraw_third_party_concrete
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let N := qW₁ + 1 + qW₂
    (sdvsThirdPartyWithdrawAdv setup baseKeyGen E G encCore distHM wSignOracle A : ℝ) ≤
      1 / 2 +
        (1 / 2) * ∑ b : Bool, ∑ idx : Fin N,
          (pkePrAdv E
              (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
           pkePrAdv E
              (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
           G.advantage
              (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx)) := by
  intro N
  let hyb (b : Bool) (k : ℕ) : ℝ :=
    (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b k ⟨0, by decide⟩ true).toReal
  let stepAdv (b : Bool) (idx : ℕ) : ℝ :=
    pkePrAdv E (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
    pkePrAdv E (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
    G.advantage (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx)
  have htele : ∀ b : Bool, |hyb b 0 - hyb b N| ≤ ∑ idx : Fin N, stepAdv b idx := by
    intro b
    have hind : ∀ k : ℕ, |hyb b 0 - hyb b k| ≤ ∑ idx ∈ Finset.range k, stepAdv b idx := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : |hyb b k - hyb b (k + 1)| ≤ stepAdv b k :=
          sdvsHybProb_step_le setup baseKeyGen E G encCore distHM wSignOracle A b k
        calc |hyb b 0 - hyb b (k + 1)|
            = |(hyb b 0 - hyb b k) + (hyb b k - hyb b (k + 1))| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih hstep)
    rw [Fin.sum_univ_eq_sum_range (stepAdv b)]
    exact hind N
  have hUnifHalf : hyb false N + hyb true N ≤ 1 := by
    let Q : PMF (Bool × Bool) :=
      setup.bind fun pp =>
      (ProbComp.eval (baseKeyGen pp)).bind fun (spk₀, _) =>
      (ProbComp.eval E.keyGen).bind fun (ek₀, _) =>
      (ProbComp.eval (baseKeyGen pp)).bind fun (spk₁, _) =>
      (ProbComp.eval E.keyGen).bind fun (ek₁, _) =>
      let π : FullPK SigPK EK × FullPK SigPK EK := (⟨spk₀, ek₀⟩, ⟨spk₁, ek₁⟩)
      (ProbOracleComp.runWith (sdvsAllUnifHandler (CT := CT) (L := L) distHM)
        (combinedWithdrawComp A pp π ()) ([], [], 0)).map fun ((b', μstar), (_, M₂, _)) =>
          (b', decide (μstar ∉ M₂))
    have hQ : ∀ b : Bool,
        sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A b N ⟨0, by decide⟩ =
          Q.map fun (b', fresh) => decide (b' = b) && fresh := by
      intro b
      rw [sdvsHybProb_allUnif_eq setup baseKeyGen E G encCore distHM wSignOracle A hA b]
      simp only [Q, PMF.map_bind, PMF.map_comp, Function.comp_def]
    dsimp only [hyb]
    rw [hQ false, hQ true]
    have hsum : (Q.map fun (b', fresh) => decide (b' = false) && fresh) true +
        (Q.map fun (b', fresh) => decide (b' = true) && fresh) true ≤ 1 := by
      calc (Q.map fun (b', fresh) => decide (b' = false) && fresh) true +
            (Q.map fun (b', fresh) => decide (b' = true) && fresh) true
          = Q (false, true) + Q (true, true) := by
            congr 1
            · rw [PMF.map_apply, tsum_eq_single (false, true)]
              · simp
              · intro x hx; rcases x with ⟨b', f⟩; cases b' <;> cases f <;> simp_all
            · rw [PMF.map_apply, tsum_eq_single (true, true)]
              · simp
              · intro x hx; rcases x with ⟨b', f⟩; cases b' <;> cases f <;> simp_all
        _ ≤ Q (false, true) + Q (true, true) + Q (false, false) + Q (true, false) :=
            le_self_add.trans le_self_add
        _ = ∑ x : Bool × Bool, Q x := by
            simp [Fintype.sum_prod_type, add_comm, add_left_comm]
        _ = 1 := (tsum_fintype (fun x => Q x)).symm.trans (PMF.tsum_coe Q)
    have hfin0 := PMF.apply_ne_top (Q.map fun (b', fresh) => decide (b' = false) && fresh) true
    have hfin1 := PMF.apply_ne_top (Q.map fun (b', fresh) => decide (b' = true) && fresh) true
    rw [← ENNReal.toReal_add hfin0 hfin1]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hsum).trans (by simp)
  have hAdv : (sdvsThirdPartyWithdrawAdv setup baseKeyGen E G encCore distHM wSignOracle A : ℝ) =
      (1 / 2) * (hyb false 0 + hyb true 0) := by
    unfold sdvsThirdPartyWithdrawAdv Game.succProbability
    rw [sdvsHybProb_zero_eq, PMF.bind_apply, tsum_fintype]
    simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    have h0ne := PMF.apply_ne_top
      (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A false 0 ⟨0, by decide⟩) true
    have h1ne := PMF.apply_ne_top
      (sdvsHybProb setup baseKeyGen E G encCore distHM wSignOracle A true 0 ⟨0, by decide⟩) true
    have h2inv : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    change ((2 : ℝ≥0∞)⁻¹ * _ + (2 : ℝ≥0∞)⁻¹ * _).toReal = _
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2inv h1ne) (ENNReal.mul_ne_top h2inv h0ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    dsimp only [hyb]
    ring
  rw [hAdv]
  have hF := (le_abs_self _).trans (htele false)
  have hT := (le_abs_self _).trans (htele true)
  rw [Fintype.sum_bool]
  dsimp only [stepAdv] at hF hT
  linarith

/-- **Proposition 1 (`prop:sdvs`), Bullet 2a (Standard Bound, L739 & L761)**:
if every PKE-PR reduction has advantage `≤ ε_pr` and every PRG reduction has advantage `≤ ε_prg`,
then for any third-party adversary `A` making `qW = qW₁ + qW₂` signing queries:
`Adv^{Withdraw}_{SDVS}(A) ≤ 1/2 + (qW + 1) * (2 * ε_pr + ε_prg)` (zero `2^(-α)` term). -/
theorem sdvs_withdraw_third_party
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig Digest St : Type} [Fintype CT] [Nonempty CT]
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq Msg] {κ L : ℕ}
    (setup : PMF PP) (baseKeyGen : PP → ProbComp (SigPK × SigSK))
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (distHM : PMF Digest)
    (wSignOracle : Bool → SigSK → FullPK SigPK EK × FullPK SigPK EK → Msg →
      ProbOracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) CoreSig)
    (A : WithdrawAdversary PP (FullPK SigPK EK) Unit Msg Comm (SDVSSig CT L) Digest St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} {ε_pr ε_prg : ℝ≥0}
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂)
    (hPRLeft : ∀ (b : Bool) (idx : Fin (qW₁ + 1 + qW₂)),
      pkePrAdv E (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) ≤
        ε_pr)
    (hPRRight : ∀ (b : Bool) (idx : Fin (qW₁ + 1 + qW₂)),
      pkePrAdv E (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) ≤
        ε_pr)
    (hPRG : ∀ (b : Bool) (idx : Fin (qW₁ + 1 + qW₂)),
      G.advantage (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) ≤
        ε_prg) :
    (sdvsThirdPartyWithdrawAdv setup baseKeyGen E G encCore distHM wSignOracle A : ℝ) ≤
      1 / 2 + ((qW₁ + qW₂ + 1 : ℕ) : ℝ) * (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
  have h1 := sdvs_withdraw_third_party_concrete setup baseKeyGen E G encCore distHM wSignOracle A hA
  have hsum : ∀ b : Bool,
      ∑ idx : Fin (qW₁ + 1 + qW₂),
        (pkePrAdv E
            (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
         pkePrAdv E
            (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
         G.advantage (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx)) ≤
      ((qW₁ + qW₂ + 1 : ℕ) : ℝ) * (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
    intro b
    calc _ ≤ ∑ _idx : Fin (qW₁ + 1 + qW₂), (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          linarith [hPRLeft b idx, hPRRight b idx, hPRG b idx]
      _ = ((qW₁ + 1 + qW₂ : ℕ) : ℝ) * (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = ((qW₁ + qW₂ + 1 : ℕ) : ℝ) * (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
          rw [show qW₁ + 1 + qW₂ = qW₁ + qW₂ + 1 by omega]
  have hboth : (1 / 2 : ℝ) * ∑ b : Bool, ∑ idx : Fin (qW₁ + 1 + qW₂),
        (pkePrAdv E
            (sdvsWithdrawPkeLeftRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
         pkePrAdv E
            (sdvsWithdrawPkeRightRed setup baseKeyGen E G encCore distHM wSignOracle A b idx) +
         G.advantage (sdvsWithdrawPrgRed setup baseKeyGen E G encCore distHM wSignOracle A b idx)) ≤
      ((qW₁ + qW₂ + 1 : ℕ) : ℝ) * (2 * (ε_pr : ℝ) + (ε_prg : ℝ)) := by
    rw [Fintype.sum_bool]
    linarith [hsum false, hsum true]
  linarith


end Papers.arxiv_2607_05831
