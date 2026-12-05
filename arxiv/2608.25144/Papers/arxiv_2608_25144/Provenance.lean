module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25144.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Attestation-Bound Key Provenance (Definition 3 and Proposition 1)

This module formalizes Section 6.3 (Definition 3 `def:prov` and Proposition 1 `prop:prov`) of
Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel
with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.AttSoundOp`, `AttSoundState`, `attSoundOracle`,
  `attSoundExperiment`, `advAttSound`: raw hardware attestation soundness experiment and advantage
  `Adv^{snd}_{Att}` (Section 3).
* `Papers.arxiv_2608_25144.ProvOp`, `ProvState`, `provOracle`, `provExperiment`, `advProv`:
  key-provenance / no-replay security experiment and advantage `Adv^{prov}_A` (Definition 3).
* `Papers.arxiv_2608_25144.provToAttSound`, `provToCR`: black-box reductions mapping any
  provenance adversary to an attestation-soundness adversary and an `H`-collision finder.

## Main results

* `Papers.arxiv_2608_25144.proposition1_provenance`: Proposition 1 (`prop:prov`),
  `Adv^{prov}_A ≤ Adv^{snd}_{B₁(A), Att} + Adv^{cr}_{B₂(A), H}`.
* `Papers.arxiv_2608_25144.proposition1_provenance_cslib`: bridge directly to
  `Cslib.Crypto.collisionExperiment`.
* `Papers.arxiv_2608_25144.proposition1_provenance_negligible`: asymptotic negligible-advantage
  consequence when `Att` is sound and `H` is collision-resistant.
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Raw hardware attestation soundness (`Adv^{snd}_{Att}`, Section 3) -/

/-- Oracle operations exposed by the hardware attestation soundness challenger:
generate a genuine secure-element key, or attest a genuine key against a client-data hash `cdh`.
-/
inductive AttSoundOp (d : ℕ) (PK : Type)
  | genKey
  | attest (pk : PK) (cdh : FixedBytes d)

/-- Reply types for `AttSoundOp`. -/
abbrev AttSoundSpec (d : ℕ) (PK Token : Type) : AttSoundOp d PK → Type
  | .genKey => PK
  | .attest _ _ => Option Token

/-- State maintained by the attestation soundness challenger: genuine secure-element keys and
client-data hashes bound at attestation generation time. -/
@[ext]
structure AttSoundState (d : ℕ) (PK : Type) where
  /-- Public keys generated inside genuine secure elements (`Genuine`). -/
  genuineKeys : List PK
  /-- Client-data hashes bound to genuine attestations at generation time. -/
  boundCDHs : List (FixedBytes d)

/-- Stateful oracle for the raw attestation soundness game. -/
def attSoundOracle {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (Att : AttestationScheme d PK Token) :
    (q : AttSoundOp d PK) → StateT (AttSoundState d PK) ProbComp (AttSoundSpec d PK Token q)
  | .genKey => fun st =>
      (fun pk => (pk, { st with genuineKeys := pk :: st.genuineKeys })) <$> Att.genKey
  | .attest pk cdh => fun st =>
      if pk ∈ st.genuineKeys then
        (fun τ => (some τ, { st with boundCDHs := cdh :: st.boundCDHs })) <$> Att.genAttest pk cdh
      else
        pure (none, st)

/-- An adversary against raw hardware attestation soundness: queries `AttSoundOp` and outputs
`(pk*, cdh*, τ*)`. -/
abbrev AttSoundAdversary (d : ℕ) (PK Token : Type) :=
  ProbOracleComp (AttSoundSpec d PK Token) (PK × FixedBytes d × Token)

/-- Winning condition of raw attestation soundness: `AttVerRaw(pk*, cdh*, τ*) = 1` while either
`pk*` is not genuine or `cdh*` was never bound to any issued attestation. -/
def attSoundWins {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (Att : AttestationScheme d PK Token) (st : AttSoundState d PK)
    (out : PK × FixedBytes d × Token) : Bool :=
  Att.verifyRaw out.1 out.2.1 out.2.2 &&
    (decide (out.1 ∉ st.genuineKeys) || decide (out.2.1 ∉ st.boundCDHs))

/-- Raw attestation soundness experiment (Section 3). -/
def attSoundExperiment {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (Att : AttestationScheme d PK Token)
    (A : AttSoundAdversary d PK Token) : Experiment := do
  let (out, st) ← (A.runState (attSoundOracle Att)).run ⟨[], []⟩
  return attSoundWins Att st out

/-- Concrete attestation soundness advantage `Adv^{snd}_{Att}`. -/
noncomputable abbrev advAttSound {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (Att : AttestationScheme d PK Token)
    (A : AttSoundAdversary d PK Token) : ℝ≥0 :=
  (attSoundExperiment Att A).succProbability

/-! ### Definition 3 (Provenance soundness, `def:prov`) -/

/-- Oracle operations in the key-provenance / no-replay experiment (Definition 3):
generate a genuine secure-element key, issue a fresh single-use challenge into `C`, or attest a
genuine key `pk` against an issued, unused challenge `c ∈ C` with `cdh = H(c || H(pk))`. -/
inductive ProvOp (PK : Type)
  | genKey
  | issueChallenge (challenge : List Byte)
  | attest (pk : PK) (challenge : List Byte)

/-- Reply types for `ProvOp`. -/
abbrev ProvSpec (PK Token : Type) : ProvOp PK → Type
  | .genKey => PK
  | .issueChallenge _ => Bool
  | .attest _ _ => Option Token

/-- State maintained by the provenance challenger: genuine keys `Genuine`, issued single-use
challenges `C`, and attested `(pk, c)` pairs. -/
@[ext]
structure ProvState (PK : Type) where
  /-- Public keys generated inside genuine secure elements. -/
  genuineKeys : List PK
  /-- Set `C` of issued fresh, single-use challenges. -/
  challenges : List (List Byte)
  /-- Pairs `(pk, c)` genuinely attested (with `pk ∈ genuineKeys`, `c ∈ challenges`, each `c`
  redeemed at most once). -/
  issued : List (PK × List Byte)

/-- Stateful provenance oracle implementing genuine key generation, fresh single-use challenge
issuance, and challenge-bound attestation `cdh = H(c || H(encPK pk))`. -/
def provOracle {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token) :
    (q : ProvOp PK) → StateT (ProvState PK) ProbComp (ProvSpec PK Token q)
  | .genKey => fun st =>
      (fun pk => (pk, { st with genuineKeys := pk :: st.genuineKeys })) <$> Att.genKey
  | .issueChallenge c => fun st =>
      if c ∉ st.challenges then
        pure (true, { st with challenges := c :: st.challenges })
      else
        pure (false, st)
  | .attest pk c => fun st =>
      if pk ∈ st.genuineKeys ∧ c ∈ st.challenges ∧ c ∉ st.issued.map Prod.snd then
        let cdh := clientDataHash H c (encPK pk)
        (fun τ => (some τ, { st with issued := (pk, c) :: st.issued })) <$> Att.genAttest pk cdh
      else
        pure (none, st)

/-- An adversary `A_key` against key provenance (Definition 3): interacts with `provOracle` and
outputs `(pk*, c*, τ*)`. -/
abbrev ProvAdversary (PK Token : Type) :=
  ProbOracleComp (ProvSpec PK Token) (PK × List Byte × Token)

/-- Winning condition of Definition 3 (`def:prov`): `AttVer(pk*, c*, τ*) = 1` and either
(a) `pk* ∉ Genuine`, or (b) `c* ∉ C` or `(pk*, c*)` was never jointly attested (cross-key or
cross-session replay / bound `cdh` mismatch). -/
def provWins {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token) (st : ProvState PK)
    (out : PK × List Byte × Token) : Bool :=
  attVer H encPK Att out.1 out.2.1 out.2.2 &&
    (decide (out.1 ∉ st.genuineKeys) || decide (out.2.1 ∉ st.challenges) ||
      decide ((out.1, out.2.1) ∉ st.issued))

/-- Key-provenance / no-replay experiment of Definition 3 (`def:prov`). -/
def provExperiment {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token)
    (A : ProvAdversary PK Token) : Experiment := do
  let (out, st) ← (A.runState (provOracle H encPK Att)).run ⟨[], [], []⟩
  return provWins H encPK Att st out

/-- Concrete key-provenance advantage `Adv^{prov}_A` (Definition 3). -/
noncomputable abbrev advProv {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token)
    (A : ProvAdversary PK Token) : ℝ≥0 :=
  (provExperiment H encPK Att A).succProbability

/-! ### Reductions `B₁` (to `Att`-soundness) and `B₂` (to `H`-collision resistance) -/

/-- Projection from provenance state to attestation-soundness state. -/
private def provToSoundState {d : ℕ} {PK : Type}
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (st : ProvState PK) : AttSoundState d PK :=
  ⟨st.genuineKeys, st.issued.map fun p => clientDataHash H p.2 (encPK p.1)⟩

/-- Stateful oracle handler translating `ProvOp` queries into `AttSoundOp` queries while enforcing
fresh single-use challenge issuance locally. -/
private def provToSoundHandler {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte) :
    (q : ProvOp PK) → StateT (ProvState PK)
      (ProbOracleComp (AttSoundSpec d PK Token)) (ProvSpec PK Token q)
  | .genKey => fun st =>
      (fun pk => (pk, { st with genuineKeys := pk :: st.genuineKeys })) <$>
        ProbOracleComp.query (spec := AttSoundSpec d PK Token) .genKey
  | .issueChallenge c => fun st =>
      if c ∉ st.challenges then
        pure (true, { st with challenges := c :: st.challenges })
      else
        pure (false, st)
  | .attest pk c => fun st =>
      if pk ∈ st.genuineKeys ∧ c ∈ st.challenges ∧ c ∉ st.issued.map Prod.snd then
        let cdh := clientDataHash H c (encPK pk)
        (fun r =>
          match r with
          | some τ => (some τ, { st with issued := (pk, c) :: st.issued })
          | none => (none, st)) <$>
          ProbOracleComp.query (spec := AttSoundSpec d PK Token) (.attest pk cdh)
      else
        pure (none, st)

/-- Reduction `B₁(A)` attacking raw attestation soundness: simulates `provOracle` using the
`AttSoundOp` oracle and outputs `(pk*, H(c* || H(pk*)), τ*)`. -/
def provToAttSound {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (A : ProvAdversary PK Token) :
    ProbOracleComp (AttSoundSpec d PK Token) (PK × FixedBytes d × Token) :=
  let runProg : ProbOracleComp (AttSoundSpec d PK Token)
      ((PK × List Byte × Token) × ProvState PK) :=
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (provToSoundHandler H encPK))
      A).run ⟨[], [], []⟩
  (fun p => (p.1.1, clientDataHash H p.1.2.1 (encPK p.1.1), p.1.2.2)) <$> runProg

/-- Deterministic collision extractor for `B₂`: finds an issued pair `(pk, c) ≠ (pk*, c*)` with
`H(c || H(pk)) = H(c* || H(pk*))` and extracts an outer or inner `H`-collision. -/
def provExtractCollision {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (out : PK × List Byte × Token) (st : ProvState PK) : List Byte × List Byte :=
  match st.issued.find? fun p =>
      decide (p ≠ (out.1, out.2.1)) &&
        decide (clientDataHash H p.2 (encPK p.1) = clientDataHash H out.2.1 (encPK out.1)) with
  | some (pk, c) => extractClientDataHashCollision H c (encPK pk) out.2.1 (encPK out.1)
  | none => ([], [])

/-- Reduction `B₂(A)` attacking collision resistance of `H`: simulates `provOracle` honestly using
`Att` and extracts an `H`-collision whenever `cdh*` collides with a different issued `(pk, c)`. -/
def provToCR {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token)
    (A : ProvAdversary PK Token) : ProbComp (List Byte × List Byte) :=
  (fun (out, st) => provExtractCollision H encPK out st) <$>
    (A.runState (provOracle H encPK Att)).run ⟨[], [], []⟩

/-- Invariant of `provOracle`: every issued pair `(pk, c)` has `pk ∈ genuineKeys` and
`c ∈ challenges`. -/
private def ProvState.Inv {PK : Type} (st : ProvState PK) : Prop :=
  ∀ p ∈ st.issued, p.1 ∈ st.genuineKeys ∧ p.2 ∈ st.challenges

private theorem provOracle_preserves_inv {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token)
    (q : ProvOp PK) (st : ProvState PK) (hst : st.Inv)
    (r : ProvSpec PK Token q) (st' : ProvState PK)
    (hstep : (r, st') ∈ (ProbComp.eval ((provOracle H encPK Att q).run st)).support) :
    st'.Inv := by
  cases q with
  | genKey =>
    simp only [provOracle, StateT.run, ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨pk, -, hEq⟩ := hstep
    rw [← (Prod.mk.inj hEq).2]
    intro p hp
    have ⟨h1, h2⟩ := hst p hp
    exact ⟨List.mem_cons_of_mem pk h1, h2⟩
  | issueChallenge c =>
    dsimp only [provOracle, StateT.run] at hstep
    by_cases hc : c ∉ st.challenges
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hstep
      rw [(Prod.mk.inj hstep).2]
      intro p hp
      have ⟨h1, h2⟩ := hst p hp
      exact ⟨h1, List.mem_cons_of_mem c h2⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hstep
      rw [(Prod.mk.inj hstep).2]
      exact hst
  | attest pk c =>
    dsimp only [provOracle, StateT.run] at hstep
    by_cases hcond : pk ∈ st.genuineKeys ∧ c ∈ st.challenges ∧ c ∉ st.issued.map Prod.snd
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), ProbComp.eval_map,
        PMF.mem_support_map_iff] at hstep
      obtain ⟨τ, -, hEq⟩ := hstep
      rw [← (Prod.mk.inj hEq).2]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hcond.1, hcond.2.1⟩
      · exact hst p hp'
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hstep
      rw [(Prod.mk.inj hstep).2]
      exact hst

/-- Exact simulation lemma for `B₁`: running `provToAttSound H encPK A` against `attSoundOracle`
induces the exact projected distribution of `(A.runState (provOracle H encPK Att)).run`. -/
private theorem eval_provToAttSound_sim {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token) (A : ProvAdversary PK Token) :
    ProbComp.eval (((provToAttSound H encPK A).runState (attSoundOracle Att)).run ⟨[], []⟩) =
      (ProbComp.eval ((A.runState (provOracle H encPK Att)).run ⟨[], [], []⟩)).map
        fun (out, st) =>
          ((out.1, clientDataHash H out.2.1 (encPK out.1), out.2.2),
            provToSoundState H encPK st) := by
  unfold provToAttSound
  rw [ProbOracleComp.runState_map, StateT.run_map, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_run_interpret]
  have hstep : ∀ (q : ProvOp PK) (st : ProvState PK),
      (ProbComp.eval (provOracle H encPK Att q st)).map
        (fun (a, st') => (a, (st', provToSoundState H encPK st'))) =
      (ProbOracleComp.runWith (fun r s => ProbComp.eval (attSoundOracle Att r s))
        ((provToSoundHandler H encPK q).run st) (provToSoundState H encPK st)).map
        (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) := by
    intro q st
    cases q with
    | genKey =>
      dsimp only [provOracle, provToSoundHandler, StateT.run]
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      simp [attSoundOracle, provToSoundState, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    | issueChallenge c =>
      by_cases hc : c ∉ st.challenges
      · simp [provOracle, provToSoundHandler, provToSoundState, hc,
          StateT.run, ProbComp.eval_pure]
      · simp [provOracle, provToSoundHandler, provToSoundState, hc,
          StateT.run, ProbComp.eval_pure]
    | attest pk c =>
      dsimp only [provOracle, provToSoundHandler, StateT.run]
      by_cases hcond : pk ∈ st.genuineKeys ∧ c ∈ st.challenges ∧ c ∉ st.issued.map Prod.snd
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
          ite_eq_left_iff.mpr (fun h => absurd hcond h),
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        simp [attSoundOracle, provToSoundState, hcond.1, ProbComp.eval_map, PMF.map_comp,
          Function.comp_def]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
          ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        simp [provToSoundState, ProbComp.eval_pure]
  let initProv : ProvState PK := ⟨[], [], []⟩
  have hmap := ProbOracleComp.runWith_map_state
    (fun q st => ProbComp.eval (provOracle H encPK Att q st))
    (fun q state => (ProbOracleComp.runWith (fun r s => ProbComp.eval (attSoundOracle Att r s))
      ((provToSoundHandler H encPK q).run state.1) state.2).map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
    (fun st => (st, provToSoundState H encPK st))
    hstep A initProv
  have hinit : (initProv, provToSoundState H encPK initProv) =
      (initProv, (⟨[], []⟩ : AttSoundState d PK)) := rfl
  rw [hinit] at hmap
  rw [← hmap, PMF.map_comp, PMF.map_comp]
  rfl

/-- **Proposition 1 (Provenance / no replay, `prop:prov`)**:
for any injective public-key serialization `encPK`, attestation scheme `Att`, hash function `H`,
and provenance adversary `A`,
`Adv^{prov}_A ≤ Adv^{snd}_{B₁(A), Att} + Adv^{cr}_{B₂(A), H}`. -/
theorem proposition1_provenance {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (hPK : Function.Injective encPK)
    (Att : AttestationScheme d PK Token)
    (A : ProvAdversary PK Token) :
    advProv H encPK Att A ≤
      advAttSound Att (provToAttSound H encPK A) +
      (byteCollisionExperiment H (provToCR H encPK Att A)).succProbability := by
  let μ := ProbComp.eval ((A.runState (provOracle H encPK Att)).run ⟨[], [], []⟩)
  have hprov : ProbComp.eval (provExperiment H encPK Att A) =
      μ.bind fun p => PMF.pure (provWins H encPK Att p.2 p.1) := by
    simp only [provExperiment, μ, ProbComp.eval_bind, ProbComp.eval_pure]
  have hsnd : ProbComp.eval (attSoundExperiment Att (provToAttSound H encPK A)) =
      μ.bind fun p => PMF.pure (attSoundWins Att (provToSoundState H encPK p.2)
        (p.1.1, clientDataHash H p.1.2.1 (encPK p.1.1), p.1.2.2)) := by
    simp only [attSoundExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_provToAttSound_sim, μ, PMF.bind_map, Function.comp_def]
  have hcr : ProbComp.eval (byteCollisionExperiment H (provToCR H encPK Att A)) =
      μ.bind fun p => PMF.pure (isByteCollision H
        (provExtractCollision H encPK p.1 p.2).1
        (provExtractCollision H encPK p.1 p.2).2) := by
    simp only [eval_byteCollisionExperiment, provToCR, ProbComp.eval_map, μ, PMF.bind_map,
      Function.comp_def]
  rw [advProv, advAttSound, Experiment.succProbability, Experiment.succProbability,
    Experiment.succProbability, hprov, hsnd, hcr]
  refine succProbability_bind_pure_le_add μ _ _ _ fun ⟨out, st⟩ hsupp hwin => ?_
  have hinv : st.Inv := by
    have hsupp' : (out, st) ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (provOracle H encPK Att q s)) A ⟨[], [], []⟩).support := by
      simpa [μ, ProbOracleComp.eval_runState] using hsupp
    exact ProbOracleComp.runWith_invariant _ ProvState.Inv
      (provOracle_preserves_inv H encPK Att) A ⟨[], [], []⟩ (by simp [ProvState.Inv])
      out st hsupp'
  simp only [provWins, Bool.and_eq_true, attVer_eq_true_iff, Bool.or_eq_true,
    decide_eq_true_eq] at hwin
  obtain ⟨hver, hbreak⟩ := hwin
  have hnotIssued : (out.1, out.2.1) ∉ st.issued := by
    intro hmem
    have ⟨hgen, hchal⟩ := hinv (out.1, out.2.1) hmem
    rcases hbreak with (h1 | h2) | h3
    · exact h1 hgen
    · exact h2 hchal
    · exact h3 hmem
  by_cases hsndCase : out.1 ∉ st.genuineKeys ∨
      clientDataHash H out.2.1 (encPK out.1) ∉ (provToSoundState H encPK st).boundCDHs
  · left
    simp only [attSoundWins, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hver, hsndCase⟩
  · right
    push Not at hsndCase
    obtain ⟨_, hmemCDH⟩ := hsndCase
    simp only [provToSoundState, List.mem_map] at hmemCDH
    obtain ⟨⟨pk, c⟩, hmemIss, hcdhEq⟩ := hmemCDH
    have hex : ∃ p ∈ st.issued,
        (decide (p ≠ (out.1, out.2.1)) &&
          decide (clientDataHash H p.2 (encPK p.1) =
            clientDataHash H out.2.1 (encPK out.1))) = true :=
      ⟨(pk, c), hmemIss, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun hEq => hnotIssued (hEq ▸ hmemIss), hcdhEq⟩⟩
    cases hfind : st.issued.find? (fun p =>
        decide (p ≠ (out.1, out.2.1)) &&
          decide (clientDataHash H p.2 (encPK p.1) =
            clientDataHash H out.2.1 (encPK out.1))) with
    | none =>
      obtain ⟨p, hp, hcond⟩ := hex
      have hfalse := List.find?_eq_none.mp hfind p hp
      exact absurd hcond hfalse
    | some pair =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      obtain ⟨hnePair, hcdhPair⟩ := hpred
      have hneBytes : (pair.2, encPK pair.1) ≠ (out.2.1, encPK out.1) := by
        intro hEq
        have ⟨hc, hpk⟩ := Prod.mk.inj hEq
        exact hnePair (Prod.ext (hPK hpk) hc)
      have hcol := extractClientDataHashCollision_spec H hneBytes hcdhPair
      rw [isByteCollision_eq_true_iff]
      unfold provExtractCollision
      rw [hfind]
      exact hcol

/-- **Proposition 1 bridged to `Cslib.Crypto.collisionExperiment`**. -/
theorem proposition1_provenance_cslib {d : ℕ} {PK Token : Type} [DecidableEq PK]
    (H : List Byte → FixedBytes d) (Hbits : List Bool → FixedBytes d)
    (hagree : ∀ x, Hbits (bytesToBitsBE x) = H x)
    (encPK : PK → List Byte) (hPK : Function.Injective encPK)
    (Att : AttestationScheme d PK Token)
    (A : ProvAdversary PK Token) :
    advProv H encPK Att A ≤
      advAttSound Att (provToAttSound H encPK A) +
      (Cslib.Crypto.collisionExperiment (Param := Unit) (Digest := fun _ => FixedBytes d)
        (fun _ => Hbits) (fun _ _ _ => true)
        (fun _ _ => (fun p => (bytesToBitsBE p.1, bytesToBitsBE p.2)) <$>
          provToCR H encPK Att A)
        0 ()).succProbability := by
  rw [← succProbability_byteCollisionExperiment_eq_cslib H Hbits hagree]
  exact proposition1_provenance H encPK hPK Att A

/-- Asymptotic negligible-advantage consequence of Proposition 1: if `Att` is sound and `H` is
collision-resistant against the reductions `B₁(A)` and `B₂(A)`, then `A`'s provenance advantage
is negligible. -/
theorem proposition1_provenance_negligible {d : ℕ → ℕ} {PK Token : ℕ → Type}
    [∀ n, DecidableEq (PK n)]
    (H : ∀ n, List Byte → FixedBytes (d n))
    (encPK : ∀ n, PK n → List Byte) (hPK : ∀ n, Function.Injective (encPK n))
    (Att : ∀ n, AttestationScheme (d n) (PK n) (Token n))
    (A : ∀ n, ProvAdversary (PK n) (Token n))
    (hSnd : Cslib.Crypto.Negligible fun n =>
      advAttSound (Att n) (provToAttSound (H n) (encPK n) (A n)))
    (hCR : Cslib.Crypto.Negligible fun n =>
      (byteCollisionExperiment (H n) (provToCR (H n) (encPK n) (Att n) (A n))).succProbability) :
    Cslib.Crypto.Negligible fun n => advProv (H n) (encPK n) (Att n) (A n) :=
  Cslib.Crypto.negligible_of_le (hSnd.add hCR) fun n =>
    proposition1_provenance (H n) (encPK n) (hPK n) (Att n) (A n)

end Papers.arxiv_2608_25144
