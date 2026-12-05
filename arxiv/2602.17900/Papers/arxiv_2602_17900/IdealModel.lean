module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import Papers.arxiv_2602_17900.AEAD
public import Papers.arxiv_2602_17900.Birthday
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Ideal-Permutation AEAD Oracle Model, Compilation, and PRP-to-Forgetful Switching

This module defines the ideal-permutation AEAD security model for SymFrog-512 (`arXiv:2602.17900`,
Section 8.1), where adversaries have bidirectional access to the ideal 1024-bit permutation
`π / π⁻¹` together with a nonce-respecting authenticated encryption oracle.

## Main definitions

* `Papers.arxiv_2602_17900.IdealAEADQuery`, `IdealAEADSpec`, `aeadPermCost`: bidirectional
  ideal-permutation plus nonce-respecting AEAD oracle specification and exact permutation-call cost.
* `Papers.arxiv_2602_17900.realAEADOracle`, `idealAEADOracle`, `realGame`, `idealGame`: real
  SymFrog-512 AEAD and ideal random-ciphertext/tag experiments.
* `Papers.arxiv_2602_17900.compileReal`, `querySymfrogEncrypt`, `querySymfrogTag`: compilation of
  deterministic AEAD adversaries and verification into `PermOracleSpec State` programs with exact
  permutation-query budgets.
* `Papers.arxiv_2602_17900.realForgetfulDetRun`, `idealForgetfulDetRun`: forgetful lazy-sampler
  counterparts of the real and ideal deterministic runs.

## Main results

* `Papers.arxiv_2602_17900.realGame_eq_idealGame_of_lt_four`: when `q < 4`, no encryption query
  can fit in the budget, so the real and ideal games are identical.
* `Papers.arxiv_2602_17900.abs_sub_realDet_realForgetful_le`,
  `Papers.arxiv_2602_17900.abs_sub_idealDet_idealForgetful_le`: bidirectional switching bounds
  (`≤ q.choose 2 / 2^1024`) from a uniform permutation `π` to `RandomPermutation.forgetfulAnswer`.
* `Papers.arxiv_2602_17900.toOuterMeasure_le_good_add_bad`,
  `Papers.arxiv_2602_17900.abs_sub_toOuterMeasure_le_of_good_coupling`: generic sub-probability
  bad-event coupling inequalities used for both IND-CPA and INT-CTXT.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal NNReal

/-! ### Oracle specification and cost model -/

/-- Queries available to an ideal-permutation AEAD adversary: direct forward/inverse permutation
queries and nonce-respecting encryption queries `(nonce, ad, pt)`. -/
inductive IdealAEADQuery where
  /-- Direct forward or inverse query to `π / π⁻¹`. -/
  | perm (q : PermQuery State)
  /-- Authenticated encryption query `(nonce, ad, pt)`. Repeated nonces return `none`. -/
  | enc (nonce : Nonce) (ad pt : List Byte)
  deriving DecidableEq

/-- Reply types for `IdealAEADQuery`. Fixing ciphertext length in the return type keeps every reply
type finite so `ProbOracleComp.coinLaw` applies directly. -/
abbrev IdealAEADSpec : OracleSpec IdealAEADQuery := fun
  | .perm _ => State
  | .enc _ _ pt => Option (FixedBytes pt.length × Tag)

/-- Every reply type of `IdealAEADSpec` is finite. -/
instance instFintypeIdealAEADSpec (q : IdealAEADQuery) : Fintype (IdealAEADSpec q) := by
  cases q with
  | perm _ => exact inferInstanceAs (Fintype State)
  | enc _ _ pt => exact inferInstanceAs (Fintype (Option (FixedBytes pt.length × Tag)))

/-- Exact permutation-call cost of an `IdealAEADQuery`: `1` for direct `P/P⁻¹` queries, and
`symfrogPermCalls ad pt = |ad|/64 + |pt|/64 + 4` for encryption queries. -/
@[expose] def aeadPermCost : IdealAEADQuery → ℕ
  | .perm _ => 1
  | .enc _ ad pt => symfrogPermCalls ad pt

/-- Cost of a direct permutation query under `aeadPermCost`. -/
@[simp] theorem aeadPermCost_perm (pq : PermQuery State) :
    aeadPermCost (.perm pq) = 1 := rfl

/-- Cost of an encryption query under `aeadPermCost`. -/
@[simp] theorem aeadPermCost_enc (n : Nonce) (ad pt : List Byte) :
    aeadPermCost (.enc n ad pt) = symfrogPermCalls ad pt := rfl

/-- Accepted encryption query record `(nonce, ad, ct, tag)`. -/
abbrev EncLogEntry := Nonce × List Byte × List Byte × Tag

/-- Fixed-length-ciphertext wrapper around `symfrogEncrypt`. -/
@[expose] def symfrogEncryptFixed (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) : FixedBytes pt.length × Tag :=
  let res := symfrogEncrypt P iv k n ad pt
  (FixedBytes.ofListExact res.1 (length_symfrogEncrypt_ct P iv k n ad pt), res.2)

/-- First projection of `symfrogEncryptFixed`. -/
theorem symfrogEncryptFixed_fst (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    (symfrogEncryptFixed P iv k n ad pt).1 =
      FixedBytes.ofListExact (symfrogEncrypt P iv k n ad pt).1
        (length_symfrogEncrypt_ct P iv k n ad pt) := rfl

/-- List view of `symfrogEncryptFixed` recovers `symfrogEncrypt`. -/
@[simp] theorem symfrogEncryptFixed_fst_toList (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    (symfrogEncryptFixed P iv k n ad pt).1.toList = (symfrogEncrypt P iv k n ad pt).1 :=
  FixedBytes.toList_ofListExact _ _

/-- Tag of `symfrogEncryptFixed` equals the tag of `symfrogEncrypt`. -/
@[simp] theorem symfrogEncryptFixed_snd (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    (symfrogEncryptFixed P iv k n ad pt).2 = (symfrogEncrypt P iv k n ad pt).2 := by
  simp only [symfrogEncryptFixed]

/-! ### Real and ideal AEAD oracles and games -/

/-- Stateful real SymFrog-512 oracle under key `k` and ideal permutation `π`, enforcing
nonce-respecting encryption queries. -/
@[expose] noncomputable def realAEADOracle (iv : IV) (k : Key) (π : Equiv.Perm State) :
    (q : IdealAEADQuery) → StateT (List EncLogEntry) PMF (IdealAEADSpec q)
  | .perm pq, log => PMF.pure (evalPerm π pq, log)
  | .enc n ad pt, log =>
    if n ∈ log.map Prod.fst then
      PMF.pure (none, log)
    else
      let res := symfrogEncryptFixed π iv k n ad pt
      PMF.pure (some res, (n, ad, res.1.toList, res.2) :: log)

/-- `realAEADOracle` response to a direct permutation query. -/
theorem realAEADOracle_perm (iv : IV) (k : Key) (π : Equiv.Perm State)
    (pq : PermQuery State) (log : List EncLogEntry) :
    realAEADOracle iv k π (.perm pq) log = PMF.pure (evalPerm π pq, log) := rfl

/-- `realAEADOracle` response to an encryption query on a repeated nonce. -/
theorem realAEADOracle_enc_of_mem (iv : IV) (k : Key) (π : Equiv.Perm State)
    (n : Nonce) (ad pt : List Byte) {log : List EncLogEntry} (h : n ∈ log.map Prod.fst) :
    realAEADOracle iv k π (.enc n ad pt) log = PMF.pure (none, log) := by
  simp [realAEADOracle, h]

/-- `realAEADOracle` response to an encryption query on a fresh nonce. -/
theorem realAEADOracle_enc_of_not_mem (iv : IV) (k : Key) (π : Equiv.Perm State)
    (n : Nonce) (ad pt : List Byte) {log : List EncLogEntry} (h : n ∉ log.map Prod.fst) :
    realAEADOracle iv k π (.enc n ad pt) log =
      let res := symfrogEncryptFixed π iv k n ad pt
      PMF.pure (some res, (n, ad, res.1.toList, res.2) :: log) := by
  simp [realAEADOracle, h]

/-- Stateful ideal AEAD oracle under ideal permutation `π`: answers direct queries via `π / π⁻¹`
and fresh encryption queries with independent uniform `(ct, tag)` of matching length. -/
@[expose] noncomputable def idealAEADOracle (π : Equiv.Perm State) :
    (q : IdealAEADQuery) → StateT (List EncLogEntry) PMF (IdealAEADSpec q)
  | .perm pq, log => PMF.pure (evalPerm π pq, log)
  | .enc n ad pt, log =>
    if n ∈ log.map Prod.fst then
      PMF.pure (none, log)
    else
      (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).map fun res ↦
        (some res, (n, ad, res.1.toList, res.2) :: log)

/-- `idealAEADOracle` response to a direct permutation query. -/
theorem idealAEADOracle_perm (π : Equiv.Perm State) (pq : PermQuery State)
    (log : List EncLogEntry) :
    idealAEADOracle π (.perm pq) log = PMF.pure (evalPerm π pq, log) := rfl

/-- `idealAEADOracle` response to an encryption query on a repeated nonce. -/
theorem idealAEADOracle_enc_of_mem (π : Equiv.Perm State) (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (h : n ∈ log.map Prod.fst) :
    idealAEADOracle π (.enc n ad pt) log = PMF.pure (none, log) := by
  simp [idealAEADOracle, h]

/-- `idealAEADOracle` response to an encryption query on a fresh nonce. -/
theorem idealAEADOracle_enc_of_not_mem (π : Equiv.Perm State) (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (h : n ∉ log.map Prod.fst) :
    idealAEADOracle π (.enc n ad pt) log =
      (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).map fun res ↦
        (some res, (n, ad, res.1.toList, res.2) :: log) := by
  simp [idealAEADOracle, h]

/-- Joint output and encryption-log distribution of a randomized adversary in the real world. -/
@[expose] noncomputable def realRun {α : Type} (iv : IV) (A : ProbOracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
      ProbOracleComp.runWith (realAEADOracle iv k π) A []

/-- Real-world IND-CPA game for SymFrog-512 in the ideal-permutation model. -/
@[expose] noncomputable def realGame (iv : IV) (A : ProbOracleComp IdealAEADSpec Bool) : Game :=
  (realRun iv A).map Prod.fst

/-- Characterization of `realGame` as the first projection of `realRun`. -/
theorem realGame_eq_map (iv : IV) (A : ProbOracleComp IdealAEADSpec Bool) :
    realGame iv A = (realRun iv A).map Prod.fst := rfl

/-- Joint output and encryption-log distribution of a randomized adversary in the ideal world. -/
@[expose] noncomputable def idealRun {α : Type} (A : ProbOracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
    ProbOracleComp.runWith (idealAEADOracle π) A []

/-- Characterization of `idealRun` as a bind over random permutations. -/
theorem idealRun_eq_bind {α : Type} (A : ProbOracleComp IdealAEADSpec α) :
    idealRun A = (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
      ProbOracleComp.runWith (idealAEADOracle π) A [] := rfl

/-- Ideal-world IND-CPA game in the ideal-permutation model. -/
@[expose] noncomputable def idealGame (A : ProbOracleComp IdealAEADSpec Bool) : Game :=
  (idealRun A).map Prod.fst

/-- Characterization of `idealGame` as the first projection of `idealRun`. -/
theorem idealGame_eq_map (A : ProbOracleComp IdealAEADSpec Bool) :
    idealGame A = (idealRun A).map Prod.fst := rfl

/-- Deterministic-adversary real-world run. -/
@[expose] noncomputable def realDetRun {α : Type} (iv : IV) (D : OracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
      OracleComp.runWith (realAEADOracle iv k π) D []

/-- Deterministic-adversary ideal-world run. -/
@[expose] noncomputable def idealDetRun {α : Type} (D : OracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
    OracleComp.runWith (idealAEADOracle π) D []

/-- Coin-fixing decomposition of `realRun`. -/
theorem realRun_eq_coinLaw_bind {α : Type} (iv : IV) (A : ProbOracleComp IdealAEADSpec α) :
    realRun iv A = (ProbOracleComp.coinLaw A).bind fun ω ↦
      realDetRun iv (ProbOracleComp.fixCoins A ω) := by
  simp only [realRun, realDetRun]
  have h1 :
      (fun k : Key ↦ (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          ProbOracleComp.runWith (realAEADOracle iv k π) A []) =
      (fun k : Key ↦ (ProbOracleComp.coinLaw A).bind fun ω ↦
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []) := by
    funext k
    simp_rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins]
    exact PMF.bind_comm _ _ _
  rw [h1]
  exact PMF.bind_comm _ _ _

/-- Coin-fixing decomposition of `idealRun`. -/
theorem idealRun_eq_coinLaw_bind {α : Type} (A : ProbOracleComp IdealAEADSpec α) :
    idealRun A = (ProbOracleComp.coinLaw A).bind fun ω ↦
      idealDetRun (ProbOracleComp.fixCoins A ω) := by
  simp only [idealRun, idealDetRun]
  simp_rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins]
  exact PMF.bind_comm _ _ _

/-- Any deterministic adversary with permutation-call budget `q < 4` makes zero encryption queries,
so its real and ideal executions agree identically for every key `k` and permutation `π`. -/
theorem runWith_real_eq_ideal_of_lt_four {α : Type} (iv : IV) (k : Key) (π : Equiv.Perm State)
    {D : OracleComp IdealAEADSpec α} {q : ℕ} (hq : q < 4)
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) (log : List EncLogEntry) :
    OracleComp.runWith (realAEADOracle iv k π) D log =
      OracleComp.runWith (idealAEADOracle π) D log := by
  induction D generalizing q log with
  | pure a => simp [OracleComp.runWith]
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    cases qu with
    | perm pq =>
      have hbind : PFunctor.FreeM.liftBind (IdealAEADQuery.perm pq) cont =
          (OracleComp.query (IdealAEADQuery.perm pq) >>= cont) := rfl
      rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_bind,
        OracleComp.runWith_query, OracleComp.runWith_query]
      simp only [realAEADOracle, idealAEADOracle, PMF.pure_bind]
      exact ih (evalPerm π pq) (by simp only [aeadPermCost] at hle; omega)
        (hcont (evalPerm π pq)) log
    | enc n ad pt =>
      have h4 := four_le_symfrogPermCalls ad pt
      simp only [aeadPermCost] at hle
      omega

/-- For budget `q < 4`, `realDetRun` and `idealDetRun` are identical. -/
theorem realDetRun_eq_idealDetRun_of_lt_four {α : Type} (iv : IV)
    {D : OracleComp IdealAEADSpec α} {q : ℕ} (hq : q < 4)
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) :
    realDetRun iv D = idealDetRun D := by
  simp only [realDetRun, idealDetRun]
  have hinner : ∀ k : Key,
      (PMF.uniformOfFintype (Equiv.Perm State)).bind (fun π ↦
        OracleComp.runWith (realAEADOracle iv k π) D []) =
      (PMF.uniformOfFintype (Equiv.Perm State)).bind (fun π ↦
        OracleComp.runWith (idealAEADOracle π) D []) := fun k ↦ by
    refine congrArg (PMF.bind _) (funext fun π ↦ ?_)
    exact runWith_real_eq_ideal_of_lt_four iv k π hq hcost []
  simp only [hinner, PMF.bind_const]

/-- For budget `q < 4`, `realGame iv A = idealGame A`. -/
theorem realGame_eq_idealGame_of_lt_four (iv : IV) {A : ProbOracleComp IdealAEADSpec Bool} {q : ℕ}
    (hq : q < 4)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost) A q) :
    realGame iv A = idealGame A := by
  simp only [realGame, idealGame, realRun_eq_coinLaw_bind, idealRun_eq_coinLaw_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ω ↦ ?_)
  rw [realDetRun_eq_idealDetRun_of_lt_four iv hq (ProbOracleComp.isCostBounded_fixCoins hcost ω)]

/-! ### Compiling AEAD operations into `PermOracleSpec State` programs -/

/-- Query the bidirectional permutation oracle in the forward direction. -/
@[expose] def queryPerm (x : State) : OracleComp (PermOracleSpec State) State :=
  OracleComp.query (PermQuery.forward x)

/-- Expansion of `queryPerm`. -/
theorem queryPerm_eq (x : State) :
    queryPerm x = OracleComp.query (PermQuery.forward x) := rfl

/-- Query one domain-separated sponge absorption step. -/
@[expose] def queryAbsorbStep (ds : Byte) (s : State) (blk : Rate) :
    OracleComp (PermOracleSpec State) State :=
  queryPerm (fixedBytesXor s.1 blk, applyDS ds s.2)

/-- Expansion of `queryAbsorbStep`. -/
theorem queryAbsorbStep_eq (ds : Byte) (s : State) (blk : Rate) :
    queryAbsorbStep ds s blk = queryPerm (fixedBytesXor s.1 blk, applyDS ds s.2) := rfl

/-- Query a sequence of block absorptions with domain separator `ds`. -/
@[expose] def queryAbsorbBlocks (ds : Byte) (s : State) :
    List Rate → OracleComp (PermOracleSpec State) State
  | [] => pure s
  | b :: bs => do
    let s' ← queryAbsorbStep ds s b
    queryAbsorbBlocks ds s' bs

/-- Base case of `queryAbsorbBlocks`. -/
theorem queryAbsorbBlocks_nil (ds : Byte) (s : State) :
    queryAbsorbBlocks ds s [] = pure s := rfl

/-- Recursive step of `queryAbsorbBlocks`. -/
theorem queryAbsorbBlocks_cons (ds : Byte) (s : State) (b : Rate) (bs : List Rate) :
    queryAbsorbBlocks ds s (b :: bs) =
      (queryAbsorbStep ds s b >>= fun s' ↦ queryAbsorbBlocks ds s' bs) := rfl

/-- Query the duplex encryption stream, returning length-certified ciphertext bytes and final
state. -/
@[expose] def queryEncryptStream (s : State) (pt : List Byte) :
    OracleComp (PermOracleSpec State) ({ ct : List Byte // ct.length = pt.length } × State) :=
  let ks := outputTransform s
  if h : pt.length < 64 then
    let ctTail : List Byte :=
      List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks ⟨i.val, by omega⟩)
    do
      let s' ← queryAbsorbStep dsCT s (padRateBlock ctTail)
      pure (⟨ctTail, List.length_ofFn⟩, s')
  else
    let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks i)
    do
      let s' ← queryAbsorbStep dsCT s ctBlk
      let res ← queryEncryptStream s' (pt.drop 64)
      pure (⟨ctBlk.toList ++ res.1.1, by
        rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
        omega⟩, res.2)
termination_by pt.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Unfolding equation for `queryEncryptStream` on short plaintexts (`pt.length < 64`). -/
theorem queryEncryptStream_of_lt (s : State) {pt : List Byte} (h : pt.length < 64) :
    queryEncryptStream s pt =
      let ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)
      (queryAbsorbStep dsCT s (padRateBlock ctTail) >>= fun s' ↦
        pure (⟨ctTail, List.length_ofFn⟩, s')) := by
  unfold queryEncryptStream
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `queryEncryptStream` on plaintexts of length `≥ 64`. -/
theorem queryEncryptStream_of_not_lt (s : State) {pt : List Byte} (h : ¬ pt.length < 64) :
    queryEncryptStream s pt =
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      (queryAbsorbStep dsCT s ctBlk >>= fun s' ↦
        queryEncryptStream s' (pt.drop 64) >>= fun res ↦
          pure (⟨ctBlk.toList ++ res.1.1, by
            rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
            omega⟩, res.2)) := by
  conv_lhs => unfold queryEncryptStream
  simp only [h, ↓reduceDIte]

/-- Query full SymFrog-512 encryption as a `PermOracleSpec State` program. -/
@[expose] def querySymfrogEncrypt (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte) :
    OracleComp (PermOracleSpec State) (FixedBytes pt.length × Tag) := do
  let s1 ← queryPerm (initInput iv k n)
  let s2 ← queryAbsorbBlocks dsAD s1 (splitPadBlocks ad)
  let (ct, s3) ← queryEncryptStream s2 pt
  let s4 ← queryPerm (s3.1, applyDS dsTAG s3.2)
  pure (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))

/-- Expansion of `querySymfrogEncrypt`. -/
theorem querySymfrogEncrypt_eq (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte) :
    querySymfrogEncrypt iv k n ad pt =
      (queryPerm (initInput iv k n) >>= fun s1 ↦
        queryAbsorbBlocks dsAD s1 (splitPadBlocks ad) >>= fun s2 ↦
          queryEncryptStream s2 pt >>= fun (ct, s3) ↦
            queryPerm (s3.1, applyDS dsTAG s3.2) >>= fun s4 ↦
              pure (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))) := rfl

/-- Query a transcript execution starting from state `s`. -/
@[expose] def queryTranscript (s : State) :
    List TranscriptStep → OracleComp (PermOracleSpec State) State
  | [] => pure s
  | step :: rest => do
    let s' ← queryAbsorbStep step.2 s step.1
    queryTranscript s' rest

/-- Base case of `queryTranscript`. -/
theorem queryTranscript_nil (s : State) : queryTranscript s [] = pure s := rfl

/-- Recursive step of `queryTranscript`. -/
theorem queryTranscript_cons (s : State) (step : TranscriptStep) (rest : List TranscriptStep) :
    queryTranscript s (step :: rest) =
      (queryAbsorbStep step.2 s step.1 >>= fun s' ↦ queryTranscript s' rest) := rfl

/-- Query SymFrog-512 tag computation for `(n, ad, ct)` as a `PermOracleSpec State` program. -/
@[expose] def querySymfrogTag (iv : IV) (k : Key) (n : Nonce) (ad ct : List Byte) :
    OracleComp (PermOracleSpec State) Tag := do
  let s1 ← queryPerm (initInput iv k n)
  let sFin ← queryTranscript s1 (aeadTranscript ad ct)
  pure (tagFromRate (outputTransform sFin))

/-- Query SymFrog-512 header-tag computation for `(n, h0, ad)`. -/
@[expose] def queryHeaderTag (iv : IV) (k : Key) (n : Nonce) (h0 ad : List Byte) :
    OracleComp (PermOracleSpec State) Tag := do
  let s1 ← queryPerm (initInput iv k n)
  let sFin ← queryTranscript s1 (headerTranscript h0 ad)
  pure (tagFromRate (outputTransform sFin))

/-- Compile a deterministic AEAD adversary `D` under key `k` into a `PermOracleSpec State`
program. -/
@[expose] def compileReal {α : Type} (iv : IV) (k : Key) :
    OracleComp IdealAEADSpec α → List EncLogEntry →
      OracleComp (PermOracleSpec State) (α × List EncLogEntry)
  | .pure a, log => pure (a, log)
  | .liftBind q cont, log =>
    match q, cont with
    | .perm pq, cont => do
      let y ← OracleComp.query pq
      compileReal iv k (cont y) log
    | .enc n ad pt, cont =>
      if n ∈ log.map Prod.fst then
        compileReal iv k (cont none) log
      else do
        let res ← querySymfrogEncrypt iv k n ad pt
        compileReal iv k (cont (some res)) ((n, ad, res.1.toList, res.2) :: log)

/-- Base case of `compileReal`. -/
theorem compileReal_pure {α : Type} (iv : IV) (k : Key) (a : α) (log : List EncLogEntry) :
    compileReal iv k (.pure a) log = pure (a, log) := rfl

/-- Direct permutation step of `compileReal`. -/
theorem compileReal_perm {α : Type} (iv : IV) (k : Key) (pq : PermQuery State)
    (cont : State → OracleComp IdealAEADSpec α) (log : List EncLogEntry) :
    compileReal iv k (.liftBind (.perm pq) cont) log =
      (OracleComp.query pq >>= fun y ↦ compileReal iv k (cont y) log) := rfl

/-- Repeated-nonce encryption step of `compileReal`. -/
theorem compileReal_enc_of_mem {α : Type} (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte)
    (cont : Option (FixedBytes pt.length × Tag) → OracleComp IdealAEADSpec α)
    {log : List EncLogEntry} (h : n ∈ log.map Prod.fst) :
    compileReal iv k (.liftBind (.enc n ad pt) cont) log = compileReal iv k (cont none) log := by
  simp [compileReal, h]

/-- Fresh-nonce encryption step of `compileReal`. -/
theorem compileReal_enc_of_not_mem {α : Type} (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte)
    (cont : Option (FixedBytes pt.length × Tag) → OracleComp IdealAEADSpec α)
    {log : List EncLogEntry} (h : n ∉ log.map Prod.fst) :
    compileReal iv k (.liftBind (.enc n ad pt) cont) log =
      (querySymfrogEncrypt iv k n ad pt >>= fun res ↦
        compileReal iv k (cont (some res)) ((n, ad, res.1.toList, res.2) :: log)) := by
  simp [compileReal, h]

private theorem interpret_evalPerm_queryPerm (π : Equiv.Perm State) (x : State) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryPerm x) = PMF.pure (π x) := by
  simp [queryPerm, OracleComp.interpret_query]

private theorem interpret_evalPerm_queryAbsorbBlocks (π : Equiv.Perm State) (ds : Byte)
    (s : State) (blks : List Rate) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryAbsorbBlocks ds s blks) =
      PMF.pure (absorbBlocks π ds s blks) := by
  induction blks generalizing s with
  | nil => simp [queryAbsorbBlocks, absorbBlocks_nil]
  | cons b bs ih =>
    simp only [queryAbsorbBlocks, absorbBlocks_cons, queryAbsorbStep, OracleComp.interpret_bind,
      interpret_evalPerm_queryPerm, monad_bind_eq_bind, PMF.pure_bind, absorbStep_eq]
    exact ih _

private theorem interpret_evalPerm_queryEncryptStream_aux (π : Equiv.Perm State) :
    ∀ n s (pt : List Byte), pt.length = n →
      OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryEncryptStream s pt) =
        PMF.pure (⟨(encryptStream π s pt).1, length_encryptStream_fst π s pt⟩,
          (encryptStream π s pt).2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s pt hn
    by_cases hlt : pt.length < 64
    · conv_lhs => unfold queryEncryptStream
      simp only [hlt, ↓reduceDIte, queryAbsorbStep, OracleComp.interpret_bind,
        OracleComp.interpret_pure, interpret_evalPerm_queryPerm, monad_bind_eq_bind, PMF.pure_bind]
      change PMF.pure _ = PMF.pure _
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        dsimp only
        rw [encryptStream_of_lt π s hlt]
      · dsimp only
        rw [encryptStream_of_lt π s hlt]
        dsimp only
        rw [absorbStep_eq]
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      conv_lhs => unfold queryEncryptStream
      simp only [hlt, ↓reduceDIte, queryAbsorbStep, OracleComp.interpret_bind,
        OracleComp.interpret_pure, interpret_evalPerm_queryPerm, monad_bind_eq_bind, PMF.pure_bind]
      rw [ih _ hdrop _ _ rfl, PMF.pure_bind]
      change PMF.pure _ = PMF.pure _
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        dsimp only
        rw [encryptStream_of_not_lt π s hlt]
        dsimp only
        rw [absorbStep_eq]
      · dsimp only
        rw [encryptStream_of_not_lt π s hlt]
        dsimp only
        rw [absorbStep_eq]

private theorem interpret_evalPerm_queryEncryptStream (π : Equiv.Perm State)
    (s : State) (pt : List Byte) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryEncryptStream s pt) =
      PMF.pure (⟨(encryptStream π s pt).1, length_encryptStream_fst π s pt⟩,
        (encryptStream π s pt).2) :=
  interpret_evalPerm_queryEncryptStream_aux π pt.length s pt rfl

private theorem ofListExact_congr {n : ℕ} {l₁ l₂ : List Byte} (heq : l₁ = l₂)
    (h₁ : l₁.length = n) (h₂ : l₂.length = n) :
    FixedBytes.ofListExact l₁ h₁ = FixedBytes.ofListExact l₂ h₂ := by
  subst heq
  rfl

/-- Interpreting `querySymfrogEncrypt` against `evalPerm π` yields `symfrogEncryptFixed π`. -/
theorem interpret_evalPerm_querySymfrogEncrypt (π : Equiv.Perm State) (iv : IV) (k : Key)
    (n : Nonce) (ad pt : List Byte) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (querySymfrogEncrypt iv k n ad pt) =
      PMF.pure (symfrogEncryptFixed π iv k n ad pt) := by
  simp only [querySymfrogEncrypt, OracleComp.interpret_bind, OracleComp.interpret_pure,
    interpret_evalPerm_queryPerm, interpret_evalPerm_queryAbsorbBlocks,
    interpret_evalPerm_queryEncryptStream, monad_bind_eq_bind, PMF.pure_bind,
    symfrogEncryptFixed]
  change PMF.pure _ = PMF.pure _
  congr 1
  refine Prod.ext (ofListExact_congr ?_ _ _) ?_
  · simp only [symfrogEncrypt_eq, initState_eq, absorbBytes_eq]
  · simp only [symfrogEncrypt_eq, initState_eq, absorbBytes_eq, finalizeTag_eq, finalizeState_eq]

private theorem interpret_evalPerm_queryTranscript (π : Equiv.Perm State)
    (s : State) (steps : List TranscriptStep) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryTranscript s steps) =
      PMF.pure (runTranscript π s steps) := by
  induction steps generalizing s with
  | nil => simp [queryTranscript, runTranscript_nil]
  | cons step rest ih =>
    simp only [queryTranscript, runTranscript_cons, queryAbsorbStep, OracleComp.interpret_bind,
      interpret_evalPerm_queryPerm, monad_bind_eq_bind, PMF.pure_bind, absorbStep_eq]
    exact ih _

/-- Interpreting `querySymfrogTag` against `evalPerm π` yields `symfrogTag π`. -/
theorem interpret_evalPerm_querySymfrogTag (π : Equiv.Perm State) (iv : IV) (k : Key)
    (n : Nonce) (ad ct : List Byte) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (querySymfrogTag iv k n ad ct) =
      PMF.pure (symfrogTag π iv k n ad ct) := by
  simp only [querySymfrogTag, OracleComp.interpret_bind, OracleComp.interpret_pure,
    interpret_evalPerm_queryPerm, interpret_evalPerm_queryTranscript, monad_bind_eq_bind,
    PMF.pure_bind, symfrogTag_eq_runTranscript, initState_eq]
  rfl

/-- Interpreting `queryHeaderTag` against `evalPerm π` yields `headerTag π`. -/
theorem interpret_evalPerm_queryHeaderTag (π : Equiv.Perm State) (iv : IV) (k : Key)
    (n : Nonce) (h0 ad : List Byte) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryHeaderTag iv k n h0 ad) =
      PMF.pure (headerTag π iv k n h0 ad) := by
  simp only [queryHeaderTag, OracleComp.interpret_bind, OracleComp.interpret_pure,
    interpret_evalPerm_queryPerm, interpret_evalPerm_queryTranscript, monad_bind_eq_bind,
    PMF.pure_bind, headerTag_eq_runTranscript, initState_eq]
  rfl

/-- Interpreting `compileReal iv k D log` against `evalPerm π` equals running `D` against
`realAEADOracle iv k π`. -/
theorem interpret_evalPerm_compileReal {α : Type} (iv : IV) (k : Key) (π : Equiv.Perm State)
    (D : OracleComp IdealAEADSpec α) (log : List EncLogEntry) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (compileReal iv k D log) =
      OracleComp.runWith (realAEADOracle iv k π) D log := by
  induction D generalizing log with
  | pure a => simp [compileReal, OracleComp.runWith]
  | liftBind q cont ih =>
    have hbind : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
    cases q with
    | perm pq =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [compileReal, OracleComp.interpret_bind, OracleComp.interpret_query,
        realAEADOracle, monad_bind_eq_bind, PMF.pure_bind]
      exact ih (evalPerm π pq) log
    | enc n ad pt =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [compileReal, realAEADOracle]
      split_ifs with hmem
      · simp only [PMF.pure_bind]
        exact ih none log
      · simp only [OracleComp.interpret_bind, interpret_evalPerm_querySymfrogEncrypt,
          monad_bind_eq_bind, PMF.pure_bind]
        exact ih _ _

/-! ### Exact query bounds for compiled programs -/

private theorem isQueryBounded_queryPerm (x : State) :
    OracleComp.IsQueryBounded (queryPerm x) 1 :=
  OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward x)

private theorem isQueryBounded_queryAbsorbBlocks (ds : Byte) (s : State) (blks : List Rate) :
    OracleComp.IsQueryBounded (queryAbsorbBlocks ds s blks) blks.length := by
  induction blks generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure s 0
  | cons b bs ih =>
    have h1 : OracleComp.IsQueryBounded (queryAbsorbStep ds s b) 1 :=
      isQueryBounded_queryPerm _
    simpa [queryAbsorbBlocks, Nat.add_comm] using h1.bind fun s' ↦ ih s'

private theorem isQueryBounded_queryEncryptStream_aux :
    ∀ n s (pt : List Byte), pt.length = n →
      OracleComp.IsQueryBounded (queryEncryptStream s pt) (pt.length / 64 + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s pt hn
    by_cases hlt : pt.length < 64
    · conv_lhs => unfold queryEncryptStream
      simp only [hlt, ↓reduceDIte]
      have h1 : OracleComp.IsQueryBounded (queryAbsorbStep dsCT s
          (padRateBlock (List.ofFn fun i : Fin pt.length ↦
            byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)))) 1 :=
        isQueryBounded_queryPerm _
      have htot := h1.bind fun s' ↦ OracleComp.IsCostBounded.pure
        (cost := fun _ ↦ 1)
        ((⟨List.ofFn fun i : Fin pt.length ↦
            byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩),
          List.length_ofFn⟩ : { ct : List Byte // ct.length = pt.length }), s') 0
      exact htot.mono (by omega)
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      conv_lhs => unfold queryEncryptStream
      simp only [hlt, ↓reduceDIte]
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      have h1 : OracleComp.IsQueryBounded (queryAbsorbStep dsCT s ctBlk) 1 :=
        isQueryBounded_queryPerm _
      have htot := h1.bind fun s' ↦
        (ih _ hdrop s' (pt.drop 64) rfl).bind fun res ↦
          OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
            ((⟨ctBlk.toList ++ res.1.1, by
              rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
              omega⟩ : { ct : List Byte // ct.length = pt.length }), res.2) 0
      refine htot.mono ?_
      rw [List.length_drop]
      omega

private theorem isQueryBounded_queryEncryptStream (s : State) (pt : List Byte) :
    OracleComp.IsQueryBounded (queryEncryptStream s pt) (pt.length / 64 + 1) :=
  isQueryBounded_queryEncryptStream_aux pt.length s pt rfl

/-- Exact permutation-query bound for `querySymfrogEncrypt`: `symfrogPermCalls ad pt`. -/
theorem isQueryBounded_querySymfrogEncrypt (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte) :
    OracleComp.IsQueryBounded (querySymfrogEncrypt iv k n ad pt) (symfrogPermCalls ad pt) := by
  refine ((isQueryBounded_queryPerm (initInput iv k n)).bind fun s1 ↦
    (isQueryBounded_queryAbsorbBlocks dsAD s1 (splitPadBlocks ad)).bind fun s2 ↦
      (isQueryBounded_queryEncryptStream s2 pt).bind fun (ct, s3) ↦
        (isQueryBounded_queryPerm (s3.1, applyDS dsTAG s3.2)).bind fun s4 ↦
          OracleComp.IsCostBounded.pure
            (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4)) 0).mono ?_
  rw [length_splitPadBlocks, symfrogPermCalls_eq]
  omega

/-- Exact permutation-query bound for `queryTranscript`. -/
theorem isQueryBounded_queryTranscript (s : State) (steps : List TranscriptStep) :
    OracleComp.IsQueryBounded (queryTranscript s steps) steps.length := by
  induction steps generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure s 0
  | cons step rest ih =>
    have h1 : OracleComp.IsQueryBounded (queryAbsorbStep step.2 s step.1) 1 :=
      isQueryBounded_queryPerm _
    simpa [queryTranscript, Nat.add_comm] using h1.bind fun s' ↦ ih s'

/-- Exact permutation-query bound for `querySymfrogTag`: `symfrogPermCalls ad ct`. -/
theorem isQueryBounded_querySymfrogTag (iv : IV) (k : Key) (n : Nonce) (ad ct : List Byte) :
    OracleComp.IsQueryBounded (querySymfrogTag iv k n ad ct) (symfrogPermCalls ad ct) := by
  refine ((isQueryBounded_queryPerm (initInput iv k n)).bind fun s1 ↦
    (isQueryBounded_queryTranscript s1 (aeadTranscript ad ct)).bind fun sFin ↦
      OracleComp.IsCostBounded.pure (tagFromRate (outputTransform sFin)) 0).mono ?_
  simp only [symfrogPermCalls_eq_one_add_length]
  omega

/-- Exact permutation-query bound for `queryHeaderTag`: `headerTagPermCalls h0 ad`. -/
theorem isQueryBounded_queryHeaderTag (iv : IV) (k : Key) (n : Nonce) (h0 ad : List Byte) :
    OracleComp.IsQueryBounded (queryHeaderTag iv k n h0 ad) (headerTagPermCalls h0 ad) := by
  refine ((isQueryBounded_queryPerm (initInput iv k n)).bind fun s1 ↦
    (isQueryBounded_queryTranscript s1 (headerTranscript h0 ad)).bind fun sFin ↦
      OracleComp.IsCostBounded.pure (tagFromRate (outputTransform sFin)) 0).mono ?_
  simp only [headerTagPermCalls_eq_one_add_length]
  omega

/-- `compileReal` preserves the total permutation-call budget `q`. -/
theorem isQueryBounded_compileReal {α : Type} (iv : IV) (k : Key)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) (log : List EncLogEntry) :
    OracleComp.IsQueryBounded (compileReal iv k D log) q := by
  induction D generalizing q log with
  | pure a => exact OracleComp.IsCostBounded.pure (a, log) q
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    cases qu with
    | perm pq =>
      have h1 : OracleComp.IsQueryBounded
          (OracleComp.query (spec := PermOracleSpec State) pq) 1 :=
        OracleComp.IsCostBounded.query pq
      have htot := h1.bind fun y ↦ ih y (hcont y) log
      refine htot.mono ?_
      simp only [aeadPermCost] at hle ⊢
      omega
    | enc n ad pt =>
      simp only [compileReal]
      split_ifs with hmem
      · exact (ih none (hcont none) log).mono (by omega)
      · have htot := (isQueryBounded_querySymfrogEncrypt iv k n ad pt).bind fun res ↦
          ih (some res) (hcont (some res)) ((n, ad, res.1.toList, res.2) :: log)
        refine htot.mono ?_
        simp only [aeadPermCost] at hle ⊢
        omega

/-! ### Forgetful lazy-sampler runs and bidirectional switching bounds -/

/-- Real deterministic run against the forgetful lazy permutation sampler `forgetfulAnswer`. -/
@[expose] noncomputable def realForgetfulDetRun {α : Type} (iv : IV)
    (D : OracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    ((OracleComp.interpret forgetfulAnswer (compileReal iv k D [])).run []).map Prod.fst

/-- Expansion of `realForgetfulDetRun`. -/
theorem realForgetfulDetRun_eq {α : Type} (iv : IV) (D : OracleComp IdealAEADSpec α) :
    realForgetfulDetRun iv D =
      (PMF.uniformOfFintype Key).bind fun k ↦
        ((OracleComp.interpret forgetfulAnswer (compileReal iv k D [])).run []).map Prod.fst := rfl

/-- Ideal stateful oracle answering direct `.perm` queries via `forgetfulAnswer` and fresh `.enc`
queries uniformly. -/
@[expose] noncomputable def idealForgetfulOracle :
    (q : IdealAEADQuery) → StateT (List EncLogEntry × Cache State) PMF (IdealAEADSpec q)
  | .perm pq, (log, cache) =>
    (forgetfulAnswer pq cache).map fun (ans, cache') ↦ (ans, (log, cache'))
  | .enc n ad pt, (log, cache) =>
    if n ∈ log.map Prod.fst then
      PMF.pure (none, (log, cache))
    else
      (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).map fun res ↦
        (some res, ((n, ad, res.1.toList, res.2) :: log, cache))

/-- `idealForgetfulOracle` response to a direct permutation query. -/
theorem idealForgetfulOracle_perm (pq : PermQuery State) (log : List EncLogEntry)
    (cache : Cache State) :
    idealForgetfulOracle (.perm pq) (log, cache) =
      (forgetfulAnswer pq cache).map fun (ans, cache') ↦ (ans, (log, cache')) := rfl

/-- `idealForgetfulOracle` response to an encryption query on a repeated nonce. -/
theorem idealForgetfulOracle_enc_of_mem (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (cache : Cache State) (h : n ∈ log.map Prod.fst) :
    idealForgetfulOracle (.enc n ad pt) (log, cache) = PMF.pure (none, (log, cache)) := by
  simp [idealForgetfulOracle, h]

/-- `idealForgetfulOracle` response to an encryption query on a fresh nonce. -/
theorem idealForgetfulOracle_enc_of_not_mem (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (cache : Cache State) (h : n ∉ log.map Prod.fst) :
    idealForgetfulOracle (.enc n ad pt) (log, cache) =
      (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).map fun res ↦
        (some res, ((n, ad, res.1.toList, res.2) :: log, cache)) := by
  simp [idealForgetfulOracle, h]

/-- Ideal deterministic run against the forgetful lazy permutation sampler. -/
@[expose] noncomputable def idealForgetfulDetRun {α : Type} (D : OracleComp IdealAEADSpec α) :
    PMF (α × List EncLogEntry) :=
  (OracleComp.runWith idealForgetfulOracle D ([], [])).map fun (a, st) ↦ (a, st.1)

/-- Expansion of `idealForgetfulDetRun`. -/
theorem idealForgetfulDetRun_eq {α : Type} (D : OracleComp IdealAEADSpec α) :
    idealForgetfulDetRun D =
      (OracleComp.runWith idealForgetfulOracle D ([], [])).map fun (a, st) ↦ (a, st.1) := rfl

/-- Finite coin tree fixing the uniform ideal-encryption replies of a deterministic AEAD adversary
`D`, leaving a pure `PermOracleSpec State` program. -/
@[expose] def IdealCoins {α : Type} : OracleComp IdealAEADSpec α → Type
  | .pure _ => PUnit
  | .liftBind (.perm _) cont => ∀ y : State, IdealCoins (cont y)
  | .liftBind (.enc _ _ pt) cont =>
    IdealCoins (cont none) ×
      ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res)))

/-- Every `IdealCoins D` type is finite. -/
instance instFiniteIdealCoins {α : Type} (D : OracleComp IdealAEADSpec α) :
    Finite (IdealCoins D) := by
  induction D with
  | pure _ => exact inferInstanceAs (Finite PUnit)
  | liftBind qu cont ih =>
    cases qu with
    | perm _ => exact @Pi.finite State (fun y ↦ IdealCoins (cont y)) _ ih
    | enc _ _ pt =>
      have h0 : Finite (IdealCoins (cont none)) := ih none
      have h1 : ∀ res : FixedBytes pt.length × Tag, Finite (IdealCoins (cont (some res))) :=
        fun res ↦ ih (some res)
      exact inferInstanceAs (Finite (IdealCoins (cont none) ×
        ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res)))))

/-- Distribution over `IdealCoins D`. -/
noncomputable def idealCoinLaw {α : Type} :
    (D : OracleComp IdealAEADSpec α) → PMF (IdealCoins D)
  | .pure _ => PMF.pure PUnit.unit
  | .liftBind (.perm _) cont => PMF.pi fun y : State ↦ idealCoinLaw (cont y)
  | .liftBind (.enc _ _ pt) cont =>
    (idealCoinLaw (cont none)).bind fun ω0 ↦
      (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
        (idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)

/-- Deterministic `PermOracleSpec State` program obtained by fixing `ω : IdealCoins D`. -/
def fixIdealCoins {α : Type} :
    (D : OracleComp IdealAEADSpec α) → List EncLogEntry → IdealCoins D →
      OracleComp (PermOracleSpec State) (α × List EncLogEntry)
  | .pure a, log, _ => pure (a, log)
  | .liftBind (.perm pq) cont, log, f => do
    let y ← OracleComp.query pq
    fixIdealCoins (cont y) log (f y)
  | .liftBind (.enc n ad _) cont, log, (ω0, ⟨res, ω1⟩) =>
    if n ∈ log.map Prod.fst then
      fixIdealCoins (cont none) log ω0
    else
      fixIdealCoins (cont (some res)) ((n, ad, res.1.toList, res.2) :: log) ω1

private theorem isQueryBounded_fixIdealCoins {α : Type}
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) (log : List EncLogEntry)
    (ω : IdealCoins D) :
    OracleComp.IsQueryBounded (fixIdealCoins D log ω) q := by
  induction D generalizing q log with
  | pure a => exact OracleComp.IsCostBounded.pure (a, log) q
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    cases qu with
    | perm pq =>
      have h1 : OracleComp.IsQueryBounded
          (OracleComp.query (spec := PermOracleSpec State) pq) 1 :=
        OracleComp.IsCostBounded.query pq
      have htot := h1.bind fun y ↦ ih y (hcont y) log (ω y)
      refine htot.mono ?_
      simp only [aeadPermCost] at hle ⊢
      omega
    | enc n ad pt =>
      rcases ω with ⟨ω0, ⟨res, ω1⟩⟩
      dsimp only [fixIdealCoins]
      split_ifs with hseen
      · exact (ih none (hcont none) log ω0).mono (by omega)
      · exact (ih (some res) (hcont (some res)) _ ω1).mono (by omega)

private theorem idealCoinLaw_bind_evalPerm {α : Type} (π : Equiv.Perm State)
    (D : OracleComp IdealAEADSpec α) (log : List EncLogEntry) :
    (idealCoinLaw D).bind (fun ω ↦
        OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq)) (fixIdealCoins D log ω)) =
      OracleComp.runWith (idealAEADOracle π) D log := by
  induction D generalizing log with
  | pure a => simp [idealCoinLaw, fixIdealCoins, OracleComp.runWith]
  | liftBind qu cont ih =>
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    cases qu with
    | perm pq =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [idealCoinLaw, fixIdealCoins, idealAEADOracle, OracleComp.interpret_bind,
        OracleComp.interpret_query, monad_bind_eq_bind, PMF.pure_bind]
      change (PMF.pi (fun y : State ↦ idealCoinLaw (cont y))).bind
          (fun ω : ∀ y : State, IdealCoins (cont y) ↦
            OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
              (fixIdealCoins (cont (evalPerm π pq)) log (ω (evalPerm π pq)))) =
        OracleComp.runWith (idealAEADOracle π) (cont (evalPerm π pq)) log
      rw [← ih (evalPerm π pq) log, ← pi_map_eval (fun y : State ↦ idealCoinLaw (cont y))
        (evalPerm π pq), PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ ↦ rfl)
    | enc n ad pt =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      change ((idealCoinLaw (cont none)).bind fun ω0 ↦
          (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
            (idealCoinLaw (cont (some res))).map fun ω1 ↦
              (ω0, ⟨res, ω1⟩)).bind
          (fun ω : IdealCoins (cont none) ×
              ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
            OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
              (if n ∈ log.map Prod.fst then
                fixIdealCoins (cont none) log ω.1
              else
                fixIdealCoins (cont (some ω.2.1))
                  ((n, ad, ω.2.1.1.toList, ω.2.1.2) :: log) ω.2.2)) = _
      dsimp only [idealAEADOracle]
      rw [PMF.bind_bind]
      by_cases hseen : n ∈ log.map Prod.fst
      · simp only [hseen, ↓reduceIte, PMF.pure_bind]
        have hinner : ∀ ω0 : IdealCoins (cont none),
            ((PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
                (idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
              (fun ω : IdealCoins (cont none) ×
                  ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                  (fixIdealCoins (cont none) log ω.1)) =
            OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
              (fixIdealCoins (cont none) log ω0) := fun ω0 ↦ by
          rw [PMF.bind_bind]
          have hstep : ∀ res : FixedBytes pt.length × Tag,
              ((idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
                (fun ω : IdealCoins (cont none) ×
                    ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                  OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                    (fixIdealCoins (cont none) log ω.1)) =
              OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                (fixIdealCoins (cont none) log ω0) := fun res ↦ by
            rw [PMF.bind_map]
            simp only [Function.comp_def, PMF.bind_const]
          simp only [hstep, PMF.bind_const]
        simp only [hinner]
        exact ih none log
      · simp only [hseen, ↓reduceIte, PMF.bind_map, Function.comp_def]
        have hinner : ∀ ω0 : IdealCoins (cont none),
            ((PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
                (idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
              (fun ω : IdealCoins (cont none) ×
                  ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                  (fixIdealCoins (cont (some ω.2.1))
                    ((n, ad, ω.2.1.1.toList, ω.2.1.2) :: log) ω.2.2)) =
            (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
              (idealCoinLaw (cont (some res))).bind fun ω1 ↦
                OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq))
                  (fixIdealCoins (cont (some res))
                    ((n, ad, res.1.toList, res.2) :: log) ω1) := fun ω0 ↦ by
          rw [PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun res ↦ ?_)
          rw [PMF.bind_map]
          rfl
        simp only [hinner, PMF.bind_const]
        exact congrArg (PMF.bind _) (funext fun res ↦ ih (some res) _)

private theorem idealCoinLaw_bind_forgetful {α : Type}
    (D : OracleComp IdealAEADSpec α) (log : List EncLogEntry) (cache : Cache State) :
    (idealCoinLaw D).bind (fun ω ↦
        ((OracleComp.interpret forgetfulAnswer (fixIdealCoins D log ω)).run cache).map
          fun (out, c') ↦ (out.1, (out.2, c'))) =
      OracleComp.runWith idealForgetfulOracle D (log, cache) := by
  induction D generalizing log cache with
  | pure a =>
    simp [idealCoinLaw, fixIdealCoins, OracleComp.runWith, PMF.pure_map]
  | liftBind qu cont ih =>
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    cases qu with
    | perm pq =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      change (PMF.pi (fun y : State ↦ idealCoinLaw (cont y))).bind
          (fun ω : ∀ y : State, IdealCoins (cont y) ↦
            ((OracleComp.interpret forgetfulAnswer
                (OracleComp.query pq >>= fun y ↦ fixIdealCoins (cont y) log (ω y))).run cache).map
              fun (out, c') ↦ (out.1, (out.2, c'))) =
        ((forgetfulAnswer pq cache).map fun (ans, c') ↦ (ans, (log, c'))).bind fun x ↦
          OracleComp.runWith idealForgetfulOracle (cont x.1) x.2
      have hbody : ∀ ω : ∀ y : State, IdealCoins (cont y),
          ((OracleComp.interpret forgetfulAnswer
              (OracleComp.query pq >>= fun y ↦ fixIdealCoins (cont y) log (ω y))).run cache).map
            (fun (out, c') ↦ (out.1, (out.2, c'))) =
          (forgetfulAnswer pq cache).bind fun a ↦
            ((OracleComp.interpret forgetfulAnswer (fixIdealCoins (cont a.1) log (ω a.1))).run
              a.2).map fun (out, c') ↦ (out.1, (out.2, c')) := fun ω ↦ by
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          monad_bind_eq_bind, PMF.map_bind]
        rfl
      simp_rw [hbody]
      rw [PMF.bind_comm, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun (ans, c₁) ↦ ?_)
      simp only [Function.comp_def]
      rw [← ih ans log c₁, ← pi_map_eval (fun y : State ↦ idealCoinLaw (cont y)) ans, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ ↦ rfl)
    | enc n ad pt =>
      conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
      change ((idealCoinLaw (cont none)).bind fun ω0 ↦
          (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
            (idealCoinLaw (cont (some res))).map fun ω1 ↦
              (ω0, ⟨res, ω1⟩)).bind
          (fun ω : IdealCoins (cont none) ×
              ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
            ((OracleComp.interpret forgetfulAnswer
                (if n ∈ log.map Prod.fst then
                  fixIdealCoins (cont none) log ω.1
                else
                  fixIdealCoins (cont (some ω.2.1))
                    ((n, ad, ω.2.1.1.toList, ω.2.1.2) :: log) ω.2.2)).run cache).map
              fun (out, c') ↦ (out.1, (out.2, c'))) = _
      dsimp only [idealForgetfulOracle]
      rw [PMF.bind_bind]
      by_cases hseen : n ∈ log.map Prod.fst
      · simp only [hseen, ↓reduceIte, PMF.pure_bind]
        have hinner : ∀ ω0 : IdealCoins (cont none),
            ((PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
                (idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
              (fun ω : IdealCoins (cont none) ×
                  ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                ((OracleComp.interpret forgetfulAnswer
                    (fixIdealCoins (cont none) log ω.1)).run cache).map
                  fun (out, c') ↦ (out.1, (out.2, c'))) =
            ((OracleComp.interpret forgetfulAnswer
                (fixIdealCoins (cont none) log ω0)).run cache).map
              fun (out, c') ↦ (out.1, (out.2, c')) := fun ω0 ↦ by
          rw [PMF.bind_bind]
          have hstep : ∀ res : FixedBytes pt.length × Tag,
              ((idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
                (fun ω : IdealCoins (cont none) ×
                    ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                  ((OracleComp.interpret forgetfulAnswer
                      (fixIdealCoins (cont none) log ω.1)).run cache).map
                    fun (out, c') ↦ (out.1, (out.2, c'))) =
              ((OracleComp.interpret forgetfulAnswer
                  (fixIdealCoins (cont none) log ω0)).run cache).map
                fun (out, c') ↦ (out.1, (out.2, c')) := fun res ↦ by
            rw [PMF.bind_map]
            simp only [Function.comp_def, PMF.bind_const]
          simp only [hstep, PMF.bind_const]
        simp only [hinner]
        exact ih none log cache
      · simp only [hseen, ↓reduceIte, PMF.bind_map, Function.comp_def]
        have hinner : ∀ ω0 : IdealCoins (cont none),
            ((PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
                (idealCoinLaw (cont (some res))).map fun ω1 ↦ (ω0, ⟨res, ω1⟩)).bind
              (fun ω : IdealCoins (cont none) ×
                  ((res : FixedBytes pt.length × Tag) × IdealCoins (cont (some res))) ↦
                ((OracleComp.interpret forgetfulAnswer
                    (fixIdealCoins (cont (some ω.2.1))
                      ((n, ad, ω.2.1.1.toList, ω.2.1.2) :: log) ω.2.2)).run cache).map
                  fun (out, c') ↦ (out.1, (out.2, c'))) =
            (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
              (idealCoinLaw (cont (some res))).bind fun ω1 ↦
                ((OracleComp.interpret forgetfulAnswer
                    (fixIdealCoins (cont (some res))
                      ((n, ad, res.1.toList, res.2) :: log) ω1)).run cache).map
                  fun (out, c') ↦ (out.1, (out.2, c')) := fun ω0 ↦ by
          rw [PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun res ↦ ?_)
          rw [PMF.bind_map]
          rfl
        simp only [hinner, PMF.bind_const]
        exact congrArg (PMF.bind _) (funext fun res ↦ ih (some res) _ cache)

/-- Bidirectional switching bound between `realDetRun` and `realForgetfulDetRun` for any boolean
post-processing predicate `pred`. -/
theorem abs_sub_realDet_realForgetful_le {α : Type} (iv : IV)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q)
    (pred : α × List EncLogEntry → Bool) :
    |(((realDetRun iv D).map pred) true).toReal -
      (((realForgetfulDetRun iv D).map pred) true).toReal| ≤
      (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
  have h1 : (realDetRun iv D).map pred =
      (PMF.uniformOfFintype Key).bind fun k ↦
        ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq)) (compileReal iv k D [])).bind
            fun r ↦ PMF.pure (pred r) := by
    simp only [realDetRun, PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun k ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun π ↦ ?_)
    rw [interpret_evalPerm_compileReal, ← PMF.bind_pure_comp]
    rfl
  have h2 : (realForgetfulDetRun iv D).map pred =
      (PMF.uniformOfFintype Key).bind fun k ↦
        (((OracleComp.interpret forgetfulAnswer (compileReal iv k D [])).run []).map Prod.fst).bind
          fun r ↦ PMF.pure (pred r) := by
    simp only [realForgetfulDetRun, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun k ↦ ?_)
    rw [← PMF.bind_pure_comp]
    rfl
  have hadv :
      (Game.advantage ((realDetRun iv D).map pred)
        ((realForgetfulDetRun iv D).map pred) : ℝ) ≤
      (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
    rw [h1, h2]
    refine Game.advantage_bind_le _ _ _ fun k ↦ ?_
    rw [Game.coe_advantage, div_eq_mul_inv]
    have hsw := abs_sub_uniformPerm_forgetful_le (isQueryBounded_compileReal iv k hcost [])
      (fun r ↦ PMF.pure (pred r)) true
    rw [card_state, Nat.cast_pow, Nat.cast_ofNat] at hsw
    simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, monad_bind_eq_bind] using hsw
  simpa only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hadv

/-- Bidirectional switching bound between `idealDetRun` and `idealForgetfulDetRun` for any boolean
post-processing predicate `pred`. -/
theorem abs_sub_idealDet_idealForgetful_le {α : Type}
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q)
    (pred : α × List EncLogEntry → Bool) :
    |(((idealDetRun D).map pred) true).toReal -
      (((idealForgetfulDetRun D).map pred) true).toReal| ≤
      (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
  have h1 : (idealDetRun D).map pred =
      (idealCoinLaw D).bind fun ω ↦
        ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq)) (fixIdealCoins D [] ω)).bind
            fun r ↦ PMF.pure (pred r) := by
    simp only [idealDetRun]
    have hcomm :
        (PMF.uniformOfFintype (Equiv.Perm State)).bind (fun π ↦
            OracleComp.runWith (idealAEADOracle π) D []) =
        (idealCoinLaw D).bind fun ω ↦
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            OracleComp.interpret (fun pq ↦ PMF.pure (evalPerm π pq)) (fixIdealCoins D [] ω) := by
      simp_rw [← idealCoinLaw_bind_evalPerm]
      exact PMF.bind_comm _ _ _
    rw [hcomm, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ω ↦ ?_)
    rw [← PMF.bind_pure_comp]
    rfl
  have h2 : (idealForgetfulDetRun D).map pred =
      (idealCoinLaw D).bind fun ω ↦
        (((OracleComp.interpret forgetfulAnswer (fixIdealCoins D [] ω)).run []).map Prod.fst).bind
          fun r ↦ PMF.pure (pred r) := by
    simp only [idealForgetfulDetRun, ← idealCoinLaw_bind_forgetful D [] [], PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ω ↦ ?_)
    rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_map]
    rfl
  have hadv :
      (Game.advantage ((idealDetRun D).map pred)
        ((idealForgetfulDetRun D).map pred) : ℝ) ≤
      (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
    rw [h1, h2]
    refine Game.advantage_bind_le _ _ _ fun ω ↦ ?_
    rw [Game.coe_advantage, div_eq_mul_inv]
    have hsw := abs_sub_uniformPerm_forgetful_le (isQueryBounded_fixIdealCoins hcost [] ω)
      (fun r ↦ PMF.pure (pred r)) true
    rw [card_state, Nat.cast_pow, Nat.cast_ofNat] at hsw
    simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, monad_bind_eq_bind] using hsw
  simpa only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hadv

/-! ### Generic sub-probability bad-event coupling inequalities -/

/-- One-sided sub-probability coupling bound: if for every predicate `Q` on `β`,
`J {r | Q (f r) ∧ ¬ bad r} ≤ μ {y | Q y}`, then
`μ {y | P y} ≤ J {r | P (f r) ∧ ¬ bad r} + J {r | bad r}`. -/
theorem toOuterMeasure_le_good_add_bad {α β : Type*} (μ : PMF β) (J : PMF α) (f : α → β)
    (bad : α → Prop)
    (hgood : ∀ Q : β → Prop,
      J.toOuterMeasure {r | Q (f r) ∧ ¬ bad r} ≤ μ.toOuterMeasure {y | Q y})
    (P : β → Prop) :
    μ.toOuterMeasure {y | P y} ≤
      J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | bad r} := by
  classical
  have hμ_sum : μ.toOuterMeasure {y | P y} + μ.toOuterMeasure {y | ¬ P y} = 1 :=
    toOuterMeasure_add_compl_ennreal μ {y | P y}
  have hJ_sum :
      J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} +
        J.toOuterMeasure {r | bad r} = 1 := by
    have hsplit :
        J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} =
          J.toOuterMeasure ({r | bad r}ᶜ) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      refine tsum_congr fun r ↦ ?_
      by_cases hb : bad r <;> by_cases hp : P (f r) <;> simp [hb, hp]
    rw [hsplit, add_comm, toOuterMeasure_add_compl_ennreal J {r | bad r}]
  have hneg := hgood (fun y ↦ ¬ P y)
  have hle :
      μ.toOuterMeasure {y | P y} + J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} ≤
        (J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | bad r}) +
          J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} := by
    calc
      μ.toOuterMeasure {y | P y} + J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r}
        ≤ μ.toOuterMeasure {y | P y} + μ.toOuterMeasure {y | ¬ P y} := add_le_add le_rfl hneg
      _ = 1 := hμ_sum
      _ = J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} +
            J.toOuterMeasure {r | bad r} := hJ_sum.symm
      _ = (J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | bad r}) +
            J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} := by ring
  have hfin : J.toOuterMeasure {r | ¬ P (f r) ∧ ¬ bad r} ≠ ⊤ :=
    toOuterMeasure_ne_top _ _
  exact (ENNReal.add_le_add_iff_right hfin).mp hle

/-- Two-sided total-variation coupling bound: if `J.map f = ν` and
`∀ Q, J {r | Q (f r) ∧ ¬ bad r} ≤ μ {y | Q y}`, then
`|μ(P) - ν(P)| ≤ J(bad)` over `ℝ`. -/
theorem abs_sub_toOuterMeasure_le_of_good_coupling {α β : Type*} (μ ν : PMF β) (J : PMF α)
    (f : α → β) (bad : α → Prop) (hν : J.map f = ν)
    (hgood : ∀ Q : β → Prop,
      J.toOuterMeasure {r | Q (f r) ∧ ¬ bad r} ≤ μ.toOuterMeasure {y | Q y})
    (P : β → Prop) :
    |(μ.toOuterMeasure {y | P y}).toReal - (ν.toOuterMeasure {y | P y}).toReal| ≤
      (J.toOuterMeasure {r | bad r}).toReal := by
  have hν_eq : ν.toOuterMeasure {y | P y} = J.toOuterMeasure {r | P (f r)} := by
    rw [← hν, PMF.toOuterMeasure_map_apply]
    rfl
  have hsub1 : J.toOuterMeasure {r | P (f r)} ≤
      μ.toOuterMeasure {y | P y} + J.toOuterMeasure {r | bad r} := by
    have hcov : {r : α | P (f r)} ⊆ {r : α | P (f r) ∧ ¬ bad r} ∪ {r : α | bad r} := by
      intro r hr
      by_cases hb : bad r
      · exact Or.inr hb
      · exact Or.inl ⟨hr, hb⟩
    calc
      J.toOuterMeasure {r | P (f r)}
        ≤ J.toOuterMeasure ({r | P (f r) ∧ ¬ bad r} ∪ {r | bad r}) :=
          MeasureTheory.measure_mono hcov
      _ ≤ J.toOuterMeasure {r | P (f r) ∧ ¬ bad r} + J.toOuterMeasure {r | bad r} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ μ.toOuterMeasure {y | P y} + J.toOuterMeasure {r | bad r} :=
          add_le_add (hgood P) le_rfl
  have hsub2 : μ.toOuterMeasure {y | P y} ≤
      J.toOuterMeasure {r | P (f r)} + J.toOuterMeasure {r | bad r} :=
    (toOuterMeasure_le_good_add_bad μ J f bad hgood P).trans
      (add_le_add (MeasureTheory.measure_mono fun _ h ↦ h.1) le_rfl)
  have hfin_μ : μ.toOuterMeasure {y | P y} ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hfin_ν : ν.toOuterMeasure {y | P y} ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hfin_b : J.toOuterMeasure {r | bad r} ≠ ⊤ := toOuterMeasure_ne_top _ _
  rw [← hν_eq] at hsub1 hsub2
  have hr1 : (ν.toOuterMeasure {y | P y}).toReal ≤
      (μ.toOuterMeasure {y | P y}).toReal + (J.toOuterMeasure {r | bad r}).toReal := by
    rw [← ENNReal.toReal_add hfin_μ hfin_b]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_μ, hfin_b⟩) hsub1
  have hr2 : (μ.toOuterMeasure {y | P y}).toReal ≤
      (ν.toOuterMeasure {y | P y}).toReal + (J.toOuterMeasure {r | bad r}).toReal := by
    rw [← ENNReal.toReal_add hfin_ν hfin_b]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_ν, hfin_b⟩) hsub2
  rw [abs_le]
  constructor <;> linarith

end Papers.arxiv_2602_17900
