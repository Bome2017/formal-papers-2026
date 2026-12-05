module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00069.QuantumPrivacy
public import Papers.arxiv_2602_00069.SecretSharing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trusted-Repeater Relay Protocol, Adaptive Quantum Adversaries, and Game Hop 1

Formalization of the trusted-repeater network topology (Section 2.3), the multipath relaying
protocol (`alg:protocol`, `main.tex:789-822`), adaptive adversaries with quantum side information,
the formal relay security games `Ind-Relay` (`alg:ind-relay`, `main.tex:1358-1399`) and
`Forge-Relay` (`fig:int-relay`, `main.tex:1573-1616`), and the QKD-to-uniform Game Hop 1
(`eq:ind-sss-g1` and `eq:int-hop1`) of Robertson, Schaffner, and Verschoor, *Integrity from
Algebraic Manipulation Detection in Trusted-Repeater QKD Networks* (`arXiv:2602.00069`).

## Main definitions

* `Papers.arxiv_2602_00069.EdgeIdx`, `Papers.arxiv_2602_00069.NodeIdx`: edges and intermediate
  relay nodes of `n` disjoint paths where path `i` has `relays i` intermediate nodes and
  `relays i + 1` edges (`1 ≤ relays i + 1 ≤ ℓ`).
* `Papers.arxiv_2602_00069.aliceEncrypt`, `Papers.arxiv_2602_00069.relayStep`,
  `Papers.arxiv_2602_00069.bobDecrypt`, `Papers.arxiv_2602_00069.honestPathCiphertext`:
  the multipath relay protocol of `alg:protocol`.
* `Papers.arxiv_2602_00069.RelayQuery`, `Papers.arxiv_2602_00069.relayResp`,
  `Papers.arxiv_2602_00069.RelayState`, `Papers.arxiv_2602_00069.relayStepFn`:
  the `Relay` and `R.Corrupt` oracles of `alg:ind-relay` and `fig:int-relay`.
* `Papers.arxiv_2602_00069.QuantumOracleAdv`: computationally unbounded adaptive adversary
  holding a quantum side-information register `ℂ^ι` and interleaving arbitrary quantum instruments
  with classical oracle queries.
* `Papers.arxiv_2602_00069.indRelayWinProb`, `Papers.arxiv_2602_00069.indRelayGameUniform`,
  `Papers.arxiv_2602_00069.forgeRelayWinProb`, `Papers.arxiv_2602_00069.forgeRelayGameUniform`:
  winning probabilities of `Ind-Relay` and `Forge-Relay` under QKD keys with quantum side
  information and in the ideal uniform-key games `G₁` and `G₂`.

## Main results

* `Papers.arxiv_2602_00069.protocol_correct`: honest execution of `alg:protocol` recovers `s`.
* `Papers.arxiv_2602_00069.winEffect_trace_re_eq_classical`: exact equivalence between an
  adaptive quantum adversary running on an independent quantum state `σ` and its compiled
  classical `OracleComp` adversary.
* `Papers.arxiv_2602_00069.indRelay_hop1_le`, `Papers.arxiv_2602_00069.forgeRelay_hop1_le`:
  Game Hop 1 bounds (`eq:ind-sss-g1` and `eq:int-hop1`) replacing QKD keys + quantum side
  information by independent uniform keys with error at most `traceDistance (cqStateXE p ρ)
  (ρ_U ⊗ ρ_E)`.
-/

public section

namespace Papers.arxiv_2602_00069

open Matrix Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal Kronecker MatrixOrder ComplexOrder

/-! ### Trusted-Repeater Network Topology and Honest Protocol (`alg:protocol`) -/

section NetworkTopology

/-- Edge index `(i, k)` in a network of `n` disjoint paths where path `i` has `relays i`
intermediate repeater nodes and `relays i + 1` edges (`main.tex:617-620`). -/
abbrev EdgeIdx {n : ℕ} (relays : Fin n → ℕ) : Type :=
  Σ i : Fin n, Fin (relays i + 1)

/-- Intermediate relay node index `(i, m)` on path `i`, sitting between edge `m.castSucc`
(incoming) and edge `m.succ` (outgoing). -/
abbrev NodeIdx {n : ℕ} (relays : Fin n → ℕ) : Type :=
  Σ i : Fin n, Fin (relays i)

/-- The total number of edges (QKD links) in a network of `n` paths each of length at most `ℓ`
is at most `n * ℓ`. -/
theorem card_edgeIdx_le {n ℓ : ℕ} (relays : Fin n → ℕ) (hlen : ∀ i : Fin n, relays i + 1 ≤ ℓ) :
    Fintype.card (EdgeIdx relays) ≤ n * ℓ := by
  calc
    Fintype.card (EdgeIdx relays) = ∑ i : Fin n, (relays i + 1) := by
      simp [EdgeIdx]
    _ ≤ ∑ _i : Fin n, ℓ := Finset.sum_le_sum fun i _ ↦ hlen i
    _ = n * ℓ := by simp

/-- A network with zero paths has zero QKD links. -/
theorem card_edgeIdx_zero (relays : Fin 0 → ℕ) : Fintype.card (EdgeIdx relays) = 0 := by
  simp [EdgeIdx]

/-- The number of edges equals the number of paths plus the number of intermediate relay nodes. -/
theorem card_edgeIdx_eq_add_card_nodeIdx {n : ℕ} (relays : Fin n → ℕ) :
    Fintype.card (EdgeIdx relays) = n + Fintype.card (NodeIdx relays) := by
  simp [EdgeIdx, NodeIdx, Finset.sum_add_distrib]
  omega

variable {n : ℕ} {relays : Fin n → ℕ} {G : Type*}

/-- Alice's initial OTP encryption along the first edge of every path (`alg:protocol:795-799`):
`c_{i, 1} = S_i + q_{i, 1}`. -/
@[expose] def aliceEncrypt [Add G] (vec : Fin n → G) (q : EdgeIdx relays → G) : Fin n → G :=
  fun i ↦ vec i + q ⟨i, 0⟩

/-- Honest re-encryption at intermediate relay node `(i, m)` (`alg:protocol:803-809`):
`c_{i, m+1} = c'_{i, m} - q_{i, m} + q_{i, m+1}`. -/
@[expose] def relayStep [AddCommGroup G] (q : EdgeIdx relays → G) (i : Fin n)
    (m : Fin (relays i)) (cIn : G) : G :=
  cIn - q ⟨i, m.castSucc⟩ + q ⟨i, m.succ⟩

/-- Honest sequential ciphertext forwarding along path `i` up to edge `k` (`alg:protocol`). -/
@[expose] def honestPathCiphertext [AddCommGroup G] (q : EdgeIdx relays → G)
    (vec : Fin n → G) (i : Fin n) : (k : Fin (relays i + 1)) → G
  | ⟨0, _⟩ => aliceEncrypt vec q i
  | ⟨m + 1, hm⟩ =>
    relayStep q i ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      (honestPathCiphertext q vec i ⟨m, Nat.lt_of_succ_lt hm⟩)

/-- Honest forwarding along path `i` delivers `S_i + q_{i, k}` on edge `k`. -/
theorem honestPathCiphertext_eq [AddCommGroup G] (q : EdgeIdx relays → G)
    (vec : Fin n → G) (i : Fin n) (k : Fin (relays i + 1)) :
    honestPathCiphertext q vec i k = vec i + q ⟨i, k⟩ := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp only [honestPathCiphertext, aliceEncrypt]; rfl
  | succ m ih =>
    simp only [honestPathCiphertext, relayStep, ih (Nat.lt_of_succ_lt hk)]
    change vec i + q ⟨i, ⟨m, _⟩⟩ - q ⟨i, ⟨m, _⟩⟩ + q ⟨i, ⟨m + 1, hk⟩⟩ = _
    abel

/-- Bob's final decryption on every path (`alg:protocol:811-817`):
`S'_i = c'_{i, ℓ_i} - q_{i, ℓ_i}` (with `⊥ - q = ⊥`). -/
@[expose] def bobDecrypt [Sub G] (q : EdgeIdx relays → G)
    (cFinal : Fin n → Option G) : Fin n → Option G :=
  fun i ↦ optSub (cFinal i) (some (q ⟨i, Fin.last (relays i)⟩))

/-- Coordinate evaluation of Bob's final decryption. -/
theorem bobDecrypt_apply [Sub G] (q : EdgeIdx relays → G)
    (cFinal : Fin n → Option G) (i : Fin n) :
    bobDecrypt q cFinal i = optSub (cFinal i) (some (q ⟨i, Fin.last (relays i)⟩)) := by
  rfl

/-- **Correctness of the multipath relay protocol** (`alg:protocol`, `main.tex:789-822`):
when no adversary tampers with messages, Bob decrypts exact shares `S'_i = S_i` and recovers `s`
whenever `Finset.univ` is qualified. -/
theorem protocol_correct {S : Type*} [AddCommGroup G]
    (sss : SecretSharingScheme n S G) (huniv : sss.access.authorized Finset.univ)
    (q : EdgeIdx relays → G) (s : S) {vec : Fin n → G} (hvec : vec ∈ (sss.share s).support) :
    sss.recover (bobDecrypt q fun i ↦
      some (honestPathCiphertext q vec i (Fin.last (relays i)))) = some s := by
  have hdec : bobDecrypt q (fun i ↦ some (honestPathCiphertext q vec i (Fin.last (relays i)))) =
      fun i ↦ if i ∈ (Finset.univ : Finset (Fin n)) then some (vec i) else none := by
    funext i
    simp only [bobDecrypt, honestPathCiphertext_eq, optSub_some_some, add_sub_cancel_right,
      Finset.mem_univ, ↓reduceIte]
  rw [hdec]
  exact sss.correct Finset.univ huniv s vec hvec

end NetworkTopology

/-! ### Key-Difference Coordinates and Path Telescoping -/

section KeyDiff

variable {n : ℕ} {relays : Fin n → ℕ} {G : Type*} [AddCommGroup G]

/-- Recursive prefix sum reconstructing key `q_{i, k}` from edge-wise key differences `d`. -/
private def keyFromDiffAux (d : EdgeIdx relays → G) (i : Fin n) :
    (k : ℕ) → k < relays i + 1 → G
  | 0, hk => d ⟨i, ⟨0, hk⟩⟩
  | m + 1, hm => keyFromDiffAux d i m (Nat.lt_of_succ_lt hm) + d ⟨i, ⟨m + 1, hm⟩⟩

/-- Reconstruct edge key vector `q` from edge-wise key differences `d`:
`q_{i, 0} = d_{i, 0}` and `q_{i, m+1} = q_{i, m} + d_{i, m+1}`. -/
def keyFromDiff (d : EdgeIdx relays → G) : EdgeIdx relays → G :=
  fun ⟨i, k⟩ ↦ keyFromDiffAux d i k.val k.isLt

/-- Edge-wise key differences `d` associated with key vector `q`:
`d_{i, 0} = q_{i, 0}` and `d_{i, m+1} = q_{i, m+1} - q_{i, m}`. -/
def keyDiff (q : EdgeIdx relays → G) : EdgeIdx relays → G
  | ⟨i, ⟨0, hk⟩⟩ => q ⟨i, ⟨0, hk⟩⟩
  | ⟨i, ⟨m + 1, hm⟩⟩ => q ⟨i, ⟨m + 1, hm⟩⟩ - q ⟨i, ⟨m, Nat.lt_of_succ_lt hm⟩⟩

theorem keyDiff_keyFromDiff (d : EdgeIdx relays → G) :
    keyDiff (keyFromDiff d) = d := by
  funext ⟨i, ⟨k, hk⟩⟩
  cases k with
  | zero => rfl
  | succ m =>
    change (keyFromDiffAux d i m (Nat.lt_of_succ_lt hk) + d ⟨i, ⟨m + 1, hk⟩⟩) -
      keyFromDiffAux d i m (Nat.lt_of_succ_lt hk) = d ⟨i, ⟨m + 1, hk⟩⟩
    abel

private theorem keyFromDiffAux_keyDiff (q : EdgeIdx relays → G) (i : Fin n) :
    ∀ (k : ℕ) (hk : k < relays i + 1), keyFromDiffAux (keyDiff q) i k hk = q ⟨i, ⟨k, hk⟩⟩
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [keyFromDiffAux, keyFromDiffAux_keyDiff q i m (Nat.lt_of_succ_lt hm)]
    change q ⟨i, ⟨m, Nat.lt_of_succ_lt hm⟩⟩ +
      (q ⟨i, ⟨m + 1, hm⟩⟩ - q ⟨i, ⟨m, Nat.lt_of_succ_lt hm⟩⟩) = q ⟨i, ⟨m + 1, hm⟩⟩
    abel

theorem keyFromDiff_keyDiff (q : EdgeIdx relays → G) :
    keyFromDiff (keyDiff q) = q := by
  funext ⟨i, ⟨k, hk⟩⟩
  exact keyFromDiffAux_keyDiff q i k hk

/-- Bijection between key vectors `q` and edge-wise key difference vectors `d`. -/
def keyDiffEquiv : (EdgeIdx relays → G) ≃ (EdgeIdx relays → G) where
  toFun := keyDiff
  invFun := keyFromDiff
  left_inv := keyFromDiff_keyDiff
  right_inv := keyDiff_keyFromDiff

theorem keyDiffEquiv_symm_apply (d : EdgeIdx relays → G) :
    (keyDiffEquiv (relays := relays) (G := G)).symm d = keyFromDiff d := by
  rfl

theorem aliceEncrypt_keyFromDiff (vec : Fin n → G) (d : EdgeIdx relays → G) (i : Fin n) :
    aliceEncrypt vec (keyFromDiff d) i = vec i + d ⟨i, 0⟩ := by
  rfl

theorem relayStep_keyFromDiff (d : EdgeIdx relays → G) (i : Fin n)
    (m : Fin (relays i)) (cIn : G) :
    relayStep (keyFromDiff d) i m cIn = cIn + d ⟨i, m.succ⟩ := by
  rcases m with ⟨m, hm⟩
  change cIn - keyFromDiffAux d i m (Nat.lt_succ_of_lt hm) +
    (keyFromDiffAux d i m (Nat.lt_succ_of_lt hm) + d ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩) =
    cIn + d ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩
  abel

private theorem keyFromDiffAux_congr {d₁ d₂ : EdgeIdx relays → G} {i : Fin n}
    (h : ∀ k : Fin (relays i + 1), d₁ ⟨i, k⟩ = d₂ ⟨i, k⟩) :
    ∀ (k : ℕ) (hk : k < relays i + 1), keyFromDiffAux d₁ i k hk = keyFromDiffAux d₂ i k hk
  | 0, hk => h ⟨0, hk⟩
  | m + 1, hm => by
    simp only [keyFromDiffAux, keyFromDiffAux_congr h m (Nat.lt_of_succ_lt hm), h ⟨m + 1, hm⟩]

theorem keyFromDiff_congr_path {d₁ d₂ : EdgeIdx relays → G} {i : Fin n}
    (h : ∀ k : Fin (relays i + 1), d₁ ⟨i, k⟩ = d₂ ⟨i, k⟩) (k : Fin (relays i + 1)) :
    keyFromDiff d₁ ⟨i, k⟩ = keyFromDiff d₂ ⟨i, k⟩ :=
  keyFromDiffAux_congr h k.val k.isLt

private theorem keyFromDiffAux_eq_sum (d : EdgeIdx relays → G) (i : Fin n) :
    ∀ (r : ℕ) (hr : r ≤ relays i),
      keyFromDiffAux d i r (Nat.lt_succ_of_le hr) =
        d ⟨i, 0⟩ + ∑ m : Fin r, d ⟨i, ⟨m.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le m.isLt hr)⟩⟩
  | 0, _ => by simp [keyFromDiffAux]
  | r + 1, hr => by
    rw [keyFromDiffAux, keyFromDiffAux_eq_sum d i r (Nat.le_of_succ_le hr),
      Fin.sum_univ_castSucc, add_assoc]
    rfl

/-- Explicit sum representation of the final key on path `i`:
`q_{i, ℓ_i} = d_{i, 0} + ∑_{m} d_{i, m+1}`. -/
theorem keyFromDiff_last (d : EdgeIdx relays → G) (i : Fin n) :
    keyFromDiff d ⟨i, Fin.last (relays i)⟩ =
      d ⟨i, 0⟩ + ∑ m : Fin (relays i), d ⟨i, m.succ⟩ := by
  exact keyFromDiffAux_eq_sum d i (relays i) le_rfl

/-- **Telescoping identity (`main.tex:1717-1728`)**: on a fully relayed uncorrupted path `i` where
`d_{i, 0} = cInit i - S_i` and `d_{i, m+1} = cOut_{i, m} - cIn_{i, m}`, Bob's decrypted share
`cLast - q_{i, ℓ_i}` equals `S_i + (cLast - cInit i + ∑_m (cIn_{i, m} - cOut_{i, m}))`. -/
theorem telescoping_path_shift (d : EdgeIdx relays → G) (i : Fin n)
    (vec_i cInit_i cLast : G) (cIn_i cOut_i : Fin (relays i) → G)
    (hd0 : d ⟨i, 0⟩ = cInit_i - vec_i)
    (hdm : ∀ m : Fin (relays i), d ⟨i, m.succ⟩ = cOut_i m - cIn_i m) :
    cLast - keyFromDiff d ⟨i, Fin.last (relays i)⟩ =
      vec_i + ((cLast - cInit_i) + ∑ m : Fin (relays i), (cIn_i m - cOut_i m)) := by
  rw [keyFromDiff_last, hd0]
  have hsum : (∑ m : Fin (relays i), d ⟨i, m.succ⟩) =
      - ∑ m : Fin (relays i), (cIn_i m - cOut_i m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hdm m, neg_sub]
  rw [hsum]
  abel

end KeyDiff

/-! ### Relay Oracle Interface (`Relay` and `R.Corrupt`) -/

/-- Oracle queries available to an adversary in `Ind-Relay` (`alg:ind-relay`) and `Forge-Relay`
(`fig:int-relay`). -/
inductive RelayQuery {n : ℕ} (relays : Fin n → ℕ) (G : Type) : Type where
  /-- `Relay(i, j, c'_{i, j-1})`: ask intermediate node `(i, m)` to re-encrypt `cIn`. -/
  | relay (i : Fin n) (m : Fin (relays i)) (cIn : G)
  /-- `R.Corrupt(i, j)`: corrupt intermediate node `(i, m)` to learn `(q_{i, j-1}, q_{i, j})`. -/
  | corrupt (i : Fin n) (m : Fin (relays i))

/-- Response type of each `RelayQuery` (`Option G` for `Relay`, `Option (G × G)` for
`R.Corrupt`, where `none` models `⊥`). -/
abbrev relayResp {n : ℕ} (relays : Fin n → ℕ) (G : Type) :
    OracleSpec.{0, 0} (RelayQuery relays G)
  | .relay _ _ _ => Option G
  | .corrupt _ _ => Option (G × G)

/-- Private game state of `Ind-Relay` and `Forge-Relay`: the set `R` of nodes that have already
relayed (and deleted their keys) and the set `T` of corrupted paths (`alg:ind-relay:1381-1397`,
`fig:int-relay:1599-1614`). -/
@[ext]
structure RelayState {n : ℕ} (relays : Fin n → ℕ) : Type where
  /-- Set `R` of intermediate relay nodes that have already relayed. -/
  relayed : Finset (NodeIdx relays)
  /-- Set `T` of paths on which at least one un-relayed node was corrupted. -/
  corrupted : Finset (Fin n)

/-- Initial empty relay game state (`R = ∅, T = ∅`). -/
@[expose] def RelayState.empty {n : ℕ} (relays : Fin n → ℕ) : RelayState relays :=
  ⟨∅, ∅⟩

/-- Characterization of `RelayState.empty`. -/
theorem RelayState.empty_eq {n : ℕ} (relays : Fin n → ℕ) :
    RelayState.empty relays = ⟨∅, ∅⟩ := by
  rfl

/-- Deterministic state update of `RelayState` on a query (independent of the QKD keys `q` and
ciphertexts). -/
@[expose] def relayNextState {n : ℕ} {relays : Fin n → ℕ} {G : Type}
    (qry : RelayQuery relays G) (st : RelayState relays) : RelayState relays :=
  match qry with
  | .relay i m _ => ⟨insert ⟨i, m⟩ st.relayed, st.corrupted⟩
  | .corrupt i m =>
    if ⟨i, m⟩ ∈ st.relayed then st else ⟨st.relayed, insert i st.corrupted⟩

/-- Deterministic transition `(response, nextState)` of the `Relay` / `R.Corrupt` oracles given
key vector `q` (`alg:ind-relay:1380-1397`, `fig:int-relay:1598-1614`). -/
@[expose] def relayStepFn {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (qry : RelayQuery relays G) (st : RelayState relays) :
    relayResp relays G qry × RelayState relays :=
  match qry with
  | .relay i m cIn =>
    if ⟨i, m⟩ ∈ st.relayed then
      (none, st)
    else
      (some (relayStep q i m cIn), ⟨insert ⟨i, m⟩ st.relayed, st.corrupted⟩)
  | .corrupt i m =>
    if ⟨i, m⟩ ∈ st.relayed then
      (none, st)
    else
      (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), ⟨st.relayed, insert i st.corrupted⟩)

/-- Evaluation of `relayStepFn` on a `Relay` query. -/
theorem relayStepFn_relay {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (i : Fin n) (m : Fin (relays i)) (cIn : G)
    (st : RelayState relays) :
    relayStepFn q (.relay i m cIn) st =
      if ⟨i, m⟩ ∈ st.relayed then (none, st)
      else (some (relayStep q i m cIn), ⟨insert ⟨i, m⟩ st.relayed, st.corrupted⟩) := by
  rfl

/-- Evaluation of `relayStepFn` on an `R.Corrupt` query. -/
theorem relayStepFn_corrupt {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (i : Fin n) (m : Fin (relays i)) (st : RelayState relays) :
    relayStepFn q (.corrupt i m) st =
      if ⟨i, m⟩ ∈ st.relayed then (none, st)
      else (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), ⟨st.relayed, insert i st.corrupted⟩) := by
  rfl

/-- The next state of `relayStepFn` always equals `relayNextState` (independent of `q`). -/
theorem relayStepFn_snd {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (qry : RelayQuery relays G) (st : RelayState relays) :
    (relayStepFn q qry st).2 = relayNextState qry st := by
  cases qry with
  | relay i m cIn =>
    dsimp only [relayStepFn, relayNextState]
    by_cases h : (⟨i, m⟩ : NodeIdx relays) ∈ st.relayed
    · simp only [h, ↓reduceIte, Finset.insert_eq_of_mem h]
    · simp only [h, ↓reduceIte]
  | corrupt i m =>
    dsimp only [relayStepFn, relayNextState]
    by_cases h : (⟨i, m⟩ : NodeIdx relays) ∈ st.relayed <;> simp [h]

/-- Stateful PMF handler for the `Relay` / `R.Corrupt` oracles given key vector `q`. -/
noncomputable def relayOracle {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (qry : RelayQuery relays G) :
    StateT (RelayState relays) PMF (relayResp relays G qry) :=
  fun st ↦ PMF.pure (relayStepFn q qry st)

/-- Evaluation of `relayOracle` on a state `st`. -/
theorem relayOracle_apply {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (q : EdgeIdx relays → G) (qry : RelayQuery relays G) (st : RelayState relays) :
    relayOracle q qry st = PMF.pure (relayStepFn q qry st) := by rfl

/-! ### Adaptive Adversaries with Quantum Side Information (`QuantumOracleAdv`) -/

/-- A computationally unbounded adaptive adversary interacting with a classical oracle `spec` while
holding a quantum side-information register `ℂ^ι`: at each step it may halt (`pure`), issue an
oracle query (`query`), or apply an arbitrary finite-outcome quantum instrument `{K_y}` satisfying
`∑_y K_yᴴ K_y = 1` (`instrument`), branching adaptively on the classical outcome `y`. Note that
classical finite `PMF` sampling is included as the special case `K_y = √(p y) • 1`. -/
inductive QuantumOracleAdv {Q : Type} (spec : OracleSpec.{0, 0} Q)
    (ι : Type) [Fintype ι] [DecidableEq ι] (α : Type) : Type where
  /-- Halt and output classical value `a : α`. -/
  | pure (a : α)
  /-- Issue classical oracle query `q : Q` and branch on the reply. -/
  | query (q : Q) (k : spec q → QuantumOracleAdv spec ι α)
  /-- Apply a quantum instrument `{K_y}_{y : Fin m}` with `∑_y K_yᴴ K_y = 1` to the quantum
  side-information register and branch on outcome `y : Fin m`. -/
  | instrument (m : ℕ) (K : Fin m → Matrix ι ι ℂ)
      (hK : ∑ y : Fin m, (K y)ᴴ * K y = 1)
      (k : Fin m → QuantumOracleAdv spec ι α)

namespace QuantumOracleAdv

variable {Q : Type} {spec : OracleSpec.{0, 0} Q} {ι : Type} [Fintype ι] [DecidableEq ι]
  {State α : Type}

/-- Backward-propagated quantum winning effect operator `0 ≤ E ≤ 1` on the adversary's initial
quantum register `ℂ^ι` for a deterministic stateful classical oracle `step` and Boolean winning
predicate `win`. -/
noncomputable def winEffect (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) (st : State) :
    QuantumOracleAdv spec ι α → Matrix ι ι ℂ
  | .pure a => if win (a, st) then 1 else 0
  | .query q k =>
    let r := step q st
    (k r.1).winEffect step win r.2
  | .instrument _ K _ k =>
    ∑ y, (K y)ᴴ * (k y).winEffect step win st * K y

/-- Evaluation of `winEffect` on a halting adversary `.pure a`. -/
@[simp] theorem winEffect_pure (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) (st : State) (a : α) :
    (QuantumOracleAdv.pure a : QuantumOracleAdv spec ι α).winEffect step win st =
      if win (a, st) then 1 else 0 := by rfl

/-- Evaluation of `winEffect` on an oracle query `.query q k`. -/
@[simp] theorem winEffect_query (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) (st : State) (q : Q)
    (k : spec q → QuantumOracleAdv spec ι α) :
    (QuantumOracleAdv.query q k : QuantumOracleAdv spec ι α).winEffect step win st =
      (k (step q st).1).winEffect step win (step q st).2 := by rfl

/-- Every `winEffect` is positive semidefinite. -/
theorem posSemidef_winEffect (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) :
    ∀ (adv : QuantumOracleAdv spec ι α) (st : State),
      (adv.winEffect step win st).PosSemidef
  | .pure a, st => by
    dsimp only [winEffect]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  | .query q k, st => posSemidef_winEffect step win (k (step q st).1) (step q st).2
  | .instrument _ K _ k, st => by
    dsimp only [winEffect]
    refine Matrix.posSemidef_sum Finset.univ fun y _ ↦ ?_
    exact (posSemidef_winEffect step win (k y) st).conjTranspose_mul_mul_same (K y)

/-- Every `winEffect` satisfies `winEffect ≤ 1`, i.e., `1 - winEffect` is positive semidefinite. -/
theorem posSemidef_one_sub_winEffect (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) :
    ∀ (adv : QuantumOracleAdv spec ι α) (st : State),
      (1 - adv.winEffect step win st).PosSemidef
  | .pure a, st => by
    dsimp only [winEffect]
    split_ifs
    · rw [sub_self]; exact Matrix.PosSemidef.zero
    · rw [sub_zero]; exact Matrix.PosSemidef.one
  | .query q k, st => posSemidef_one_sub_winEffect step win (k (step q st).1) (step q st).2
  | .instrument _ K hK k, st => by
    dsimp only [winEffect]
    have hrew : 1 - ∑ y, (K y)ᴴ * (k y).winEffect step win st * K y =
        ∑ y, (K y)ᴴ * (1 - (k y).winEffect step win st) * K y := by
      calc
        1 - ∑ y, (K y)ᴴ * (k y).winEffect step win st * K y
            = (∑ y, (K y)ᴴ * K y) - ∑ y, (K y)ᴴ * (k y).winEffect step win st * K y := by
          rw [hK]
        _ = ∑ y, ((K y)ᴴ * K y - (K y)ᴴ * (k y).winEffect step win st * K y) := by
          rw [← Finset.sum_sub_distrib]
        _ = ∑ y, (K y)ᴴ * (1 - (k y).winEffect step win st) * K y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hrew]
    refine Matrix.posSemidef_sum Finset.univ fun y _ ↦ ?_
    exact (posSemidef_one_sub_winEffect step win (k y) st).conjTranspose_mul_mul_same (K y)

/-- Real trace probability `(K_y σ K_yᴴ).trace.re` of outcome `y` when applying Kraus family `K`
to density matrix `σ`. -/
private noncomputable def krausProb {m : ℕ} (K : Fin m → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ)
    (y : Fin m) : ℝ :=
  (K y * σ * (K y)ᴴ).trace.re

omit [DecidableEq ι] in
private theorem krausProb_nonneg {m : ℕ} (K : Fin m → Matrix ι ι ℂ) {σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) (y : Fin m) : 0 ≤ krausProb K σ y :=
  (Complex.nonneg_iff.mp (hσ.posSemidef.mul_mul_conjTranspose_same (K y)).trace_nonneg).1

private theorem sum_krausProb {m : ℕ} {K : Fin m → Matrix ι ι ℂ}
    (hK : ∑ y : Fin m, (K y)ᴴ * K y = 1) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    ∑ y : Fin m, krausProb K σ y = 1 := by
  have htr : ∑ y : Fin m, (K y * σ * (K y)ᴴ).trace = 1 := by
    calc
      ∑ y : Fin m, (K y * σ * (K y)ᴴ).trace
          = ∑ y : Fin m, ((K y)ᴴ * K y * σ).trace := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ((∑ y : Fin m, (K y)ᴴ * K y) * σ).trace := by
        rw [← Matrix.trace_sum, Finset.sum_mul]
      _ = 1 := by rw [hK, Matrix.one_mul, hσ.trace_eq_one]
  have hre := congrArg Complex.re htr
  simpa only [Complex.re_sum, Complex.one_re, krausProb] using hre

/-- Born-rule outcome distribution `PMF (Fin m)` of a quantum instrument `{K_y}` on density
matrix `σ`. -/
noncomputable def krausOutcomePMF {m : ℕ} (K : Fin m → Matrix ι ι ℂ)
    (hK : ∑ y : Fin m, (K y)ᴴ * K y = 1) (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ) :
    PMF (Fin m) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (krausProb K σ y)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ krausProb_nonneg K hσ y),
      sum_krausProb hK hσ, ENNReal.ofReal_one]

/-- Normalized post-measurement density matrix `(K_y σ K_yᴴ) / p(y)` for a positive-probability
outcome `y`. -/
noncomputable def krausPostState {m : ℕ} (K : Fin m → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ)
    (y : Fin m) : Matrix ι ι ℂ :=
  (((krausProb K σ y)⁻¹ : ℝ) : ℂ) • (K y * σ * (K y)ᴴ)

omit [DecidableEq ι] in
private theorem isDensityMatrix_krausPostState {m : ℕ} (K : Fin m → Matrix ι ι ℂ)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) {y : Fin m} (hy : 0 < krausProb K σ y) :
    IsDensityMatrix (krausPostState K σ y) := by
  have hpsd := hσ.posSemidef.mul_mul_conjTranspose_same (K y)
  have him : (K y * σ * (K y)ᴴ).trace.im = 0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  have htr : (K y * σ * (K y)ᴴ).trace = (krausProb K σ y : ℂ) :=
    Complex.ext rfl him
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℂ) ≤ ((krausProb K σ y)⁻¹ : ℝ) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr hy.le)
    exact hpsd.smul hpos
  · rw [krausPostState, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hy.ne', Complex.ofReal_one]

omit [DecidableEq ι] in
private theorem kraus_branch_eq_zero_of_prob_zero {m : ℕ} (K : Fin m → Matrix ι ι ℂ)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) {y : Fin m} (hy : krausProb K σ y = 0) :
    K y * σ * (K y)ᴴ = 0 := by
  classical
  have hpsd := hσ.posSemidef.mul_mul_conjTranspose_same (K y)
  have him : (K y * σ * (K y)ᴴ).trace.im = 0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  have htr : (K y * σ * (K y)ᴴ).trace = 0 := Complex.ext hy him
  simpa only [Matrix.mul_one] using
    (hpsd.trace_mul_eq_zero_iff Matrix.PosSemidef.one).mp (by simpa only [Matrix.mul_one] using htr)

/-- Compile an adaptive quantum adversary running on an independent quantum state `σ` into an
equivalent computationally unbounded classical `ClassicalOracleAdv` by simulating each quantum
instrument using its Born-rule distribution `krausOutcomePMF`. -/
noncomputable def toClassical :
    QuantumOracleAdv spec ι α → (σ : Matrix ι ι ℂ) → IsDensityMatrix σ → ClassicalOracleAdv spec α
  | .pure a, _, _ => Pure.pure a
  | .query q k, σ, hσ => OracleComp.query (Sum.inr q) >>= fun ans ↦ toClassical (k ans) σ hσ
  | .instrument m K hK k, σ, hσ =>
    let p := krausOutcomePMF K hK σ hσ
    OracleComp.query (Sum.inl ⟨m, p⟩) >>= fun (y : Fin m) ↦
      @dite _ (0 < krausProb K σ y) (Classical.propDecidable _)
        (fun hy ↦ toClassical (k y) (krausPostState K σ y) (isDensityMatrix_krausPostState K hσ hy))
        (fun _ ↦ toClassical (k y) σ hσ)

/-- **Exact equivalence on an independent quantum state**: when a `QuantumOracleAdv` holds a
density matrix `σ` independent of the classical oracle `step`, its quantum acceptance probability
`(winEffect * σ).trace.re` equals the classical acceptance probability of `adv.toClassical σ hσ`. -/
theorem winEffect_trace_re_eq_classical (step : (q : Q) → State → spec q × State)
    (win : α × State → Bool) :
    ∀ (adv : QuantumOracleAdv spec ι α) (st : State) (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ),
      ((adv.winEffect step win st) * σ).trace.re =
        (((OracleComp.interpret
            (OracleComp.sumHandler (fun q ↦ StateT.lift (pmfHandler q))
              (fun q s ↦ PMF.pure (step q s)))
            (adv.toClassical σ hσ)).run st).map win true).toReal
  | .pure a, st, σ, hσ => by
    dsimp only [winEffect, toClassical]
    rw [OracleComp.run_interpret_pure]
    change (((if win (a, st) = true then (1 : Matrix ι ι ℂ) else 0) * σ).trace.re) =
      ((PMF.pure (a, st)).map win true).toReal
    rw [PMF.pure_map, PMF.pure_apply]
    cases hw : win (a, st) <;> simp [hσ.trace_eq_one]
  | .query q k, st, σ, hσ => by
    dsimp only [winEffect, toClassical]
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact winEffect_trace_re_eq_classical step win (k (step q st).1) (step q st).2 σ hσ
  | .instrument m K hK k, st, σ, hσ => by
    classical
    dsimp only [winEffect, toClassical]
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp only [StateT.lift, pmfHandler, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul]
    have hp : (krausOutcomePMF K hK σ hσ y).toReal = krausProb K σ y := by
      simp only [krausOutcomePMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (krausProb_nonneg K hσ y)]
    rw [hp]
    have hcyc : ((K y)ᴴ * (k y).winEffect step win st * K y * σ).trace =
        ((k y).winEffect step win st * (K y * σ * (K y)ᴴ)).trace := by
      rw [Matrix.mul_assoc ((K y)ᴴ), Matrix.mul_assoc ((K y)ᴴ), Matrix.trace_mul_comm,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (K y)]
    rw [hcyc]
    by_cases hy : 0 < krausProb K σ y
    · simp only [hy, ↓reduceDIte]
      have hscale : K y * σ * (K y)ᴴ = (krausProb K σ y : ℂ) • krausPostState K σ y := by
        rw [krausPostState, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy.ne',
          Complex.ofReal_one, one_smul]
      rw [hscale, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        winEffect_trace_re_eq_classical step win (k y) st (krausPostState K σ y)
          (isDensityMatrix_krausPostState K hσ hy)]
      rfl
    · have hzero : krausProb K σ y = 0 :=
        le_antisymm (le_of_not_gt hy) (krausProb_nonneg K hσ y)
      simp only [hy, ↓reduceDIte]
      rw [kraus_branch_eq_zero_of_prob_zero K hσ hzero, Matrix.mul_zero, Matrix.trace_zero,
        Complex.zero_re, hzero, zero_mul]

/-- Embed a classical `ClassicalOracleAdv` as a `QuantumOracleAdv` over the trivial 1-dimensional
quantum register `Unit`, using scalar Kraus operators `K_y = √(p y) • 1`. -/
noncomputable def ofClassical :
    ClassicalOracleAdv spec α → QuantumOracleAdv spec Unit α
  | .pure a => .pure a
  | .liftBind (.inl ⟨m, p⟩) k =>
    .instrument m
      (fun y ↦ (Real.sqrt (p y).toReal : ℂ) • (1 : Matrix Unit Unit ℂ))
      (by
        ext u v
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fintype.sum_unique, ↓reduceIte, mul_one,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt ENNReal.toReal_nonneg, ← Complex.ofReal_sum]
        have hsum : ∑ y : Fin m, (p y).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
        rw [hsum, Complex.ofReal_one])
      (fun y ↦ ofClassical (k y))
  | .liftBind (.inr q) k => .query q (fun ans ↦ ofClassical (k ans))

/-- Structural unqualified-adversary predicate for a `QuantumOracleAdv` against `Relay` /
`R.Corrupt`: every reachable branch maintains an unqualified corrupted path set `T`. -/
def NeverQualifies {n : ℕ} {relays : Fin n → ℕ} {G : Type}
    (access : AccessStructure (Fin n)) (st : RelayState relays) :
    QuantumOracleAdv (relayResp relays G) ι α → Prop
  | .pure _ => ¬ access.authorized st.corrupted
  | .query qry k => ∀ ans, (k ans).NeverQualifies access (relayNextState qry st)
  | .instrument _ _ _ k => ∀ y, (k y).NeverQualifies access st

/-- If a `QuantumOracleAdv` satisfies `NeverQualifies`, then every supported final state of its
compiled classical adversary `toClassical σ hσ` has an unqualified corrupted path set `T`. -/
theorem toClassical_neverQualifies {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G]
    (access : AccessStructure (Fin n)) (q : EdgeIdx relays → G) :
    ∀ (adv : QuantumOracleAdv (relayResp relays G) ι α) (st : RelayState relays)
      (_hadv : adv.NeverQualifies access st) (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ)
      (a : α) (st' : RelayState relays),
      (a, st') ∈ ((OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
          (adv.toClassical σ hσ)).run st).support →
        ¬ access.authorized st'.corrupted
  | .pure a₀, st, hadv, σ, hσ, a, st', hmem => by
    dsimp only [toClassical] at hmem
    rw [OracleComp.run_interpret_pure] at hmem
    simp only [Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    rw [hmem.2]
    exact hadv
  | .query qry k, st, hadv, σ, hσ, a, st', hmem => by
    dsimp only [toClassical] at hmem
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query] at hmem
    simp only [relayOracle, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind] at hmem
    have hnext := hadv (relayStepFn q qry st).1
    rw [← relayStepFn_snd q qry st] at hnext
    exact toClassical_neverQualifies access q (k (relayStepFn q qry st).1)
      (relayStepFn q qry st).2 hnext σ hσ a st' hmem
  | .instrument m K hK k, st, hadv, σ, hσ, a, st', hmem => by
    classical
    dsimp only [toClassical] at hmem
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query] at hmem
    simp only [StateT.lift, pmfHandler_apply, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    by_cases hpos : 0 < krausProb K σ y
    · simp only [hpos, ↓reduceDIte] at hy
      exact toClassical_neverQualifies access q (k y) st (hadv y)
        (krausPostState K σ y) (isDensityMatrix_krausPostState K hσ hpos) a st' hy
    · simp only [hpos, ↓reduceDIte] at hy
      exact toClassical_neverQualifies access q (k y) st (hadv y) σ hσ a st' hy

end QuantumOracleAdv

/-! ### Formal Relay Security Games (`Ind-Relay`, `Forge-Relay`) and Game Hop 1 -/

section RelayGames

/-- Helper: expectation of a bounded real-valued function under an arbitrary `PMF`. -/
private theorem summable_pmf_toReal_mul {α : Type*} (μ : PMF α) {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Summable fun x ↦ (μ x).toReal * f x := by
  have hsum : Summable fun x ↦ (μ x).toReal := by
    have hne : ∑' x, μ x ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
    exact ENNReal.summable_toReal hne
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x))
    (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x)) hsum

/-- Averaging a pointwise bound `|f x - g x| ≤ B` over an arbitrary `PMF μ` preserves the bound. -/
private theorem abs_tsum_pmf_sub_le {α : Type*} (μ : PMF α) {f g : α → ℝ} {B : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hdiff : ∀ x, |f x - g x| ≤ B) :
    |(∑' x, (μ x).toReal * f x) - (∑' x, (μ x).toReal * g x)| ≤ B := by
  have hsf := summable_pmf_toReal_mul μ hf0 hf1
  have hsg := summable_pmf_toReal_mul μ hg0 hg1
  have hsumμ : Summable fun x ↦ (μ x).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hdiff_s : Summable fun x ↦ (μ x).toReal * |f x - g x| := by
    have hle2 : ∀ x, |f x - g x| ≤ 2 := fun x ↦ by
      rw [abs_le]; constructor <;> linarith [hf0 x, hf1 x, hg0 x, hg1 x]
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hle2 x) ENNReal.toReal_nonneg)
      (hsumμ.mul_right 2)
  have hsub : (∑' x, (μ x).toReal * f x) - (∑' x, (μ x).toReal * g x) =
      ∑' x, (μ x).toReal * (f x - g x) := by
    rw [← hsf.tsum_sub hsg]
    refine tsum_congr fun x ↦ by ring
  rw [hsub]
  have habs_eq : ∀ x, |(μ x).toReal * (f x - g x)| = (μ x).toReal * |f x - g x| := fun x ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    |∑' x, (μ x).toReal * (f x - g x)|
        ≤ ∑' x, |(μ x).toReal * (f x - g x)| := by
      have hnorm : Summable fun x ↦ ‖(μ x).toReal * (f x - g x)‖ := by
        simpa only [Real.norm_eq_abs, habs_eq] using hdiff_s
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ = ∑' x, (μ x).toReal * |f x - g x| := tsum_congr habs_eq
    _ ≤ ∑' x, (μ x).toReal * B :=
      hdiff_s.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hdiff x) ENNReal.toReal_nonneg)
        (hsumμ.mul_right B)
    _ = B := by rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]

private theorem effect_trace_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E σ : Matrix ι ι ℂ} (hE0 : E.PosSemidef) (hE1 : (1 - E).PosSemidef)
    (hσ : IsDensityMatrix σ) :
    0 ≤ (E * σ).trace.re ∧ (E * σ).trace.re ≤ 1 := by
  have h0 : 0 ≤ (E * σ).trace.re :=
    (Complex.nonneg_iff.mp (hE0.trace_mul_nonneg hσ.posSemidef)).1
  have h1 : 0 ≤ ((1 - E) * σ).trace.re :=
    (Complex.nonneg_iff.mp (hE1.trace_mul_nonneg hσ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hσ.trace_eq_one,
    Complex.one_re] at h1
  exact ⟨h0, by linarith⟩

/-- An adversary `A = (A₀, A₁)` against `Ind-Relay` (`alg:ind-relay`, `main.tex:1358-1399`)
holding quantum side information in `ℂ^ι`. -/
structure IndRelayAdv {n : ℕ} (relays : Fin n → ℕ) (S : Type*) (G : Type)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: outputs challenge secrets `(s₀, s₁)` and internal state `stA`. -/
  chooseSecrets : PMF (S × S × StateA)
  /-- Stage `A₁`: receives initial ciphertexts `c : Fin n → G` and interacts with `Relay` and
  `R.Corrupt` using quantum side information `ℂ^ι` before outputting a guess `b' : Bool`. -/
  guess : StateA → (Fin n → G) → QuantumOracleAdv (relayResp relays G) ι Bool

/-- Classical `Ind-Relay` adversary (without external quantum side information, e.g. compiled via
`toClassical` on an independent state `ρ_E`). -/
structure ClassicalIndRelayAdv {n : ℕ} (relays : Fin n → ℕ) (S : Type*) (G : Type) where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: outputs `(s₀, s₁, stA)`. -/
  chooseSecrets : PMF (S × S × StateA)
  /-- Stage `A₁`: classical adaptive oracle adversary receiving `c : Fin n → G`. -/
  guess : StateA → (Fin n → G) → ClassicalOracleAdv (relayResp relays G) Bool

/-- Compile a quantum `IndRelayAdv` into a classical one on a fixed density matrix `σ`. -/
noncomputable def IndRelayAdv.toClassical {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [Fintype ι] [DecidableEq ι] (adv : IndRelayAdv relays S G ι)
    (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ) : ClassicalIndRelayAdv relays S G where
  StateA := adv.StateA
  chooseSecrets := adv.chooseSecrets
  guess stA c := (adv.guess stA c).toClassical σ hσ

/-- Unqualified-adversary predicate for `Ind-Relay`: on every supported `A₀` output and every
initial ciphertext vector `c`, `A₁` never corrupts a qualified set of paths. -/
@[expose] def IndRelayAdv.IsUnqualified {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [Fintype ι] [DecidableEq ι] (access : AccessStructure (Fin n))
    (adv : IndRelayAdv relays S G ι) : Prop :=
  ∀ (s₀ s₁ : S) (stA : adv.StateA), (s₀, s₁, stA) ∈ adv.chooseSecrets.support →
    ∀ c : Fin n → G, (adv.guess stA c).NeverQualifies access (RelayState.empty relays)

/-- Unqualified-adversary predicate for a classical `Ind-Relay` adversary. -/
@[expose] def ClassicalIndRelayAdv.IsUnqualified {n : ℕ} {relays : Fin n → ℕ}
    {S : Type*} {G : Type} [AddCommGroup G]
    (access : AccessStructure (Fin n)) (adv : ClassicalIndRelayAdv relays S G) : Prop :=
  ∀ (s₀ s₁ : S) (stA : adv.StateA), (s₀, s₁, stA) ∈ adv.chooseSecrets.support →
    ∀ (q : EdgeIdx relays → G) (c : Fin n → G) (b' : Bool) (st : RelayState relays),
      (b', st) ∈ ((OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
          (adv.guess stA c)).run (RelayState.empty relays)).support →
        ¬ access.authorized st.corrupted

/-- Compilation `toClassical` preserves the unqualified-adversary property. -/
theorem IndRelayAdv.toClassical_isUnqualified {n : ℕ} {relays : Fin n → ℕ} {S : Type*}
    {G ι : Type} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    {access : AccessStructure (Fin n)} {adv : IndRelayAdv relays S G ι}
    (hunq : adv.IsUnqualified access) (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ) :
    (adv.toClassical σ hσ).IsUnqualified access :=
  fun s₀ s₁ stA hmem q c b' st hsupp ↦
    QuantumOracleAdv.toClassical_neverQualifies access q (adv.guess stA c)
      (RelayState.empty relays) (hunq s₀ s₁ stA hmem c) σ hσ b' st hsupp

/-- Distribution of pre-key randomness `(b, (s₀, s₁, stA), vec)` in `Ind-Relay`. -/
private noncomputable def indRelayPreDist {n : ℕ} {S : Type*} {G StateA : Type}
    (sss : SecretSharingScheme n S G) (chooseSecrets : PMF (S × S × StateA)) :
    PMF (Bool × (S × S × StateA) × (Fin n → G)) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
    chooseSecrets.bind fun x ↦
      (sss.share (if b then x.2.1 else x.1)).map fun vec ↦ (b, x, vec)

/-- Key-indexed quantum winning effect operator for `Ind-Relay` at fixed pre-key outcome
`(b, (s₀, s₁, stA), vec)`. -/
private noncomputable def indRelayEffect {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G) (adv : IndRelayAdv relays S G ι)
    (pre : Bool × (S × S × adv.StateA) × (Fin n → G))
    (q : EdgeIdx relays → G) : Matrix ι ι ℂ :=
  (adv.guess pre.2.1.2.2 (aliceEncrypt pre.2.2 q)).winEffect
    (relayStepFn q)
    (fun ⟨b', st⟩ ↦ indWinCond sss.access pre.1 b' st.corrupted)
    (RelayState.empty relays)

/-- Winning probability `Pr[Ind-Relay(Π_r, A) = 1]` (`alg:ind-relay`, `main.tex:1358-1399`)
when QKD keys `q` and quantum side information `ρ_E^q` are given by classical-quantum state
`(pQKD, ρQKD)`. -/
noncomputable def indRelayWinProb {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G)
    (pQKD : PMF (EdgeIdx relays → G))
    (ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ)
    (adv : IndRelayAdv relays S G ι) : ℝ :=
  ∑' pre : Bool × (S × S × adv.StateA) × (Fin n → G),
    ((indRelayPreDist sss adv.chooseSecrets) pre).toReal *
      ∑ q : EdgeIdx relays → G, (pQKD q).toReal * (indRelayEffect sss adv pre q * ρQKD q).trace.re

/-- If every branch's `winEffect` vanishes for all challenge bits, internal states, ciphertexts, and
key vectors, then `indRelayWinProb = 0`. -/
theorem indRelayWinProb_eq_zero_of_winEffect_eq_zero {n : ℕ} {relays : Fin n → ℕ} {S : Type*}
    {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G)
    (pQKD : PMF (EdgeIdx relays → G))
    (ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ)
    (adv : IndRelayAdv relays S G ι)
    (hzero : ∀ (b : Bool) (stA : adv.StateA) (c : Fin n → G) (q : EdgeIdx relays → G),
      (adv.guess stA c).winEffect (relayStepFn q)
        (fun ⟨b', st⟩ ↦ indWinCond sss.access b b' st.corrupted)
        (RelayState.empty relays) = 0) :
    indRelayWinProb sss pQKD ρQKD adv = 0 := by
  classical
  unfold indRelayWinProb
  have hterm : ∀ pre : Bool × (S × S × adv.StateA) × (Fin n → G),
      ((indRelayPreDist sss adv.chooseSecrets) pre).toReal *
        (∑ q : EdgeIdx relays → G,
          (pQKD q).toReal * (indRelayEffect sss adv pre q * ρQKD q).trace.re) = 0 := fun pre ↦ by
    have hsum : (∑ q : EdgeIdx relays → G,
        (pQKD q).toReal * (indRelayEffect sss adv pre q * ρQKD q).trace.re) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have heff : indRelayEffect sss adv pre q = 0 := by
        unfold indRelayEffect
        exact hzero pre.1 pre.2.1.2.2 (aliceEncrypt pre.2.2 q) q
      rw [heff, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
    rw [hsum, mul_zero]
  simp_rw [hterm]
  exact tsum_zero

/-- Game `G₁` (`main.tex:1428-1430`): `Ind-Relay` with uniformly random keys `q ← U(G^{|E|})`
against a classical adaptive adversary `adv`. -/
noncomputable def indRelayGameUniform {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type}
    [AddCommGroup G] [Fintype G]
    (sss : SecretSharingScheme n S G) (adv : ClassicalIndRelayAdv relays S G) : Game :=
  (indRelayPreDist sss adv.chooseSecrets).bind fun pre ↦
    (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
      ((OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
          (adv.guess pre.2.1.2.2 (aliceEncrypt pre.2.2 q))).run (RelayState.empty relays)).map
        fun ⟨b', st⟩ ↦ indWinCond sss.access pre.1 b' st.corrupted

/-- Flattened `PMF.bind` characterization of `indRelayGameUniform`. -/
theorem indRelayGameUniform_eq_bind {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type}
    [AddCommGroup G] [Fintype G]
    (sss : SecretSharingScheme n S G) (adv : ClassicalIndRelayAdv relays S G) :
    indRelayGameUniform sss adv =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        adv.chooseSecrets.bind fun ⟨s₀, s₁, stA⟩ ↦
          (sss.share (if b then s₁ else s₀)).bind fun vec ↦
            (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
              ((OracleComp.interpret
                  (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
                  (adv.guess stA (aliceEncrypt vec q))).run (RelayState.empty relays)).map
                fun ⟨b', st⟩ ↦ indWinCond sss.access b b' st.corrupted := by
  unfold indRelayGameUniform indRelayPreDist
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- **Game Hop 1 for Confidentiality (`eq:ind-sss-g1`, `main.tex:1434-1436`)**:
replacing the QKD classical-quantum state `(pQKD, ρQKD)` by independent uniform keys changes the
`Ind-Relay` winning probability by at most `traceDistance (cqStateXE pQKD ρQKD) (ρ_U ⊗ ρ_E)`. -/
theorem indRelay_hop1_le {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G)
    (pQKD : PMF (EdgeIdx relays → G))
    {ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ}
    (hρ : ∀ q, IsDensityMatrix (ρQKD q))
    (adv : IndRelayAdv relays S G ι) :
    let ρE := reducedQuantumState pQKD ρQKD
    let hρE := isDensityMatrix_reducedQuantumState pQKD hρ
    |indRelayWinProb sss pQKD ρQKD adv -
        ((indRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ)| ≤
      traceDistance (cqStateXE pQKD ρQKD)
        (uniformClassicalState (EdgeIdx relays → G) ⊗ₖ ρE) := by
  classical
  intro ρE hρE
  let μ := indRelayPreDist sss adv.chooseSecrets
  let f (pre : Bool × (S × S × adv.StateA) × (Fin n → G)) : ℝ :=
    ∑ q : EdgeIdx relays → G, (pQKD q).toReal * (indRelayEffect sss adv pre q * ρQKD q).trace.re
  let g (pre : Bool × (S × S × adv.StateA) × (Fin n → G)) : ℝ :=
    ∑ q : EdgeIdx relays → G,
      (Fintype.card (EdgeIdx relays → G) : ℝ)⁻¹ * (indRelayEffect sss adv pre q * ρE).trace.re
  have hg_eq : ((indRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) =
      ∑' pre, (μ pre).toReal * g pre := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, indRelayGameUniform]
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun pre ↦ ?_
    congr 1
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun q _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    congr 1
    exact (QuantumOracleAdv.winEffect_trace_re_eq_classical (relayStepFn q)
      (fun ⟨b', st⟩ ↦ indWinCond sss.access pre.1 b' st.corrupted)
      (adv.guess pre.2.1.2.2 (aliceEncrypt pre.2.2 q)) (RelayState.empty relays) ρE hρE).symm
  rw [hg_eq]
  change |(∑' pre, (μ pre).toReal * f pre) - (∑' pre, (μ pre).toReal * g pre)| ≤ _
  refine abs_tsum_pmf_sub_le μ ?_ ?_ ?_ ?_ ?_
  · intro pre
    refine Finset.sum_nonneg fun q _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact (effect_trace_bounds
      (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) (hρ q)).1
  · intro pre
    calc
      f pre ≤ ∑ q : EdgeIdx relays → G, (pQKD q).toReal * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (effect_trace_bounds
            (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
            (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) (hρ q)).2
          ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  · intro pre
    refine Finset.sum_nonneg fun q _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact (effect_trace_bounds
      (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) hρE).1
  · intro pre
    calc
      g pre ≤ ∑ _q : EdgeIdx relays → G, (Fintype.card (EdgeIdx relays → G) : ℝ)⁻¹ * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (effect_trace_bounds
            (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
            (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) hρE).2
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by
        simp
  · intro pre
    exact abs_sum_effect_sub_le_traceDistance pQKD hρ (indRelayEffect sss adv pre)
      (fun _ ↦ QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (fun _ ↦ QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _)

/-- An adversary `A = (A₀, A₁)` against `Forge-Relay` (`fig:int-relay`, `main.tex:1573-1616`)
holding quantum side information in `ℂ^ι`. -/
structure ForgeRelayAdv {n : ℕ} (relays : Fin n → ℕ) (S : Type*) (G : Type)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: selects challenge secret `s` and internal state `stA`. -/
  chooseSecret : PMF (S × StateA)
  /-- Stage `A₁`: receives initial ciphertexts `c : Fin n → G`, interacts with `Relay` and
  `R.Corrupt` using quantum side information `ℂ^ι`, and outputs delivered final ciphertexts
  `c' : Fin n → Option G` for Bob. -/
  forge : StateA → (Fin n → G) → QuantumOracleAdv (relayResp relays G) ι (Fin n → Option G)

/-- Classical `Forge-Relay` adversary (e.g. compiled via `toClassical` on `ρ_E`). -/
structure ClassicalForgeRelayAdv {n : ℕ} (relays : Fin n → ℕ) (S : Type*) (G : Type) where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: selects `(s, stA)`. -/
  chooseSecret : PMF (S × StateA)
  /-- Stage `A₁`: classical adaptive oracle adversary receiving `c : Fin n → G` and outputting
  `c' : Fin n → Option G`. -/
  forge : StateA → (Fin n → G) → ClassicalOracleAdv (relayResp relays G) (Fin n → Option G)

/-- Compile a quantum `ForgeRelayAdv` into a classical one on a fixed density matrix `σ`. -/
noncomputable def ForgeRelayAdv.toClassical {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [Fintype ι] [DecidableEq ι] (adv : ForgeRelayAdv relays S G ι)
    (σ : Matrix ι ι ℂ) (hσ : IsDensityMatrix σ) : ClassicalForgeRelayAdv relays S G where
  StateA := adv.StateA
  chooseSecret := adv.chooseSecret
  forge stA c := (adv.forge stA c).toClassical σ hσ

/-- Distribution of pre-key randomness `((s, stA), vec)` in `Forge-Relay`. -/
private noncomputable def forgeRelayPreDist {n : ℕ} {S : Type*} {G StateA : Type}
    (sss : SecretSharingScheme n S G) (chooseSecret : PMF (S × StateA)) :
    PMF ((S × StateA) × (Fin n → G)) :=
  chooseSecret.bind fun x ↦ (sss.share x.1).map fun vec ↦ (x, vec)

/-- Key-indexed quantum winning effect operator for `Forge-Relay` at fixed pre-key outcome
`((s, stA), vec)`. -/
private noncomputable def forgeRelayEffect {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G) (adv : ForgeRelayAdv relays S G ι)
    (pre : (S × adv.StateA) × (Fin n → G))
    (q : EdgeIdx relays → G) : Matrix ι ι ℂ :=
  (adv.forge pre.1.2 (aliceEncrypt pre.2 q)).winEffect
    (relayStepFn q)
    (fun ⟨cFinal, st⟩ ↦ forgeWinCond sss pre.1.1 (bobDecrypt q cFinal) st.corrupted)
    (RelayState.empty relays)

/-- Winning probability `Pr[Forge-Relay(Π_r, A) = 1]` (`fig:int-relay`, `main.tex:1573-1616`)
under QKD classical-quantum state `(pQKD, ρQKD)`. -/
noncomputable def forgeRelayWinProb {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G)
    (pQKD : PMF (EdgeIdx relays → G))
    (ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ)
    (adv : ForgeRelayAdv relays S G ι) : ℝ :=
  ∑' pre : (S × adv.StateA) × (Fin n → G),
    ((forgeRelayPreDist sss adv.chooseSecret) pre).toReal *
      ∑ q : EdgeIdx relays → G,
        (pQKD q).toReal * (forgeRelayEffect sss adv pre q * ρQKD q).trace.re

/-- Game `G₂` (`main.tex:1637-1639`): `Forge-Relay` with uniformly random keys `q ← U(G^{|E|})`
against a classical adaptive adversary `adv`. -/
noncomputable def forgeRelayGameUniform {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type}
    [AddCommGroup G] [Fintype G]
    (sss : SecretSharingScheme n S G) (adv : ClassicalForgeRelayAdv relays S G) : Game :=
  (forgeRelayPreDist sss adv.chooseSecret).bind fun pre ↦
    (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
      ((OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
          (adv.forge pre.1.2 (aliceEncrypt pre.2 q))).run (RelayState.empty relays)).map
        fun ⟨cFinal, st⟩ ↦ forgeWinCond sss pre.1.1 (bobDecrypt q cFinal) st.corrupted

/-- Flattened `PMF.bind` characterization of `forgeRelayGameUniform`. -/
theorem forgeRelayGameUniform_eq_bind {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type}
    [AddCommGroup G] [Fintype G]
    (sss : SecretSharingScheme n S G) (adv : ClassicalForgeRelayAdv relays S G) :
    forgeRelayGameUniform sss adv =
      adv.chooseSecret.bind fun ⟨s, stA⟩ ↦
        (sss.share s).bind fun vec ↦
          (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
            ((OracleComp.interpret
                (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
                (adv.forge stA (aliceEncrypt vec q))).run (RelayState.empty relays)).map
              fun ⟨cFinal, st⟩ ↦ forgeWinCond sss s (bobDecrypt q cFinal) st.corrupted := by
  unfold forgeRelayGameUniform forgeRelayPreDist
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- **Game Hop 1 for Integrity (`eq:int-hop1`, `main.tex:1642-1644`)**:
replacing the QKD classical-quantum state `(pQKD, ρQKD)` by independent uniform keys changes the
`Forge-Relay` winning probability by at most `traceDistance (cqStateXE pQKD ρQKD) (ρ_U ⊗ ρ_E)`. -/
theorem forgeRelay_hop1_le {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    (sss : SecretSharingScheme n S G)
    (pQKD : PMF (EdgeIdx relays → G))
    {ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ}
    (hρ : ∀ q, IsDensityMatrix (ρQKD q))
    (adv : ForgeRelayAdv relays S G ι) :
    let ρE := reducedQuantumState pQKD ρQKD
    let hρE := isDensityMatrix_reducedQuantumState pQKD hρ
    |forgeRelayWinProb sss pQKD ρQKD adv -
        ((forgeRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ)| ≤
      traceDistance (cqStateXE pQKD ρQKD)
        (uniformClassicalState (EdgeIdx relays → G) ⊗ₖ ρE) := by
  classical
  intro ρE hρE
  let μ := forgeRelayPreDist sss adv.chooseSecret
  let f (pre : (S × adv.StateA) × (Fin n → G)) : ℝ :=
    ∑ q : EdgeIdx relays → G, (pQKD q).toReal * (forgeRelayEffect sss adv pre q * ρQKD q).trace.re
  let g (pre : (S × adv.StateA) × (Fin n → G)) : ℝ :=
    ∑ q : EdgeIdx relays → G,
      (Fintype.card (EdgeIdx relays → G) : ℝ)⁻¹ * (forgeRelayEffect sss adv pre q * ρE).trace.re
  have hg_eq : ((forgeRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) =
      ∑' pre, (μ pre).toReal * g pre := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, forgeRelayGameUniform]
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun pre ↦ ?_
    congr 1
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun q _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    congr 1
    exact (QuantumOracleAdv.winEffect_trace_re_eq_classical (relayStepFn q)
      (fun ⟨cFinal, st⟩ ↦ forgeWinCond sss pre.1.1 (bobDecrypt q cFinal) st.corrupted)
      (adv.forge pre.1.2 (aliceEncrypt pre.2 q)) (RelayState.empty relays) ρE hρE).symm
  rw [hg_eq]
  change |(∑' pre, (μ pre).toReal * f pre) - (∑' pre, (μ pre).toReal * g pre)| ≤ _
  refine abs_tsum_pmf_sub_le μ ?_ ?_ ?_ ?_ ?_
  · intro pre
    refine Finset.sum_nonneg fun q _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact (effect_trace_bounds
      (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) (hρ q)).1
  · intro pre
    calc
      f pre ≤ ∑ q : EdgeIdx relays → G, (pQKD q).toReal * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (effect_trace_bounds
            (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
            (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) (hρ q)).2
          ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  · intro pre
    refine Finset.sum_nonneg fun q _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact (effect_trace_bounds
      (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) hρE).1
  · intro pre
    calc
      g pre ≤ ∑ _q : EdgeIdx relays → G, (Fintype.card (EdgeIdx relays → G) : ℝ)⁻¹ * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (effect_trace_bounds
            (QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
            (QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _) hρE).2
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by
        simp
  · intro pre
    exact abs_sum_effect_sub_le_traceDistance pQKD hρ (forgeRelayEffect sss adv pre)
      (fun _ ↦ QuantumOracleAdv.posSemidef_winEffect _ _ _ _)
      (fun _ ↦ QuantumOracleAdv.posSemidef_one_sub_winEffect _ _ _ _)

end RelayGames

end Papers.arxiv_2602_00069
