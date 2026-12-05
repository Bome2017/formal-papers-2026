module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tushin Mallick, Ashish Kundu, Ramana
   Kompella, "Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions",
   arXiv:2605.21349, https://arxiv.org/abs/2605.21349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.IID
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2605_21349.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_21349.Correlation

/-!
# Multi-Fragment Key Establishment: Correctness and All-or-Nothing Secrecy (Sections 2.3, 5)

Formalizes the `(n, n)` key fragmentation, permutation shuffling, per-fragment public-key
encryption, client-side reassembly, two-party tagname-matched session agreement, and all-or-nothing
secrecy for uniformly sampled session keys from Tushin Mallick, Ashish Kundu, and Ramana Kompella,
*Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions* (`arXiv:2605.21349`,
`main.tex:308-328, 592-793, 832-838`).

## Main definitions

* `Papers.arxiv_2605_21349.splitOffsets`, `splitKey`, `splitPayloads`, `shuffleFragments`:
  QKMS key partitioning into `n` fragments of lengths `lens : Fin n → ℕ` and optional random
  permutation (`main.tex:606-618, 762-766`).
* `Papers.arxiv_2605_21349.reconstructKey`, `clientReceiveAndReconstruct`: client-side
  per-fragment decryption via `Cslib.Crypto.PKE`, completeness validation, unshuffling, and key
  reassembly (`main.tex:711-717, 771-774`).
* `Papers.arxiv_2605_21349.qkmsIssuePair`: mutual `tagname` matching at the QKMS
  (`main.tex:600-604, 762-766`).
* `Papers.arxiv_2605_21349.partialKeyGuessProb`: full-key guessing probability of an unbounded
  adversary given decrypted plaintext fragments on a subset `I ⊆ Fin n`.

## Main results

* `Papers.arxiv_2605_21349.flatten_splitPayloads`, `reconstructKey_of_perm`: exact round-trip
  reconstruction under arbitrary fragment-length partitions and arbitrary shuffle/delivery
  permutations, and rejection (`none`) whenever any fragment is missing or duplicated.
* `Papers.arxiv_2605_21349.clientReceiveAndReconstruct_correct`,
  `twoParty_session_key_agreement`: end-to-end correctness with any `Cslib.Crypto.PKE.Correct`
  encryption scheme and mutual session-key agreement between Alice and Bob upon matching tagnames.
* `Papers.arxiv_2605_21349.uniformList_map_splitPayloads`,
  `uniformList_splitPayloads_indep`: a uniformly sampled session key (`Cslib.BitString.uniformList`)
  induces mutually independent uniform fragment payloads (`Cslib.Probability.PMF.piFin`), with
  product-event probability factorization.
* `Papers.arxiv_2605_21349.partialFragments_keyGuess_prob_le`,
  `missingSingleFragment_keyGuess_prob_le`: even a quantum adversary that decrypts all fragments
  in `I ⊆ Fin n` guesses the full session key with probability at most `2 ^ (- ∑_{j ∉ I} lens j)`.
-/

public section

namespace Papers.arxiv_2605_21349

open scoped ENNReal

/-! ### Key Fragmentation, Shuffling, and Client Reassembly (§5.1–§5.4) -/

/-- Starting bit offset of fragment `i` for a partition with fragment lengths `lens : Fin n → ℕ`.
-/
def splitOffsets {n : ℕ} (lens : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), lens j

/-- Partition a session key `key : List Bool` into `n` indexed fragments of specified lengths
`lens : Fin n → ℕ` (`main.tex:606-612, 762-766`). -/
def splitKey {n : ℕ} (lens : Fin n → ℕ) (key : List Bool) : Fin n → IndexedFragment n :=
  fun i => ⟨i, (key.drop (splitOffsets lens i)).take (lens i)⟩

/-- Extract the `n` raw bitstring payloads from `splitKey lens key`. -/
def splitPayloads {n : ℕ} (lens : Fin n → ℕ) (key : List Bool) : Fin n → List Bool :=
  fun i => (splitKey lens key i).payload

/-- Index of the `i`-th fragment produced by `splitKey`. -/
@[simp]
theorem splitKey_index {n : ℕ} (lens : Fin n → ℕ) (key : List Bool) (i : Fin n) :
    (splitKey lens key i).index = i := by
  rfl

/-- Payload of the `i`-th fragment produced by `splitKey`. -/
theorem splitKey_payload {n : ℕ} (lens : Fin n → ℕ) (key : List Bool) (i : Fin n) :
    (splitKey lens key i).payload = splitPayloads lens key i := by
  rfl

/-- Permute the dispatch order of the `n` indexed fragments by a shuffle permutation `σ`
(`main.tex:614-618`). -/
def shuffleFragments {n : ℕ} (σ : Equiv.Perm (Fin n)) (frags : Fin n → IndexedFragment n) :
    Fin n → IndexedFragment n :=
  fun i => frags (σ i)

/-- Evaluation of `shuffleFragments`. -/
theorem shuffleFragments_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (frags : Fin n → IndexedFragment n) (i : Fin n) :
    shuffleFragments σ frags i = frags (σ i) := by
  rfl

/-- Client-side key reconstruction from a list of decrypted indexed fragments (`main.tex:711-717,
771-774`): validates that exactly `n` fragments with distinct part-indices arrived, restores
canonical order `0, …, n - 1` using each fragment's index, and concatenates the payloads. -/
def reconstructKey {n : ℕ} (received : List (IndexedFragment n)) : Option (List Bool) :=
  if received.length = n ∧ (received.map IndexedFragment.index).Nodup then
    let ordered : List (Option (List Bool)) :=
      (List.finRange n).map fun i =>
        (received.find? fun f => decide (f.index = i)).map IndexedFragment.payload
    (ordered.mapM id).map List.flatten
  else
    none

/-- Missing or extra fragments cause `reconstructKey` to reject (`none`, `(n, n)` requirement). -/
theorem reconstructKey_of_length_ne {n : ℕ} {received : List (IndexedFragment n)}
    (hlen : received.length ≠ n) :
    reconstructKey received = none := by
  simp [reconstructKey, hlen]

/-- Duplicate fragment indices cause `reconstructKey` to reject (`none`). -/
theorem reconstructKey_of_not_nodup {n : ℕ} {received : List (IndexedFragment n)}
    (hdup : ¬ (received.map IndexedFragment.index).Nodup) :
    reconstructKey received = none := by
  simp [reconstructKey, hdup]

private theorem splitOffsets_zero {n : ℕ} (lens : Fin (n + 1) → ℕ) :
    splitOffsets lens 0 = 0 := by
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) => j < 0) = ∅ := by
    ext j
    simp
  rw [splitOffsets, hfilt, Finset.sum_empty]

private theorem splitOffsets_succ {n : ℕ} (lens : Fin (n + 1) → ℕ) (i : Fin n) :
    splitOffsets lens i.succ = lens 0 + splitOffsets (fun j : Fin n => lens j.succ) i := by
  rw [splitOffsets, splitOffsets]
  have hdisj : (0 : Fin (n + 1)) ∉
      (Finset.univ.filter fun j : Fin n => j < i).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    simp
  have hset : (Finset.univ.filter fun j : Fin (n + 1) => j < i.succ) =
      insert (0 : Fin (n + 1))
        ((Finset.univ.filter fun j : Fin n => j < i).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Fin.succ_pos]
    · simp [Fin.succ_lt_succ_iff]
  rw [hset, Finset.sum_insert hdisj, Finset.sum_map]
  rfl

private theorem splitPayloads_zero {n : ℕ} (lens : Fin (n + 1) → ℕ) (key : List Bool) :
    splitPayloads lens key 0 = key.take (lens 0) := by
  simp [splitPayloads, splitKey, splitOffsets_zero]

private theorem splitPayloads_succ {n : ℕ} (lens : Fin (n + 1) → ℕ) (key : List Bool)
    (i : Fin n) :
    splitPayloads lens key i.succ =
      splitPayloads (fun j : Fin n => lens j.succ) (key.drop (lens 0)) i := by
  simp [splitPayloads, splitKey, splitOffsets_succ, List.drop_drop]

private theorem splitPayloads_append_head {n : ℕ} (lens : Fin (n + 1) → ℕ)
    (head tail : List Bool) (hhead : head.length = lens 0) :
    splitPayloads lens (head ++ tail) =
      Fin.cons head (splitPayloads (fun j : Fin n => lens j.succ) tail) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, splitPayloads_zero, ← hhead, List.take_left]
  · rw [Fin.cons_succ, splitPayloads_succ, ← hhead, List.drop_left]

/-- Each fragment extracted by `splitPayloads` has exact bit-length `lens i` whenever the session
key has length `∑ i, lens i`. -/
theorem splitPayloads_length :
    ∀ {n : ℕ} (lens : Fin n → ℕ) (key : List Bool),
      key.length = ∑ i : Fin n, lens i →
      ∀ i : Fin n, (splitPayloads lens key i).length = lens i
  | 0, _, _, _, i => i.elim0
  | n + 1, lens, key, hlen, i => by
    have hsum : key.length = lens 0 + ∑ j : Fin n, lens j.succ := by
      simpa only [Fin.sum_univ_succ] using hlen
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [splitPayloads_zero, List.length_take]
      omega
    · rw [splitPayloads_succ]
      apply splitPayloads_length (fun k => lens k.succ) (key.drop (lens 0))
      rw [List.length_drop, hsum]
      omega

/-- Concatenating the `n` fragment payloads in canonical order `0, …, n - 1` recovers the exact
session key `key` whenever `key.length = ∑ i, lens i` (`main.tex:715, 772-774`). -/
theorem flatten_splitPayloads :
    ∀ {n : ℕ} (lens : Fin n → ℕ) (key : List Bool),
      key.length = ∑ i : Fin n, lens i →
      (List.ofFn (splitPayloads lens key)).flatten = key
  | 0, _, key, hlen => by
    simp only [Fin.sum_univ_zero, List.length_eq_zero_iff] at hlen
    subst hlen
    simp
  | n + 1, lens, key, hlen => by
    have hsum : key.length = lens 0 + ∑ j : Fin n, lens j.succ := by
      simpa only [Fin.sum_univ_succ] using hlen
    have hdrop_len : (key.drop (lens 0)).length = ∑ j : Fin n, lens j.succ := by
      rw [List.length_drop, hsum]
      omega
    rw [List.ofFn_succ, List.flatten_cons, splitPayloads_zero]
    have htail :
        (fun j : Fin n => splitPayloads lens key j.succ) =
          splitPayloads (fun j : Fin n => lens j.succ) (key.drop (lens 0)) := by
      funext j
      exact splitPayloads_succ lens key j
    rw [htail, flatten_splitPayloads (fun j => lens j.succ) (key.drop (lens 0)) hdrop_len,
      List.take_append_drop]

private theorem find_ofFn_shuffle {n : ℕ} (lens : Fin n → ℕ) (key : List Bool)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (List.ofFn (shuffleFragments σ (splitKey lens key))).find? (fun f => decide (f.index = i)) =
      some (splitKey lens key i) := by
  have hmem : splitKey lens key i ∈ List.ofFn (shuffleFragments σ (splitKey lens key)) := by
    rw [List.mem_ofFn]
    exact ⟨σ.symm i, by simp [shuffleFragments]⟩
  have hpred :
      (fun f : IndexedFragment n => decide (f.index = i)) (splitKey lens key i) = true := by
    simp
  have hisSome :
      ((List.ofFn (shuffleFragments σ (splitKey lens key))).find?
        fun f => decide (f.index = i)).isSome :=
    List.find?_isSome.mpr ⟨splitKey lens key i, hmem, hpred⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hisSome
  have hf_mem : f ∈ List.ofFn (shuffleFragments σ (splitKey lens key)) :=
    List.mem_of_find?_eq_some hf
  have hf_dec : decide (f.index = i) = true :=
    List.find?_some (p := fun g : IndexedFragment n => decide (g.index = i)) hf
  have hf_idx : f.index = i := of_decide_eq_true hf_dec
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hf_mem
  have hk : σ k = i := by
    simpa [shuffleFragments] using hf_idx
  rw [hf, shuffleFragments, hk]

/-- **Protocol round-trip reconstruction correctness (`main.tex:711-717, 771-774`)**: for any
fragment-length partition `lens` of `key.length` and any permutation `σ : Equiv.Perm (Fin n)`
(combining QKMS shuffling and arbitrary network/circuit arrival order), `reconstructKey` recovers
`some key`. -/
theorem reconstructKey_of_perm {n : ℕ} (lens : Fin n → ℕ) (key : List Bool)
    (hlen : key.length = ∑ i : Fin n, lens i) (σ : Equiv.Perm (Fin n)) :
    reconstructKey (List.ofFn (shuffleFragments σ (splitKey lens key))) = some key := by
  have hlen_list : (List.ofFn (shuffleFragments σ (splitKey lens key))).length = n :=
    List.length_ofFn
  have hnodup :
      ((List.ofFn (shuffleFragments σ (splitKey lens key))).map IndexedFragment.index).Nodup := by
    have hmap :
        (List.ofFn (shuffleFragments σ (splitKey lens key))).map IndexedFragment.index =
          List.ofFn (fun i : Fin n => σ i) := by
      rw [List.map_ofFn]
      congr 1
    rw [hmap, List.nodup_ofFn]
    exact σ.injective
  have hordered :
      ((List.finRange n).map fun i =>
        ((List.ofFn (shuffleFragments σ (splitKey lens key))).find?
            fun f => decide (f.index = i)).map IndexedFragment.payload) =
      (List.ofFn (splitPayloads lens key)).map some := by
    rw [List.map_ofFn, ← List.ofFn_eq_map]
    refine List.ofFn_inj.mpr ?_
    funext i
    rw [find_ofFn_shuffle lens key σ i]
    rfl
  simp only [reconstructKey, hlen_list, hnodup, and_self, ↓reduceIte, hordered]
  have hmapM : ∀ (l : List (List Bool)), (l.map some).mapM id = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, ih]
  rw [hmapM, Option.map_some, flatten_splitPayloads lens key hlen]

/-! ### Per-Fragment `Cslib.Crypto.PKE` Encryption and Two-Party Agreement (§5.1–§5.4) -/

/-- Client-side reception pipeline (`main.tex:711-717, 771-774`): decrypt each received ciphertext
under secret key `sk` using `P : Cslib.Crypto.PKE`, fail if any decryption returns `none`, and
reconstruct the session key from the decrypted indexed fragments. -/
def clientReceiveAndReconstruct {PK SK CT : Type} {n : ℕ}
    (P : Cslib.Crypto.PKE PK SK (IndexedFragment n) CT)
    (sk : SK) (ciphertexts : List CT) : Option (List Bool) :=
  (ciphertexts.mapM (P.decrypt sk)).bind reconstructKey

/-- **End-to-end encrypted protocol correctness (`main.tex:750-774`)**: for any perfectly correct
public-key encryption scheme `P : Cslib.Crypto.PKE`, any supported key pair `(pk, sk)`, any session
key `key` of length `∑ i, lens i`, any shuffle/delivery permutation `σ`, and any supported
per-fragment ciphertexts `cts`, the client decrypts, unshuffles, and recovers `some key`. -/
theorem clientReceiveAndReconstruct_correct {PK SK CT : Type} {n : ℕ}
    (P : Cslib.Crypto.PKE PK SK (IndexedFragment n) CT)
    (hP : P.Correct)
    {pk : PK} {sk : SK}
    (hkeys : (pk, sk) ∈ P.keyGen.eval.support)
    (lens : Fin n → ℕ) (key : List Bool) (hlen : key.length = ∑ i : Fin n, lens i)
    (σ : Equiv.Perm (Fin n)) (cts : Fin n → CT)
    (hcts : ∀ i : Fin n,
      cts i ∈ (P.encrypt pk (shuffleFragments σ (splitKey lens key) i)).eval.support) :
    clientReceiveAndReconstruct P sk (List.ofFn cts) = some key := by
  have hdec : ∀ i : Fin n, P.decrypt sk (cts i) = some (shuffleFragments σ (splitKey lens key) i) :=
    fun i => hP (pk, sk) hkeys (shuffleFragments σ (splitKey lens key) i) (cts i) (hcts i)
  have hmapM_ofFn :
      ∀ {α β : Type} {m : ℕ} (f : α → Option β) (xs : Fin m → α) (ys : Fin m → β),
        (∀ i, f (xs i) = some (ys i)) →
        (List.ofFn xs).mapM f = some (List.ofFn ys) := by
    intro α β m
    induction m with
    | zero =>
      intro f xs ys _
      simp
    | succ m ih =>
      intro f xs ys h
      rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, h 0]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [ih f (fun j => xs j.succ) (fun j => ys j.succ) (fun j => h j.succ)]
      rfl
  rw [clientReceiveAndReconstruct, hmapM_ofFn (P.decrypt sk) cts _ hdec, Option.bind_some]
  exact reconstructKey_of_perm lens key hlen σ

/-- QKMS mutual `tagname` gate (`main.tex:600-604, 762-766`): key issuance proceeds iff the
tagnames submitted on behalf of Alice and Bob match. -/
def qkmsIssuePair {Tag : Type*} [DecidableEq Tag] (tagA tagB : Tag) (key : List Bool) :
    Option (List Bool × List Bool) :=
  if tagA = tagB then some (key, key) else none

/-- Mismatched session tagnames prevent QKMS key issuance (`main.tex:600-604`). -/
theorem qkmsIssuePair_ne {Tag : Type*} [DecidableEq Tag] {tagA tagB : Tag} (hne : tagA ≠ tagB)
    (key : List Bool) :
    qkmsIssuePair tagA tagB key = none := by
  simp [qkmsIssuePair, hne]

/-- **Two-party session key agreement (`main.tex:750-774`)**: when Alice and Bob present matching
tagnames (`tagA = tagB`), QKMS issues the same session key to both proxies and both clients
independently decrypt, unshuffle, and reconstruct the identical key `key`. -/
theorem twoParty_session_key_agreement
    {Tag : Type*} [DecidableEq Tag] {PK SK CT : Type} {n : ℕ}
    (P : Cslib.Crypto.PKE PK SK (IndexedFragment n) CT)
    (hP : P.Correct)
    {tagA tagB : Tag} (htag : tagA = tagB)
    {pkA pkB : PK} {skA skB : SK}
    (hkeysA : (pkA, skA) ∈ P.keyGen.eval.support)
    (hkeysB : (pkB, skB) ∈ P.keyGen.eval.support)
    (lens : Fin n → ℕ) (key : List Bool) (hlen : key.length = ∑ i : Fin n, lens i)
    (σA σB : Equiv.Perm (Fin n)) (ctsA ctsB : Fin n → CT)
    (hctsA : ∀ i : Fin n,
      ctsA i ∈ (P.encrypt pkA (shuffleFragments σA (splitKey lens key) i)).eval.support)
    (hctsB : ∀ i : Fin n,
      ctsB i ∈ (P.encrypt pkB (shuffleFragments σB (splitKey lens key) i)).eval.support) :
    qkmsIssuePair tagA tagB key = some (key, key) ∧
      clientReceiveAndReconstruct P skA (List.ofFn ctsA) = some key ∧
      clientReceiveAndReconstruct P skB (List.ofFn ctsB) = some key := by
  refine ⟨by simp [qkmsIssuePair, htag],
    clientReceiveAndReconstruct_correct P hP hkeysA lens key hlen σA ctsA hctsA,
    clientReceiveAndReconstruct_correct P hP hkeysB lens key hlen σB ctsB hctsB⟩

/-! ### All-or-Nothing Uniform Key Secrecy against Partial Quantum Decryption (§2.3, §5.1) -/

/-- When a session key is sampled uniformly at random from `{0, 1}^{∑ i, lens i}`
(`Cslib.BitString.uniformList`, `main.tex:606-607`), its `n` fragment payloads follow the exact
independent product distribution `Cslib.Probability.PMF.piFin`. -/
theorem uniformList_map_splitPayloads :
    ∀ {n : ℕ} (lens : Fin n → ℕ),
      (Cslib.BitString.uniformList (∑ i : Fin n, lens i)).map (splitPayloads lens) =
        Cslib.Probability.PMF.piFin fun i : Fin n => Cslib.BitString.uniformList (lens i)
  | 0, lens => by
    simp only [Fin.sum_univ_zero, Cslib.BitString.uniformList_zero, PMF.pure_map,
      Cslib.Probability.PMF.piFin]
    congr 1
    exact Subsingleton.elim _ _
  | n + 1, lens => by
    rw [Fin.sum_univ_succ, Cslib.BitString.uniformList_add, PMF.map_bind,
      Cslib.Probability.PMF.piFin]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun head hhead => ?_
    have hhead_len : head.length = lens 0 :=
      Cslib.BitString.length_of_mem_support_uniformList hhead
    rw [PMF.map_comp]
    have hcomp :
        (splitPayloads lens ∘ (head ++ ·)) =
          Fin.cons head ∘ splitPayloads (fun j : Fin n => lens j.succ) := by
      funext tail
      exact splitPayloads_append_head lens head tail hhead_len
    rw [hcomp, ← PMF.map_comp, uniformList_map_splitPayloads (fun j => lens j.succ)]

/-- Mutual independence of the `n` fragment payloads: for any per-fragment events
`E : Fin n → Set (List Bool)`, the joint probability factors as the product of the marginal
uniform probabilities. -/
theorem uniformList_splitPayloads_indep {n : ℕ} (lens : Fin n → ℕ)
    (E : Fin n → Set (List Bool)) :
    ((Cslib.BitString.uniformList (∑ i : Fin n, lens i)).map (splitPayloads lens)).toOuterMeasure
        {v | ∀ i, v i ∈ E i} =
      ∏ i : Fin n, (Cslib.BitString.uniformList (lens i)).toOuterMeasure (E i) := by
  rw [uniformList_map_splitPayloads, toOuterMeasure_piFin_forall]

/-- Probability that an unbounded (possibly quantum) adversary `guesser`, observing only the
decrypted plaintext fragments on a subset `I ⊆ Fin n`, outputs the exact full session key drawn
from `Cslib.BitString.uniformList (∑ i, lens i)`. -/
noncomputable def partialKeyGuessProb {n : ℕ} (lens : Fin n → ℕ) (I : Finset (Fin n))
    (guesser : ((i : I) → List Bool) → PMF (List Bool)) : ℝ≥0∞ :=
  ((Cslib.BitString.uniformList (∑ i : Fin n, lens i)).bind fun key =>
    (guesser fun i : I => splitPayloads lens key i.1).map fun g => (key, g)).toOuterMeasure
      {p | p.2 = p.1}

private def bitListEquiv (m : ℕ) : {w : List Bool // w.length = m} ≃ (Fin m → Bool) where
  toFun w := fun j => w.1.get (j.cast w.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv := by
    intro ⟨w, hw⟩
    apply Subtype.ext
    apply List.ext_getElem
    · rw [List.length_ofFn, hw]
    · intro k hk1 hk2
      simp
  right_inv := by
    intro f
    funext j
    simp

/-- **All-or-nothing uniform key secrecy (`main.tex:311-327, 606-612, 832-838`)**: even if a
quantum adversary decrypts every fragment in a subset `I ⊆ Fin n`, any guessing strategy `guesser`
recovers the uniformly sampled session key with probability at most `2 ^ (- ∑_{j ∉ I} lens j)`.
-/
theorem partialFragments_keyGuess_prob_le {n : ℕ} (lens : Fin n → ℕ) (I : Finset (Fin n))
    (guesser : ((i : I) → List Bool) → PMF (List Bool)) :
    partialKeyGuessProb lens I guesser ≤ ((2 : ℝ≥0∞) ^ ∑ j ∈ Iᶜ, lens j)⁻¹ := by
  classical
  let L : ℕ := ∑ i : Fin n, lens i
  let Obs : Type := (i : I) → {w : List Bool // w.length = lens i.1}
  let _ : ∀ i : I, Fintype {w : List Bool // w.length = lens i.1} :=
    fun i => Fintype.ofEquiv (Fin (lens i.1) → Bool) (bitListEquiv (lens i.1)).symm
  -- Step 1: express `partialKeyGuessProb` as a `tsum` over keys `k`.
  have hprob :
      partialKeyGuessProb lens I guesser =
        ∑' k : List Bool, Cslib.BitString.uniformList L k *
          guesser (fun i : I => splitPayloads lens k i.1) k := by
    rw [partialKeyGuessProb, PMF.toOuterMeasure_apply]
    have hdiag :
        (∑' p : List Bool × List Bool,
          Set.indicator {q : List Bool × List Bool | q.2 = q.1}
            ((Cslib.BitString.uniformList L).bind fun key =>
              (guesser fun i : I => splitPayloads lens key i.1).map fun g => (key, g)) p) =
        ∑' k : List Bool,
          ((Cslib.BitString.uniformList L).bind fun key =>
            (guesser fun i : I => splitPayloads lens key i.1).map fun g => (key, g)) (k, k) := by
      rw [tsum_prod']
      refine tsum_congr fun k => ?_
      rw [tsum_eq_single k]
      · simp
      · intro g hne
        simp [hne]
    rw [hdiag]
    refine tsum_congr fun k => ?_
    simp only [PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single k]
    · congr 1
      rw [tsum_eq_single k]
      · simp
      · intro g hne
        simp [hne.symm]
    · intro k' hne
      simp [hne.symm]
  -- Step 2: partition keys of length `L` by their observed fragments `y : Obs`.
  let obsOf (k : List Bool) (hk : k.length = L) : Obs :=
    fun i => ⟨splitPayloads lens k i.1, splitPayloads_length lens k hk i.1⟩
  let toRaw (y : Obs) : (i : I) → List Bool := fun i => (y i).1
  have hpart :
      (∑' k : List Bool, Cslib.BitString.uniformList L k *
          guesser (fun i : I => splitPayloads lens k i.1) k) ≤
        ∑ y : Obs, ∑' k : List Bool,
          if hk : k.length = L then
            if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
          else 0 := by
    have hswap :
        (∑ y : Obs, ∑' k : List Bool,
          if hk : k.length = L then
            if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
          else 0) =
        ∑' k : List Bool, ∑ y : Obs,
          if hk : k.length = L then
            if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
          else 0 := by
      have h1 :
          (∑ y : Obs, ∑' k : List Bool,
            if hk : k.length = L then
              if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
            else 0) =
          ∑' y : Obs, ∑' k : List Bool,
            if hk : k.length = L then
              if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
            else 0 :=
        (tsum_eq_sum fun y hy => absurd (Finset.mem_univ y) hy).symm
      rw [h1, tsum_comm]
      refine tsum_congr fun k => ?_
      exact tsum_eq_sum fun y hy => absurd (Finset.mem_univ y) hy
    rw [hswap]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k.length = L
    · rw [Finset.sum_eq_single (obsOf k hk)]
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        have hraw : toRaw (obsOf k hk) = fun i : I => splitPayloads lens k i.1 := rfl
        rw [hraw]
        have hle : Cslib.BitString.uniformList L k ≤ ((2 : ℝ≥0∞) ^ L)⁻¹ := by
          simpa only [one_div] using Cslib.BitString.uniformList_apply_le L k
        gcongr
      · intro y _ hne
        simp [hk, hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hzero : Cslib.BitString.uniformList L k = 0 := by
        by_contra hne
        have hsupp : k ∈ (Cslib.BitString.uniformList L).support :=
          (PMF.mem_support_iff _ _).mpr hne
        exact hk (Cslib.BitString.length_of_mem_support_uniformList hsupp)
      simp [hzero]
  -- Step 3: each observed fiber contributes at most `(2^L)⁻¹`, and `|Obs| = 2^(∑_{i ∈ I} lens i)`.
  have hfiber : ∀ y : Obs,
      (∑' k : List Bool,
        if hk : k.length = L then
          if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
        else 0) ≤ ((2 : ℝ≥0∞) ^ L)⁻¹ := by
    intro y
    calc
      (∑' k : List Bool,
        if hk : k.length = L then
          if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
        else 0)
        ≤ ∑' k : List Bool, ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k := by
            refine tsum_le_tsum fun k => ?_
            split_ifs <;> simp
      _ = ((2 : ℝ≥0∞) ^ L)⁻¹ * ∑' k : List Bool, guesser (toRaw y) k := ENNReal.tsum_mul_left
      _ = ((2 : ℝ≥0∞) ^ L)⁻¹ := by rw [(guesser (toRaw y)).tsum_coe, mul_one]
  have hcardObs : Fintype.card Obs = 2 ^ ∑ i ∈ I, lens i := by
    calc
      Fintype.card Obs = ∏ i : I, Fintype.card {w : List Bool // w.length = lens i.1} :=
        Fintype.card_pi
      _ = ∏ i : I, 2 ^ lens i.1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.card_congr (bitListEquiv (lens i.1)), Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
      _ = ∏ i ∈ I, 2 ^ lens i := Finset.prod_coe_sort I (fun i => 2 ^ lens i)
      _ = 2 ^ ∑ i ∈ I, lens i := Finset.prod_pow_eq_pow_sum I lens 2
  have hsplit_L : L = (∑ i ∈ I, lens i) + (∑ j ∈ Iᶜ, lens j) :=
    (Finset.sum_add_sum_compl I lens).symm
  have hpowI_ne0 : (2 : ℝ≥0∞) ^ ∑ i ∈ I, lens i ≠ 0 := by positivity
  have hpowI_top : (2 : ℝ≥0∞) ^ ∑ i ∈ I, lens i ≠ ⊤ :=
    ENNReal.pow_ne_top (by norm_num)
  rw [hprob]
  calc
    (∑' k : List Bool, Cslib.BitString.uniformList L k *
        guesser (fun i : I => splitPayloads lens k i.1) k)
      ≤ ∑ y : Obs, ∑' k : List Bool,
          if hk : k.length = L then
            if obsOf k hk = y then ((2 : ℝ≥0∞) ^ L)⁻¹ * guesser (toRaw y) k else 0
          else 0 := hpart
    _ ≤ ∑ _y : Obs, ((2 : ℝ≥0∞) ^ L)⁻¹ := Finset.sum_le_sum fun y _ => hfiber y
    _ = (Fintype.card Obs : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ L)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ≥0∞) ^ (∑ i ∈ I, lens i) *
          (((2 : ℝ≥0∞) ^ ∑ i ∈ I, lens i)⁻¹ * ((2 : ℝ≥0∞) ^ ∑ j ∈ Iᶜ, lens j)⁻¹) := by
        rw [hcardObs, hsplit_L, pow_add,
          ENNReal.mul_inv (Or.inl hpowI_ne0) (Or.inl hpowI_top)]
        push_cast
        rfl
    _ = ((2 : ℝ≥0∞) ^ ∑ j ∈ Iᶜ, lens j)⁻¹ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpowI_ne0 hpowI_top, one_mul]

/-- Missing even a single fragment `j ∉ I` of bit-length `lens j` bounds full-key guessing
probability by `2 ^ (- lens j)` (`main.tex:315-327`). -/
theorem missingSingleFragment_keyGuess_prob_le {n : ℕ} (lens : Fin n → ℕ)
    {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (guesser : ((i : I) → List Bool) → PMF (List Bool)) :
    partialKeyGuessProb lens I guesser ≤ ((2 : ℝ≥0∞) ^ lens j)⁻¹ := by
  have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj
  have hle : lens j ≤ ∑ k ∈ Iᶜ, lens k := Finset.single_le_sum (fun _ _ => zero_le) hjc
  have hpow : (2 : ℝ≥0∞) ^ lens j ≤ (2 : ℝ≥0∞) ^ ∑ k ∈ Iᶜ, lens k :=
    pow_le_pow_right₀ (by norm_num) hle
  exact (partialFragments_keyGuess_prob_le lens I guesser).trans (ENNReal.inv_le_inv.mpr hpow)

end Papers.arxiv_2605_21349
