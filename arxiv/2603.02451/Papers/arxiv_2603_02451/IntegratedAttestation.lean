module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Sun, Sarah Evans, "Composable
   Attestation: A Generalized Framework for Continuous and Incremental Trust in AI-Driven
   Distributed Systems", arXiv:2603.02451, https://arxiv.org/abs/2603.02451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02451.MerkleAttestation
public import Papers.arxiv_2603_02451.AccumulatorAttestation
public import Papers.arxiv_2603_02451.MultiSigAttestation

/-!
# Integrated Merkle-Accumulator-Signature Attestation (Algorithm 4, Figure 1 & Section IV)

Formalizes Section III.D (Algorithm 4, `main.tex:261-285`),
Figure 1 (`\label{fig:integrated-construction}`, `main.tex:103-162`), and the multi-layer security
and hierarchical verification analysis of Section IV (`main.tex:287-298`) of Sheng Sun and Sarah
Evans, *Composable Attestation: A Generalized Framework for Continuous and Incremental Trust in
AI-Driven Distributed Systems* (`arXiv:2603.02451`).

The construction composes three upstream cryptographic stages from `CslibFrontier`:

1. **Merkle Tree (`Cslib.Crypto.merkleRoot` / `merklePath` / `merkleVerify`)**: aggregates sorted
   system components into a root `π_root` with `⌈log₂ n⌉`-length selective-disclosure paths.
2. **GUO Accumulator (`Cslib.Crypto.guoCommit` / `guoSubsetWitness` / `guoVerifySubset`)**:
   commits `π_root` (or a batch of subsystem roots) to a constant-size (`< N`) accumulator `π_acc`
   with constant-size inclusion witness `w_root`.
3. **BLS Signature (`Cslib.Crypto.PairingGroupFamily` / `DecodablePairingGroupFamily`)**:
   authenticates `π_acc` with a single pairing-verifiable signature `σ_acc ∈ G₀`.

## Main definitions

* `Papers.arxiv_2603_02451.IntegratedProof`: the bundled proof `(π_root, π_acc, w_root, σ_acc)`
  returned by Algorithm 4 (`main.tex:281`).
* `Papers.arxiv_2603_02451.integratedAttest`, `integratedBatchAttest`: single-system
  Algorithm 4 proof generation (`main.tex:271-283`) and hierarchical multi-subsystem batch
  commitment (`main.tex:262`).
* `Papers.arxiv_2603_02451.verifyIntegratedRootInBatch`, `verifyIntegratedSystem`,
  `verifyIntegratedComponent`: hierarchical verifiers for accumulator-authenticated root check,
  full-system verification, and single-component selective disclosure.
* `Papers.arxiv_2603_02451.integratedScheme`: sequence-level `AttestationScheme` for
  Algorithm 4.

## Main results

* `Papers.arxiv_2603_02451.integratedScheme_isComplete`,
  `integratedScheme_isOrderIndependent`, `integratedScheme_isDeterministic`: completeness, order
  independence, and determinism of Algorithm 4.
* `Papers.arxiv_2603_02451.integrated_selective_disclosure_verify`: individual component
  selective disclosure with `O(log n)` Merkle path and `O(1)` accumulator/signature evidence
  (`main.tex:262, 295`).
* `Papers.arxiv_2603_02451.integratedBatch_verifySystem`,
  `integratedBatch_incremental_add_subsystem`: hierarchical batch verification and `O(1)` witness
  update when a fresh subsystem Merkle root joins the batch accumulator.
* `Papers.arxiv_2603_02451.integrated_merkle_binding`,
  `integrated_accumulator_strongRSA`, `integrated_bls_coCDH`: three-stage computational security
  guarantees under collision resistance, Strong RSA, and Co-CDH (`main.tex:262, 297`).
* `Papers.arxiv_2603_02451.integrated_nonvacuity`: unconditional joint non-vacuity witness on a
  four-component system combining `Cslib` Merkle trees, RSA modulus `N = 35`, and
  `zmod7PairingGroupFamily`.
-/

public section

namespace Papers.arxiv_2603_02451

open Cslib Cslib.Crypto Protocols _root_.Turing _root_.Turing.MultiTapeTM

section Algorithm4

variable (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)

/-- Final attestation proof `π_final` returned by Algorithm 4 (`main.tex:281`, Figure 1): pairs
the Merkle root `π_root`, the accumulator value `π_acc`, the inclusion witness of `π_root` in
`π_acc`, and the system BLS signature `σ_acc` over `π_acc`. -/
@[ext]
structure IntegratedProof where
  /-- Step 1 Merkle tree root `π_root` (`main.tex:272`). -/
  merkleRoot : List Bool
  /-- Step 2 accumulator commitment `π_acc` (`main.tex:277`). -/
  accValue : ℕ
  /-- Accumulator inclusion witness for `merkleRoot` in `accValue` (`main.tex:281`). -/
  accWitness : ℕ
  /-- Step 3 BLS signature `σ_acc` authenticating `accValue` (`main.tex:280`). -/
  signature : P.G₀.Carrier d

/-- Algorithm 4 (`alg:integrated_construction`, `main.tex:264-285`):
1. Compute sorted Merkle root `π_root` via `cslibSortedMerkleRoot`.
2. Commit `π_root` into a GUO accumulator via `accAdd (accInit N g) π_root` with inclusion witness.
3. Authenticate `π_acc` with a system BLS signature `sk_sys • H_sig(π_acc)`. -/
@[expose]
def integratedAttest (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    (cs : List (List Bool)) : IntegratedProof P d :=
  let piRoot := cslibSortedMerkleRoot H_merkle k cs
  let piAcc := accAdd N H_acc (accInit N g) piRoot
  let wit := accGenerateWitness N g H_acc {piRoot} piRoot
  let sig := sk_sys • H_sig piAcc
  ⟨piRoot, piAcc, wit, sig⟩

/-- Hierarchical batch variant of Algorithm 4 (`main.tex:262`, "hierarchical verification
(individual, batch, or system-wide)"): commits a batch `roots : Finset (List Bool)` of subsystem
Merkle roots into a single constant-size GUO accumulator, emits the witness for `cs`'s Merkle root,
and signs the batch accumulator. -/
@[expose]
def integratedBatchAttest (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    (roots : Finset (List Bool)) (cs : List (List Bool)) : IntegratedProof P d :=
  let piRoot := cslibSortedMerkleRoot H_merkle k cs
  let piAcc := Cslib.Crypto.guoCommit N g H_acc roots
  let wit := accGenerateWitness N g H_acc roots piRoot
  let sig := sk_sys • H_sig piAcc
  ⟨piRoot, piAcc, wit, sig⟩

/-- Verify Steps 2 and 3 of an `IntegratedProof`: (a) `merkleRoot` is included in `accValue` via
`accWitness`, and (b) `signature` is a valid BLS signature on `accValue` under `vk_sys`. -/
@[expose]
def verifyIntegratedRootInBatch (N : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (vk_sys : P.G₁.Carrier d)
    (proof : IntegratedProof P d) : Bool :=
  accVerifyInclusion N H_acc proof.accValue proof.merkleRoot proof.accWitness &&
    decide (P.pair d proof.signature (P.G₁.generator d) = P.pair d (H_sig proof.accValue) vk_sys)

/-- System-wide verifier for Algorithm 4 (`main.tex:262`): recomputes the sorted Merkle root of
`cs` and checks Steps 2 and 3 via `verifyIntegratedRootInBatch`. -/
@[expose]
def verifyIntegratedSystem (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (vk_sys : P.G₁.Carrier d)
    (proof : IntegratedProof P d) (cs : List (List Bool)) : Bool :=
  decide (proof.merkleRoot = cslibSortedMerkleRoot H_merkle k cs) &&
    verifyIntegratedRootInBatch P d N H_acc H_sig vk_sys proof

/-- Selective-disclosure verifier for a single component `c` (`main.tex:262`): checks `c`'s
Merkle authentication path against `proof.merkleRoot` together with Steps 2 and 3, without needing
the remaining system components. -/
@[expose]
def verifyIntegratedComponent (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (vk_sys : P.G₁.Carrier d)
    (proof : IntegratedProof P d) (depth i : ℕ) (c : List Bool) (path : List (List Bool)) :
    Bool :=
  Cslib.Crypto.merkleVerify H_merkle k depth proof.merkleRoot i c path &&
    verifyIntegratedRootInBatch P d N H_acc H_sig vk_sys proof

/-- Sequence-level `AttestationScheme` for Algorithm 4 (`main.tex:264-285`). -/
@[expose, simps]
def integratedScheme (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d)) :
    AttestationScheme (List Bool) (IntegratedProof P d) where
  attest cs := integratedAttest P d H_merkle k N g H_acc H_sig sk_sys cs
  verify proof cs :=
    verifyIntegratedSystem P d H_merkle k N H_acc H_sig (sk_sys • P.G₁.generator d) proof cs

/-- Single-system Algorithm 4 coincides identically with `integratedBatchAttest` on the singleton
batch `{cslibSortedMerkleRoot H_merkle k cs}`. -/
theorem integratedAttest_eq_batch_singleton (H_merkle : List Bool → List Bool → List Bool)
    (k : List Bool) (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d)) (cs : List (List Bool)) :
    integratedAttest P d H_merkle k N g H_acc H_sig sk_sys cs =
      integratedBatchAttest P d H_merkle k N g H_acc H_sig sk_sys
        {cslibSortedMerkleRoot H_merkle k cs} cs := by
  ext <;> simp only [integratedAttest, integratedBatchAttest]
  · exact accAdd_accInit_eq_guoCommit_singleton N g H_acc (cslibSortedMerkleRoot H_merkle k cs)
  · rw [accAdd_accInit_eq_guoCommit_singleton]

/-- Steps 2 and 3 verification for any batch proof whose subsystem root belongs to `roots`. -/
theorem verifyIntegratedRootInBatch_batch (H_merkle : List Bool → List Bool → List Bool)
    (k : List Bool) (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    {roots : Finset (List Bool)} {cs : List (List Bool)}
    (hmem : cslibSortedMerkleRoot H_merkle k cs ∈ roots) :
    verifyIntegratedRootInBatch P d N H_acc H_sig (sk_sys • P.G₁.generator d)
      (integratedBatchAttest P d H_merkle k N g H_acc H_sig sk_sys roots cs) = true := by
  simp only [verifyIntegratedRootInBatch, integratedBatchAttest, Bool.and_eq_true,
    map_smul, LinearMap.smul_apply, decide_true, and_true]
  exact acc_verifyInclusion_correct N g H_acc hmem

/-- Full-system verification for hierarchical batch proofs (`main.tex:262`). -/
theorem integratedBatch_verifySystem (H_merkle : List Bool → List Bool → List Bool)
    (k : List Bool) (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    {roots : Finset (List Bool)} {cs : List (List Bool)}
    (hmem : cslibSortedMerkleRoot H_merkle k cs ∈ roots) :
    verifyIntegratedSystem P d H_merkle k N H_acc H_sig (sk_sys • P.G₁.generator d)
      (integratedBatchAttest P d H_merkle k N g H_acc H_sig sk_sys roots cs) cs = true := by
  simp only [verifyIntegratedSystem, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, verifyIntegratedRootInBatch_batch P d H_merkle k N g H_acc H_sig sk_sys hmem⟩

/-- End-to-end completeness of Algorithm 4 (`main.tex:264-285`). -/
theorem integratedScheme_isComplete (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d)) :
    (integratedScheme P d H_merkle k N g H_acc H_sig sk_sys).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp only [integratedScheme_verify, integratedScheme_attest,
    integratedAttest_eq_batch_singleton]
  exact integratedBatch_verifySystem P d H_merkle k N g H_acc H_sig sk_sys
    (Finset.mem_singleton_self _)

/-- Order independence of Algorithm 4 (`main.tex:75, 264-285`): permuting the component list
leaves the entire `IntegratedProof` (Merkle root, accumulator value, witness, and BLS signature)
invariant. -/
theorem integratedScheme_isOrderIndependent (H_merkle : List Bool → List Bool → List Bool)
    (k : List Bool) (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d)) :
    (integratedScheme P d H_merkle k N g H_acc H_sig sk_sys).IsOrderIndependent := by
  rw [AttestationScheme.isOrderIndependent_iff]
  intro l₁ l₂ hperm
  have hroot : cslibSortedMerkleRoot H_merkle k l₁ = cslibSortedMerkleRoot H_merkle k l₂ :=
    cslibSortedMerkleRoot_perm H_merkle k hperm
  simp only [integratedScheme_attest, integratedAttest, hroot]

/-- Determinism of Algorithm 4 (`main.tex:87`, eq. (6)). -/
theorem integratedScheme_isDeterministic (H_merkle : List Bool → List Bool → List Bool)
    (k : List Bool) (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d)) :
    (integratedScheme P d H_merkle k N g H_acc H_sig sk_sys).IsDeterministic :=
  (integratedScheme P d H_merkle k N g H_acc H_sig sk_sys).isDeterministic

/-- Selective-disclosure component verification for hierarchical batch proofs (`main.tex:262, 295`):
for any fixed-length Merkle hash and any component `c ∈ cs`, there exists a position
`i < cs.length` with an `O(log n)`-length Merkle path (`length = ⌈log₂ |cs|⌉`) passing
`verifyIntegratedComponent` against `integratedBatchAttest`, with constant-size (`< N`)
accumulator commitment and witness. -/
theorem integratedBatch_selective_disclosure {H_merkle : List Bool → List Bool → List Bool}
    {k : List Bool} {ℓ : ℕ} (hlen : ∀ x, (H_merkle k x).length = ℓ)
    {N : ℕ} (hN : 0 < N) (g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    {roots : Finset (List Bool)} {cs : List (List Bool)} {c : List Bool}
    (hmem : cslibSortedMerkleRoot H_merkle k cs ∈ roots) (hc : c ∈ cs) :
    let proof := integratedBatchAttest P d H_merkle k N g H_acc H_sig sk_sys roots cs
    ∃ i < cs.length,
      (Cslib.Crypto.merklePath H_merkle k (sortBitLists cs) i).length = Nat.clog 2 cs.length ∧
      verifyIntegratedComponent P d H_merkle k N H_acc H_sig (sk_sys • P.G₁.generator d)
        proof (Nat.clog 2 cs.length) i c
        (Cslib.Crypto.merklePath H_merkle k (sortBitLists cs) i) = true ∧
      proof.accValue < N ∧ proof.accWitness < N := by
  obtain ⟨i, hi, hmerkle⟩ := cslibSortedMerkle_inclusion_verify hlen hc
  refine ⟨i, hi, cslibSortedMerkle_path_length H_merkle k cs i, ?_,
    acc_proof_lt_modulus hN g H_acc roots, acc_witness_lt_modulus hN g H_acc roots _⟩
  simp only [verifyIntegratedComponent, Bool.and_eq_true]
  exact ⟨hmerkle, verifyIntegratedRootInBatch_batch P d H_merkle k N g H_acc H_sig sk_sys hmem⟩

/-- Selective-disclosure component verification for single-system Algorithm 4 (`main.tex:262, 295`).
-/
theorem integrated_selective_disclosure_verify {H_merkle : List Bool → List Bool → List Bool}
    {k : List Bool} {ℓ : ℕ} (hlen : ∀ x, (H_merkle k x).length = ℓ)
    {N : ℕ} (hN : 0 < N) (g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    {cs : List (List Bool)} {c : List Bool} (hc : c ∈ cs) :
    let proof := integratedAttest P d H_merkle k N g H_acc H_sig sk_sys cs
    ∃ i < cs.length,
      (Cslib.Crypto.merklePath H_merkle k (sortBitLists cs) i).length = Nat.clog 2 cs.length ∧
      verifyIntegratedComponent P d H_merkle k N H_acc H_sig (sk_sys • P.G₁.generator d)
        proof (Nat.clog 2 cs.length) i c
        (Cslib.Crypto.merklePath H_merkle k (sortBitLists cs) i) = true ∧
      proof.accValue < N ∧ proof.accWitness < N := by
  rw [integratedAttest_eq_batch_singleton]
  exact integratedBatch_selective_disclosure P d hlen hN g H_acc H_sig sk_sys
    (Finset.mem_singleton_self _) hc

/-- Incremental subsystem addition in the integrated batch scheme (`main.tex:262, 295, 341`):
when a fresh subsystem root `r_new ∉ roots` is added to the accumulator, an existing verified
`IntegratedProof` for `cs` updates its accumulator via `accAdd`, updates its accumulator witness in
`O(1)` via `powMod N proof.accWitness (H_acc r_new)`, and signs the new accumulator value to remain
valid without recomputing `cs`'s Merkle tree. -/
theorem integratedBatch_incremental_add_subsystem
    (H_merkle : List Bool → List Bool → List Bool) (k : List Bool)
    (N g : ℕ) (H_acc : List Bool → ℕ)
    (H_sig : ℕ → P.G₀.Carrier d) (sk_sys : ZMod (P.G₀.order d))
    {roots : Finset (List Bool)} {r_new : List Bool} (hfresh : r_new ∉ roots)
    {cs : List (List Bool)} (hmem : cslibSortedMerkleRoot H_merkle k cs ∈ roots) :
    let oldProof := integratedBatchAttest P d H_merkle k N g H_acc H_sig sk_sys roots cs
    let newAcc := accAdd N H_acc oldProof.accValue r_new
    let newWit := powMod N oldProof.accWitness (H_acc r_new)
    let newProof : IntegratedProof P d :=
      ⟨oldProof.merkleRoot, newAcc, newWit, sk_sys • H_sig newAcc⟩
    newAcc = Cslib.Crypto.guoCommit N g H_acc (insert r_new roots) ∧
      verifyIntegratedSystem P d H_merkle k N H_acc H_sig (sk_sys • P.G₁.generator d)
        newProof cs = true := by
  have hacc :
      accAdd N H_acc (Cslib.Crypto.guoCommit N g H_acc roots) r_new =
        Cslib.Crypto.guoCommit N g H_acc (insert r_new roots) :=
    (Cslib.Crypto.guoCommit_insert N g H_acc hfresh).symm
  refine ⟨hacc, ?_⟩
  simp only [verifyIntegratedSystem, verifyIntegratedRootInBatch, integratedBatchAttest,
    Bool.and_eq_true, decide_true, true_and, map_smul, LinearMap.smul_apply, and_true]
  rw [hacc]
  exact acc_witness_update_valid N g H_acc hfresh
    (acc_verifyInclusion_correct N g H_acc hmem)

/-! ### Three-Stage Computational Security Synthesis (Section III.D & Section IV) -/

/-- Step 1 security of the integrated scheme (`main.tex:262, 297`): Merkle tree position binding
follows from collision resistance of the hash family. -/
theorem integrated_merkle_binding {H : List Bool → List Bool → List Bool}
    (hH : Cslib.Crypto.HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    Cslib.Crypto.MerklePositionBinding H leafSpace :=
  cslibMerkle_positionBinding_of_hashFamily hH leafSpace

/-- Step 2 security of the integrated scheme (`main.tex:262, 297`): GUO accumulator soundness
follows from the Strong RSA assumption. -/
theorem integrated_accumulator_strongRSA {setup : ℕ → PMF Cslib.Crypto.GUOParams}
    (h : Cslib.Crypto.StrongRSA setup) {H : List Bool → ℕ} (hH : ∀ x, H x ≠ 1)
    (hHc : ComputableInPolyTime H encBits encNat) {A : Cslib.Crypto.GUOForger} (hA : A.IsPPT) :
    Negligible fun n ↦ Game.succProbability (Cslib.Crypto.guoAccumulatorGame setup H A n) :=
  acc_secure_under_strongRSA h hH hHc hA

/-- Step 3 security of the integrated scheme (`main.tex:262, 297`): BLS signature authentication
achieves both EUF-CMA and SUF-CMA security in the random-oracle model under the co-CDH assumption.
-/
theorem integrated_bls_coCDH (P : Cslib.Crypto.DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n ↦ PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n ↦ (P.G₀.encDesc (description n)).length) :
    ROMSignature.EUFCMA
      (fun n ↦ ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n ↦ P.blsNativeROMScheme n (description n)) ∧
    ROMSignature.SUFCMA
      (fun n ↦ ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n ↦ P.blsNativeROMScheme n (description n)) :=
  ⟨bls_eufCma_of_coCDH P hCoCDH hdescription, bls_sufCma_of_coCDH P hCoCDH hdescription⟩

end Algorithm4

/-! ### Unconditional Joint Non-Vacuity Witness -/

private def sampleIntegratedMerkleHash (_k x : List Bool) : List Bool :=
  [x.headD false, x.length % 2 == 1]

private def sampleIntegratedAccHash (r : List Bool) : ℕ :=
  match r with
  | [false, false] => 3
  | [false, true] => 7
  | [true, false] => 11
  | _ => 13

private theorem integrated_nonvacuity_of_pairing
    (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc) :
    ∃ (H_merkle : List Bool → List Bool → List Bool)
      (H_acc : List Bool → ℕ)
      (H_sig : ℕ → P.G₀.Carrier d)
      (sk_sys : ZMod (P.G₀.order d)),
      let cs : List (List Bool) := [[false], [true], [false, false], [true, true]]
      let csPerm : List (List Bool) := [[true, true], [false], [true], [false, false]]
      let proof := integratedAttest P d H_merkle [] 35 2 H_acc H_sig sk_sys cs
      verifyIntegratedSystem P d H_merkle [] 35 H_acc H_sig
          (sk_sys • P.G₁.generator d) proof cs = true ∧
        proof = integratedAttest P d H_merkle [] 35 2 H_acc H_sig sk_sys csPerm ∧
        (∃ i < cs.length,
          (Cslib.Crypto.merklePath H_merkle [] (sortBitLists cs) i).length = 2 ∧
          verifyIntegratedComponent P d H_merkle [] 35 H_acc H_sig
            (sk_sys • P.G₁.generator d) proof 2 i [true, true]
            (Cslib.Crypto.merklePath H_merkle [] (sortBitLists cs) i) = true) ∧
        proof.accValue < 35 ∧ proof.accWitness < 35 := by
  let H_sig : ℕ → P.G₀.Carrier d :=
    fun n ↦ ((n + 1 : ℕ) : ZMod (P.G₀.order d)) • P.G₀.generator d
  let sk_sys : ZMod (P.G₀.order d) := (3 : ZMod (P.G₀.order d))
  refine ⟨sampleIntegratedMerkleHash, sampleIntegratedAccHash, H_sig, sk_sys,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (AttestationScheme.isComplete_iff _).mp
      (integratedScheme_isComplete P d sampleIntegratedMerkleHash []
        35 2 sampleIntegratedAccHash H_sig sk_sys) _
  · have hperm :
        ([[false], [true], [false, false], [true, true]] : List (List Bool)).Perm
          [[true, true], [false], [true], [false, false]] := by
      decide
    exact (AttestationScheme.isOrderIndependent_iff _).mp
      (integratedScheme_isOrderIndependent P d sampleIntegratedMerkleHash []
        35 2 sampleIntegratedAccHash H_sig sk_sys) _ _ hperm
  · obtain ⟨i, hi, hlen, hver, _, _⟩ :=
      integrated_selective_disclosure_verify P d
        (H_merkle := sampleIntegratedMerkleHash) (k := []) (ℓ := 2) (fun _ ↦ rfl)
        (by decide : 0 < 35) 2 sampleIntegratedAccHash H_sig sk_sys
        (cs := [[false], [true], [false, false], [true, true]]) (c := [true, true]) (by decide)
    exact ⟨i, hi, hlen, hver⟩
  · rw [integratedAttest_eq_batch_singleton]
    exact acc_proof_lt_modulus (by decide : 0 < 35) 2 sampleIntegratedAccHash _
  · rw [integratedAttest_eq_batch_singleton]
    exact acc_witness_lt_modulus (by decide : 0 < 35) 2 sampleIntegratedAccHash _ _

/-- Unconditional joint non-vacuity of Algorithm 4 (`IntegratedAttestation`) on a four-component
bit-string system: exhibits a 2-bit Merkle hash, an RSA accumulator hash on modulus `N = 35`
(`g = 2`), and the concrete `Cslib.Crypto.PairingGroupFamily` `zmod7PairingGroupFamily`, verifying
full-system completeness, order independence across permutations, selective-disclosure verification
with path length `2 = ⌈log₂ 4⌉`, and constant-size `< 35` accumulator bounds simultaneously. -/
theorem integrated_nonvacuity :
    ∃ (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)
      (H_merkle : List Bool → List Bool → List Bool)
      (H_acc : List Bool → ℕ)
      (H_sig : ℕ → P.G₀.Carrier d)
      (sk_sys : ZMod (P.G₀.order d)),
      let cs : List (List Bool) := [[false], [true], [false, false], [true, true]]
      let csPerm : List (List Bool) := [[true, true], [false], [true], [false, false]]
      let proof := integratedAttest P d H_merkle [] 35 2 H_acc H_sig sk_sys cs
      verifyIntegratedSystem P d H_merkle [] 35 H_acc H_sig
          (sk_sys • P.G₁.generator d) proof cs = true ∧
        proof = integratedAttest P d H_merkle [] 35 2 H_acc H_sig sk_sys csPerm ∧
        (∃ i < cs.length,
          (Cslib.Crypto.merklePath H_merkle [] (sortBitLists cs) i).length = 2 ∧
          verifyIntegratedComponent P d H_merkle [] 35 H_acc H_sig
            (sk_sys • P.G₁.generator d) proof 2 i [true, true]
            (Cslib.Crypto.merklePath H_merkle [] (sortBitLists cs) i) = true) ∧
        proof.accValue < 35 ∧ proof.accWitness < 35 := by
  obtain ⟨d⟩ := zmod7PairingGroupFamily_nonempty_desc
  exact ⟨zmod7PairingGroupFamily, d, integrated_nonvacuity_of_pairing zmod7PairingGroupFamily d⟩

end Papers.arxiv_2603_02451
