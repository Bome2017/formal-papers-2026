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

public import Papers.arxiv_2603_02451.Foundations
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Multi-Signature Based Composable Attestation (Algorithm 3 & Section IV)

Formalizes Section III.C (Algorithm 3, `main.tex:234-260`) and the
BLS multi-signature composability, order-independence, transitivity, inclusion, and Co-CDH security
analysis of Section IV (`main.tex:291-297`) of Sheng Sun and Sarah Evans, *Composable Attestation:
A Generalized Framework for Continuous and Incremental Trust in AI-Driven Distributed Systems*
(`arXiv:2603.02451`), built directly on `CslibFrontier.Crypto.Computational.Pairing`,
`Pairing.BLS`, and `Pairing.BLSSecurity`.

## Main definitions

* `Papers.arxiv_2603_02451.blsSignComponent`, `blsAggSigList`, `blsAttestList`, `blsAttest`,
  `blsVerifyAgg`, `blsVerifyAggList`: per-component BLS signing, constant-size signature
  aggregation in `P.G₀.Carrier d`, and pairing-based aggregate verification (Algorithm 3).
* `Papers.arxiv_2603_02451.blsSetScheme`, `blsListScheme`: finite-set and ordered-sequence
  attestation schemes backed by a `Cslib.Crypto.PairingGroupFamily`.
* `Papers.arxiv_2603_02451.zmod7PairingGroupFamily`: concrete `Cslib.Crypto.PairingGroupFamily`
  over `ZMod 7` with certified polynomial-time operations, witnessing non-vacuity.

## Main results

* `Papers.arxiv_2603_02451.blsVerifyAgg_eq_true_iff`: exact soundness-and-completeness
  characterization `V(σ, S) = true ↔ σ = A(S)` via non-degeneracy of the bilinear pairing.
* `Papers.arxiv_2603_02451.blsSetScheme_isComplete`, `blsListScheme_isComplete`,
  `blsVerifyAgg_masterKey_iff`: completeness for unique per-component keys and single-pairing
  simplification under a shared master key (`main.tex:246`).
* `Papers.arxiv_2603_02451.blsSetScheme_isDisjointlyComposable`: sharp disjoint composability
  `A(S₁ ∪ S₂) = A(S₁) + A(S₂)` (`main.tex:69, 259, 291`).
* `Papers.arxiv_2603_02451.blsListScheme_isOrderIndependent`: order independence across all
  component permutations (`main.tex:75, 259`).
* `Papers.arxiv_2603_02451.blsSetScheme_isTransitive`, `blsSetScheme_isDeterministic`,
  `blsSetScheme_hasFreshInclusion`, `bls_incremental_updates`, `bls_llm_compose`: transitivity,
  determinism, fresh inclusion, runtime incremental updates, and LLM four-domain composition.
* `Papers.arxiv_2603_02451.blsSetScheme_not_overlapping_composable`: formalization-note
  counterexample proving that literal overlapping eq. (3) fails whenever some component has a
  non-zero signature.
* `Papers.arxiv_2603_02451.bls_eufCma_of_coCDH`, `bls_sufCma_of_coCDH`: single-signer BLS
  EUF-CMA and SUF-CMA security in the random-oracle model under Co-CDH (`main.tex:297`), invoking
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` and
  `sufCma_blsNativeROMScheme`.
* `Papers.arxiv_2603_02451.bls_nonvacuity`: unconditional joint non-vacuity witness on
  `zmod7PairingGroupFamily`.
-/

public section

namespace Papers.arxiv_2603_02451

open Cslib Cslib.Crypto Protocols _root_.Turing _root_.Turing.MultiTapeTM

universe u

section Algorithm3

variable {C : Type u} (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)

/-- Per-component BLS signing (`main.tex:246`, Algorithm 3: `σᵢ ← Sign(SKᵢ, H(Cᵢ))`), mapping a
component hash `H c ∈ G₀` and secret key `sk c ∈ ZMod q` to `sk c • H c ∈ G₀`. -/
@[expose]
def blsSignComponent (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) (c : C) :
    P.G₀.Carrier d :=
  sk c • H c

/-- Public verification key `VKᵢ = skᵢ • g₁ ∈ G₁` corresponding to secret key `skᵢ`. -/
@[expose]
def blsVerifyKey (sk : C → ZMod (P.G₀.order d)) (c : C) : P.G₁.Carrier d :=
  sk c • P.G₁.generator d

/-- `AggSig(σ₁, …, σₙ)` of Algorithm 3 (`main.tex:249`): aggregate a list of individual BLS
signatures into a single `O(1)`-size group element by addition in `G₀`. -/
@[expose]
def blsAggSigList (sigs : List (P.G₀.Carrier d)) : P.G₀.Carrier d :=
  sigs.sum

/-- Sequence-level BLS multi-signature proof generation (`main.tex:244-250`, Algorithm 3): sign each
component in `cs` and aggregate via `blsAggSigList`. -/
@[expose]
def blsAttestList (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) (cs : List C) :
    P.G₀.Carrier d :=
  blsAggSigList P d (cs.map (blsSignComponent P d H sk))

/-- Finite-set BLS multi-signature proof generation (`main.tex:241-250`): aggregate the individual
component signatures over `S : Finset C`. -/
@[expose]
def blsAttest (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) (S : Finset C) :
    P.G₀.Carrier d :=
  ∑ c ∈ S, blsSignComponent P d H sk c

/-- `VerifyAttestation(VK_agg, S_hashes, π_sig)` of Algorithm 3 (`main.tex:253-255`) on a finite
component set: check the bilinear pairing equation `e(σ, g₁) = ∑_{c ∈ S} e(H(c), VK(c))`. -/
@[expose]
def blsVerifyAgg (H : C → P.G₀.Carrier d) (vk : C → P.G₁.Carrier d)
    (σ : P.G₀.Carrier d) (S : Finset C) : Bool :=
  decide (P.pair d σ (P.G₁.generator d) = ∑ c ∈ S, P.pair d (H c) (vk c))

/-- Sequence-level aggregate pairing verification (`main.tex:253-255`). -/
@[expose]
def blsVerifyAggList (H : C → P.G₀.Carrier d) (vk : C → P.G₁.Carrier d)
    (σ : P.G₀.Carrier d) (cs : List C) : Bool :=
  decide (P.pair d σ (P.G₁.generator d) = (cs.map (fun c ↦ P.pair d (H c) (vk c))).sum)

/-- Finite-set `SetAttestationScheme` for Algorithm 3 BLS multi-signature attestation. -/
@[expose, simps]
def blsSetScheme (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    SetAttestationScheme C (P.G₀.Carrier d) where
  attest S := blsAttest P d H sk S
  verify σ S := blsVerifyAgg P d H (blsVerifyKey P d sk) σ S

/-- Ordered-sequence `AttestationScheme` for Algorithm 3 BLS multi-signature attestation. -/
@[expose, simps]
def blsListScheme (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    AttestationScheme C (P.G₀.Carrier d) where
  attest cs := blsAttestList P d H sk cs
  verify σ cs := blsVerifyAggList P d H (blsVerifyKey P d sk) σ cs

/-- Exact equivalence between the Algorithm 3 list loop (`blsAttestList`) and finite-set aggregation
(`blsAttest`) on duplicate-free component lists. -/
theorem blsAttestList_eq_blsAttest [DecidableEq C] (H : C → P.G₀.Carrier d)
    (sk : C → ZMod (P.G₀.order d)) {cs : List C} (hnodup : cs.Nodup) :
    blsAttestList P d H sk cs = blsAttest P d H sk cs.toFinset := by
  rw [blsAttestList, blsAggSigList, blsAttest, List.sum_toFinset _ hnodup]

/-- Bilinear pairing identity for honestly aggregated finite-set BLS signatures. -/
theorem pair_blsAttest (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) (S : Finset C) :
    P.pair d (blsAttest P d H sk S) (P.G₁.generator d) =
      ∑ c ∈ S, P.pair d (H c) (blsVerifyKey P d sk c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [blsAttest]
  | @insert a s ha ih =>
    rw [blsAttest, Finset.sum_insert ha, map_add, LinearMap.add_apply, ← blsAttest, ih,
      Finset.sum_insert ha]
    simp only [blsSignComponent, blsVerifyKey, map_smul, LinearMap.smul_apply]

/-- Exact soundness-and-completeness characterization (`main.tex:62`, eq. (2)): under honest public
keys `vk c = sk c • g₁`, a candidate proof `σ` passes `blsVerifyAgg` if and only if `σ` is the
unique honestly aggregated BLS signature `blsAttest P d H sk S`. -/
theorem blsVerifyAgg_eq_true_iff (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d))
    (σ : P.G₀.Carrier d) (S : Finset C) :
    blsVerifyAgg P d H (blsVerifyKey P d sk) σ S = true ↔ σ = blsAttest P d H sk S := by
  rw [blsVerifyAgg, decide_eq_true_eq, ← pair_blsAttest P d H sk S]
  exact (P.pair_right_generator_injective d).eq_iff

/-- Completeness of set-level BLS multi-signature attestation (`main.tex:62, 255`). -/
theorem blsSetScheme_isComplete (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsSetScheme P d H sk).IsComplete := by
  rw [SetAttestationScheme.isComplete_iff]
  intro S
  exact (blsVerifyAgg_eq_true_iff P d H sk _ S).mpr rfl

/-- Completeness of sequence-level BLS multi-signature attestation (`main.tex:244-255`). -/
theorem blsListScheme_isComplete (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsListScheme P d H sk).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp only [blsListScheme_verify, blsListScheme_attest, blsVerifyAggList, blsAttestList,
    blsAggSigList, decide_eq_true_eq]
  induction cs with
  | nil =>
    simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih,
      blsSignComponent, blsVerifyKey, map_smul, LinearMap.smul_apply]

/-- Master-key single-pairing simplification (`main.tex:246` comment: "`SK_i` could be unique per
component or a master key"): when all components share a master verification key `vk₀`, aggregate
verification reduces to a single pairing comparison `e(σ, g₁) = e(∑_{c ∈ S} H(c), vk₀)`. -/
theorem blsVerifyAgg_masterKey_iff (H : C → P.G₀.Carrier d) (vk₀ : P.G₁.Carrier d)
    (σ : P.G₀.Carrier d) (S : Finset C) :
    blsVerifyAgg P d H (fun _ ↦ vk₀) σ S = true ↔
      P.pair d σ (P.G₁.generator d) = P.pair d (∑ c ∈ S, H c) vk₀ := by
  have hsum : ∑ c ∈ S, P.pair d (H c) vk₀ = P.pair d (∑ c ∈ S, H c) vk₀ := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, LinearMap.add_apply, ih]
  rw [blsVerifyAgg, decide_eq_true_eq, hsum]

/-- Sharp disjoint composability of BLS multi-signature attestation (`main.tex:69, 259, 291`):
for disjoint component sets `S₁, S₂`, `A(S₁ ∪ S₂) = A(S₁) + A(S₂)`. -/
theorem blsSetScheme_isDisjointlyComposable [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsSetScheme P d H sk).IsDisjointlyComposable (· + ·) := by
  rw [SetAttestationScheme.isDisjointlyComposable_iff]
  intro S₁ S₂ hdisj
  exact Finset.sum_union hdisj

/-- Order independence of Algorithm 3 (`main.tex:75, 259`, eq. (4)): permuting components yields
the exact same aggregated BLS signature because group addition in `G₀` is commutative and
associative. -/
theorem blsListScheme_isOrderIndependent (H : C → P.G₀.Carrier d)
    (sk : C → ZMod (P.G₀.order d)) :
    (blsListScheme P d H sk).IsOrderIndependent := by
  rw [AttestationScheme.isOrderIndependent_iff]
  intro l₁ l₂ hperm
  simp only [blsListScheme_attest, blsAttestList, blsAggSigList]
  exact (hperm.map (blsSignComponent P d H sk)).sum_eq

/-- Transitivity of BLS multi-signature attestation (`main.tex:81, 293`, eq. (5)). -/
theorem blsSetScheme_isTransitive [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsSetScheme P d H sk).IsTransitive :=
  SetAttestationScheme.isTransitive_of_isComplete (blsSetScheme_isComplete P d H sk)

/-- Determinism of BLS multi-signature attestation (`main.tex:87`, eq. (6)). -/
theorem blsSetScheme_isDeterministic (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsSetScheme P d H sk).IsDeterministic :=
  (blsSetScheme P d H sk).isDeterministic

/-- Fresh incremental inclusion for BLS multi-signature attestation (`main.tex:93`, eq. (7)):
adding a new component `c ∉ S` adds its individual signature to `A(S)`. -/
theorem blsSetScheme_hasFreshInclusion [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d)) :
    (blsSetScheme P d H sk).HasFreshInclusion (· + ·) :=
  SetAttestationScheme.hasFreshInclusion_of_isDisjointlyComposable
    (blsSetScheme_isDisjointlyComposable P d H sk)

/-- Runtime incremental updates for BLS multi-signature attestation (`main.tex:97, 340-391`,
Figure 3): folding signature additions over fresh distinct components yields a valid aggregate
signature for `S₀ ∪ updates.toFinset`. -/
theorem bls_incremental_updates [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d))
    (S₀ : Finset C) (updates : List C) (hnodup : updates.Nodup)
    (hfresh : ∀ c ∈ updates, c ∉ S₀) :
    blsVerifyAgg P d H (blsVerifyKey P d sk)
      (updates.foldl (fun acc c ↦ acc + blsSignComponent P d H sk c) (blsAttest P d H sk S₀))
      (S₀ ∪ updates.toFinset) = true := by
  have hval := incremental_attestation_valid
    (blsSetScheme_hasFreshInclusion P d H sk)
    (blsSetScheme_isComplete P d H sk) S₀ updates hnodup hfresh
  simpa only [blsSetScheme_verify, blsSetScheme_attest, blsAttest, Finset.sum_singleton] using hval

/-- Four-subsystem LLM attestation composition via BLS multi-signatures (`main.tex:336`,
Section V.A). -/
theorem bls_llm_compose [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d))
    {S_env S_hw S_model S_lib : Finset C}
    (h12 : Disjoint S_env S_hw)
    (h13 : Disjoint S_env S_model) (h23 : Disjoint S_hw S_model)
    (h14 : Disjoint S_env S_lib) (h24 : Disjoint S_hw S_lib) (h34 : Disjoint S_model S_lib) :
    blsAttest P d H sk (S_env ∪ S_hw ∪ S_model ∪ S_lib) =
      blsAttest P d H sk S_env + blsAttest P d H sk S_hw +
        blsAttest P d H sk S_model + blsAttest P d H sk S_lib :=
  llm_attestation_compose (blsSetScheme_isDisjointlyComposable P d H sk)
    h12 h13 h23 h14 h24 h34

/-! ### Formalization Note: Overlapping Composability Obstruction -/

/-- Counterexample (`## Formalization Notes`, `main.tex:69`, eq. (3)): whenever some component `c`
has a non-zero BLS signature `sk c • H c ≠ 0`, literal overlapping composability without
disjointness fails at `S₁ = S₂ = {c}` because group addition is not idempotent. -/
theorem blsSetScheme_not_overlapping_composable [DecidableEq C]
    (H : C → P.G₀.Carrier d) (sk : C → ZMod (P.G₀.order d))
    {c : C} (hne : blsSignComponent P d H sk c ≠ 0) :
    ¬ (blsSetScheme P d H sk).IsComposable (· + ·) := by
  apply not_isComposable_of_non_idempotent (S := {c})
  simp only [blsSetScheme_attest, blsAttest, Finset.sum_singleton]
  intro hadd
  exact hne (add_left_cancel (hadd.trans (add_zero _).symm))

/-! ### Section IV Security: Co-CDH Reduction in the Random-Oracle Model -/

/-- EUF-CMA security of native BLS signatures under the co-CDH assumption in the random-oracle
model (`main.tex:297`, Section IV): directly invokes
`Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`. -/
theorem bls_eufCma_of_coCDH (P : Cslib.Crypto.DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n ↦ PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n ↦ (P.G₀.encDesc (description n)).length) :
    ROMSignature.EUFCMA
      (fun n ↦ ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n ↦ P.blsNativeROMScheme n (description n)) :=
  Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescription

/-- SUF-CMA security of native BLS signatures under the co-CDH assumption in the random-oracle
model (`main.tex:297`, Section IV): directly invokes
`Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme`. -/
theorem bls_sufCma_of_coCDH (P : Cslib.Crypto.DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n ↦ PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n ↦ (P.G₀.encDesc (description n)).length) :
    ROMSignature.SUFCMA
      (fun n ↦ ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n ↦ P.blsNativeROMScheme n (description n)) :=
  Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme P hCoCDH hdescription

end Algorithm3

/-! ### Concrete `Cslib.Crypto.PairingGroupFamily` Witness over `ZMod 7` -/

/-- Trivial encoding of the singleton parameter type `Unit` for `zmod7GroupFamily`. -/
@[expose]
def zmod7EncDesc : Unit ↪ List Bool where
  toFun _ := []
  inj' _ _ _ := rfl

/-- Encoded addition modulo `7` on `zmod7GroupFamily`. -/
@[expose]
def zmod7Add : Unit × List Bool × List Bool → List Bool
  | (_, x, y) => ((ofBits x + ofBits y) % 7).bits

/-- Encoded scalar multiplication modulo `7` on `zmod7GroupFamily`. -/
@[expose]
def zmod7Smul : Unit × ℕ × List Bool → List Bool
  | (_, a, x) => ((a * ofBits x) % 7).bits

/-- Encoded bilinear pairing `(x, y) ↦ x * y mod 7` on `zmod7PairingGroupFamily`. -/
@[expose]
def zmod7PairEncoded : Unit × List Bool × List Bool → List Bool
  | (_, x, y) => ((ofBits x * ofBits y) % 7).bits

/-- Encoded addition modulo `7` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Add :
    ComputableInPolyTime zmod7Add (encDescBitsPair zmod7EncDesc) encBits := by
  change ComputableInPolyTime (fun p : Unit × List Bool × List Bool ↦
    ((ofBits p.2.1 + ofBits p.2.2) % 7).bits)
    (encPair zmod7EncDesc (encPair encBits encBits)) encBits
  have hmod : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool ↦ (ofBits p.2.1 + ofBits p.2.2) % 7)
      (encPair zmod7EncDesc (encPair encBits encBits)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (ComputableInPolyTime.const 7)
  simpa only [encNat_apply, Function.comp_def] using hmod.encoding_comp

/-- Encoded scalar multiplication modulo `7` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Smul :
    ComputableInPolyTime zmod7Smul (encPair zmod7EncDesc (encPair encNat encBits)) encBits := by
  change ComputableInPolyTime (fun p : Unit × ℕ × List Bool ↦
    ((p.2.1 * ofBits p.2.2) % 7).bits)
    (encPair zmod7EncDesc (encPair encNat encBits)) encBits
  have hmod : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool ↦ (p.2.1 * ofBits p.2.2) % 7)
      (encPair zmod7EncDesc (encPair encNat encBits)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (ComputableInPolyTime.const 7)
  simpa only [encNat_apply, Function.comp_def] using hmod.encoding_comp

/-- Encoded bilinear pairing modulo `7` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7PairEncoded :
    ComputableInPolyTime zmod7PairEncoded (encDescBitsPair zmod7EncDesc) encBits := by
  change ComputableInPolyTime (fun p : Unit × List Bool × List Bool ↦
    ((ofBits p.2.1 * ofBits p.2.2) % 7).bits)
    (encPair zmod7EncDesc (encPair encBits encBits)) encBits
  have hmod : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool ↦ (ofBits p.2.1 * ofBits p.2.2) % 7)
      (encPair zmod7EncDesc (encPair encBits encBits)) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (ComputableInPolyTime.const 7)
  simpa only [encNat_apply, Function.comp_def] using hmod.encoding_comp

/-- Concrete `Cslib.Crypto.PrimeOrderGroupFamily` of prime order `7` (`ZMod 7` under addition),
used to instantiate `zmod7PairingGroupFamily` for unconditional non-vacuity verification. -/
@[expose]
def zmod7GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := zmod7EncDesc
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  generator _ := 1
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := x.val.bits
  encode_injective _ _ _ h := ZMod.val_injective 7 (encNat.injective h)
  add := zmod7Add
  add_encode _ x y := by
    simp [zmod7Add, ofBits_bits, ZMod.val_add]
  smul := zmod7Smul
  smul_encode _ a x := by
    change ((a * ofBits x.val.bits) % 7).bits = (((a : ZMod 7) * x).val).bits
    rw [ofBits_bits, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 7
  computableInPolyTime_generator := ComputableInPolyTime.const (1 : ℕ).bits
  computableInPolyTime_add := computableInPolyTime_zmod7Add
  computableInPolyTime_smul := computableInPolyTime_zmod7Smul

/-- Bilinear multiplication map `(a, b) ↦ a * b` on `ZMod 7`. -/
private def zmod7PairMap : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 :=
  LinearMap.mk₂ (ZMod 7) (· * ·) add_mul
    (fun c x y ↦ by simp [smul_eq_mul, mul_assoc])
    mul_add
    (fun c x y ↦ by simp [smul_eq_mul, mul_left_comm])

private theorem zmod7PairMap_apply (u v : ZMod 7) : zmod7PairMap u v = u * v :=
  LinearMap.mk₂_apply _ _ u v

private theorem zmod7PairEncoded_encode (u v : ZMod 7) :
    zmod7PairEncoded ((), u.val.bits, v.val.bits) = (zmod7PairMap u v).val.bits := by
  rw [zmod7PairMap_apply, zmod7PairEncoded, ofBits_bits, ofBits_bits, ZMod.val_mul]

/-- Concrete `Cslib.Crypto.PairingGroupFamily` of prime order `7` (`G₀ = G₁ = GT = ZMod 7` with
bilinear pairing `(a, b) ↦ a * b`), providing a non-degenerate algebraic witness for BLS
multi-signature and integrated attestation theorems. -/
def zmod7PairingGroupFamily : Cslib.Crypto.PairingGroupFamily where
  G₀ := zmod7GroupFamily
  G₁ := zmod7GroupFamily.self
  GT := zmod7GroupFamily.self
  pair _ := zmod7PairMap
  pair_generator _ := zmod7PairMap_apply 1 1 ▸ mul_one (1 : ZMod 7)
  pairEncoded := zmod7PairEncoded
  pairEncoded_encode _ u v := zmod7PairEncoded_encode u v
  computableInPolyTime_pairEncoded := computableInPolyTime_zmod7PairEncoded

/-- `zmod7PairingGroupFamily` has a non-empty parameter space. -/
theorem zmod7PairingGroupFamily_nonempty_desc : Nonempty zmod7PairingGroupFamily.G₀.Desc :=
  ⟨()⟩

private theorem bls_nonvacuity_of_pairing (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)
    (hord : 2 < P.G₀.order d) :
    ∃ (H : Fin 4 → P.G₀.Carrier d) (sk : Fin 4 → ZMod (P.G₀.order d)),
      let S₁ : Finset (Fin 4) := {0, 1}
      let S₂ : Finset (Fin 4) := {2, 3}
      (blsSetScheme P d H sk).IsComplete ∧
        (blsSetScheme P d H sk).IsDisjointlyComposable (· + ·) ∧
        (blsListScheme P d H sk).IsOrderIndependent ∧
        blsAttest P d H sk (S₁ ∪ S₂) = blsAttest P d H sk S₁ + blsAttest P d H sk S₂ ∧
        blsVerifyAgg P d H (blsVerifyKey P d sk) (blsAttest P d H sk (S₁ ∪ S₂)) (S₁ ∪ S₂) =
          true ∧
        ¬ (blsSetScheme P d H sk).IsComposable (· + ·) := by
  let H : Fin 4 → P.G₀.Carrier d :=
    fun i ↦ ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)) • P.G₀.generator d
  let sk : Fin 4 → ZMod (P.G₀.order d) :=
    fun i ↦ ((i.val + 2 : ℕ) : ZMod (P.G₀.order d))
  refine ⟨H, sk, blsSetScheme_isComplete P d H sk,
    blsSetScheme_isDisjointlyComposable P d H sk,
    blsListScheme_isOrderIndependent P d H sk, ?_, ?_, ?_⟩
  · exact (SetAttestationScheme.isDisjointlyComposable_iff _ _).mp
      (blsSetScheme_isDisjointlyComposable P d H sk) {0, 1} {2, 3} (by decide)
  · exact (blsVerifyAgg_eq_true_iff P d H sk _ _).mpr rfl
  · apply blsSetScheme_not_overlapping_composable P d H sk (c := 0)
    have h2ne : ((2 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
      intro h2
      have hdvd : P.G₀.order d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (P.G₀.order d)).mp h2
      have hle : P.G₀.order d ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h1ne : ((1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
      intro h1
      have hdvd : P.G₀.order d ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (P.G₀.order d)).mp h1
      have hle : P.G₀.order d ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hne : ((2 : ℕ) : ZMod (P.G₀.order d)) * ((1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 :=
      mul_ne_zero h2ne h1ne
    intro hzero
    have hzero' :
        (((2 : ℕ) : ZMod (P.G₀.order d)) * ((1 : ℕ) : ZMod (P.G₀.order d))) •
          P.G₀.generator d = 0 := by
      simpa only [blsSignComponent, H, sk, Fin.val_zero, zero_add, smul_smul] using hzero
    have hinv := congrArg ((((2 : ℕ) : ZMod (P.G₀.order d)) *
        ((1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • ·) hzero'
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    exact P.G₀.generator_ne_zero d hinv

/-- Unconditional joint non-vacuity of the BLS multi-signature attestation module: exhibits a
concrete prime-order `Cslib.Crypto.PairingGroupFamily` (`zmod7PairingGroupFamily`), parameters `d`,
component hash `H`, and keys `sk` on a four-component system `{0, 1, 2, 3}` satisfying
completeness, disjoint composability, order independence, verification, and the overlapping-union
non-idempotence counterexample simultaneously. -/
theorem bls_nonvacuity :
    ∃ (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)
      (H : Fin 4 → P.G₀.Carrier d) (sk : Fin 4 → ZMod (P.G₀.order d)),
      let S₁ : Finset (Fin 4) := {0, 1}
      let S₂ : Finset (Fin 4) := {2, 3}
      (blsSetScheme P d H sk).IsComplete ∧
        (blsSetScheme P d H sk).IsDisjointlyComposable (· + ·) ∧
        (blsListScheme P d H sk).IsOrderIndependent ∧
        blsAttest P d H sk (S₁ ∪ S₂) = blsAttest P d H sk S₁ + blsAttest P d H sk S₂ ∧
        blsVerifyAgg P d H (blsVerifyKey P d sk) (blsAttest P d H sk (S₁ ∪ S₂)) (S₁ ∪ S₂) =
          true ∧
        ¬ (blsSetScheme P d H sk).IsComposable (· + ·) :=
  ⟨zmod7PairingGroupFamily, (), bls_nonvacuity_of_pairing zmod7PairingGroupFamily () (by decide)⟩

end Papers.arxiv_2603_02451
