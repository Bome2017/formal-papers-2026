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
public import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Cryptographic Accumulator-Based Composable Attestation (Algorithm 2 & Section IV)

Formalizes Section III.B (Algorithm 2, `main.tex:204-232`) and the
accumulator composability, transitivity, constant-size inclusion, dynamic witness update, and
Strong RSA security analysis of Section IV (`main.tex:291-297`) of Sheng Sun and Sarah Evans,
*Composable Attestation: A Generalized Framework for Continuous and Incremental Trust in AI-Driven
Distributed Systems* (`arXiv:2603.02451`), built directly on the upstream group-of-unknown-order
(RSA) accumulator `CslibFrontier.Crypto.Computational.GUOAccumulator` and
`CslibFrontier.Crypto.Computational.GUOAccumulator.Security`.

## Main definitions

* `Papers.arxiv_2603_02451.accInit`, `accAdd`, `accAttestList`, `accAttest`,
  `accGenerateWitness`, `accVerifyInclusion`: the operations `AccInit`, `AccAdd`, `AccWit`, and
  `AccVerify` of Algorithm 2 (`main.tex:207-229`) instantiated over `(ℤ/Nℤ)ˣ` via
  `Cslib.Crypto.guoCommit`, `Cslib.Crypto.guoSubsetWitness`, and `Cslib.Crypto.guoVerifySubset`.
* `Papers.arxiv_2603_02451.accSetScheme`, `accListScheme`: set-level and sequence-level
  attestation schemes backed by the GUO accumulator.

## Main results

* `Papers.arxiv_2603_02451.accAttestList_eq_guoCommit`: exact equivalence between the iterative
  Algorithm 2 loop (`foldl accAdd`) and `Cslib.Crypto.guoCommit` on duplicate-free component lists.
* `Papers.arxiv_2603_02451.accListScheme_isOrderIndependent`: order independence (eq. (4)) for
  all component permutations.
* `Papers.arxiv_2603_02451.accSetScheme_hasIncrementalUpdate`: dynamic fresh inclusion
  `A(S ∪ {c}) = AccAdd(A(S), c)` (`main.tex:93, 205, 291`), via `Cslib.Crypto.guoCommit_insert`.
* `Papers.arxiv_2603_02451.acc_disjoint_batch_compose`: disjoint batch update
  `A(S₁ ∪ S₂) = A(S₁) ^ E(S₂) mod N`.
* `Papers.arxiv_2603_02451.acc_verifyInclusion_correct`, `acc_witness_update_valid`,
  `acc_subset_transitivity`, `acc_witness_aggregation`: honest membership verification, `O(1)`
  dynamic witness update upon adding a fresh component, subset verification splitting
  (transitivity), and witness aggregation via Shamir's trick (`Cslib.Crypto.guoVerifySubset_split`
  and `Cslib.Crypto.guoVerifySubset_commonRoot`).
* `Papers.arxiv_2603_02451.acc_proof_lt_modulus`, `acc_witness_lt_modulus`: constant-size
  (`O(1)`, bounded by `N` independent of `|S|`) accumulator proofs and inclusion witnesses
  (`main.tex:205, 295`).
* `Papers.arxiv_2603_02451.acc_duplicate_add_ne`: formalization-note counterexample proving
  that `AccAdd` requires freshness (`c ∉ S`).
* `Papers.arxiv_2603_02451.acc_secure_under_strongRSA`: security under the Strong RSA
  assumption (`main.tex:297`), invoking `Cslib.Crypto.StrongRSA.negligible_guoAccumulatorGame`.
* `Papers.arxiv_2603_02451.acc_nonvacuity`: unconditional joint non-vacuity witness on a
  concrete four-component RSA modulus `N = 35`, base `g = 2`.
-/

public section

namespace Papers.arxiv_2603_02451

open Cslib.Crypto Turing.MultiTapeTM

universe u

section Algorithm2

variable {X : Type u}

/-- `AccInit()` of Algorithm 2 (`main.tex:214`): initial empty-set accumulator `g ^ 1 mod N`
(matching `Cslib.Crypto.guoCommit N g H ∅`). -/
@[expose]
def accInit (N g : ℕ) : ℕ :=
  powMod N g 1

/-- `AccAdd(acc, C)` of Algorithm 2 (`main.tex:216`): raise the accumulator value to `H(C)` modulo
`N`. -/
@[expose]
def accAdd (N : ℕ) (H : X → ℕ) (acc : ℕ) (c : X) : ℕ :=
  powMod N acc (H c)

/-- Iterative accumulator proof generation loop of Algorithm 2 (`main.tex:214-219`): initialize via
`accInit` and fold `accAdd` across the list of components. -/
@[expose]
def accAttestList (N g : ℕ) (H : X → ℕ) (cs : List X) : ℕ :=
  cs.foldl (accAdd N H) (accInit N g)

/-- Finite-set accumulator proof `π_acc` (`main.tex:212`): direct alias to
`Cslib.Crypto.guoCommit`. -/
abbrev accAttest (N g : ℕ) (H : X → ℕ) (S : Finset X) : ℕ :=
  Cslib.Crypto.guoCommit N g H S

/-- `GenerateWitness(π_acc, C_k)` of Algorithm 2 (`main.tex:222-223`): membership witness for
component `c` in `S`, via `Cslib.Crypto.guoSubsetWitness`. -/
abbrev accGenerateWitness [DecidableEq X] (N g : ℕ) (H : X → ℕ) (S : Finset X) (c : X) : ℕ :=
  Cslib.Crypto.guoSubsetWitness N g H S {c}

/-- `VerifyInclusion(π_acc, C_k, witness_k)` of Algorithm 2 (`main.tex:226-227`): check
`witness ^ H(c) ≡ π_acc [MOD N]` via `Cslib.Crypto.guoVerifySubset`. -/
abbrev accVerifyInclusion (N : ℕ) (H : X → ℕ) (acc : ℕ) (c : X) (wit : ℕ) : Bool :=
  Cslib.Crypto.guoVerifySubset N acc (H c) wit

/-- Set-level `SetAttestationScheme` for the GUO accumulator (`main.tex:207-229`). -/
@[expose, simps]
def accSetScheme (N g : ℕ) (H : X → ℕ) : SetAttestationScheme X ℕ where
  attest S := accAttest N g H S
  verify pi S := pi == accAttest N g H S

/-- Sequence-level `AttestationScheme` for the iterative Algorithm 2 loop (`main.tex:214-219`). -/
@[expose, simps]
def accListScheme (N g : ℕ) (H : X → ℕ) : AttestationScheme X ℕ where
  attest cs := accAttestList N g H cs
  verify pi cs := pi == accAttestList N g H cs

private theorem foldl_accAdd_powMod (N g : ℕ) (H : X → ℕ) (e : ℕ) (cs : List X) :
    cs.foldl (accAdd N H) (powMod N g e) = powMod N g (e * (cs.map H).prod) := by
  induction cs generalizing e with
  | nil =>
    simp
  | cons c rest ih =>
    simp only [List.foldl_cons, accAdd, powMod_powMod, List.map_cons, List.prod_cons]
    rw [ih (e * H c), mul_assoc]

/-- Adding a single component to `accInit N g` yields the singleton GUO accumulator commitment
`Cslib.Crypto.guoCommit N g H {c}` (`main.tex:275-277`). -/
theorem accAdd_accInit_eq_guoCommit_singleton (N g : ℕ) (H : X → ℕ) (c : X) :
    accAdd N H (accInit N g) c = Cslib.Crypto.guoCommit N g H {c} := by
  rw [accAdd, accInit, powMod_powMod, one_mul, Cslib.Crypto.guoCommit, Cslib.Crypto.guoExponent,
    Finset.prod_singleton]

/-- Closed-form evaluation of the Algorithm 2 fold loop: `accAttestList N g H cs` equals
`powMod N g (cs.map H).prod`. -/
theorem accAttestList_eq_powMod (N g : ℕ) (H : X → ℕ) (cs : List X) :
    accAttestList N g H cs = powMod N g (cs.map H).prod := by
  simpa only [accAttestList, accInit, one_mul] using foldl_accAdd_powMod N g H 1 cs

/-- Exact equivalence between the iterative Algorithm 2 loop (`accAttestList`) and
`Cslib.Crypto.guoCommit` on every duplicate-free component list (`main.tex:214-219`). -/
theorem accAttestList_eq_guoCommit [DecidableEq X] (N g : ℕ) (H : X → ℕ)
    {cs : List X} (hnodup : cs.Nodup) :
    accAttestList N g H cs = Cslib.Crypto.guoCommit N g H cs.toFinset := by
  rw [accAttestList_eq_powMod, Cslib.Crypto.guoCommit, Cslib.Crypto.guoExponent,
    List.prod_toFinset H hnodup]

/-- Completeness of the set-level GUO accumulator scheme. -/
theorem accSetScheme_isComplete (N g : ℕ) (H : X → ℕ) :
    (accSetScheme N g H).IsComplete := by
  rw [SetAttestationScheme.isComplete_iff]
  intro S
  simp

/-- Completeness of the sequence-level Algorithm 2 accumulator scheme. -/
theorem accListScheme_isComplete (N g : ℕ) (H : X → ℕ) :
    (accListScheme N g H).IsComplete := by
  rw [AttestationScheme.isComplete_iff]
  intro cs
  simp

/-- Order independence of Algorithm 2 (`main.tex:75, 205`, eq. (4)): permuting the component list
always produces the exact same accumulator value, even before deduplication. -/
theorem accListScheme_isOrderIndependent (N g : ℕ) (H : X → ℕ) :
    (accListScheme N g H).IsOrderIndependent := by
  rw [AttestationScheme.isOrderIndependent_iff]
  intro l₁ l₂ hperm
  simp only [accListScheme_attest, accAttestList_eq_powMod]
  rw [(hperm.map H).prod_eq]

/-- Transitivity of the set-level GUO accumulator scheme (`main.tex:81`, eq. (5)). -/
theorem accSetScheme_isTransitive [DecidableEq X] (N g : ℕ) (H : X → ℕ) :
    (accSetScheme N g H).IsTransitive :=
  SetAttestationScheme.isTransitive_of_isComplete (accSetScheme_isComplete N g H)

/-- Determinism of the GUO accumulator scheme (`main.tex:87`, eq. (6)). -/
theorem accSetScheme_isDeterministic (N g : ℕ) (H : X → ℕ) :
    (accSetScheme N g H).IsDeterministic :=
  (accSetScheme N g H).isDeterministic

/-- Dynamic incremental inclusion (`main.tex:93, 205, 291`): adding a fresh component `c ∉ S`
updates the accumulator in one modular exponentiation via `accAdd`, directly invoking
`Cslib.Crypto.guoCommit_insert`. -/
theorem accSetScheme_hasIncrementalUpdate [DecidableEq X] (N g : ℕ) (H : X → ℕ) :
    (accSetScheme N g H).HasIncrementalUpdate (accAdd N H) := by
  rw [SetAttestationScheme.hasIncrementalUpdate_iff]
  intro S c hc
  exact Cslib.Crypto.guoCommit_insert N g H hc

/-- Multi-step runtime incremental accumulator update (`main.tex:97, 340-391`): folding `accAdd`
over a list of pairwise distinct fresh components updates `guoCommit N g H S₀` to
`guoCommit N g H (S₀ ∪ updates.toFinset)`. -/
theorem acc_incremental_updates [DecidableEq X] (N g : ℕ) (H : X → ℕ)
    (S₀ : Finset X) (updates : List X) (hnodup : updates.Nodup)
    (hfresh : ∀ c ∈ updates, c ∉ S₀) :
    updates.foldl (accAdd N H) (Cslib.Crypto.guoCommit N g H S₀) =
      Cslib.Crypto.guoCommit N g H (S₀ ∪ updates.toFinset) :=
  incremental_update_foldl (accSetScheme_hasIncrementalUpdate N g H) S₀ updates hnodup hfresh

/-- Disjoint batch composition (`main.tex:69, 291`): for disjoint component sets `S₁, S₂`, the
accumulator of `S₁ ∪ S₂` is `A(S₁)` raised to `guoExponent H S₂` modulo `N`. -/
theorem acc_disjoint_batch_compose [DecidableEq X] (N g : ℕ) (H : X → ℕ)
    {S₁ S₂ : Finset X} (hdisj : Disjoint S₁ S₂) :
    Cslib.Crypto.guoCommit N g H (S₁ ∪ S₂) =
      powMod N (Cslib.Crypto.guoCommit N g H S₁) (Cslib.Crypto.guoExponent H S₂) := by
  rw [Cslib.Crypto.guoCommit, Cslib.Crypto.guoCommit, powMod_powMod,
    Cslib.Crypto.guoExponent, Cslib.Crypto.guoExponent, Cslib.Crypto.guoExponent,
    Finset.prod_union hdisj]

/-- Honest component inclusion verification (`main.tex:222-227`): for `c ∈ S`, `accGenerateWitness`
passes `accVerifyInclusion`, directly invoking `Cslib.Crypto.guoVerifySubset_singleton`. -/
theorem acc_verifyInclusion_correct [DecidableEq X] (N g : ℕ) (H : X → ℕ)
    {S : Finset X} {c : X} (hc : c ∈ S) :
    accVerifyInclusion N H (accAttest N g H S) c (accGenerateWitness N g H S c) = true :=
  Cslib.Crypto.guoVerifySubset_singleton N g H hc

/-- Dynamic `O(1)` witness update (`main.tex:205, 295`): when a fresh component `c' ∉ S` is added
to the accumulator, any existing membership witness `w` for `c ∈ S` updates to `powMod N w (H c')`
and verifies against `guoCommit N g H (insert c' S)`. -/
theorem acc_witness_update_valid [DecidableEq X] (N g : ℕ) (H : X → ℕ)
    {S : Finset X} {c c' : X} (hc' : c' ∉ S) {w : ℕ}
    (hw : accVerifyInclusion N H (Cslib.Crypto.guoCommit N g H S) c w = true) :
    accVerifyInclusion N H (Cslib.Crypto.guoCommit N g H (insert c' S)) c
      (powMod N w (H c')) = true := by
  simp only [accVerifyInclusion, Cslib.Crypto.guoVerifySubset, beq_iff_eq] at hw ⊢
  rw [Cslib.Crypto.guoCommit_insert N g H hc', powMod_powMod, mul_comm, ← powMod_powMod, hw]

/-- Witness-level subset transitivity (`main.tex:293`, Section IV): if `b` verifies membership of a
disjoint union `S₁ ∪ S₂` against accumulator `c`, then `powMod N b (guoExponent H S₂)` verifies
membership of the subsystem `S₁` against `c` (`Cslib.Crypto.guoVerifySubset_split`). -/
theorem acc_subset_transitivity [DecidableEq X] {N c b : ℕ} {H : X → ℕ}
    {S₁ S₂ : Finset X} (hdisj : Disjoint S₁ S₂)
    (h : Cslib.Crypto.guoVerifySubset N c (Cslib.Crypto.guoExponent H (S₁ ∪ S₂)) b = true) :
    Cslib.Crypto.guoVerifySubset N c (Cslib.Crypto.guoExponent H S₁)
      (powMod N b (Cslib.Crypto.guoExponent H S₂)) = true := by
  rw [Cslib.Crypto.guoExponent, Finset.prod_union hdisj] at h
  exact Cslib.Crypto.guoVerifySubset_split h

/-- Witness aggregation via Shamir's trick (`main.tex:231, 291`): verified witnesses for disjoint
subsets with coprime exponents aggregate into a single witness for their union
(`Cslib.Crypto.guoVerifySubset_commonRoot`). -/
theorem acc_witness_aggregation [DecidableEq X] {N c b₁ b₂ : ℕ} {H : X → ℕ}
    {S₁ S₂ : Finset X} (hdisj : Disjoint S₁ S₂)
    (hcop : Nat.Coprime (Cslib.Crypto.guoExponent H S₁) (Cslib.Crypto.guoExponent H S₂))
    (hc : Nat.Coprime c N)
    (h₁ : Cslib.Crypto.guoVerifySubset N c (Cslib.Crypto.guoExponent H S₁) b₁ = true)
    (h₂ : Cslib.Crypto.guoVerifySubset N c (Cslib.Crypto.guoExponent H S₂) b₂ = true) :
    Cslib.Crypto.guoVerifySubset N c (Cslib.Crypto.guoExponent H (S₁ ∪ S₂))
      (Cslib.Crypto.commonRoot N (Cslib.Crypto.guoExponent H S₁)
        (Cslib.Crypto.guoExponent H S₂) b₁ b₂) = true := by
  rw [Cslib.Crypto.guoExponent, Finset.prod_union hdisj]
  exact Cslib.Crypto.guoVerifySubset_commonRoot hcop hc h₁ h₂

/-- Constant-size (`O(1)`) accumulator proof bound (`main.tex:205, 295`): for any positive modulus
`N`, the accumulator value `guoCommit N g H S` is strictly less than `N`, independent of `|S|`. -/
theorem acc_proof_lt_modulus {N : ℕ} (hN : 0 < N) (g : ℕ) (H : X → ℕ) (S : Finset X) :
    Cslib.Crypto.guoCommit N g H S < N := by
  rw [Cslib.Crypto.guoCommit, powMod_of_ne_zero hN.ne']
  exact Nat.mod_lt _ hN

/-- Constant-size (`O(1)`) inclusion witness bound (`main.tex:205, 295`): for any positive modulus
`N`, every inclusion witness `accGenerateWitness N g H S c` is strictly less than `N`, independent
of `|S|`. -/
theorem acc_witness_lt_modulus [DecidableEq X] {N : ℕ} (hN : 0 < N) (g : ℕ) (H : X → ℕ)
    (S : Finset X) (c : X) :
    accGenerateWitness N g H S c < N := by
  rw [accGenerateWitness, Cslib.Crypto.guoSubsetWitness, powMod_of_ne_zero hN.ne']
  exact Nat.mod_lt _ hN

/-! ### Formalization Note: Freshness Precondition for `AccAdd` -/

/-- Counterexample (`## Formalization Notes`, `main.tex:69, 93, 216`): applying `accAdd` with an
already-present component `c ∈ S` violates `A(insert c S) = AccAdd(A(S), c)`. -/
theorem acc_duplicate_add_ne :
    let N := 15
    let g := 2
    let H : ℕ → ℕ := fun _ ↦ 3
    let S : Finset ℕ := {0}
    accAdd N H (Cslib.Crypto.guoCommit N g H S) 0 ≠
      Cslib.Crypto.guoCommit N g H (insert 0 S) := by
  simp only [accAdd, Cslib.Crypto.guoCommit, Cslib.Crypto.guoExponent, powMod_of_ne_zero
    (by decide : (15 : ℕ) ≠ 0), Finset.insert_eq_of_mem (Finset.mem_singleton_self 0),
    Finset.prod_singleton]
  decide

/-! ### Section IV Security: Strong RSA Reduction -/

/-- Security of the GUO accumulator under the Strong RSA assumption (`main.tex:297`, Section IV):
if `StrongRSA setup` holds and `H : List Bool → ℕ` is polynomial-time computable and never returns
`1`, then every PPT adversary has negligible probability of producing simultaneous valid membership
and non-membership proofs. Directly invokes
`Cslib.Crypto.StrongRSA.negligible_guoAccumulatorGame`. -/
theorem acc_secure_under_strongRSA {setup : ℕ → PMF Cslib.Crypto.GUOParams}
    (h : Cslib.Crypto.StrongRSA setup) {H : List Bool → ℕ} (hH : ∀ x, H x ≠ 1)
    (hHc : ComputableInPolyTime H encBits encNat) {A : Cslib.Crypto.GUOForger} (hA : A.IsPPT) :
    Negligible fun n ↦ Game.succProbability (Cslib.Crypto.guoAccumulatorGame setup H A n) :=
  h.negligible_guoAccumulatorGame hH hHc hA

end Algorithm2

/-! ### Unconditional Non-Vacuity Witness -/

/-- Prime-valued component hash into `{3, 7, 11, 13, 17}` for the concrete RSA modulus `N = 35`. -/
private def samplePrimeHash : ℕ → ℕ
  | 0 => 3
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | _ => 17

/-- Unconditional joint non-vacuity of the accumulator attestation module on RSA modulus `N = 35`
(`5 * 7`), generator `g = 2`, and a four-component system `{0, 1, 2, 3}`: exhibits a prime-valued
hash witnessing loop-commit coincidence, incremental inclusion, witness verification, dynamic
witness update, non-membership verification, and constant-size `< 35` bounds simultaneously. -/
theorem acc_nonvacuity :
    ∃ H : ℕ → ℕ,
      let N := 35
      let g := 2
      let S : Finset ℕ := {0, 1, 2}
      let acc0 := Cslib.Crypto.guoCommit N g H S
      let acc1 := Cslib.Crypto.guoCommit N g H (insert 3 S)
      let w0 := accGenerateWitness N g H S 0
      accAttestList N g H [0, 1, 2] = acc0 ∧
        acc1 = accAdd N H acc0 3 ∧
        accVerifyInclusion N H acc0 0 w0 = true ∧
        accVerifyInclusion N H acc1 0 (powMod N w0 (H 3)) = true ∧
        Cslib.Crypto.guoVerifyNonMem N g acc0 (H 3)
          (Cslib.Crypto.guoNonMemWitness N g (H 3) (Cslib.Crypto.guoExponent H S))
          (-(Cslib.Crypto.guoNonMemCoeff (H 3) (Cslib.Crypto.guoExponent H S) : ℤ)) = true ∧
        acc1 < N ∧ w0 < N := by
  refine ⟨samplePrimeHash, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact accAttestList_eq_guoCommit 35 2 samplePrimeHash (by decide)
  · exact (SetAttestationScheme.hasIncrementalUpdate_iff _ _).mp
      (accSetScheme_hasIncrementalUpdate 35 2 samplePrimeHash) {0, 1, 2} 3 (by decide)
  · exact acc_verifyInclusion_correct 35 2 samplePrimeHash (by decide)
  · exact acc_witness_update_valid 35 2 samplePrimeHash (by decide)
      (acc_verifyInclusion_correct 35 2 samplePrimeHash (by decide))
  · exact Cslib.Crypto.guoVerifyNonMem_guoCommit 35 2 (by decide) (by decide)
      (by intro y hy; fin_cases hy <;> decide)
      (by intro y hy; fin_cases hy <;> decide)
  · exact acc_proof_lt_modulus (by decide) 2 samplePrimeHash _
  · exact acc_witness_lt_modulus (by decide) 2 samplePrimeHash _ 0

end Papers.arxiv_2603_02451
