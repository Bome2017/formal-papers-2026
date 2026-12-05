module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Core Definitions for $q$-ary EAQECCs with Noisy Ebits (`arXiv:2605.23119v1`)

Shared symplectic phase-space, Pauli-group projection/distance, and combination EAQECC-Ne
structures backed by canonical `TauCeti` and `PaperLib` carriers (`TauCeti.symplecticForm`,
`TauCeti.symplecticDual`, `TauCeti.symplecticHull`, `TauCeti.symplecticWeight`, and
`Matrix.quditPauliGroup`).
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Symplectic Phase-Space Carriers -/

/-- The `2n`-dimensional symplectic coordinate space `F^J × F^J` with elements `(a | b)`. -/
abbrev SymplecticSpace (F J : Type*) :=
  (J → F) × (J → F)

/-- Symplectic inner product `⟨(a | b), (a' | b')⟩_s = a · b' - b · a'`. -/
@[expose]
def symplecticInner {F J : Type*} [CommRing F] [Fintype J]
    (x y : SymplecticSpace F J) : F :=
  ∑ j : J, (x.1 j * y.2 j - x.2 j * y.1 j)

/-- Symplectic weight `wt(a | b) = |{j : a_j ≠ 0 ∨ b_j ≠ 0}|`, backed by
`TauCeti.symplecticWeight`. -/
noncomputable def symplecticWeight {F J : Type*} [Field F] [Fintype J]
    (x : SymplecticSpace F J) : ℕ :=
  @TauCeti.symplecticWeight F J _ _ (Classical.decEq F) x

/-- Definitional bridge from `symplecticWeight` to `TauCeti.symplecticWeight`. -/
theorem symplecticWeight_eq_tauCeti {F J : Type*} [Field F] [Fintype J]
    (x : SymplecticSpace F J) :
    symplecticWeight x = @TauCeti.symplecticWeight F J _ _ (Classical.decEq F) x := by rfl

/-- Canonical symplectic bilinear form `B_s((a | b), (a' | b')) = a · b' - b · a'`, backed by
`TauCeti.symplecticForm`. -/
abbrev symplecticBilinForm (F J : Type*) [Field F] [Fintype J] :
    LinearMap.BilinForm F (SymplecticSpace F J) :=
  TauCeti.symplecticForm

/-- Symplectic dual `S^{⊥_s}` of a subspace `S ≤ SymplecticSpace F J`, backed by
`TauCeti.symplecticDual`. -/
abbrev symplecticDual {F J : Type*} [Field F] [Fintype J]
    (S : Submodule F (SymplecticSpace F J)) : Submodule F (SymplecticSpace F J) :=
  TauCeti.symplecticDual S

/-- A subspace `S ≤ SymplecticSpace F J` is totally isotropic if `S ≤ S^{⊥_s}`. -/
@[expose]
def IsSymplecticIsotropic {F J : Type*} [Field F] [Fintype J]
    (S : Submodule F (SymplecticSpace F J)) : Prop :=
  S ≤ symplecticDual S

/-- A subspace `S ≤ SymplecticSpace F J` is non-isotropic (symplectic) if `Disjoint S S^{⊥_s}`. -/
@[expose]
def IsSymplecticNonIsotropic {F J : Type*} [Field F] [Fintype J]
    (S : Submodule F (SymplecticSpace F J)) : Prop :=
  Disjoint S (symplecticDual S)

/-- Symplectic radical `S_I = S ⊓ S^{⊥_s}` of `S`, backed by `TauCeti.symplecticHull`. -/
abbrev symplecticRadical {F J : Type*} [Field F] [Fintype J]
    (S : Submodule F (SymplecticSpace F J)) : Submodule F (SymplecticSpace F J) :=
  TauCeti.symplecticHull S

/-! ### 2. Pauli Group Projection, Centralizers, and Distances -/

section PauliDefs

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- Projective projection `τ : quditPauliGroup α β J → SymplecticSpace F J` sending
`ω_p^{r/2} E_{a,b}` to `(a, b)`. -/
noncomputable def pauliTau {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    SymplecticSpace F J :=
  let h := (Matrix.mem_quditPauliGroup_iff hαβ).mp U.2
  (h.choose_spec.choose, h.choose_spec.choose_spec.choose)

/-- Definitional expansion of `Papers.arxiv_2605_23119.pauliTau`. -/
theorem pauliTau_def {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    pauliTau hαβ U =
      (((Matrix.mem_quditPauliGroup_iff hαβ).mp U.2).choose_spec.choose,
        ((Matrix.mem_quditPauliGroup_iff hαβ).mp U.2).choose_spec.choose_spec.choose) := by rfl

/-- Pauli weight `wt(U) = symplecticWeight (pauliTau hαβ U)` on `quditPauliGroup`. -/
noncomputable def pauliWeight {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) : ℕ :=
  symplecticWeight (pauliTau hαβ U)

/-- Definitional expansion of `Papers.arxiv_2605_23119.pauliWeight`. -/
theorem pauliWeight_def {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (U : Matrix.quditPauliGroup α β J) :
    pauliWeight hαβ U = symplecticWeight (pauliTau hαβ U) := by rfl

/-- Centralizer `C(𝒮)` of a Pauli subgroup `𝒮 ≤ Matrix.quditPauliGroup α β J`. -/
noncomputable def pauliCentralizer {J : Type*} [Fintype J] [DecidableEq J]
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    Subgroup (Matrix.quditPauliGroup α β J) :=
  Subgroup.centralizer (𝒮 : Set (Matrix.quditPauliGroup α β J))

/-- Definitional expansion of `Papers.arxiv_2605_23119.pauliCentralizer`. -/
theorem pauliCentralizer_def {J : Type*} [Fintype J] [DecidableEq J]
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    pauliCentralizer 𝒮 = Subgroup.centralizer (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by rfl

/-- Set of weights of nontrivial logical errors `U ∈ pauliCentralizer 𝒮` with
`pauliTau hαβ U ∉ pauliTau hαβ '' 𝒮`. -/
@[expose]
def logicalErrorWeights {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) : Set ℕ :=
  {w : ℕ | ∃ U ∈ pauliCentralizer 𝒮,
    pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) ∧
    pauliWeight hαβ U = w}

/-- Minimum distance `d = min {wt(g) : g ∈ C(𝒮) \ (Z · 𝒮)}` of a stabilizer code `𝒮`. -/
noncomputable def stabilizerDistance {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) : ℕ :=
  sInf (logicalErrorWeights hαβ 𝒮)

/-- Definitional expansion of `Papers.arxiv_2605_23119.stabilizerDistance`. -/
theorem stabilizerDistance_def {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    stabilizerDistance hαβ 𝒮 = sInf (logicalErrorWeights hαβ 𝒮) := by rfl

/-- Set of weights of nontrivial entanglement-assisted logical errors `U ∈ pauliCentralizer 𝒮`
with `pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 ⊓ pauliCentralizer 𝒮)`. -/
@[expose]
def eaLogicalErrorWeights {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) : Set ℕ :=
  {w : ℕ | ∃ U ∈ pauliCentralizer 𝒮,
    pauliTau hαβ U ∉
      pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
        Set (Matrix.quditPauliGroup α β J)) ∧
    pauliWeight hαβ U = w}

/-- Entanglement-assisted minimum distance `d_{ea} = min {wt(g) : g ∈ C(𝒮) \ (Z · 𝒮_I)}`. -/
noncomputable def eaStabilizerDistance {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) : ℕ :=
  sInf (eaLogicalErrorWeights hαβ 𝒮)

/-- Definitional expansion of `Papers.arxiv_2605_23119.eaStabilizerDistance`. -/
theorem eaStabilizerDistance_def {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    eaStabilizerDistance hαβ 𝒮 = sInf (eaLogicalErrorWeights hαβ 𝒮) := by rfl

/-! ### 3. Combination EAQECC-Ne Structure & Matching Predicates -/

/-- Product group `𝒢 = ℰ_n * ℰ_m` for Alice's `JA` qudits and Bob's `JB` qudits. -/
abbrev CombinedPauliGroup (α β : Module.Basis I (ZMod p) F)
    (JA JB : Type*) [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB] :=
  Matrix.quditPauliGroup α β JA × Matrix.quditPauliGroup α β JB

/-- Definition 5(1): `𝒮b` *matches* `𝒮` (`(𝒮, 𝒮b)` is a matching subgroup). -/
@[expose]
def IsMatchingSubgroup {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB)) : Prop :=
  ∃ (S : Submodule F (SymplecticSpace F JA)) (l c kb : ℕ),
    pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)) ∧
    Module.finrank F (symplecticRadical S) = l ∧
    Module.finrank F S = l + 2 * c ∧
    (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧
    Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)) ∧
    Nat.card 𝒮b * Nat.card F ^ kb = Nat.card F ^ Fintype.card JB ∧
    c ≤ kb

/-- Definition 5(2): `(𝒮, 𝒮b)` is a *faithful* matching subgroup (`d_b ≥ 3`). -/
@[expose]
def IsFaithfulMatchingSubgroup {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB)) : Prop :=
  IsMatchingSubgroup hαβ 𝒮 𝒮b ∧ 3 ≤ stabilizerDistance hαβ 𝒮b

/-- Definition 5(3): `(𝒮, 𝒮b)` is a *properly matching subgroup* (`k_b = c`). -/
@[expose]
def IsProperlyMatchingSubgroup {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB)) : Prop :=
  ∃ (S : Submodule F (SymplecticSpace F JA)) (l c : ℕ),
    pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)) ∧
    Module.finrank F (symplecticRadical S) = l ∧
    Module.finrank F S = l + 2 * c ∧
    (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧
    Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)) ∧
    Nat.card 𝒮b * Nat.card F ^ c = Nat.card F ^ Fintype.card JB

/-- Combination EAQECC with noisy ebits `𝒬_c^{ea} = [[n, k, d_{ea}; c]]_q + [[m, k_b, d_b]]_q`
on Alice's `JA` qudits and Bob's `JB` qudits (Section 3.2). -/
@[ext]
structure EAQECCNe (hαβ : FiniteField.IsTraceDualBasis p α β)
    (JA JB : Type*) [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB] where
  /-- Alice's entanglement-assisted Pauli stabilizer subgroup `𝒮` on `JA`. -/
  aliceStabilizer : Subgroup (Matrix.quditPauliGroup α β JA)
  /-- Bob's Abelian scalar-free Pauli stabilizer subgroup `𝒮^b` on `JB`. -/
  bobStabilizer : Subgroup (Matrix.quditPauliGroup α β JB)
  /-- Combined Abelian scalar-free Pauli stabilizer subgroup on `JA ⊕ JB`. -/
  jointStabilizer : Subgroup (Matrix.quditPauliGroup α β (JA ⊕ JB))
  /-- Symplectic `F`-subspace `S` equal to the `pauliTau` image of `aliceStabilizer`. -/
  aliceSubspace : Submodule F (SymplecticSpace F JA)
  /-- Dimension `l` over `F` of the symplectic radical of `aliceSubspace`. -/
  aliceIsotropicDim : ℕ
  /-- Number `c` of entangled qudit pairs (ebits), satisfying `dim S = l + 2c`. -/
  numEbits : ℕ
  /-- Number `k_b` of logical qudits encoded by Bob's code (`c ≤ k_b`). -/
  bobLogicalDim : ℕ
  alice_tau : pauliTau hαβ '' (aliceStabilizer : Set (Matrix.quditPauliGroup α β JA)) =
    (aliceSubspace : Set (SymplecticSpace F JA))
  alice_isotropic_finrank : Module.finrank F (symplecticRadical aliceSubspace) = aliceIsotropicDim
  alice_finrank : Module.finrank F aliceSubspace = aliceIsotropicDim + 2 * numEbits
  bob_abelian : ∀ U ∈ bobStabilizer, ∀ V ∈ bobStabilizer, Commute U V
  bob_scalarFree : Disjoint bobStabilizer (Subgroup.center (Matrix.quditPauliGroup α β JB))
  bob_card : Nat.card bobStabilizer * Nat.card F ^ bobLogicalDim = Nat.card F ^ Fintype.card JB
  matching : numEbits ≤ bobLogicalDim
  joint_abelian : ∀ U ∈ jointStabilizer, ∀ V ∈ jointStabilizer, Commute U V
  joint_scalarFree : Disjoint jointStabilizer
    (Subgroup.center (Matrix.quditPauliGroup α β (JA ⊕ JB)))
  joint_card :
    Nat.card jointStabilizer = Nat.card F ^ (aliceIsotropicDim + Fintype.card JB + numEbits)
  joint_distance_bound :
    ∀ U ∈ pauliCentralizer jointStabilizer,
      pauliTau hαβ U ∉
        pauliTau hαβ '' (jointStabilizer : Set (Matrix.quditPauliGroup α β (JA ⊕ JB))) →
      min (eaStabilizerDistance hαβ aliceStabilizer)
        (stabilizerDistance hαβ bobStabilizer + 1) ≤ pauliWeight hαβ U
  pure_alice_distance_bound :
    ∀ U ∈ pauliCentralizer jointStabilizer,
      pauliTau hαβ U ∉
        pauliTau hαβ '' (jointStabilizer : Set (Matrix.quditPauliGroup α β (JA ⊕ JB))) →
      (pauliTau hαβ U).1 ∘ Sum.inr = 0 →
      (pauliTau hαβ U).2 ∘ Sum.inr = 0 →
      eaStabilizerDistance hαβ aliceStabilizer ≤ pauliWeight hαβ U

/-- Number of encoded logical qudits `k = n - c - l` of an `EAQECCNe`. -/
@[expose]
def EAQECCNe.codeDim {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    {hαβ : FiniteField.IsTraceDualBasis p α β} (Q : EAQECCNe hαβ JA JB) : ℕ :=
  Fintype.card JA - Q.numEbits - Q.aliceIsotropicDim

/-- Definitional expansion of `Papers.arxiv_2605_23119.EAQECCNe.codeDim`. -/
theorem EAQECCNe.codeDim_def {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] {hαβ : FiniteField.IsTraceDualBasis p α β}
    (Q : EAQECCNe hαβ JA JB) :
    Q.codeDim = Fintype.card JA - Q.numEbits - Q.aliceIsotropicDim := by rfl

end PauliDefs

end Papers.arxiv_2605_23119
