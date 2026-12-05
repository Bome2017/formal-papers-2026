module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Computability.Complexity.RankOneCS
public import Papers.arxiv_2608_09087.Defs
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Cholesky Spectral Certificate and Algebraic Cubic Sponge R1CS

This module formalizes the real Cholesky characterization of the static spectral governance
certificate and the explicit rank-1 constraint system (`R1CS`) for Section 6 of
`arXiv:2608.09087` under standard Lean axioms:

- **Real Cholesky equivalence**: characterization of `S.PosDef` via existence of a
  lower-triangular Cholesky factor `L` with positive diagonal (and equivalently nonzero diagonal)
  satisfying `L * Lᵀ = S`, specializing to
  `γ < gammaCert α_self A ↔ ∃ L, L.IsPosDiagLowerTriangular ∧ L * Lᵀ = α_self • 1 + γ • symPart A`.
- **Algebraic cubic sponge hash and field symmetric part**: construction of `fieldSymPart`,
  `spongeStep`, `hashMsg`, `spongeState`, and `cubicSpongeHash` (a simplified single-wire cubic
  sponge `(s + m + rc)^3`, rather than a full width-$t \ge 3$ MDS-matrix Poseidon permutation)
  absorbing `(A, γ, key)` over any commutative ring or field `F`.
- **Explicit R1CS circuit**: construction of `choleskyCertR1CS` with `choleskyCertNumWit K`
  private witnesses and `choleskyCertConstraints K ≤ 3 * K ^ 3 + 12 * K ^ 2 + 10` constraints,
  canonical witness assembly `choleskyCertWitness` with `@[simp]` extractors, exact
  satisfiability and language characterizations over any field with `2 ≠ 0`, and real
  positive-definiteness / spectral certification soundness.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix
open Computability

/-! ### Section 1: Real Cholesky Equivalence and Spectral Certificate -/

/-- A real `K × K` matrix `S` is positive definite if and only if it admits a lower-triangular
Cholesky factorization `S = L * Lᵀ` with strictly positive diagonal entries. -/
theorem posDef_iff_exists_posDiagLowerTriangular_mul_transpose {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) :
    S.PosDef ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ, L.IsPosDiagLowerTriangular ∧ L * Lᵀ = S := by
  constructor
  · intro hS
    exact ⟨hS.posSemidef.minimalCholesky,
      Matrix.PosSemidef.minimalCholesky_isPosDiag_of_posDef hS,
      hS.posSemidef.minimalCholesky_mul_transpose⟩
  · rintro ⟨L, hL, hLL⟩
    have hrec := (TauCeti.choleskyReconstruction hL.toTauCeti).2
    rwa [TauCeti.choleskyReconstruction_coe, Matrix.IsPosDiagLowerTriangular.coe_toTauCeti,
      hLL] at hrec

/-- A real `K × K` matrix `S` is positive definite if and only if it admits a lower-triangular
factorization `S = L * Lᵀ` with nonzero diagonal entries (sign normalization of columns restores
strictly positive diagonals). -/
theorem posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) :
    S.PosDef ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ L * Lᵀ = S := by
  rw [posDef_iff_exists_posDiagLowerTriangular_mul_transpose]
  constructor
  · rintro ⟨L, hL, hLL⟩
    exact ⟨L, hL.isLowerTriangular, hL.diag_ne_zero, hLL⟩
  · rintro ⟨L, htri, hdiag, hLL⟩
    let L' : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun i j ↦ if 0 < L j j then L i j else -L i j
    refine ⟨L', Matrix.isPosDiagLowerTriangular_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · simp only [L', Matrix.of_apply, htri hij, neg_zero, ite_self]
    · simp only [L', Matrix.of_apply]
      split_ifs with hpos
      · exact hpos
      · have hlt : L i i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hdiag i)
        linarith
    · rw [← hLL]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, L', Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring

/-- Static spectral certificate characterization: for `2 ≤ K`, `0 < α_self`, `0 ≤ γ`, and an
admissible interaction matrix `A`, `γ < gammaCert α_self A` holds if and only if
`α_self • 1 + γ • symPart A` admits a real positive-diagonal Cholesky factor. -/
theorem lt_gammaCert_iff_cholesky {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    γ < gammaCert α_self A ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsPosDiagLowerTriangular ∧
        L * Lᵀ = α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A := by
  rw [lt_gammaCert_iff_posDef hK hα hγ hA, posDef_iff_exists_posDiagLowerTriangular_mul_transpose]

/-- Nonzero-diagonal Cholesky form of the static spectral certificate characterization. -/
theorem lt_gammaCert_iff_nonzeroDiag_cholesky {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    γ < gammaCert α_self A ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
        L * Lᵀ = α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A := by
  rw [lt_gammaCert_iff_posDef hK hα hγ hA,
    posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose]

/-! ### Section 2: Algebraic Cubic Sponge Hash and Field Symmetric Part -/

/-- Symmetric part `(2 : F)⁻¹ • (A + Aᵀ)` of a square matrix over a field `F`. -/
noncomputable def fieldSymPart {F : Type*} [Field F] {K : ℕ}
    (A : Matrix (Fin K) (Fin K) F) : Matrix (Fin K) (Fin K) F :=
  (2 : F)⁻¹ • (A + Aᵀ)

/-- Definitional expansion of `fieldSymPart`. -/
theorem fieldSymPart_def {F : Type*} [Field F] {K : ℕ} (A : Matrix (Fin K) (Fin K) F) :
    fieldSymPart A = (2 : F)⁻¹ • (A + Aᵀ) := by rfl

/-- Entrywise evaluation of `fieldSymPart`. -/
@[simp] theorem fieldSymPart_apply {F : Type*} [Field F] {K : ℕ}
    (A : Matrix (Fin K) (Fin K) F) (i j : Fin K) :
    fieldSymPart A i j = (2 : F)⁻¹ * (A i j + A j i) := by
  simp [fieldSymPart]

/-- Over `ℝ`, `fieldSymPart` coincides with `symPart`. -/
@[simp] theorem fieldSymPart_real_eq_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    fieldSymPart A = symPart A := by
  ext i j; simp [fieldSymPart_apply, symPart_apply]

/-- One absorption round of a simplified width-1 cubic sponge `s ↦ (s + m + rc) ^ 3` (a minimal
algebraic stand-in rather than a width-`t ≥ 3` MDS-matrix Poseidon permutation). -/
def spongeStep {F : Type*} [CommRing F] (rc m s : F) : F := (s + m + rc) ^ 3

/-- Definitional expansion of `spongeStep`. -/
theorem spongeStep_def {F : Type*} [CommRing F] (rc m s : F) :
    spongeStep rc m s = (s + m + rc) ^ 3 := by rfl

/-- Evaluation of `spongeStep`. -/
@[simp] theorem spongeStep_apply {F : Type*} [CommRing F] (rc m s : F) :
    spongeStep rc m s = (s + m + rc) ^ 3 := by rfl

/-- Flattened message stream `(A_{0,0}, …, A_{K-1,K-1}, γ, key)` absorbed by the hash gadget. -/
def hashMsg {F : Type*} {K : ℕ} (A : Matrix (Fin K) (Fin K) F) (γ key : F)
    (t : Fin (K * K + 2)) : F :=
  if h : t.1 < K * K then
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    A ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩
  else if t.1 = K * K then γ
  else key

/-- Definitional expansion of `hashMsg`. -/
theorem hashMsg_def {F : Type*} {K : ℕ} (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    hashMsg A γ key = fun t : Fin (K * K + 2) ↦
      if h : t.1 < K * K then
        have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
        A ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩
      else if t.1 = K * K then γ
      else key := by rfl

/-- Iterated cubic sponge state after absorbing the first `n` message elements. -/
def spongeState {F : Type*} [CommRing F] {K : ℕ} (rc msg : Fin (K * K + 2) → F) : ℕ → F
  | 0 => 0
  | n + 1 =>
    if hn : n < K * K + 2 then
      spongeStep (rc ⟨n, hn⟩) (msg ⟨n, hn⟩) (spongeState rc msg n)
    else spongeState rc msg n

/-- Base state of `spongeState`. -/
@[simp] theorem spongeState_zero {F : Type*} [CommRing F] {K : ℕ}
    (rc msg : Fin (K * K + 2) → F) : spongeState rc msg 0 = 0 := by rfl

/-- One-step recurrence of `spongeState` for in-range absorption indices `n < K * K + 2`. -/
theorem spongeState_succ_of_lt {F : Type*} [CommRing F] {K : ℕ}
    (rc msg : Fin (K * K + 2) → F) {n : ℕ} (hn : n < K * K + 2) :
    spongeState rc msg (n + 1) =
      (spongeState rc msg n + msg ⟨n, hn⟩ + rc ⟨n, hn⟩) ^ 3 := by
  simp [spongeState, hn]

/-- Simplified width-1 iterated cubic sponge hash absorbing `(A, γ, key)` (note that over primes
`p` with `3 ∣ (p - 1)`, such as `p = 1009`, `x ↦ x ^ 3` is 3-to-1 rather than a permutation). -/
def cubicSpongeHash {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A : Matrix (Fin K) (Fin K) F) (γ key : F) : F :=
  spongeState rc (hashMsg A γ key) (K * K + 2)

/-- Definitional expansion of `cubicSpongeHash`. -/
theorem cubicSpongeHash_def {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    cubicSpongeHash rc A γ key = spongeState rc (hashMsg A γ key) (K * K + 2) := by rfl

/-! ### Section 3: Explicit R1CS Circuit Construction for the Cholesky Certificate -/

/-- Number of private witness wires in `choleskyCertR1CS K`. -/
def choleskyCertNumWit (K : ℕ) : ℕ := K ^ 3 + 5 * K ^ 2 + K + 5

/-- Definitional expansion of `choleskyCertNumWit`. -/
theorem choleskyCertNumWit_def (K : ℕ) :
    choleskyCertNumWit K = K ^ 3 + 5 * K ^ 2 + K + 5 := by rfl

/-- Number of rank-1 constraints in `choleskyCertR1CS K`. -/
def choleskyCertConstraints (K : ℕ) : ℕ := K ^ 3 + 5 * K ^ 2 + K + 5

/-- Definitional expansion of `choleskyCertConstraints`. -/
theorem choleskyCertConstraints_def (K : ℕ) :
    choleskyCertConstraints K = K ^ 3 + 5 * K ^ 2 + K + 5 := by rfl

/-- Explicit `O(K ^ 3)` polynomial constraint-count bound independent of model dimension `d`
and live weights. -/
theorem choleskyCertConstraints_le {K : ℕ} (_hK : 1 ≤ K) :
    choleskyCertConstraints K ≤ 3 * K ^ 3 + 12 * K ^ 2 + 10 := by
  dsimp [choleskyCertConstraints]
  have h1 : K ≤ K ^ 2 := by nlinarith
  have h2 : K ^ 2 ≤ K ^ 3 := by nlinarith
  omega

/-- Structured index type for the private witness wires `(A, L, S, P, inv, key, sq, st)`. -/
private abbrev CholeskyWitIdx (K : ℕ) : Type :=
  (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕
    (Fin K × Fin K × Fin K) ⊕ Fin K ⊕ Unit ⊕
    Fin (K * K + 2) ⊕ Fin (K * K + 2)

/-- Structured index type for the 8 constraint blocks of `choleskyCertR1CS K`. -/
private abbrev CholeskyRowIdx (K : ℕ) : Type :=
  (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕ (Fin K × Fin K × Fin K) ⊕
    (Fin K × Fin K) ⊕ Fin K ⊕ Fin (K * K + 2) ⊕ Fin (K * K + 2) ⊕ Unit

private lemma card_choleskyWitIdx (K : ℕ) :
    Fintype.card (CholeskyWitIdx K) = choleskyCertNumWit K := by
  simp only [CholeskyWitIdx, choleskyCertNumWit, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit]
  ring

private lemma card_choleskyRowIdx (K : ℕ) :
    Fintype.card (CholeskyRowIdx K) = choleskyCertConstraints K := by
  simp only [CholeskyRowIdx, choleskyCertConstraints, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit]
  ring

private noncomputable def witEquiv (K : ℕ) : CholeskyWitIdx K ≃ Fin (choleskyCertNumWit K) :=
  Fintype.equivFinOfCardEq (card_choleskyWitIdx K)

private noncomputable def rowEquiv (K : ℕ) : CholeskyRowIdx K ≃ Fin (choleskyCertConstraints K) :=
  Fintype.equivFinOfCardEq (card_choleskyRowIdx K)

private def witA {K : ℕ} (i j : Fin K) : CholeskyWitIdx K := Sum.inl (i, j)
private def witL {K : ℕ} (i j : Fin K) : CholeskyWitIdx K := Sum.inr (Sum.inl (i, j))
private def witS {K : ℕ} (i j : Fin K) : CholeskyWitIdx K := Sum.inr (Sum.inr (Sum.inl (i, j)))
private def witP {K : ℕ} (i j k : Fin K) : CholeskyWitIdx K :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, k))))
private def witInv {K : ℕ} (i : Fin K) : CholeskyWitIdx K :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
private def witKey {K : ℕ} : CholeskyWitIdx K :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
private def witSq {K : ℕ} (t : Fin (K * K + 2)) : CholeskyWitIdx K :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))))
private def witSt {K : ℕ} (t : Fin (K * K + 2)) : CholeskyWitIdx K :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))))

/-- Extract the private interaction matrix `A` from a witness vector `w`. -/
noncomputable def extractA {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F) :
    Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K (witA i j))

/-- Extract the private Cholesky factor `L` from a witness vector `w`. -/
noncomputable def extractL {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F) :
    Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K (witL i j))

/-- Extract the symmetric certificate matrix `S` from a witness vector `w`. -/
noncomputable def extractS {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F) :
    Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K (witS i j))

/-- Extract the Cholesky product witness entries `P (i, j, k)` from `w`. -/
noncomputable def extractP {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F)
    (i j k : Fin K) : F :=
  w (witEquiv K (witP i j k))

/-- Extract the diagonal pivot inverse witness entries `inv i` from `w`. -/
noncomputable def extractInv {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F)
    (i : Fin K) : F :=
  w (witEquiv K (witInv i))

/-- Extract the commitment secret key `key` from a witness vector `w`. -/
noncomputable def extractKey {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F) : F :=
  w (witEquiv K witKey)

/-- Extract the cubic-sponge squaring auxiliary wire `sq t` from `w`. -/
noncomputable def extractSq {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F)
    (t : Fin (K * K + 2)) : F :=
  w (witEquiv K (witSq t))

/-- Extract the cubic-sponge state auxiliary wire `st t` from `w`. -/
noncomputable def extractSt {F : Type*} {K : ℕ} (w : Fin (choleskyCertNumWit K) → F)
    (t : Fin (K * K + 2)) : F :=
  w (witEquiv K (witSt t))

/-- Assemble a canonical R1CS private witness from `(A, L, α_self, γ, key)` over a field `F`. -/
noncomputable def choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F)
    (α_self γ key : F) : Fin (choleskyCertNumWit K) → F :=
  let S : Matrix (Fin K) (Fin K) F := α_self • 1 + γ • fieldSymPart A
  let msg := hashMsg A γ key
  fun idx ↦
    match (witEquiv K).symm idx with
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl (i, j)) => L i j
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => S i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) => L i k * L j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => (L i i)⁻¹
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => key
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) =>
        (spongeState rc msg t.1 + msg t + rc t) ^ 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))) =>
        spongeState rc msg (t.1 + 1)

/-- Extracting `A` from `choleskyCertWitness` recovers `A`. -/
@[simp] theorem extractA_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractA (choleskyCertWitness rc A L α_self γ key) = A := by
  ext i j; simp [extractA, choleskyCertWitness, witA]

/-- Extracting `L` from `choleskyCertWitness` recovers `L`. -/
@[simp] theorem extractL_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractL (choleskyCertWitness rc A L α_self γ key) = L := by
  ext i j; simp [extractL, choleskyCertWitness, witL]

/-- Extracting `S` from `choleskyCertWitness` recovers `α_self • 1 + γ • fieldSymPart A`. -/
@[simp] theorem extractS_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractS (choleskyCertWitness rc A L α_self γ key) = α_self • 1 + γ • fieldSymPart A := by
  ext i j; simp [extractS, choleskyCertWitness, witS]

/-- Extracting `P` from `choleskyCertWitness` recovers `L i k * L j k`. -/
@[simp] theorem extractP_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (i j k : Fin K) :
    extractP (choleskyCertWitness rc A L α_self γ key) i j k = L i k * L j k := by
  simp [extractP, choleskyCertWitness, witP]

/-- Extracting `inv` from `choleskyCertWitness` recovers `(L i i)⁻¹`. -/
@[simp] theorem extractInv_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (i : Fin K) :
    extractInv (choleskyCertWitness rc A L α_self γ key) i = (L i i)⁻¹ := by
  simp [extractInv, choleskyCertWitness, witInv]

/-- Extracting `key` from `choleskyCertWitness` recovers `key`. -/
@[simp] theorem extractKey_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractKey (choleskyCertWitness rc A L α_self γ key) = key := by
  simp [extractKey, choleskyCertWitness, witKey]

/-- Extracting `sq` from `choleskyCertWitness` recovers the squared round input. -/
@[simp] theorem extractSq_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (t : Fin (K * K + 2)) :
    extractSq (choleskyCertWitness rc A L α_self γ key) t =
      (spongeState rc (hashMsg A γ key) t.1 + hashMsg A γ key t + rc t) ^ 2 := by
  simp [extractSq, choleskyCertWitness, witSq]

/-- Extracting `st` from `choleskyCertWitness` recovers
`spongeState rc (hashMsg A γ key) (t.1 + 1)`. -/
@[simp] theorem extractSt_choleskyCertWitness {F : Type*} [Field F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (t : Fin (K * K + 2)) :
    extractSt (choleskyCertWitness rc A L α_self γ key) t =
      spongeState rc (hashMsg A γ key) (t.1 + 1) := by
  simp [extractSt, choleskyCertWitness, witSt]

private def cWire (K : ℕ) : Fin (1 + 3 + choleskyCertNumWit K) := 0
private def pAlpha (K : ℕ) : Fin (1 + 3 + choleskyCertNumWit K) := RankOneCS.pubIdx 0
private def pGamma (K : ℕ) : Fin (1 + 3 + choleskyCertNumWit K) := RankOneCS.pubIdx 1
private def pHash (K : ℕ) : Fin (1 + 3 + choleskyCertNumWit K) := RankOneCS.pubIdx 2
private noncomputable def wWire {K : ℕ} (idx : CholeskyWitIdx K) :
    Fin (1 + 3 + choleskyCertNumWit K) :=
  RankOneCS.witIdx (witEquiv K idx)

private noncomputable def hashMsgRow {F : Type*} [CommRing F] (K : ℕ)
    (t : Fin (K * K + 2)) : Fin (1 + 3 + choleskyCertNumWit K) → F :=
  if h : t.1 < K * K then
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    Pi.single (wWire (witA ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩)) 1
  else if t.1 = K * K then Pi.single (pGamma K) 1
  else Pi.single (wWire witKey) 1

private noncomputable def hashInRow {F : Type*} [CommRing F] (K : ℕ)
    (rc : Fin (K * K + 2) → F) (t : Fin (K * K + 2)) :
    Fin (1 + 3 + choleskyCertNumWit K) → F :=
  (if ht : 0 < t.1 then Pi.single (wWire (witSt ⟨t.1 - 1, by omega⟩)) 1 else 0) +
    hashMsgRow K t + Pi.single (cWire K) (rc t)

private noncomputable def rowU {F : Type*} [CommRing F] (K : ℕ)
    (rc : Fin (K * K + 2) → F) : CholeskyRowIdx K → Fin (1 + 3 + choleskyCertNumWit K) → F
  | Sum.inl (_, _) => Pi.single (pGamma K) 1
  | Sum.inr (Sum.inl (i, j)) => if i < j then Pi.single (cWire K) 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (i, _, k))) => Pi.single (wWire (witL i k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _)))) => Pi.single (cWire K) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Pi.single (wWire (witL i i)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) => hashInRow K rc t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) =>
      Pi.single (wWire (witSq t)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      Pi.single (cWire K) 1

private noncomputable def rowV {F : Type*} [CommRing F] (K : ℕ)
    (rc : Fin (K * K + 2) → F) : CholeskyRowIdx K → Fin (1 + 3 + choleskyCertNumWit K) → F
  | Sum.inl (i, j) => Pi.single (wWire (witA i j)) 1 + Pi.single (wWire (witA j i)) 1
  | Sum.inr (Sum.inl (i, j)) => if i < j then Pi.single (wWire (witL i j)) 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (_, j, k))) => Pi.single (wWire (witL j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) =>
      ∑ k : Fin K, Pi.single (wWire (witP i j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Pi.single (wWire (witInv i)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) => hashInRow K rc t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) => hashInRow K rc t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      Pi.single (wWire (witSt ⟨K * K + 1, by omega⟩)) 1

private noncomputable def rowW {F : Type*} [CommRing F] (K : ℕ) :
    CholeskyRowIdx K → Fin (1 + 3 + choleskyCertNumWit K) → F
  | Sum.inl (i, j) =>
      Pi.single (wWire (witS i j)) 2 - (if i = j then Pi.single (pAlpha K) 2 else 0)
  | Sum.inr (Sum.inl (_, _)) => 0
  | Sum.inr (Sum.inr (Sum.inl (i, j, k))) => Pi.single (wWire (witP i j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => Pi.single (wWire (witS i j)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => Pi.single (cWire K) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) =>
      Pi.single (wWire (witSq t)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) =>
      Pi.single (wWire (witSt t)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) =>
      Pi.single (pHash K) 1

/-- Explicit rank-1 constraint system encoding the Cholesky spectral certificate
`L * Lᵀ = α_self • 1 + γ • fieldSymPart A`, lower-triangularity and non-vanishing pivots of `L`,
and the cubic sponge commitment `cubicSpongeHash rc A γ key = H_pub`, with 3 public inputs
`![α_self, γ, H_pub]`. -/
noncomputable def choleskyCertR1CS {F : Type*} [CommRing F] (K : ℕ)
    (rc : Fin (K * K + 2) → F) :
    RankOneCS F (choleskyCertConstraints K) 3 (choleskyCertNumWit K) where
  matU := Matrix.of fun q k ↦ rowU K rc ((rowEquiv K).symm q) k
  matV := Matrix.of fun q k ↦ rowV K rc ((rowEquiv K).symm q) k
  matW := Matrix.of fun q k ↦ rowW K ((rowEquiv K).symm q) k

private lemma single_dotProduct_fullVec {F : Type*} [CommRing F] {K : ℕ}
    (x : Fin 3 → F) (w : Fin (choleskyCertNumWit K) → F)
    (k : Fin (1 + 3 + choleskyCertNumWit K)) (c : F) :
    Pi.single k c ⬝ᵥ RankOneCS.fullVec x w = c * RankOneCS.fullVec x w k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma hashMsgRow_dotProduct {F : Type*} [CommRing F] {K : ℕ}
    (α_self γ H_pub : F) (w : Fin (choleskyCertNumWit K) → F) (t : Fin (K * K + 2)) :
    hashMsgRow K t ⬝ᵥ RankOneCS.fullVec ![α_self, γ, H_pub] w =
      hashMsg (extractA w) γ (extractKey w) t := by
  dsimp only [hashMsgRow, hashMsg]
  split_ifs with h1 h2
  · simp [wWire, extractA]
  · simp [pGamma]
  · simp [wWire, extractKey]

private lemma hashInRow_dotProduct {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (α_self γ H_pub : F) (w : Fin (choleskyCertNumWit K) → F)
    (t : Fin (K * K + 2)) :
    hashInRow K rc t ⬝ᵥ RankOneCS.fullVec ![α_self, γ, H_pub] w =
      (if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
        hashMsg (extractA w) γ (extractKey w) t + rc t := by
  dsimp only [hashInRow]
  rw [add_dotProduct, add_dotProduct, hashMsgRow_dotProduct, single_dotProduct_fullVec]
  simp only [cWire, RankOneCS.fullVec_zero, mul_one]
  congr 2
  split_ifs with ht
  · simp [wWire, extractSt]
  · simp

private lemma sponge_constraints_eq_state {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (γ : F) (w : Fin (choleskyCertNumWit K) → F)
    (hsq : ∀ t : Fin (K * K + 2),
      ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractA w) γ (extractKey w) t + rc t) *
        ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractA w) γ (extractKey w) t + rc t) = extractSq w t)
    (hst : ∀ t : Fin (K * K + 2),
      extractSq w t *
        ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractA w) γ (extractKey w) t + rc t) = extractSt w t) :
    ∀ (n : ℕ) (hn : n < K * K + 2),
      extractSt w ⟨n, hn⟩ = spongeState rc (hashMsg (extractA w) γ (extractKey w)) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h1 := hsq ⟨0, hn⟩
    have h2 := hst ⟨0, hn⟩
    simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at h1 h2
    rw [spongeState_succ_of_lt _ _ hn, spongeState_zero, zero_add, ← h2, ← h1]
    ring
  | succ m ih =>
    intro hn
    have hm : m < K * K + 2 := by omega
    have h1 := hsq ⟨m + 1, hn⟩
    have h2 := hst ⟨m + 1, hn⟩
    have hpos : 0 < m + 1 := Nat.succ_pos m
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
    rw [ih hm] at h1 h2
    rw [spongeState_succ_of_lt _ _ hn, ← h2, ← h1]
    ring

/-- Exact characterization of R1CS satisfaction for `choleskyCertR1CS K rc` over any field `F`
with `(2 : F) ≠ 0`, describing both the algebraic certificate clauses and the auxiliary wire
assignments. -/
theorem choleskyCertR1CS_satisfies_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {K : ℕ}
    (rc : Fin (K * K + 2) → F) (α_self γ H_pub : F) (w : Fin (choleskyCertNumWit K) → F) :
    (choleskyCertR1CS K rc).Satisfies ![α_self, γ, H_pub] w ↔
      extractS w = α_self • 1 + γ • fieldSymPart (extractA w) ∧
      (extractL w).IsLowerTriangular ∧
      (∀ i, extractL w i i ≠ 0) ∧
      extractL w * (extractL w)ᵀ = extractS w ∧
      cubicSpongeHash rc (extractA w) γ (extractKey w) = H_pub ∧
      (∀ i j k, extractP w i j k = extractL w i k * extractL w j k) ∧
      (∀ i, extractInv w i = (extractL w i i)⁻¹) ∧
      (∀ t : Fin (K * K + 2),
        extractSq w t =
          (spongeState rc (hashMsg (extractA w) γ (extractKey w)) t.1 +
            hashMsg (extractA w) γ (extractKey w) t + rc t) ^ 2) ∧
      (∀ t : Fin (K * K + 2),
        extractSt w t = spongeState rc (hashMsg (extractA w) γ (extractKey w)) (t.1 + 1)) := by
  let x : Fin 3 → F := ![α_self, γ, H_pub]
  let z := RankOneCS.fullVec x w
  have hrow : (choleskyCertR1CS K rc).Satisfies x w ↔
      ∀ r : CholeskyRowIdx K, (rowU K rc r ⬝ᵥ z) * (rowV K rc r ⬝ᵥ z) = rowW K r ⬝ᵥ z := by
    rw [RankOneCS.satisfies_iff]
    constructor
    · intro h r; simpa [choleskyCertR1CS, Matrix.mulVec, z] using h (rowEquiv K r)
    · intro h q; simpa [choleskyCertR1CS, Matrix.mulVec, z] using h ((rowEquiv K).symm q)
  rw [hrow]
  have heval : (∀ r : CholeskyRowIdx K,
      (rowU K rc r ⬝ᵥ z) * (rowV K rc r ⬝ᵥ z) = rowW K r ⬝ᵥ z) ↔
      (∀ i j : Fin K, γ * (extractA w i j + extractA w j i) =
        2 * extractS w i j - (if i = j then 2 * α_self else 0)) ∧
      (∀ i j : Fin K, i < j → extractL w i j = 0) ∧
      (∀ i j k : Fin K, extractL w i k * extractL w j k = extractP w i j k) ∧
      (∀ i j : Fin K, (∑ k : Fin K, extractP w i j k) = extractS w i j) ∧
      (∀ i : Fin K, extractL w i i * extractInv w i = 1) ∧
      (∀ t : Fin (K * K + 2),
        ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractA w) γ (extractKey w) t + rc t) *
          ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractA w) γ (extractKey w) t + rc t) = extractSq w t) ∧
      (∀ t : Fin (K * K + 2),
        extractSq w t *
          ((if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractA w) γ (extractKey w) t + rc t) = extractSt w t) ∧
      extractSt w ⟨K * K + 1, by omega⟩ = H_pub := by
    simp only [Sum.forall, Prod.forall, Unique.forall_iff]
    refine and_congr (forall₂_congr fun i j ↦ ?_) (and_congr ?_ (and_congr
      (forall₃_congr fun i j k ↦ ?_) (and_congr (forall₂_congr fun i j ↦ ?_) (and_congr
      (forall_congr' fun i ↦ ?_) (and_congr (forall_congr' fun t ↦ ?_) (and_congr
      (forall_congr' fun t ↦ ?_) ?_))))))
    · dsimp only [rowU, rowV, rowW]
      rw [add_dotProduct, sub_dotProduct, single_dotProduct_fullVec, single_dotProduct_fullVec,
        single_dotProduct_fullVec, single_dotProduct_fullVec]
      by_cases heq : i = j <;>
        simp only [heq, ↓reduceIte, single_dotProduct_fullVec, zero_dotProduct, pGamma, pAlpha,
          wWire, RankOneCS.fullVec_pubIdx, RankOneCS.fullVec_witIdx, one_mul, x, z, extractA,
          extractS, Matrix.of_apply] <;>
        rfl
    · constructor
      · intro h i j hij
        have h' := h i j
        dsimp only [rowU, rowV, rowW] at h'
        simpa [hij, cWire, wWire, z, extractL] using h'
      · intro h i j
        dsimp only [rowU, rowV, rowW]
        split_ifs with hij
        · simpa [cWire, wWire, z, extractL] using h i j hij
        · simp
    · dsimp only [rowU, rowV, rowW]
      simp [wWire, z, extractL, extractP]
    · dsimp only [rowU, rowV, rowW]
      rw [sum_dotProduct, single_dotProduct_fullVec, single_dotProduct_fullVec]
      simp [cWire, wWire, z, extractP, extractS]
    · dsimp only [rowU, rowV, rowW]
      simp [cWire, wWire, z, extractL, extractInv]
    · dsimp only [rowU, rowV, rowW]
      rw [hashInRow_dotProduct, single_dotProduct_fullVec]
      simp [wWire, extractSq]
    · dsimp only [rowU, rowV, rowW]
      rw [hashInRow_dotProduct, single_dotProduct_fullVec, single_dotProduct_fullVec]
      simp [wWire, extractSq, extractSt]
    · dsimp only [rowU, rowV, rowW]
      simp [cWire, pHash, wWire, x, z, extractSt]
  rw [heval]
  constructor
  · rintro ⟨h1, h2a, h2b, h2c, h3, h4a, h4b, h4c⟩
    have hS : extractS w = α_self • 1 + γ • fieldSymPart (extractA w) := by
      ext i j
      have hij := h1 i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fieldSymPart_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      apply mul_left_cancel₀ h2
      by_cases heq : i = j
      · simp only [heq, ↓reduceIte] at hij ⊢
        calc 2 * extractS w j j = 2 * α_self + γ * (extractA w j j + extractA w j j) := by
              linear_combination -hij
          _ = 2 * (α_self + γ * ((2 : F)⁻¹ * (extractA w j j + extractA w j j))) := by
              field_simp [h2]
      · simp only [heq, ↓reduceIte, sub_zero, zero_add] at hij ⊢
        calc 2 * extractS w i j = γ * (extractA w i j + extractA w j i) := hij.symm
          _ = 2 * (γ * ((2 : F)⁻¹ * (extractA w i j + extractA w j i))) := by
              field_simp [h2]
    have htri : (extractL w).IsLowerTriangular := fun i j hij ↦ h2a i j hij
    have hdiag : ∀ i, extractL w i i ≠ 0 := fun i h0 ↦ by
      have hi := h3 i; rw [h0, zero_mul] at hi; exact zero_ne_one hi
    have hinv : ∀ i, extractInv w i = (extractL w i i)⁻¹ := fun i ↦ by
      apply mul_left_cancel₀ (hdiag i); rw [h3 i, mul_inv_cancel₀ (hdiag i)]
    have hLL : extractL w * (extractL w)ᵀ = extractS w := by
      ext i j
      rw [Matrix.mul_apply, ← h2c i j]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply, h2b i j k]
    have hst_all := sponge_constraints_eq_state rc γ w h4a h4b
    have hhash : cubicSpongeHash rc (extractA w) γ (extractKey w) = H_pub := by
      rw [cubicSpongeHash_def, ← h4c]
      exact (hst_all (K * K + 1) (by omega)).symm
    have hsq_all : ∀ t : Fin (K * K + 2),
        extractSq w t =
          (spongeState rc (hashMsg (extractA w) γ (extractKey w)) t.1 +
            hashMsg (extractA w) γ (extractKey w) t + rc t) ^ 2 := fun t ↦ by
      rw [← h4a t, sq]
      have hprev : (if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) =
          spongeState rc (hashMsg (extractA w) γ (extractKey w)) t.1 := by
        split_ifs with ht
        · have hsub := hst_all (t.1 - 1) (by omega)
          have hadd : t.1 - 1 + 1 = t.1 := by omega
          rwa [hadd] at hsub
        · have ht0 : t.1 = 0 := by omega
          rw [ht0, spongeState_zero]
      rw [hprev]
    exact ⟨hS, htri, hdiag, hLL, hhash, fun i j k ↦ (h2b i j k).symm, hinv, hsq_all,
      fun t ↦ hst_all t.1 t.2⟩
  · rintro ⟨hS, htri, hdiag, hLL, hhash, hP, hinv, hsq, hst⟩
    have hprev : ∀ t : Fin (K * K + 2),
        (if ht : 0 < t.1 then extractSt w ⟨t.1 - 1, by omega⟩ else 0) =
          spongeState rc (hashMsg (extractA w) γ (extractKey w)) t.1 := fun t ↦ by
      split_ifs with ht
      · rw [hst ⟨t.1 - 1, by omega⟩]; congr 1; dsimp; omega
      · have ht0 : t.1 = 0 := by omega
        rw [ht0, spongeState_zero]
    refine ⟨?_, fun i j hij ↦ htri hij, fun i j k ↦ (hP i j k).symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hSij := congr_fun₂ hS i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fieldSymPart_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hSij
      rw [hSij]
      split_ifs <;> field_simp [h2] <;> ring
    · intro i j
      have hLLij := congr_fun₂ hLL i j
      rw [← hLLij, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hP i j k, Matrix.transpose_apply]
    · intro i; rw [hinv i, mul_inv_cancel₀ (hdiag i)]
    · intro t; rw [hsq t, sq, hprev t]
    · intro t; rw [hsq t, hst t, spongeState_succ_of_lt _ _ t.2, hprev t]; ring
    · rw [hst ⟨K * K + 1, by omega⟩, ← cubicSpongeHash_def, hhash]

/-- The canonical witness `choleskyCertWitness` satisfies `choleskyCertR1CS K rc` whenever `L` is
lower-triangular with nonzero diagonal, `L * Lᵀ = α_self • 1 + γ • fieldSymPart A`, and
`cubicSpongeHash rc A γ key = H_pub`. -/
theorem choleskyCertR1CS_satisfies_witness {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {K : ℕ}
    (rc : Fin (K * K + 2) → F) {A L : Matrix (Fin K) (Fin K) F} {α_self γ key H_pub : F}
    (htri : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    (hLL : L * Lᵀ = α_self • 1 + γ • fieldSymPart A)
    (hhash : cubicSpongeHash rc A γ key = H_pub) :
    (choleskyCertR1CS K rc).Satisfies ![α_self, γ, H_pub]
      (choleskyCertWitness rc A L α_self γ key) := by
  rw [choleskyCertR1CS_satisfies_iff h2]
  refine ⟨by simp, by simpa using htri, by simpa using hdiag, by simpa using hLL,
    by simpa using hhash, by simp, by simp, by simp, by simp⟩

/-- Exact language characterization of `choleskyCertR1CS K rc` over any field `F` with `2 ≠ 0`. -/
theorem mem_language_choleskyCertR1CS_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {K : ℕ}
    (rc : Fin (K * K + 2) → F) (α_self γ H_pub : F) :
    (![α_self, γ, H_pub] : Fin 3 → F) ∈ (choleskyCertR1CS K rc).language ↔
      ∃ (A L : Matrix (Fin K) (Fin K) F) (key : F),
        L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
        L * Lᵀ = α_self • 1 + γ • fieldSymPart A ∧
        cubicSpongeHash rc A γ key = H_pub := by
  rw [RankOneCS.mem_language]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hS, htri, hdiag, hLL, hhash, -⟩ := (choleskyCertR1CS_satisfies_iff h2 rc _ _ _ w).mp hw
    exact ⟨extractA w, extractL w, extractKey w, htri, hdiag, hLL.trans hS, hhash⟩
  · rintro ⟨A, L, key, htri, hdiag, hLL, hhash⟩
    exact ⟨choleskyCertWitness rc A L α_self γ key,
      choleskyCertR1CS_satisfies_witness h2 rc htri hdiag hLL hhash⟩

/-- Over `ℝ`, every satisfying witness of `choleskyCertR1CS K rc` certifies positive
definiteness of `α_self • 1 + γ • symPart (extractA w)` and hash binding. -/
theorem posDef_of_choleskyCertR1CS_satisfies_real {K : ℕ} (rc : Fin (K * K + 2) → ℝ)
    {α_self γ H_pub : ℝ} {w : Fin (choleskyCertNumWit K) → ℝ}
    (hSat : (choleskyCertR1CS K rc).Satisfies ![α_self, γ, H_pub] w) :
    (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart (extractA w)).PosDef ∧
      cubicSpongeHash rc (extractA w) γ (extractKey w) = H_pub := by
  obtain ⟨hS, htri, hdiag, hLL, hhash, -⟩ :=
    (choleskyCertR1CS_satisfies_iff (by norm_num : (2 : ℝ) ≠ 0) rc α_self γ H_pub w).mp hSat
  rw [fieldSymPart_real_eq_symPart] at hS
  exact ⟨(posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose _).mpr
    ⟨extractL w, htri, hdiag, hLL.trans hS⟩, hhash⟩

/-- Over `ℝ`, satisfying `choleskyCertR1CS K rc` with an admissible interaction matrix implies
`γ < gammaCert α_self (extractA w)`. -/
theorem lt_gammaCert_of_choleskyCertR1CS_satisfies_real {K : ℕ} (hK : 2 ≤ K)
    (rc : Fin (K * K + 2) → ℝ) {α_self γ H_pub : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ)
    {w : Fin (choleskyCertNumWit K) → ℝ}
    (hSat : (choleskyCertR1CS K rc).Satisfies ![α_self, γ, H_pub] w)
    (hA : IsAdmissibleAdjacency (extractA w)) :
    γ < gammaCert α_self (extractA w) :=
  (lt_gammaCert_iff_posDef hK hα hγ hA).mpr
    (posDef_of_choleskyCertR1CS_satisfies_real rc hSat).1

/-- For `1 ≤ K`, the zero-parameter input `![0, 0, H_pub]` never belongs to
`(choleskyCertR1CS K rc).language` over any field `F` with `2 ≠ 0`. -/
theorem zero_notMem_language_choleskyCertR1CS {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {K : ℕ} (hK : 1 ≤ K) (rc : Fin (K * K + 2) → F) (H_pub : F) :
    (![0, 0, H_pub] : Fin 3 → F) ∉ (choleskyCertR1CS K rc).language := by
  rw [mem_language_choleskyCertR1CS_iff h2]
  rintro ⟨A, L, _, htri, hdiag, hLL, -⟩
  let z0 : Fin K := ⟨0, by omega⟩
  have h00 := congr_fun₂ hLL z0 z0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, zero_smul, add_zero,
    Matrix.zero_apply] at h00
  rw [Finset.sum_eq_single z0] at h00
  · exact hdiag z0 (mul_self_eq_zero.mp h00)
  · intro k _ hkz
    have hlt : z0 < k := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.1)) hkz.symm
    rw [htri hlt, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ z0))

end Papers.arxiv_2608_09087

end
