module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2609_15757.GraphSpectra
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Entanglement-Assisted Zero-Error Source Coding and Spectral Communication Bound

This module formalizes the foundational Section 6 (`\label{sec:source-coding}`) definitions and
spectral lower bound from Julius A. Zeiss, *"Optimal entanglement-assisted source coding under a
balanced-difference promise"* (`arXiv:2609.15757v1`), under standard Lean axioms:

1. **POVMs, conditional state assemblages, and zero-error source protocols**:
   `IsPOVM` (reusing `Matrix.IsPOVM`), `condState`, `EntAssistedSourceProtocol`,
   `entAssistedChromaticNumber`, and the no-signalling / orthogonal-support characterization
   (`eq:source-conditional-states`, `eq:source-ensembles`).
2. **Spectral communication lower bound (`\label{lem:source-hoffman}`)**:
   for any finite `D`-regular graph `G` with `minAdjEigenvalue G < 0`, every perfect protocol
   satisfies `1 - D / minAdjEigenvalue G ≤ k`, hence `1 - D / minAdjEigenvalue G ≤ χ*(G)`.

## Main declarations

* `Papers.«arxiv-2609.15757».IsPOVM`, `Papers.«arxiv-2609.15757».condState`,
  `Papers.«arxiv-2609.15757».re_trace_mul_nonneg_of_posSemidef`,
  `Papers.«arxiv-2609.15757».mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero`,
  `Papers.«arxiv-2609.15757».EntAssistedSourceProtocol`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber`.
* `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_of_protocol`,
  `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber`.

## Source correspondence

* `\label{sec:source-coding}` (`\label{eq:source-conditional-states}`,
  `\label{eq:source-ensembles}`): `IsPOVM`, `condState`, `EntAssistedSourceProtocol`,
  `entAssistedChromaticNumber`, `EntAssistedSourceProtocol.assemblage`,
  `EntAssistedSourceProtocol.sum_assemblage`, `EntAssistedSourceProtocol.assemblage_mul_eq_zero`.
* `\label{lem:source-hoffman}` (`\label{eq:source-spectral-bound}`,
  `\label{eq:source-edge-quadratic}`, `\label{eq:source-constant-component}`,
  `\label{eq:source-message-cauchy-schwarz}`): `one_sub_div_minAdjEigenvalue_le_of_protocol`,
  `one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_15757

/-! ### 1. POVMs, Positive Annihilation, Conditional States, and Protocols -/

/-- A finite family `E : α → Matrix (Fin d) (Fin d) ℂ` is a positive operator-valued measure
(POVM) if every effect is positive semidefinite and the effects sum to the identity matrix
(reusing `Matrix.IsPOVM`). -/
abbrev IsPOVM {d : ℕ} {α : Type*} [Fintype α] (E : α → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsPOVM E

/-- Definitional expansion of `IsPOVM`. -/
theorem isPOVM_def {d : ℕ} {α : Type*} [Fintype α] (E : α → Matrix (Fin d) (Fin d) ℂ) :
    IsPOVM E = ((∀ a : α, (E a).PosSemidef) ∧ ∑ a : α, E a = 1) :=
  rfl

/-- Characterization of `IsPOVM`. -/
@[grind =]
theorem isPOVM_iff {d : ℕ} {α : Type*} [Fintype α] {E : α → Matrix (Fin d) (Fin d) ℂ} :
    IsPOVM E ↔ (∀ a : α, (E a).PosSemidef) ∧ ∑ a : α, E a = 1 :=
  Iff.rfl

/-- The squared Hilbert--Schmidt norm `(Mᴴ * M).trace` equals the sum of squared entry moduli. -/
theorem trace_conjTranspose_mul_self_eq_sum_normSq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    (Mᴴ * M).trace = ((∑ i : m, ∑ j : n, Complex.normSq (M i j) : ℝ) : ℂ) := by
  calc (Mᴴ * M).trace
    _ = ∑ j : n, ∑ i : m, (Complex.normSq (M i j) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    _ = ((∑ j : n, ∑ i : m, Complex.normSq (M i j) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum]
    _ = ((∑ i : m, ∑ j : n, Complex.normSq (M i j) : ℝ) : ℂ) := by
        rw [Finset.sum_comm]

/-- For positive semidefinite matrices `R` and `E`, there exists a matrix `S` whose squared
Hilbert--Schmidt norm equals `(R * E).trace` and whose vanishing implies `E * R = 0`. -/
private lemma exists_sqrt_prod_trace_eq {m : Type*} [Fintype m]
    {R E : Matrix m m ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef) :
    ∃ S : Matrix m m ℂ,
      (R * E).trace = ((∑ i : m, ∑ j : m, Complex.normSq (S i j) : ℝ) : ℂ) ∧
      0 ≤ (R * E).trace.re ∧ (S = 0 → E * R = 0) := by
  classical
  let S : Matrix m m ℂ := CFC.sqrt E * CFC.sqrt R
  have hE_herm : (CFC.sqrt E).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hR_herm : (CFC.sqrt R).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hSS : (Sᴴ * S).trace = (R * E).trace := by
    have hS_conj : Sᴴ = CFC.sqrt R * CFC.sqrt E := by
      simp [S, Matrix.conjTranspose_mul, hE_herm.eq, hR_herm.eq]
    rw [hS_conj]
    calc (CFC.sqrt R * CFC.sqrt E * (CFC.sqrt E * CFC.sqrt R)).trace
      _ = (CFC.sqrt R * ((CFC.sqrt E * CFC.sqrt E) * CFC.sqrt R)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R * E * CFC.sqrt R).trace := by
          rw [CFC.sqrt_mul_sqrt_self E hE.nonneg, Matrix.mul_assoc]
      _ = (E * R).trace := hR.trace_sqrt_mul_mul_sqrt E
      _ = (R * E).trace := Matrix.trace_mul_comm E R
  have htr := trace_conjTranspose_mul_self_eq_sum_normSq S
  rw [hSS] at htr
  refine ⟨S, htr, ?_, fun hS0 ↦ ?_⟩
  · rw [htr, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  · calc E * R = (CFC.sqrt E * CFC.sqrt E) * (CFC.sqrt R * CFC.sqrt R) := by
          rw [CFC.sqrt_mul_sqrt_self E hE.nonneg, CFC.sqrt_mul_sqrt_self R hR.nonneg]
      _ = CFC.sqrt E * S * CFC.sqrt R := by simp only [S, Matrix.mul_assoc]
      _ = 0 := by rw [hS0, Matrix.mul_zero, Matrix.zero_mul]

/-- For two positive semidefinite matrices `R, S`, `0 ≤ (R * S).trace.re`. -/
theorem re_trace_mul_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {R S : Matrix m m ℂ} (hR : R.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ (R * S).trace.re := by
  obtain ⟨_, _, h, _⟩ := exists_sqrt_prod_trace_eq hR hS
  exact h

/-- Positive annihilation (`eq:trace-zero`): if `E` and `R` are positive semidefinite and
`(E * R).trace = 0`, then `E * R = 0` and `R * E = 0`. -/
theorem mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero {m : Type*} [Fintype m]
    {E R : Matrix m m ℂ} (hE : E.PosSemidef) (hR : R.PosSemidef) (htr : (E * R).trace = 0) :
    E * R = 0 ∧ R * E = 0 := by
  classical
  have htr' : (R * E).trace = 0 := by rwa [Matrix.trace_mul_comm]
  obtain ⟨S, hnorm, _, hvan⟩ := exists_sqrt_prod_trace_eq hR hE
  rw [htr'] at hnorm
  have hsum0 : (∑ i : m, ∑ j : m, Complex.normSq (S i j) : ℝ) = 0 :=
    Complex.ofReal_injective hnorm.symm
  have hS0 : S = 0 := by
    ext i j
    have hij_sum : ∑ k : m, Complex.normSq (S i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hij : Complex.normSq (S i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hij_sum j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  have hER : E * R = 0 := hvan hS0
  have hRE : R * E = 0 := by
    have hconj := congrArg Matrix.conjTranspose hER
    rw [Matrix.conjTranspose_mul, hR.isHermitian.eq, hE.isHermitian.eq,
      Matrix.conjTranspose_zero] at hconj
    exact hconj
  exact ⟨hER, hRE⟩

/-- Partial-trace cyclicity for a left tensor factor `X ⊗ₖ 1`:
`partialTraceLeft ((X ⊗ₖ 1) * Y) = partialTraceLeft (Y * (X ⊗ₖ 1))`. -/
theorem partialTraceLeft_kronecker_one_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceLeft ((X ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      Matrix.partialTraceLeft (Y * (X ⊗ₖ (1 : Matrix n n ℂ))) := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL : ∀ k : m,
      (∑ k' : m, ∑ i' : n, (X k k' * (if i = i' then (1 : ℂ) else 0)) * Y (k', i') (k, j)) =
        ∑ k' : m, X k k' * Y (k', i) (k, j) := by
    intro k
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hR : ∀ k : m,
      (∑ k' : m, ∑ i' : n, Y (k, i) (k', i') * (X k' k * (if i' = j then (1 : ℂ) else 0))) =
        ∑ k' : m, Y (k, i) (k', j) * X k' k := by
    intro k
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro i' _ hi'
      simp [hi']
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

/-- Bob's unnormalized conditional state
`R_{x,a} = Tr_A[(A_{x,a} ⊗ I) σ]` (`eq:source-conditional-states`). -/
noncomputable def condState {dA dB : ℕ} (σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Matrix (Fin dA) (Fin dA) ℂ) : Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.partialTraceLeft ((M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * σ)

/-- Definitional expansion of `condState`. -/
theorem condState_def {dA dB : ℕ} (σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Matrix (Fin dA) (Fin dA) ℂ) :
    condState σ M = Matrix.partialTraceLeft ((M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * σ) :=
  rfl

/-- Square-root form of Eq. `eq:source-conditional-states`: for `M.PosSemidef`,
`condState σ M = Tr_A[(M^{1/2} ⊗ I) σ (M^{1/2} ⊗ I)]`. -/
theorem condState_eq_sqrt_conj {dA dB : ℕ}
    (σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) {M : Matrix (Fin dA) (Fin dA) ℂ}
    (hM : M.PosSemidef) :
    condState σ M =
      Matrix.partialTraceLeft
        ((CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * σ *
          (CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))) := by
  have hcomm := (partialTraceLeft_kronecker_one_mul_comm (CFC.sqrt M)
    ((CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * σ)).symm
  rw [hcomm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    CFC.sqrt_mul_sqrt_self M hM.nonneg, Matrix.one_mul, condState_def]

/-- Bob's conditional state `condState σ M` is positive semidefinite whenever `σ` and `M` are. -/
theorem posSemidef_condState {dA dB : ℕ}
    {σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hσ : σ.PosSemidef)
    {M : Matrix (Fin dA) (Fin dA) ℂ} (hM : M.PosSemidef) :
    (condState σ M).PosSemidef := by
  rw [condState_eq_sqrt_conj σ hM]
  have hsqrt_herm : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hW_herm : (CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ =
      CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hsqrt_herm.eq, Matrix.conjTranspose_one]
  have hconj_psd :
      ((CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * σ *
        (CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))).PosSemidef := by
    simpa [hW_herm] using hσ.mul_mul_conjTranspose_same
      (CFC.sqrt M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))
  exact hconj_psd.partialTraceLeft

/-- Trace pairing duality: `tr((M ⊗ₖ B) σ) = tr(B * condState σ M)`. -/
theorem trace_kronecker_mul_eq_trace_mul_condState {dA dB : ℕ}
    (σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    ((M ⊗ₖ B) * σ).trace = (B * condState σ M).trace := by
  have hfact : (M ⊗ₖ B) =
      ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ B) * (M ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hfact, Matrix.mul_assoc, ← Matrix.trace_partialTraceLeft,
    Matrix.partialTraceLeft_one_kronecker_mul, condState_def]

/-- An entanglement-assisted zero-error source-coding protocol with `k` classical messages for a
characteristic graph `G : SimpleGraph V`. Alice holds register `Fin dA`, Bob holds `Fin dB`,
the shared state `σ` is input-independent, Alice applies a POVM `alicePOVM x` (`Fin k`), and Bob
uses a binary POVM `{F, 1 - F}` depending only on the unordered pair `s(u, v) : Sym2 V` and
message `a : Fin k` to recover Alice's word with probability `1` on every edge of `G`. -/
structure EntAssistedSourceProtocol {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Dimension of Alice's local Hilbert space. -/
  dA : ℕ
  /-- Dimension of Bob's local Hilbert space. -/
  dB : ℕ
  /-- Shared bipartite quantum density matrix on `Fin dA × Fin dB`. -/
  σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- Proof that `σ` is a valid density matrix. -/
  isDensity_σ : σ.IsDensityMatrix
  /-- Alice's measurement POVM indexed by input vertex `x : V` and message `a : Fin k`. -/
  alicePOVM : V → Fin k → Matrix (Fin dA) (Fin dA) ℂ
  /-- Proof that `alicePOVM x` is a valid POVM for every input `x`. -/
  alicePOVM_isPOVM : ∀ x : V, IsPOVM (alicePOVM x)
  /-- Bob's binary decoding effect for unordered pair `s(u, v) : Sym2 V`, message `a`, and
  candidate vertex `x`. -/
  bobEffect : Sym2 V → Fin k → V → Matrix (Fin dB) (Fin dB) ℂ
  /-- Positivity of Bob's decoding effects on every edge. -/
  bobEffect_posSemidef : ∀ u v : V, G.Adj u v → ∀ a : Fin k, (bobEffect s(u, v) a u).PosSemidef
  /-- Completeness of Bob's binary POVM `{E_u, E_v}` on every edge `{u, v}`. -/
  bobEffect_add : ∀ u v : V, G.Adj u v → ∀ a : Fin k,
    bobEffect s(u, v) a u + bobEffect s(u, v) a v = 1
  /-- Zero-error decoding guarantee: Bob never outputs `v` when Alice holds `u` with `G.Adj u v`. -/
  zero_error : ∀ u v : V, G.Adj u v → ∀ a : Fin k,
    ((alicePOVM u a ⊗ₖ bobEffect s(u, v) a v) * σ).trace = 0

namespace EntAssistedSourceProtocol

/-- Alice's Hilbert space dimension `dA` is strictly positive. -/
theorem dA_pos {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : EntAssistedSourceProtocol G k) :
    0 < P.dA := by
  have hne := P.isDensity_σ.nonempty
  obtain ⟨⟨i, _⟩⟩ := hne
  exact Fin.pos i

/-- Bob's Hilbert space dimension `dB` is strictly positive. -/
theorem dB_pos {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : EntAssistedSourceProtocol G k) :
    0 < P.dB := by
  have hne := P.isDensity_σ.nonempty
  obtain ⟨⟨_, j⟩⟩ := hne
  exact Fin.pos j

/-- On a nonempty graph `V`, any zero-error protocol uses at least `1` classical message. -/
theorem one_le_messages {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨x⟩ := ‹Nonempty V›
  have hsum := (P.alicePOVM_isPOVM x).2
  have h01 : (0 : Matrix (Fin P.dA) (Fin P.dA) ℂ) = 1 := by simpa using hsum
  have hi : Fin P.dA := ⟨0, P.dA_pos⟩
  have h := congr_fun (congr_fun h01 hi) hi
  simp at h

/-- Bob's unnormalized conditional state `R_{x,a} = Tr_A[(A_{x,a} ⊗ I) σ]`. -/
noncomputable def assemblage {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) (x : V) (a : Fin k) : Matrix (Fin P.dB) (Fin P.dB) ℂ :=
  condState P.σ (P.alicePOVM x a)

/-- Bob's marginal reduced density matrix `ρ = Tr_A(σ)`. -/
noncomputable def marginalState {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) : Matrix (Fin P.dB) (Fin P.dB) ℂ :=
  Matrix.partialTraceLeft P.σ

/-- Every conditional state `P.assemblage x a` is positive semidefinite. -/
theorem assemblage_posSemidef {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) (x : V) (a : Fin k) :
    (P.assemblage x a).PosSemidef :=
  posSemidef_condState P.isDensity_σ.posSemidef ((P.alicePOVM_isPOVM x).1 a)

/-- Bob's marginal state `P.marginalState` is a density matrix. -/
theorem isDensityMatrix_marginalState {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) : P.marginalState.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨P.isDensity_σ.posSemidef.partialTraceLeft, ?_⟩
  rw [marginalState, Matrix.trace_partialTraceLeft, P.isDensity_σ.trace]

/-- No-signalling identity (`eq:source-ensembles`): `∑ a, R_{x,a} = ρ`. -/
theorem sum_assemblage {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) (x : V) :
    ∑ a : Fin k, P.assemblage x a = P.marginalState := by
  have hsum : (∑ a : Fin k, P.alicePOVM x a ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    rw [← Matrix.sum_apply, (P.alicePOVM_isPOVM x).2]
    simp only [Matrix.one_apply]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  calc ∑ a : Fin k, P.assemblage x a
    _ = ∑ a : Fin k,
          Matrix.partialTraceLeft ((P.alicePOVM x a ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *
            P.σ) := rfl
    _ = Matrix.partialTraceLeft
          (∑ a : Fin k,
            (P.alicePOVM x a ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.σ) := by
        ext i j
        simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
        exact Finset.sum_comm
    _ = Matrix.partialTraceLeft
          ((∑ a : Fin k, P.alicePOVM x a ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.σ) := by
        rw [Finset.sum_mul]
    _ = P.marginalState := by rw [hsum, Matrix.one_mul]; rfl

/-- Orthogonal conditional-state supports on adjacent vertices (`eq:source-ensembles`):
whenever `G.Adj u v`, `P.assemblage u a * P.assemblage v a = 0` for every message `a`. -/
theorem assemblage_mul_eq_zero {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) {u v : V} (huv : G.Adj u v) (a : Fin k) :
    P.assemblage u a * P.assemblage v a = 0 := by
  let F : Matrix (Fin P.dB) (Fin P.dB) ℂ := P.bobEffect s(u, v) a u
  let G_eff : Matrix (Fin P.dB) (Fin P.dB) ℂ := P.bobEffect s(u, v) a v
  have hF_psd : F.PosSemidef := P.bobEffect_posSemidef u v huv a
  have hG_psd : G_eff.PosSemidef := by
    simpa [G_eff, Sym2.eq_swap] using P.bobEffect_posSemidef v u huv.symm a
  have hFG : F + G_eff = 1 := P.bobEffect_add u v huv a
  have hG_sub : G_eff = 1 - F := eq_sub_of_add_eq' hFG
  have htr_u : (G_eff * P.assemblage u a).trace = 0 := by
    rw [assemblage, ← trace_kronecker_mul_eq_trace_mul_condState]
    exact P.zero_error u v huv a
  have htr_v : (F * P.assemblage v a).trace = 0 := by
    rw [assemblage, ← trace_kronecker_mul_eq_trace_mul_condState]
    simpa [F, Sym2.eq_swap] using P.zero_error v u huv.symm a
  have hGu_zero : G_eff * P.assemblage u a = 0 :=
    (mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero hG_psd (P.assemblage_posSemidef u a) htr_u).1
  have hFv_zero : F * P.assemblage v a = 0 :=
    (mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero hF_psd (P.assemblage_posSemidef v a) htr_v).1
  have huF : P.assemblage u a * F = P.assemblage u a := by
    have huG : P.assemblage u a * G_eff = 0 := by
      have hconj := congrArg Matrix.conjTranspose hGu_zero
      rw [Matrix.conjTranspose_mul, (P.assemblage_posSemidef u a).isHermitian.eq,
        hG_psd.isHermitian.eq, Matrix.conjTranspose_zero] at hconj
      exact hconj
    rw [hG_sub, Matrix.mul_sub, Matrix.mul_one] at huG
    exact (sub_eq_zero.mp huG).symm
  calc P.assemblage u a * P.assemblage v a
    _ = (P.assemblage u a * F) * P.assemblage v a := by rw [huF]
    _ = P.assemblage u a * (F * P.assemblage v a) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hFv_zero, Matrix.mul_zero]

/-- Pullback of an entanglement-assisted protocol along a graph homomorphism `f : G →g H`. -/
noncomputable def pullbackHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {k : ℕ} (P : EntAssistedSourceProtocol H k) :
    EntAssistedSourceProtocol G k where
  dA := P.dA
  dB := P.dB
  σ := P.σ
  isDensity_σ := P.isDensity_σ
  alicePOVM x a := P.alicePOVM (f x) a
  alicePOVM_isPOVM x := P.alicePOVM_isPOVM (f x)
  bobEffect L a x := P.bobEffect (Sym2.map f L) a (f x)
  bobEffect_posSemidef _ _ huv a := by
    simpa [Sym2.map_mk] using P.bobEffect_posSemidef _ _ (f.map_rel huv) a
  bobEffect_add _ _ huv a := by
    simpa [Sym2.map_mk] using P.bobEffect_add _ _ (f.map_rel huv) a
  zero_error _ _ huv a := by
    simpa [Sym2.map_mk] using P.zero_error _ _ (f.map_rel huv) a

/-- A proper `k`-coloring of `G` yields a deterministic (dimension `1 × 1`) source protocol. -/
noncomputable def ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ} [DecidableEq V]
    (C : G.Coloring (Fin k)) : EntAssistedSourceProtocol G k where
  dA := 1
  dB := 1
  σ := 1
  isDensity_σ := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [Matrix.trace]
  alicePOVM x a := if C x = a then 1 else 0
  alicePOVM_isPOVM x := by
    refine ⟨fun a ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp
  bobEffect L a x := if x = L.out.1 then (if C L.out.1 = a then 1 else 0)
      else (if C L.out.1 = a then 0 else 1)
  bobEffect_posSemidef u v huv a := by
    split_ifs <;> first | exact Matrix.PosSemidef.one | exact Matrix.PosSemidef.zero
  bobEffect_add u v huv a := by
    have hne : u ≠ v := G.ne_of_adj huv
    have hout : s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    rcases hout with h | h
    · simp only [h, ↓reduceIte, hne.symm]
      split_ifs <;> simp
    · simp only [h, hne, ↓reduceIte]
      split_ifs <;> simp
  zero_error u v huv a := by
    have hne : u ≠ v := G.ne_of_adj huv
    have hcol : C u ≠ C v := C.valid huv
    have hout : s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    rw [Matrix.mul_one]
    rcases hout with h | h
    · simp only [h, hne.symm, ↓reduceIte]
      by_cases hu : C u = a
      · simp [hu]
      · simp [hu]
    · simp only [h, ↓reduceIte]
      by_cases hv : C v = a
      · have hcu : C u ≠ a := fun hEq ↦ hcol (hEq.trans hv.symm)
        simp [hv, hcu]
      · simp [hv]

end EntAssistedSourceProtocol

/-- Existence of a finite-alphabet source protocol for any finite simple graph `G`. -/
theorem exists_entAssistedSourceProtocol {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, Nonempty (EntAssistedSourceProtocol G k) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C⟩ := G.colorable_of_fintype
  exact ⟨Fintype.card V, ⟨EntAssistedSourceProtocol.ofColoring C⟩⟩

/-- The **entanglement-assisted chromatic number** $\chi^\star(G)$ (`\label{sec:source-coding}`):
the minimum classical message alphabet size `k` admitting a perfect entanglement-assisted
zero-error source protocol for `G`. -/
noncomputable def entAssistedChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_entAssistedSourceProtocol G)

/-- Definitional expansion of `entAssistedChromaticNumber`. -/
theorem entAssistedChromaticNumber_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    entAssistedChromaticNumber G =
      @Nat.find _ (Classical.decPred _) (exists_entAssistedSourceProtocol G) :=
  rfl

/-- Attainment: there exists a perfect source protocol using `entAssistedChromaticNumber G`
messages. -/
theorem nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nonempty (EntAssistedSourceProtocol G (entAssistedChromaticNumber G)) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_entAssistedSourceProtocol G)

/-- Upper bound: any perfect source protocol with `k` messages certifies
`entAssistedChromaticNumber G ≤ k`. -/
theorem entAssistedChromaticNumber_le_of_protocol {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (P : EntAssistedSourceProtocol G k) :
    entAssistedChromaticNumber G ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (exists_entAssistedSourceProtocol G) k ⟨P⟩

/-- On a nonempty finite graph, `1 ≤ entAssistedChromaticNumber G`. -/
theorem entAssistedChromaticNumber_pos {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ entAssistedChromaticNumber G := by
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber G
  exact P.one_le_messages

/-- A proper `k`-coloring gives `entAssistedChromaticNumber G ≤ k`. -/
theorem entAssistedChromaticNumber_le_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hc : G.Colorable k) :
    entAssistedChromaticNumber G ≤ k := by
  classical
  obtain ⟨C⟩ := hc
  exact entAssistedChromaticNumber_le_of_protocol (EntAssistedSourceProtocol.ofColoring C)

/-- Upper bound by classical chromatic number:
`entAssistedChromaticNumber G ≤ G.chromaticNumber.toNat`. -/
theorem entAssistedChromaticNumber_le_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    entAssistedChromaticNumber G ≤ G.chromaticNumber.toNat := by
  have := Fintype.ofFinite V
  exact entAssistedChromaticNumber_le_of_colorable G.colorable_chromaticNumber_of_fintype

/-- Graph homomorphism monotonicity: `G →g H` implies `χ*(G) ≤ χ*(H)`. -/
theorem entAssistedChromaticNumber_le_of_hom {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    entAssistedChromaticNumber G ≤ entAssistedChromaticNumber H := by
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber H
  exact entAssistedChromaticNumber_le_of_protocol (P.pullbackHom f)

/-! ### 2. Spectral Communication Lower Bound (`lem:source-hoffman`) -/

/-- Lemma `lem:source-hoffman` (`\label{eq:source-spectral-bound}`):
for any nonempty finite `D`-regular simple graph `G` with least adjacency eigenvalue
`τ = minAdjEigenvalue G < 0`, every perfect entanglement-assisted source-coding protocol with `k`
messages satisfies `1 - D / τ ≤ k`. -/
theorem one_sub_div_minAdjEigenvalue_le_of_protocol {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D k : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0)
    (P : EntAssistedSourceProtocol G k) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (k : ℝ) := by
  classical
  have h1k : 1 ≤ k := P.one_le_messages
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h1k
  let R : V → Fin k → Matrix (Fin P.dB) (Fin P.dB) ℂ := P.assemblage
  let ρ : Matrix (Fin P.dB) (Fin P.dB) ℂ := P.marginalState
  have hρ : ρ.IsDensityMatrix := P.isDensityMatrix_marginalState
  let c : ℝ := (ρ * ρ).trace.re
  have hc_eq_sq : c = ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (ρ i j) := by
    have hconj : (ρᴴ * ρ).trace = (ρ * ρ).trace := by rw [hρ.isHermitian.eq]
    have htr := trace_conjTranspose_mul_self_eq_sum_normSq ρ
    rw [hconj] at htr
    have hre := congrArg Complex.re htr
    simpa [c] using hre
  have hc_pos : 0 < c := by
    by_contra hc_np
    have hc0 : c = 0 := le_antisymm (not_lt.mp hc_np)
      (re_trace_mul_nonneg_of_posSemidef hρ.posSemidef hρ.posSemidef)
    rw [hc_eq_sq] at hc0
    have hρ0 : ρ = 0 := by
      ext i j
      have hi : ∑ j' : Fin P.dB, Complex.normSq (ρ i j') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hc0 i (Finset.mem_univ i)
      have hij : Complex.normSq (ρ i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hi j
          (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hij
    have htr := hρ.trace
    rw [hρ0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  let f : Fin k → Fin P.dB → Fin P.dB → V → ℂ := fun a i j u ↦ R u a i j
  have hquad_a : ∀ a : Fin k,
      ∑ i : Fin P.dB, ∑ j : Fin P.dB, (star (f a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ f a i j)).re =
        0 := by
    intro a
    have hC : ∑ i : Fin P.dB, ∑ j : Fin P.dB, star (f a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ f a i j) =
        ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (R u a * R v a).trace := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, f, Finset.mul_sum]
      calc ∑ i : Fin P.dB, ∑ j : Fin P.dB, ∑ u : V, ∑ v : V,
            star (R u a i j) * (G.adjMatrix ℂ u v * R v a i j)
        _ = ∑ u : V, ∑ v : V, ∑ i : Fin P.dB, ∑ j : Fin P.dB,
              G.adjMatrix ℂ u v * (R u a j i * R v a i j) := by
            have hstep1 :
                (∑ i : Fin P.dB, ∑ j : Fin P.dB, ∑ u : V, ∑ v : V,
                    star (R u a i j) * (G.adjMatrix ℂ u v * R v a i j)) =
                  ∑ u : V, ∑ i : Fin P.dB, ∑ j : Fin P.dB, ∑ v : V,
                    star (R u a i j) * (G.adjMatrix ℂ u v * R v a i j) := by
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            have hstep2 :
                (∑ u : V, ∑ i : Fin P.dB, ∑ j : Fin P.dB, ∑ v : V,
                    star (R u a i j) * (G.adjMatrix ℂ u v * R v a i j)) =
                  ∑ u : V, ∑ v : V, ∑ i : Fin P.dB, ∑ j : Fin P.dB,
                    star (R u a i j) * (G.adjMatrix ℂ u v * R v a i j) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            rw [hstep1, hstep2]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hconj : star (R u a i j) = R u a j i := by
              have hh := (P.assemblage_posSemidef u a).isHermitian
              simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh.eq j) i
            rw [hconj]
            ring
        _ = ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (R u a * R v a).trace := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
    have h0 : ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (R u a * R v a).trace = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : G.Adj u v
      · rw [P.assemblage_mul_eq_zero huv a, Matrix.trace_zero, mul_zero]
      · simp [SimpleGraph.adjMatrix_apply, huv]
    rw [← Complex.zero_re, ← h0, ← hC, Complex.re_sum]
    simp_rw [Complex.re_sum]
  have hnorm_a_x : ∀ x : V,
      ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (R x a i j) ≤ c := by
    intro x
    have hsum_R : ∑ a : Fin k, R x a = ρ := P.sum_assemblage x
    have hc_expand :
        (c : ℂ) = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace := by
      calc (c : ℂ) = ((ρ * ρ).trace.re : ℂ) := rfl
        _ = (ρ * ρ).trace := by
            have hh := hρ.isHermitian
            have hstar : star (ρ * ρ).trace = (ρ * ρ).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hh.eq]
            exact Complex.conj_eq_iff_re.mp hstar
        _ = ((∑ a : Fin k, R x a) * (∑ b : Fin k, R x b)).trace := by rw [hsum_R]
        _ = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace := by
            simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
            exact Finset.sum_comm
    have hc_re : c = ∑ a : Fin k, ∑ b : Fin k, (R x a * R x b).trace.re := by
      have hre := congrArg Complex.re hc_expand
      simpa [Complex.re_sum] using hre
    have hdiag_le : ∑ a : Fin k, (R x a * R x a).trace.re ≤ c := by
      rw [hc_re]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ ?_)
      exact re_trace_mul_nonneg_of_posSemidef (P.assemblage_posSemidef x a)
        (P.assemblage_posSemidef x b)
    have hhs : ∀ a : Fin k,
        ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (R x a i j) = (R x a * R x a).trace.re := by
      intro a
      have hconj : (R x a)ᴴ * R x a = R x a * R x a := by
        rw [(P.assemblage_posSemidef x a).isHermitian.eq]
      have htr := trace_conjTranspose_mul_self_eq_sum_normSq (R x a)
      rw [hconj] at htr
      have hre := congrArg Complex.re htr
      simpa using hre.symm
    simpa [hhs] using hdiag_le
  have hnorm_sum :
      ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, (star (f a i j) ⬝ᵥ f a i j).re ≤
        (Fintype.card V : ℝ) * c := by
    have heq : ∀ a : Fin k,
        (∑ i : Fin P.dB, ∑ j : Fin P.dB, (star (f a i j) ⬝ᵥ f a i j).re) =
          ∑ x : V, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (R x a i j) := by
      intro a
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.re_sum, f]
      simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [heq]
    rw [Finset.sum_comm]
    calc ∑ x : V, ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (R x a i j)
      _ ≤ ∑ _x : V, c := Finset.sum_le_sum fun x _ ↦ hnorm_a_x x
      _ = (Fintype.card V : ℝ) * c := by simp
  let T : Fin k → Matrix (Fin P.dB) (Fin P.dB) ℂ := fun a ↦ ∑ u : V, R u a
  have hproj_a : ∀ a : Fin k,
      ∑ i : Fin P.dB, ∑ j : Fin P.dB,
        Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) =
        (∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (T a i j)) / (Fintype.card V : ℝ) := by
    intro a
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : star (normConstVec V) ⬝ᵥ f a i j =
        (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) * T a i j := by
      simp only [dotProduct, Pi.star_apply, normConstVec_apply, Complex.star_def,
        Complex.conj_ofReal, T, Matrix.sum_apply, Finset.mul_sum, f]
    rw [hdot, Complex.normSq_mul, Complex.normSq_ofReal]
    have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : (Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹ =
        (Fintype.card V : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    rw [hsq, div_eq_inv_mul]
  have hsum_T : ∑ a : Fin k, T a = (Fintype.card V : ℂ) • ρ := by
    simp only [T, R, ρ]
    rw [Finset.sum_comm]
    simp_rw [P.sum_assemblage, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcs_T :
      ((Fintype.card V : ℝ) ^ 2 * c) ≤
        (k : ℝ) * ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (T a i j) := by
    have hlhs :
        (Fintype.card V : ℝ) ^ 2 * c =
          ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq ((∑ a : Fin k, T a) i j) := by
      rw [hsum_T, hc_eq_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_natCast]
      ring
    have hswap :
        (∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (T a i j)) =
          ∑ i : Fin P.dB, ∑ j : Fin P.dB, ∑ a : Fin k, Complex.normSq (T a i j) := by
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext j
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    rw [hlhs, hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsum_ij : Complex.normSq ((∑ a : Fin k, T a) i j) =
        ‖∑ a : Fin k, (1 : ℂ) * T a i j‖ ^ 2 := by
      simp [Matrix.sum_apply, Complex.normSq_eq_norm_sq]
    have hnorm_sum_le : ‖∑ a : Fin k, (1 : ℂ) * T a i j‖ ≤
        ∑ a : Fin k, ‖T a i j‖ := by
      simpa using norm_sum_le (Finset.univ : Finset (Fin k)) (fun a ↦ T a i j)
    have hcs_real := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun a ↦ ‖T a i j‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs_real
    have hsq_le : ‖∑ a : Fin k, (1 : ℂ) * T a i j‖ ^ 2 ≤ (∑ a : Fin k, ‖T a i j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum_le 2
    rw [hsum_ij]
    calc ‖∑ a : Fin k, (1 : ℂ) * T a i j‖ ^ 2
      _ ≤ (∑ a : Fin k, ‖T a i j‖) ^ 2 := hsq_le
      _ ≤ (k : ℝ) * ∑ a : Fin k, ‖T a i j‖ ^ 2 := hcs_real
      _ = (k : ℝ) * ∑ a : Fin k, Complex.normSq (T a i j) := by
          simp_rw [Complex.normSq_eq_norm_sq]
  have hspec_all :
      minAdjEigenvalue G *
          ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, (star (f a i j) ⬝ᵥ f a i j).re +
        ((D : ℝ) - minAdjEigenvalue G) *
          ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB,
            Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) ≤
        0 := by
    have hle_single : ∀ a i j,
        minAdjEigenvalue G * (star (f a i j) ⬝ᵥ f a i j).re +
          ((D : ℝ) - minAdjEigenvalue G) *
            Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) ≤
          (star (f a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ f a i j)).re :=
      fun a i j ↦ minAdjEigenvalue_add_regular_proj_le_re_quadForm hreg (f a i j)
    have hsum3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle_single a i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hquad_a, Finset.sum_const_zero] at hsum3
    exact hsum3
  have hD_sub_pos : 0 < (D : ℝ) - minAdjEigenvalue G := by
    have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hterm1 :
      minAdjEigenvalue G * ((Fintype.card V : ℝ) * c) ≤
        minAdjEigenvalue G *
          ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, (star (f a i j) ⬝ᵥ f a i j).re :=
    mul_le_mul_of_nonpos_left hnorm_sum hτ.le
  have hterm2 :
      ((D : ℝ) - minAdjEigenvalue G) * ((Fintype.card V : ℝ) * c / (k : ℝ)) ≤
        ((D : ℝ) - minAdjEigenvalue G) *
          ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB,
            Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) := by
    refine mul_le_mul_of_nonneg_left ?_ hD_sub_pos.le
    simp_rw [hproj_a, ← Finset.sum_div]
    rw [div_le_div_iff₀ hk_pos hN_pos]
    calc ((Fintype.card V : ℝ) * c) * (Fintype.card V : ℝ)
      _ = (Fintype.card V : ℝ) ^ 2 * c := by ring
      _ ≤ (k : ℝ) * ∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (T a i j) :=
          hcs_T
      _ = (∑ a : Fin k, ∑ i : Fin P.dB, ∑ j : Fin P.dB, Complex.normSq (T a i j)) * (k : ℝ) := by
          ring
  have hcomb :
      minAdjEigenvalue G * ((Fintype.card V : ℝ) * c) +
        ((D : ℝ) - minAdjEigenvalue G) * ((Fintype.card V : ℝ) * c / (k : ℝ)) ≤ 0 :=
    (add_le_add hterm1 hterm2).trans hspec_all
  have hNc_pos : 0 < (Fintype.card V : ℝ) * c := mul_pos hN_pos hc_pos
  have hfactored :
      ((Fintype.card V : ℝ) * c) *
        (minAdjEigenvalue G + ((D : ℝ) - minAdjEigenvalue G) / (k : ℝ)) ≤ 0 := by
    linarith [show minAdjEigenvalue G * ((Fintype.card V : ℝ) * c) +
        ((D : ℝ) - minAdjEigenvalue G) * ((Fintype.card V : ℝ) * c / (k : ℝ)) =
      ((Fintype.card V : ℝ) * c) *
        (minAdjEigenvalue G + ((D : ℝ) - minAdjEigenvalue G) / (k : ℝ)) by ring]
  have hinner_nonpos : minAdjEigenvalue G + ((D : ℝ) - minAdjEigenvalue G) / (k : ℝ) ≤ 0 :=
    nonpos_of_mul_nonpos_right hfactored hNc_pos
  have hmul_k : minAdjEigenvalue G * (k : ℝ) + ((D : ℝ) - minAdjEigenvalue G) ≤ 0 := by
    have hk := mul_le_mul_of_nonneg_right hinner_nonpos hk_pos.le
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hk_pos.ne'] at hk
    exact hk
  have hneg_τ_pos : 0 < -minAdjEigenvalue G := neg_pos.mpr hτ
  have hrearr : (D : ℝ) - minAdjEigenvalue G ≤ (-minAdjEigenvalue G) * (k : ℝ) := by linarith
  have hdiv : ((D : ℝ) - minAdjEigenvalue G) / (-minAdjEigenvalue G) ≤ (k : ℝ) :=
    (div_le_iff₀' hneg_τ_pos).mpr hrearr
  calc 1 - (D : ℝ) / minAdjEigenvalue G
    _ = ((D : ℝ) - minAdjEigenvalue G) / (-minAdjEigenvalue G) := by
        field_simp [hτ.ne]
        ring
    _ ≤ (k : ℝ) := hdiv

/-- Spectral lower bound on `entAssistedChromaticNumber G` (`\label{lem:source-hoffman}`). -/
theorem one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (entAssistedChromaticNumber G : ℝ) := by
  obtain ⟨P⟩ := nonempty_entAssistedSourceProtocol_entAssistedChromaticNumber G
  exact one_sub_div_minAdjEigenvalue_le_of_protocol hreg hτ P

end Papers.arxiv_2609_15757
