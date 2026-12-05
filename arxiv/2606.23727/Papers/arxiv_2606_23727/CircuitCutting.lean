module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Daskin, "Pauli-Z Moment Matrices in
   the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a
   Correlation-Based Circuit-Cutting Heuristic", arXiv:2606.23727,
   https://arxiv.org/abs/2606.23727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2606_23727.MomentMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation-Based Circuit Cutting and Single-Probe Unitary Certification

This module formalizes Sections 4.1, 4.3, and 4.4.1 of *Certifying Quantum Optimization and
Circuit Cutting by Using Quantum--Classical Moment Duality* (`arXiv:2606.23727`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_23727.connectedCorr`, `Papers.arxiv_2606_23727.correlationGraph`,
  `Papers.arxiv_2606_23727.cutCorrelationWeight`: the connected Pauli-`Z` correlation matrix
  `C_{ij} = ⟨Z_i Z_j⟩ - ⟨Z_i⟩⟨Z_j⟩` (Eq. `eq:connected`), thresholded correlation graph, and
  cut correlation weight (Eq. `eq:mincut`).
* `Papers.arxiv_2606_23727.splitBitsEquiv`, `Papers.arxiv_2606_23727.bipartiteVec`,
  `Papers.arxiv_2606_23727.bipartiteMatrix`, `Papers.arxiv_2606_23727.prodUnitary`,
  `Papers.arxiv_2606_23727.reducedStateLeft`, `Papers.arxiv_2606_23727.reducedStateRight`:
  canonical bipartition of a `V`-qubit register along `S : Finset V`.
* `Papers.arxiv_2606_23727.bipartiteMutualInfo`: global bipartite quantum mutual information
  `I(S:T) = S(ρ_S) + S(ρ_T) - S(ρ)`.

## Main results

* `Papers.arxiv_2606_23727.connectedCorr_eq_zero_of_prodState` and
  `Papers.arxiv_2606_23727.correlationGraph_not_reachable_of_prodState`: vanishing connected
  correlations and disconnection of the thresholded correlation graph across exact tensor-product
  cuts (Sections 4.1 & 4.3).
* `Papers.arxiv_2606_23727.purity_eq_one_iff_exists_prodState`: purity criterion
  `Tr(ρ_S²) = 1 ↔ |ψ⟩ = |φ_S⟩ ⊗ |φ_T⟩` for bipartite pure states (Section 4.1).
* `Papers.arxiv_2606_23727.bipartiteMutualInfo_pureState` and
  `Papers.arxiv_2606_23727.bipartiteMutualInfo_eq_zero_iff_exists_prodState`:
  `I(S:T) = 2 S(ρ_S)` and exact characterization `I(S:T) = 0 ↔ |ψ⟩ = |φ_S⟩ ⊗ |φ_T⟩`
  (Sections 4.2 & 4.4.1).
* `Papers.arxiv_2606_23727.one_sub_max_eigenvalue_le_vonNeumannEntropy`: universal lower bound
  `1 - λ_max ≤ S(ρ)` for base-2 von Neumann entropy.
* `Papers.arxiv_2606_23727.proximity_to_product_unitaries`: Theorem 4.1 (`thm:unitary-product`),
  certifying existence of product unitaries `A_S ⊗ B_T` approximating `U|0⟩^{⊗n}` within `√ε` in
  `L²` norm and fidelity at least `1 - ε/2`.
-/

public section

open Matrix Real
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2606_23727

section ConnectedCorrelations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected Pauli-`Z` correlation matrix `C_{ij} = ⟨Z_i Z_j⟩ - ⟨Z_i⟩⟨Z_j⟩`
(Section 4.1, Eq. `eq:connected`). -/
noncomputable def connectedCorr (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) : ℝ :=
  quantumMomentMatrix ρ (some i) (some j) -
    quantumMomentMatrix ρ none (some i) * quantumMomentMatrix ρ none (some j)

/-- `connectedCorr` is symmetric in `i` and `j`. -/
theorem connectedCorr_symm (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) :
    connectedCorr ρ i j = connectedCorr ρ j i := by
  rw [connectedCorr, connectedCorr, quantumMomentMatrix_some_some, quantumMomentMatrix_some_some,
    pauliZAt_mul_comm, mul_comm (quantumMomentMatrix ρ none (some i))]

/-- Thresholded correlation graph with an edge `(i, j)` whenever `i ≠ j` and `|C_{ij}| > ε`
(Section 4.1, `main.tex:539`). -/
def correlationGraph (ρ : Matrix (V → Bool) (V → Bool) ℂ) (ε : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ε < |connectedCorr ρ i j|
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [connectedCorr_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `correlationGraph ρ ε`. -/
theorem correlationGraph_adj_iff (ρ : Matrix (V → Bool) (V → Bool) ℂ) (ε : ℝ) (i j : V) :
    (correlationGraph ρ ε).Adj i j ↔ i ≠ j ∧ ε < |connectedCorr ρ i j| :=
  Iff.rfl

/-- Total absolute connected correlation crossing a bipartition `(S, Sᶜ)`
(Section 4.3, Eq. `eq:mincut`). -/
noncomputable def cutCorrelationWeight (ρ : Matrix (V → Bool) (V → Bool) ℂ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, |connectedCorr ρ i j|

/-- `cutCorrelationWeight` is always non-negative. -/
theorem cutCorrelationWeight_nonneg (ρ : Matrix (V → Bool) (V → Bool) ℂ) (S : Finset V) :
    0 ≤ cutCorrelationWeight ρ S :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end ConnectedCorrelations

section Bipartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical bijection splitting a `V`-qubit bitstring into its restrictions on `S` and `Sᶜ`. -/
def splitBitsEquiv (S : Finset V) :
    (V → Bool) ≃ ({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool) where
  toFun z := (fun i ↦ z i.1, fun j ↦ z j.1)
  invFun p v := if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
  left_inv z := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  right_inv p := by
    ext ⟨v, hv⟩
    · simp [hv]
    · simp [hv]

omit [Fintype V] in
/-- First projection of `splitBitsEquiv S z`. -/
theorem splitBitsEquiv_fst (S : Finset V) (z : V → Bool) (i : {i // i ∈ S}) :
    (splitBitsEquiv S z).1 i = z i.1 := by
  rfl

omit [Fintype V] in
/-- Second projection of `splitBitsEquiv S z`. -/
theorem splitBitsEquiv_snd (S : Finset V) (z : V → Bool) (j : {j // j ∉ S}) :
    (splitBitsEquiv S z).2 j = z j.1 := by
  rfl

omit [Fintype V] in
/-- Evaluation of `(splitBitsEquiv S).symm (a, b)` at `v ∈ S`. -/
theorem splitBitsEquiv_symm_of_mem (S : Finset V)
    (a : {i // i ∈ S} → Bool) (b : {j // j ∉ S} → Bool) {v : V} (hv : v ∈ S) :
    (splitBitsEquiv S).symm (a, b) v = a ⟨v, hv⟩ := by
  simp [splitBitsEquiv, hv]

omit [Fintype V] in
/-- Evaluation of `(splitBitsEquiv S).symm (a, b)` at `v ∉ S`. -/
theorem splitBitsEquiv_symm_of_notMem (S : Finset V)
    (a : {i // i ∈ S} → Bool) (b : {j // j ∉ S} → Bool) {v : V} (hv : v ∉ S) :
    (splitBitsEquiv S).symm (a, b) v = b ⟨v, hv⟩ := by
  simp [splitBitsEquiv, hv]

/-- Reindexing a `V`-qubit state vector across the bipartition `(S, Sᶜ)`. -/
def bipartiteVec (S : Finset V) (ψ : EuclideanSpace ℂ (V → Bool)) :
    EuclideanSpace ℂ (({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool)) :=
  WithLp.toLp 2 fun p ↦ ψ.ofLp ((splitBitsEquiv S).symm p)

omit [Fintype V] in
/-- Entry evaluation of `bipartiteVec S ψ`. -/
theorem bipartiteVec_apply (S : Finset V) (ψ : EuclideanSpace ℂ (V → Bool))
    (p : ({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool)) :
    (bipartiteVec S ψ).ofLp p = ψ.ofLp ((splitBitsEquiv S).symm p) := by
  rfl

/-- Reindexing a `V`-qubit matrix across the bipartition `(S, Sᶜ)`. -/
def bipartiteMatrix (S : Finset V) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix (({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool))
      (({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool)) ℂ :=
  M.reindex (splitBitsEquiv S) (splitBitsEquiv S)

omit [Fintype V] in
/-- Entry evaluation of `bipartiteMatrix S M`. -/
theorem bipartiteMatrix_apply (S : Finset V) (M : Matrix (V → Bool) (V → Bool) ℂ)
    (p q : ({i // i ∈ S} → Bool) × ({j // j ∉ S} → Bool)) :
    bipartiteMatrix S M p q = M ((splitBitsEquiv S).symm p) ((splitBitsEquiv S).symm q) := by
  rfl

/-- Reduced density matrix `ρ_S = Tr_T(ρ)` on subsystem `S`. -/
def reducedStateLeft (S : Finset V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ :=
  Cslib.Quantum.partialTraceRight (bipartiteMatrix S ρ)

/-- Defining equation of `reducedStateLeft S ρ`. -/
theorem reducedStateLeft_eq (S : Finset V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    reducedStateLeft S ρ = Cslib.Quantum.partialTraceRight (bipartiteMatrix S ρ) := by
  rfl

/-- Entry evaluation of `reducedStateLeft S ρ`. -/
theorem reducedStateLeft_apply (S : Finset V) (ρ : Matrix (V → Bool) (V → Bool) ℂ)
    (a a' : {i // i ∈ S} → Bool) :
    reducedStateLeft S ρ a a' =
      ∑ b : {j // j ∉ S} → Bool,
        ρ ((splitBitsEquiv S).symm (a, b)) ((splitBitsEquiv S).symm (a', b)) := by
  rw [reducedStateLeft, Cslib.Quantum.partialTraceRight_apply]
  rfl

/-- Reduced density matrix `ρ_T = Tr_S(ρ)` on the complementary subsystem `Sᶜ`. -/
def reducedStateRight (S : Finset V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft (bipartiteMatrix S ρ)

/-- Tensor-product operator `A_S ⊗ B_T` lifted back to the `V`-qubit computational basis. -/
def prodUnitary (S : Finset V)
    (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  (A ⊗ₖ B).reindex (splitBitsEquiv S).symm (splitBitsEquiv S).symm

omit [Fintype V] in
/-- Entry evaluation of `prodUnitary S A B`. -/
theorem prodUnitary_apply (S : Finset V)
    (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ)
    (y z : V → Bool) :
    prodUnitary S A B y z =
      A (splitBitsEquiv S y).1 (splitBitsEquiv S z).1 *
        B (splitBitsEquiv S y).2 (splitBitsEquiv S z).2 := by
  simp [prodUnitary, Matrix.kroneckerMap_apply]

/-- `bipartiteVec` preserves the `L²` norm. -/
theorem norm_bipartiteVec (S : Finset V) (ψ : EuclideanSpace ℂ (V → Bool)) :
    ‖bipartiteVec S ψ‖ = ‖ψ‖ := by
  have hsq : ‖bipartiteVec S ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl)
  nlinarith [norm_nonneg (bipartiteVec S ψ), norm_nonneg ψ]

/-- `bipartiteVec` preserves inner products. -/
theorem inner_bipartiteVec (S : Finset V) (ψ φ : EuclideanSpace ℂ (V → Bool)) :
    inner ℂ (bipartiteVec S ψ) (bipartiteVec S φ) = inner ℂ ψ φ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl)

omit [Fintype V] in
/-- `bipartiteVec` is linear in subtraction. -/
theorem bipartiteVec_sub (S : Finset V) (ψ φ : EuclideanSpace ℂ (V → Bool)) :
    bipartiteVec S (ψ - φ) = bipartiteVec S ψ - bipartiteVec S φ := by
  ext p
  rfl

omit [Fintype V] in
/-- `bipartiteMatrix` commutes with `pureState`. -/
theorem bipartiteMatrix_pureState (S : Finset V) (ψ : EuclideanSpace ℂ (V → Bool)) :
    bipartiteMatrix S (Cslib.Quantum.pureState ψ) =
      Cslib.Quantum.pureState (bipartiteVec S ψ) := by
  ext p q
  simp [bipartiteMatrix, bipartiteVec, Cslib.Quantum.pureState_apply]

/-- `bipartiteVec S` maps the all-zero state `|0⟩^{⊗n}` to `|0⟩_S ⊗ |0⟩_T`. -/
theorem bipartiteVec_ket_false (S : Finset V) :
    bipartiteVec S (Cslib.Quantum.ket (fun _ : V ↦ false)) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : {i // i ∈ S} ↦ false))
        (Cslib.Quantum.ket (fun _ : {j // j ∉ S} ↦ false)) := by
  ext ⟨a, b⟩
  simp only [bipartiteVec, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hiff : (splitBitsEquiv S).symm (a, b) = (fun _ : V ↦ false) ↔
      a = (fun _ ↦ false) ∧ b = (fun _ ↦ false) := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · have := congrFun h i.1
        simpa [splitBitsEquiv, i.2] using this
      · have := congrFun h j.1
        simpa [splitBitsEquiv, j.2] using this
    · rintro ⟨rfl, rfl⟩
      ext v
      by_cases hv : v ∈ S <;> simp [splitBitsEquiv, hv]
  simp only [hiff]
  by_cases ha : a = fun _ ↦ false <;> by_cases hb : b = fun _ ↦ false <;> simp [ha, hb]

/-- `bipartiteVec S` intertwines `prodUnitary S A B` with `A ⊗ₖ B`. -/
theorem bipartiteVec_prodUnitary_mulVec (S : Finset V)
    (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ)
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    bipartiteVec S (WithLp.toLp 2 (prodUnitary S A B *ᵥ ψ.ofLp)) =
      WithLp.toLp 2 ((A ⊗ₖ B) *ᵥ (bipartiteVec S ψ).ofLp) := by
  ext p
  change (prodUnitary S A B *ᵥ ψ.ofLp) ((splitBitsEquiv S).symm p) =
    ((A ⊗ₖ B) *ᵥ (bipartiteVec S ψ).ofLp) p
  simp only [prodUnitary, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  exact Fintype.sum_equiv (splitBitsEquiv S) _ _ fun z ↦ by
    simp [bipartiteVec]

/-- The tensor product of two unitary matrices is unitary (`prodUnitary S A B ∈ unitaryGroup`). -/
theorem prodUnitary_mem_unitaryGroup (S : Finset V)
    {A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ}
    {B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ}
    (hA : A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ)
    (hB : B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ) :
    prodUnitary S A B ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hAA : Aᴴ * A = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hBB : Bᴴ * B = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hB
  ext y z
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hkr : (Aᴴ * A) ⊗ₖ (Bᴴ * B) = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
    rw [conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  have hsum :
      (∑ x : V → Bool, (prodUnitary S A B)ᴴ y x * prodUnitary S A B x z) =
        ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) (splitBitsEquiv S y) (splitBitsEquiv S z) := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv (splitBitsEquiv S) _ _ fun x ↦ by
      simp [prodUnitary, conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul]
  rw [hsum, ← hkr, hAA, hBB, Matrix.one_kronecker_one, Matrix.one_apply]
  exact if_congr (splitBitsEquiv S).injective.eq_iff rfl rfl

/-- **Exact Tensor-Product Detection (Section 4.1, `main.tex:535-538`)**: If a pure state
factorizes across `(S, Sᶜ)`, then the connected Pauli-`Z` correlation `C_{ij}` vanishes for every
`i ∈ S` and `j ∉ S`. -/
theorem connectedCorr_eq_zero_of_prodState (S : Finset V) {ψ : EuclideanSpace ℂ (V → Bool)}
    {φS : EuclideanSpace ℂ ({i // i ∈ S} → Bool)}
    {φT : EuclideanSpace ℂ ({j // j ∉ S} → Bool)}
    (hφS : ‖φS‖ = 1) (hφT : ‖φT‖ = 1)
    (hprod : bipartiteVec S ψ = Cslib.Quantum.prodState φS φT)
    {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    connectedCorr (Cslib.Quantum.pureState ψ) i j = 0 := by
  have hψ_entry : ∀ z : V → Bool,
      ψ.ofLp z = φS.ofLp (splitBitsEquiv S z).1 * φT.ofLp (splitBitsEquiv S z).2 := fun z ↦ by
    have h := congrFun (congrArg WithLp.ofLp hprod) (splitBitsEquiv S z)
    simpa [bipartiteVec, Cslib.Quantum.prodState_apply] using h
  have hsumS : (∑ a : {i // i ∈ S} → Bool, φS.ofLp a * star (φS.ofLp a)) = 1 := by
    have h := Cslib.Quantum.trace_pureState φS
    rw [hφS, one_pow, Complex.ofReal_one] at h
    simpa [Matrix.trace, Matrix.diag_apply, Cslib.Quantum.pureState_apply] using h
  have hsumT : (∑ b : {j // j ∉ S} → Bool, φT.ofLp b * star (φT.ofLp b)) = 1 := by
    have h := Cslib.Quantum.trace_pureState φT
    rw [hφT, one_pow, Complex.ofReal_one] at h
    simpa [Matrix.trace, Matrix.diag_apply, Cslib.Quantum.pureState_apply] using h
  let sS : ℂ := ∑ a : {k // k ∈ S} → Bool,
    φS.ofLp a * star (φS.ofLp a) * (Cslib.BitString.signVal (a ⟨i, hi⟩) : ℂ)
  let sT : ℂ := ∑ b : {k // k ∉ S} → Bool,
    φT.ofLp b * star (φT.ofLp b) * (Cslib.BitString.signVal (b ⟨j, hj⟩) : ℂ)
  have hsS_im : sS.im = 0 := by
    dsimp only [sS]
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    ring
  have hsT_im : sT.im = 0 := by
    dsimp only [sT]
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    ring
  have hZi : (Cslib.Quantum.pureState ψ * pauliZAt i).trace = sS := by
    rw [trace_mul_pauliZAt_eq, ← Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hfac :
        (∑ a : {k // k ∈ S} → Bool, ∑ b : {k // k ∉ S} → Bool,
            Cslib.Quantum.pureState ψ ((splitBitsEquiv S).symm (a, b))
              ((splitBitsEquiv S).symm (a, b)) *
              (Cslib.BitString.signVal ((splitBitsEquiv S).symm (a, b) i) : ℂ)) =
          sS * ∑ b : {k // k ∉ S} → Bool, φT.ofLp b * star (φT.ofLp b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, hψ_entry, Equiv.apply_symm_apply,
        splitBitsEquiv_symm_of_mem S a b hi, star_mul]
      ring
    rw [hfac, hsumT, mul_one]
  have hZj : (Cslib.Quantum.pureState ψ * pauliZAt j).trace = sT := by
    rw [trace_mul_pauliZAt_eq, ← Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hfac :
        (∑ a : {k // k ∈ S} → Bool, ∑ b : {k // k ∉ S} → Bool,
            Cslib.Quantum.pureState ψ ((splitBitsEquiv S).symm (a, b))
              ((splitBitsEquiv S).symm (a, b)) *
              (Cslib.BitString.signVal ((splitBitsEquiv S).symm (a, b) j) : ℂ)) =
          (∑ a : {k // k ∈ S} → Bool, φS.ofLp a * star (φS.ofLp a)) * sT := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, hψ_entry, Equiv.apply_symm_apply,
        splitBitsEquiv_symm_of_notMem S a b hj, star_mul]
      ring
    rw [hfac, hsumS, one_mul]
  have hZij : (Cslib.Quantum.pureState ψ * (pauliZAt i * pauliZAt j)).trace = sS * sT := by
    rw [trace_mul_pauliZAt_mul_eq, ← Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, hψ_entry, Equiv.apply_symm_apply,
      splitBitsEquiv_symm_of_mem S a b hi, splitBitsEquiv_symm_of_notMem S a b hj,
      star_mul, Complex.ofReal_mul]
    ring
  rw [connectedCorr, quantumMomentMatrix_some_some, quantumMomentMatrix_none_some,
    quantumMomentMatrix_none_some, hZij, hZi, hZj, Complex.mul_re, hsS_im, hsT_im]
  ring

/-- Across an exact tensor-product cut `(S, Sᶜ)`, the thresholded correlation graph (`ε ≥ 0`)
has no path connecting any `i ∈ S` to any `j ∉ S`, and the cut correlation weight vanishes
(Sections 4.1 & 4.3). -/
theorem correlationGraph_not_reachable_of_prodState (S : Finset V) {ψ : EuclideanSpace ℂ (V → Bool)}
    {φS : EuclideanSpace ℂ ({i // i ∈ S} → Bool)}
    {φT : EuclideanSpace ℂ ({j // j ∉ S} → Bool)}
    (hφS : ‖φS‖ = 1) (hφT : ‖φT‖ = 1)
    (hprod : bipartiteVec S ψ = Cslib.Quantum.prodState φS φT) :
    cutCorrelationWeight (Cslib.Quantum.pureState ψ) S = 0 ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ∀ {i j : V}, i ∈ S → j ∉ S →
        ¬ (correlationGraph (Cslib.Quantum.pureState ψ) ε).Reachable i j := by
  have hzero : ∀ {i j : V}, i ∈ S → j ∉ S → connectedCorr (Cslib.Quantum.pureState ψ) i j = 0 :=
    fun hi hj ↦ connectedCorr_eq_zero_of_prodState S hφS hφT hprod hi hj
  refine ⟨?_, ?_⟩
  · rw [cutCorrelationWeight]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hzero hi (Finset.mem_compl.mp hj), abs_zero]
  · intro ε hε i j hi hj ⟨p⟩
    have hstay : ∀ {u v : V},
        (correlationGraph (Cslib.Quantum.pureState ψ) ε).Walk u v → u ∈ S → v ∈ S := by
      intro u v w
      induction w with
      | nil => exact id
      | cons hadj _ ih =>
        intro hu
        refine ih ?_
        by_contra hv
        have h0 := hzero hu hv
        have hlt := hadj.2
        rw [h0, abs_zero] at hlt
        linarith
    exact hj (hstay p hi)

end Bipartition

section SchmidtAndPurity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Partial trace over the right subsystem preserves the density-matrix property. -/
theorem isDensityMatrix_partialTraceRight {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.partialTraceRight ρ) :=
  ⟨Cslib.Quantum.posSemidef_partialTraceRight hρ.posSemidef, by
    rw [Cslib.Quantum.trace_partialTraceRight, hρ.trace_eq_one]⟩

/-- Helper relating `∑ a, star (u a) * u a` to `(‖u‖ : ℂ) ^ 2` for `EuclideanSpace ℂ α`. -/
private theorem sum_star_mul_self_eq_norm_sq {α : Type*} [Fintype α]
    (u : EuclideanSpace ℂ α) :
    (∑ a : α, star (u.ofLp a) * u.ofLp a) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

omit [DecidableEq κ] in
/-- **Dominant Eigenvector Product Approximation Lemma**: For any bipartite unit vector `ψ` and
any eigenvector index `k` of `ρ_S = Tr_κ(|ψ⟩⟨ψ|)` with eigenvalue `λ = hH.eigenvalues k`,
there exist unit vectors `φS` and `φT` such that `⟨ψ, φS ⊗ φT⟩ = √λ` (real and non-negative),
`‖⟨ψ, φS ⊗ φT⟩‖² = λ`, and `‖ψ - φS ⊗ φT‖² = 2 (1 - √λ)`. -/
theorem exists_prodState_inner_eq_sqrt_eigenvalue [Nonempty κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) (k : ι) :
    let hH := (Cslib.Quantum.posSemidef_partialTraceRight
      (Cslib.Quantum.posSemidef_pureState ψ)).isHermitian
    let lam := hH.eigenvalues k
    ∃ (φS : EuclideanSpace ℂ ι) (φT : EuclideanSpace ℂ κ),
      ‖φS‖ = 1 ∧ ‖φT‖ = 1 ∧
      inner ℂ ψ (Cslib.Quantum.prodState φS φT) = (Real.sqrt lam : ℂ) ∧
      ‖inner ℂ ψ (Cslib.Quantum.prodState φS φT)‖ ^ 2 = lam ∧
      ‖ψ - Cslib.Quantum.prodState φS φT‖ ^ 2 = 2 * (1 - Real.sqrt lam) := by
  classical
  intro hH lam
  let ρS := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)
  have hPos : ρS.PosSemidef :=
    Cslib.Quantum.posSemidef_partialTraceRight (Cslib.Quantum.posSemidef_pureState ψ)
  have hlam_nonneg : 0 ≤ lam := hPos.eigenvalues_nonneg k
  let φS : EuclideanSpace ℂ ι := hH.eigenvectorBasis k
  have hφS_norm : ‖φS‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  let w : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun b ↦ ∑ a : ι, star (φS.ofLp a) * ψ.ofLp (a, b)
  have hw_norm_sq : ‖w‖ ^ 2 = lam := by
    have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ a : ι, star (φS.ofLp a) * (ρS *ᵥ φS.ofLp) a := by
      rw [← sum_star_mul_self_eq_norm_sq w]
      calc
        ∑ b : κ, star (w.ofLp b) * w.ofLp b
            = ∑ b : κ, (∑ a' : ι, φS.ofLp a' * star (ψ.ofLp (a', b))) *
                (∑ a : ι, star (φS.ofLp a) * ψ.ofLp (a, b)) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [w, star_sum, star_mul', star_star]
        _ = ∑ a : ι, star (φS.ofLp a) * ∑ a' : ι,
              (∑ b : κ, ψ.ofLp (a, b) * star (ψ.ofLp (a', b))) * φS.ofLp a' := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext a'
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ a : ι, star (φS.ofLp a) * (ρS *ᵥ φS.ofLp) a := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              congr 1
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              dsimp only [ρS]
              rw [Cslib.Quantum.partialTraceRight_apply]
              simp [Cslib.Quantum.pureState_apply]
    have heig : ρS *ᵥ φS.ofLp = (lam : ℂ) • φS.ofLp := by
      simpa [φS, lam, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
    rw [heig] at h1
    have h2 : (∑ a : ι, star (φS.ofLp a) * ((lam : ℂ) • φS.ofLp) a) = (lam : ℂ) := by
      have hunit : (∑ a : ι, star (φS.ofLp a) * φS.ofLp a) = 1 := by
        rw [sum_star_mul_self_eq_norm_sq φS, hφS_norm, one_pow, Complex.ofReal_one]
      calc
        ∑ a : ι, star (φS.ofLp a) * ((lam : ℂ) • φS.ofLp) a
            = (lam : ℂ) * ∑ a : ι, star (φS.ofLp a) * φS.ofLp a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by
                simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = (lam : ℂ) := by rw [hunit, mul_one]
    rw [h2] at h1
    exact_mod_cast h1
  have hw_inner : inner ℂ ψ (Cslib.Quantum.prodState φS w) = (lam : ℂ) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hre :
        (∑ a : ι, ∑ b : κ, inner ℂ (ψ.ofLp (a, b)) ((Cslib.Quantum.prodState φS w).ofLp (a, b))) =
          ∑ b : κ, star (w.ofLp b) * w.ofLp b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Cslib.Quantum.prodState_apply, RCLike.inner_apply, ← Complex.star_def, w,
        star_sum, star_mul', star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hre, sum_star_mul_self_eq_norm_sq w, hw_norm_sq]
  have hnorm_sub : ∀ (φT : EuclideanSpace ℂ κ),
      ‖φT‖ = 1 → inner ℂ ψ (Cslib.Quantum.prodState φS φT) = (Real.sqrt lam : ℂ) →
      ‖ψ - Cslib.Quantum.prodState φS φT‖ ^ 2 = 2 * (1 - Real.sqrt lam) := by
    intro φT hφT hinner
    rw [norm_sub_sq (𝕜 := ℂ), hψ, Cslib.Quantum.norm_prodState, hφS_norm, hφT, hinner]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, mul_one, one_pow]
    ring
  by_cases hlam0 : lam = 0
  · obtain ⟨b0⟩ := ‹Nonempty κ›
    have hw0 : w = 0 := by
      rw [hlam0, sq_eq_zero_iff] at hw_norm_sq
      exact norm_eq_zero.mp hw_norm_sq
    have hinner0 : inner ℂ ψ (Cslib.Quantum.prodState φS (Cslib.Quantum.ket b0)) = 0 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      have hsum :
          (∑ a : ι, ∑ b : κ,
              inner ℂ (ψ.ofLp (a, b))
                ((Cslib.Quantum.prodState φS (Cslib.Quantum.ket b0)).ofLp (a, b))) =
            star (w.ofLp b0) := by
        rw [Finset.sum_comm, Finset.sum_eq_single b0]
        · simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, ↓reduceIte, mul_one,
            RCLike.inner_apply, ← Complex.star_def, w, star_sum, star_mul', star_star]
        · intro b _ hb
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, hb]
        · simp
      rw [hsum, hw0]
      simp
    have hinner_eq :
        inner ℂ ψ (Cslib.Quantum.prodState φS (Cslib.Quantum.ket b0)) = (Real.sqrt lam : ℂ) := by
      rw [hinner0, hlam0, Real.sqrt_zero, Complex.ofReal_zero]
    refine ⟨φS, Cslib.Quantum.ket b0, hφS_norm, Cslib.Quantum.norm_ket b0, hinner_eq, ?_,
      hnorm_sub _ (Cslib.Quantum.norm_ket b0) hinner_eq⟩
    rw [hinner0, hlam0]
    simp
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hw_norm : ‖w‖ = Real.sqrt lam := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
    let φT : EuclideanSpace ℂ κ := (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • w
    have hφT_norm : ‖φT‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos hsqrt_pos, hw_norm, inv_mul_cancel₀ (ne_of_gt hsqrt_pos)]
    have hinner : inner ℂ ψ (Cslib.Quantum.prodState φS φT) = (Real.sqrt lam : ℂ) := by
      have hsmul : Cslib.Quantum.prodState φS φT =
          (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • Cslib.Quantum.prodState φS w := by
        ext ⟨a, b⟩
        simp only [φT, Cslib.Quantum.prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsmul, inner_smul_right, hw_inner, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_nonneg
      have hne : Real.sqrt lam ≠ 0 := ne_of_gt hsqrt_pos
      calc
        (Real.sqrt lam)⁻¹ * lam = (Real.sqrt lam)⁻¹ * (Real.sqrt lam * Real.sqrt lam) := by
          rw [hsq]
        _ = ((Real.sqrt lam)⁻¹ * Real.sqrt lam) * Real.sqrt lam := by ring
        _ = Real.sqrt lam := by rw [inv_mul_cancel₀ hne, one_mul]
    have hfid : ‖inner ℂ ψ (Cslib.Quantum.prodState φS φT)‖ ^ 2 = lam := by
      rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
        Real.sq_sqrt hlam_nonneg]
    exact ⟨φS, φT, hφS_norm, hφT_norm, hinner, hfid, hnorm_sub φT hφT_norm hinner⟩

/-- Trace of the square of a Hermitian matrix equals the sum of squares of its eigenvalues. -/
theorem trace_mul_self_eq_sum_sq_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ k : α, ((hA.eigenvalues k : ℂ) ^ 2) := by
  have hspec := hA.spectral_theorem
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  let D : Matrix α α ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hspec
  have hUU : Uᴴ * U = 1 := by
    have h := hA.eigenvectorUnitary.2.1
    simpa [U, star_eq_conjTranspose] using h
  calc
    (A * A).trace = ((U * D * Uᴴ) * (U * D * Uᴴ)).trace := by rw [hA_eq]
    _ = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]
    _ = (Uᴴ * (U * (D * D))).trace := by
          rw [trace_mul_comm (U * (D * D)) Uᴴ]
    _ = (D * D).trace := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    _ = ∑ k : α, ((hA.eigenvalues k : ℂ) ^ 2) := by
          simp [D, diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply, sq]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Purity Criterion (Section 4.1, `main.tex:542, 549-551`)**: For a bipartite unit pure state
`ψ`, the reduced density matrix `ρ_S = Tr_κ(|ψ⟩⟨ψ|)` has purity `Tr(ρ_S²) = 1` if and only if `ψ`
factorizes as a product state `φ_S ⊗ φ_T`. -/
theorem purity_eq_one_iff_exists_prodState [Nonempty κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ) *
      Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)).trace.re = 1 ↔
      ∃ (φS : EuclideanSpace ℂ ι) (φT : EuclideanSpace ℂ κ),
        ‖φS‖ = 1 ∧ ‖φT‖ = 1 ∧ ψ = Cslib.Quantum.prodState φS φT := by
  classical
  let ρS := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)
  have hρS : Cslib.Quantum.IsDensityMatrix ρS :=
    isDensityMatrix_partialTraceRight (Cslib.Quantum.isDensityMatrix_pureState hψ)
  have hH := hρS.posSemidef.isHermitian
  constructor
  · intro hpurity
    have hsum1 : ∑ k : ι, hH.eigenvalues k = 1 := by
      have htr := hH.trace_eq_sum_eigenvalues
      rw [hρS.trace_eq_one] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum] using hre.symm
    have hsum2 : ∑ k : ι, hH.eigenvalues k ^ 2 = 1 := by
      have htr2 := trace_mul_self_eq_sum_sq_eigenvalues hH
      have hre := congrArg Complex.re htr2
      change (ρS * ρS).trace.re = 1 at hpurity
      rw [hpurity, Complex.re_sum] at hre
      have hcast : ∀ k, (((hH.eigenvalues k : ℂ) ^ 2).re) = hH.eigenvalues k ^ 2 := fun k ↦ by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hcast] at hre
      exact hre.symm
    have hle1 : ∀ k : ι, hH.eigenvalues k ≤ 1 := fun k ↦ by
      rw [← hsum1]
      exact Finset.single_le_sum (fun j _ ↦ hρS.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k)
    have h01 : ∀ k : ι, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
      have hzero : ∑ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) = 0 := by
        have h : ∑ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) =
            (∑ k : ι, hH.eigenvalues k) - ∑ k : ι, hH.eigenvalues k ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h, hsum1, hsum2, sub_self]
      intro k
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hρS.posSemidef.eigenvalues_nonneg j) (sub_nonneg.mpr (hle1 j))).mp
        hzero k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hterm with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    obtain ⟨k0, hk0⟩ : ∃ k0 : ι, hH.eigenvalues k0 = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ k : ι, hH.eigenvalues k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ (h01 k).resolve_right (hall k)
      linarith
    obtain ⟨φS, φT, hφS, hφT, _, _, hdist⟩ := exists_prodState_inner_eq_sqrt_eigenvalue ψ hψ k0
    rw [hk0, Real.sqrt_one, sub_self, mul_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdist
    exact ⟨φS, φT, hφS, hφT, hdist⟩
  · rintro ⟨φS, φT, hφS, hφT, rfl⟩
    have hρS_eq : Cslib.Quantum.partialTraceRight
        (Cslib.Quantum.pureState (Cslib.Quantum.prodState φS φT)) = Cslib.Quantum.pureState φS := by
      ext a a'
      rw [Cslib.Quantum.partialTraceRight_apply]
      have hsumT : (∑ b : κ, φT.ofLp b * star (φT.ofLp b)) = 1 := by
        have h := Cslib.Quantum.trace_pureState φT
        rw [hφT, one_pow, Complex.ofReal_one] at h
        simpa [Matrix.trace, Matrix.diag_apply, Cslib.Quantum.pureState_apply] using h
      simp only [Cslib.Quantum.pureState_apply, Cslib.Quantum.prodState_apply, star_mul]
      calc
        ∑ b : κ, φS.ofLp a * φT.ofLp b * (star (φT.ofLp b) * star (φS.ofLp a'))
            = φS.ofLp a * star (φS.ofLp a') * ∑ b : κ, φT.ofLp b * star (φT.ofLp b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = φS.ofLp a * star (φS.ofLp a') := by rw [hsumT, mul_one]
    rw [hρS_eq, Cslib.Quantum.pureState_mul_self_of_norm_eq_one φS hφS,
      Cslib.Quantum.trace_pureState, hφS]
    simp

/-- Global bipartite quantum mutual information `I(S:T) = S(ρ_S) + S(ρ_T) - S(ρ)` (in bits). -/
noncomputable def bipartiteMutualInfo (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) -
    Cslib.Quantum.vonNeumannEntropy ρ

/-- For any bipartite pure state `|ψ⟩`, `I(S:T) = 2 S(ρ_S)` (Section 4.4.1, `main.tex:595`). -/
theorem bipartiteMutualInfo_pureState (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    bipartiteMutualInfo (Cslib.Quantum.pureState ψ) =
      2 * Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)) := by
  rw [bipartiteMutualInfo, Cslib.Quantum.vonNeumannEntropy_partialTrace_pureState_eq ψ,
    Cslib.Quantum.vonNeumannEntropy_pureState hψ]
  ring

/-- `Real.negMulLog x = 0` on `[0, 1]` iff `x = 0 ∨ x = 1`. -/
private theorem negMulLog_eq_zero_iff_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) :
    Real.negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [Real.negMulLog, mul_eq_zero, neg_eq_zero]
  constructor
  · rintro (rfl | hlog)
    · exact Or.inl rfl
    · rcases Real.log_eq_zero.mp hlog with rfl | rfl | hneg
      · exact Or.inl rfl
      · exact Or.inr rfl
      · linarith
  · rintro (rfl | rfl) <;> simp

/-- **Basis-Independent Exact Factorization Criterion (Section 4.2, `main.tex:560`)**: A bipartite
pure state `ψ` has zero mutual information `I(S:T) = 0` iff it factorizes as `φ_S ⊗ φ_T`. -/
theorem bipartiteMutualInfo_eq_zero_iff_exists_prodState [Nonempty κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) (hψ : ‖ψ‖ = 1) :
    bipartiteMutualInfo (Cslib.Quantum.pureState ψ) = 0 ↔
      ∃ (φS : EuclideanSpace ℂ ι) (φT : EuclideanSpace ℂ κ),
        ‖φS‖ = 1 ∧ ‖φT‖ = 1 ∧ ψ = Cslib.Quantum.prodState φS φT := by
  rw [bipartiteMutualInfo_pureState ψ hψ, ← purity_eq_one_iff_exists_prodState ψ hψ]
  let ρS := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState ψ)
  have hρS : Cslib.Quantum.IsDensityMatrix ρS :=
    isDensityMatrix_partialTraceRight (Cslib.Quantum.isDensityMatrix_pureState hψ)
  have hH := hρS.posSemidef.isHermitian
  have hsum1 : ∑ k : ι, hH.eigenvalues k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρS.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hle1 : ∀ k : ι, hH.eigenvalues k ≤ 1 := fun k ↦ by
    rw [← hsum1]
    exact Finset.single_le_sum (fun j _ ↦ hρS.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : Cslib.Quantum.vonNeumannEntropy ρS =
      (∑ k : ι, Real.negMulLog (hH.eigenvalues k)) / Real.log 2 :=
    Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues hH
  have hpurity : (ρS * ρS).trace.re = ∑ k : ι, hH.eigenvalues k ^ 2 := by
    have htr2 := trace_mul_self_eq_sum_sq_eigenvalues hH
    have hre := congrArg Complex.re htr2
    rw [Complex.re_sum] at hre
    have hcast : ∀ k, (((hH.eigenvalues k : ℂ) ^ 2).re) = hH.eigenvalues k ^ 2 := fun k ↦ by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hcast] at hre
    exact hre
  change 2 * Cslib.Quantum.vonNeumannEntropy ρS = 0 ↔ (ρS * ρS).trace.re = 1
  rw [hS, hpurity]
  constructor
  · intro h
    have hsum0 : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) = 0 := by
      have h0 : (∑ k : ι, Real.negMulLog (hH.eigenvalues k)) / Real.log 2 = 0 := by linarith
      exact (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hlog2)
    have h01 : ∀ k : ι, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := fun k ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Real.negMulLog_nonneg (hρS.posSemidef.eigenvalues_nonneg j) (hle1 j)).mp
        hsum0 k (Finset.mem_univ k)
      exact (negMulLog_eq_zero_iff_of_mem_Icc (hρS.posSemidef.eigenvalues_nonneg k)).mp hterm
    calc
      ∑ k : ι, hH.eigenvalues k ^ 2 = ∑ k : ι, hH.eigenvalues k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases h01 k with hk | hk <;> simp [hk]
      _ = 1 := hsum1
  · intro hsum2
    have hzero : ∑ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) = 0 := by
      have h : ∑ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) =
          (∑ k : ι, hH.eigenvalues k) - ∑ k : ι, hH.eigenvalues k ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h, hsum1, hsum2, sub_self]
    have hsum0 : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hρS.posSemidef.eigenvalues_nonneg j) (sub_nonneg.mpr (hle1 j))).mp
        hzero k (Finset.mem_univ k)
      have h01 : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
        rcases mul_eq_zero.mp hterm with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      exact (negMulLog_eq_zero_iff_of_mem_Icc (hρS.posSemidef.eigenvalues_nonneg k)).mpr h01
    rw [hsum0, zero_div, mul_zero]

/-- **Universal Entropy-Eigenvalue Bound (`main.tex:613`)**: For any density matrix `ρ` on a
nonempty finite index set `ι`, there is a largest eigenvalue `λ_max` satisfying
`1 - λ_max ≤ S(ρ)` (where `S` is the base-2 von Neumann entropy). -/
theorem one_sub_max_eigenvalue_le_vonNeumannEntropy [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∃ k0 : ι,
      (∀ k : ι, hρ.posSemidef.isHermitian.eigenvalues k ≤
        hρ.posSemidef.isHermitian.eigenvalues k0) ∧
      1 - hρ.posSemidef.isHermitian.eigenvalues k0 ≤ Cslib.Quantum.vonNeumannEntropy ρ := by
  let hH := hρ.posSemidef.isHermitian
  obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨k0, fun k ↦ hk0_max k (Finset.mem_univ k), ?_⟩
  have hsum1 : ∑ k : ι, hH.eigenvalues k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hterm : ∀ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) ≤
      Real.negMulLog (hH.eigenvalues k) := fun k ↦ by
    have hp0 : 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg k
    by_cases hp : hH.eigenvalues k = 0
    · simp [hp]
    · have hp_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog : Real.log (hH.eigenvalues k) ≤ hH.eigenvalues k - 1 :=
        Real.log_le_sub_one_of_pos hp_pos
      rw [Real.negMulLog]
      nlinarith
  have hnat : 1 - hH.eigenvalues k0 ≤ ∑ k : ι, Real.negMulLog (hH.eigenvalues k) := by
    have hsum_sq : ∑ k : ι, hH.eigenvalues k ^ 2 ≤ hH.eigenvalues k0 := by
      calc
        ∑ k : ι, hH.eigenvalues k ^ 2
            ≤ ∑ k : ι, hH.eigenvalues k * hH.eigenvalues k0 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have h0 := hρ.posSemidef.eigenvalues_nonneg k
              have hm := hk0_max k (Finset.mem_univ k)
              nlinarith
        _ = (∑ k : ι, hH.eigenvalues k) * hH.eigenvalues k0 := by rw [Finset.sum_mul]
        _ = hH.eigenvalues k0 := by rw [hsum1, one_mul]
    calc
      1 - hH.eigenvalues k0
          ≤ (∑ k : ι, hH.eigenvalues k) - ∑ k : ι, hH.eigenvalues k ^ 2 := by
            rw [hsum1]; linarith
      _ = ∑ k : ι, hH.eigenvalues k * (1 - hH.eigenvalues k) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : ι, Real.negMulLog (hH.eigenvalues k) := Finset.sum_le_sum fun k _ ↦ hterm k
  rw [Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues hH]
  have hS_nonneg : 0 ≤ ∑ k : ι, Real.negMulLog (hH.eigenvalues k) := by
    have hle1 : ∀ k : ι, hH.eigenvalues k ≤ 1 := fun k ↦ by
      rw [← hsum1]
      exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k)
    exact Finset.sum_nonneg fun k _ ↦
      Real.negMulLog_nonneg (hρ.posSemidef.eigenvalues_nonneg k) (hle1 k)
  have hdiv : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) ≤
      (∑ k : ι, Real.negMulLog (hH.eigenvalues k)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- Any unit vector `u` in `ℂ^α` can be mapped to any other unit vector `v` by a unitary matrix. -/
theorem exists_unitary_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α]
    (u v : EuclideanSpace ℂ α) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ A ∈ unitaryGroup α ℂ, WithLp.toLp 2 (A *ᵥ u.ofLp) = v := by
  let Mu : Matrix α Unit ℂ := Matrix.of fun a _ ↦ u.ofLp a
  let Mv : Matrix α Unit ℂ := Matrix.of fun a _ ↦ v.ofLp a
  have hGram : Muᴴ * Mu = Mvᴴ * Mv := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, Mu, Mv, Matrix.of_apply]
    rw [sum_star_mul_self_eq_norm_sq u, sum_star_mul_self_eq_norm_sq v, hu, hv]
  obtain ⟨A, hA, hAM⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq Mu Mv hGram
  refine ⟨A, hA, ?_⟩
  ext a
  have h := congrFun (congrFun hAM a) ()
  simpa [Mu, Mv, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

end SchmidtAndPurity

section SingleProbeCertification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 4.1 (Proximity to Product Unitaries, `thm:unitary-product`, `main.tex:598-631`)**:
Let `U` be a unitary on `V` qubits, `|ψ⟩ = U |0⟩^{⊗n}`, and `(S, Sᶜ)` a bipartition. If the
quantum mutual information across the cut satisfies `I(S:T) ≤ ε`, then there exist unitaries
`A_S` on `S` and `B_T` on `Sᶜ` such that
`‖(U - A_S ⊗ B_T)|0⟩^{⊗n}‖ ≤ √ε` and `|⟨ψ | (A_S ⊗ B_T)|0⟩^{⊗n}⟩|² ≥ 1 - ε/2`. -/
theorem proximity_to_product_unitaries (S : Finset V)
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ unitaryGroup (V → Bool) ℂ) {ε : ℝ}
    (hMI :
      bipartiteMutualInfo
        (bipartiteMatrix S
          (Cslib.Quantum.pureState
            (WithLp.toLp 2 (U *ᵥ (Cslib.Quantum.ket (fun _ : V ↦ false)).ofLp)))) ≤ ε) :
    let ket0 : EuclideanSpace ℂ (V → Bool) := Cslib.Quantum.ket (fun _ : V ↦ false)
    let ψ : EuclideanSpace ℂ (V → Bool) := WithLp.toLp 2 (U *ᵥ ket0.ofLp)
    ∃ (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
      (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ),
      A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ ∧
      B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ ∧
      ‖WithLp.toLp 2 ((U - prodUnitary S A B) *ᵥ ket0.ofLp)‖ ≤ Real.sqrt ε ∧
      1 - ε / 2 ≤
        ‖inner ℂ ψ (WithLp.toLp 2 (prodUnitary S A B *ᵥ ket0.ofLp))‖ ^ 2 := by
  intro ket0 ψ
  have hψ_norm : ‖ψ‖ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ket0
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U ket0‖ = 1
    rw [h, Cslib.Quantum.norm_ket]
  have hψB_norm : ‖bipartiteVec S ψ‖ = 1 := by
    rw [norm_bipartiteVec, hψ_norm]
  rw [bipartiteMatrix_pureState, bipartiteMutualInfo_pureState _ hψB_norm] at hMI
  let ρS := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (bipartiteVec S ψ))
  have hρS : Cslib.Quantum.IsDensityMatrix ρS :=
    isDensityMatrix_partialTraceRight (Cslib.Quantum.isDensityMatrix_pureState hψB_norm)
  obtain ⟨k0, _, hlam_ge⟩ := one_sub_max_eigenvalue_le_vonNeumannEntropy hρS
  let lam := hρS.posSemidef.isHermitian.eigenvalues k0
  have hlam_bound : 1 - ε / 2 ≤ lam := by
    have : 1 - lam ≤ Cslib.Quantum.vonNeumannEntropy ρS := hlam_ge
    linarith
  have hε_nonneg : 0 ≤ ε := by
    have := Cslib.Quantum.vonNeumannEntropy_nonneg hρS
    linarith
  obtain ⟨φS, φT, hφS, hφT, _, hfid, hdist⟩ :=
    exists_prodState_inner_eq_sqrt_eigenvalue (bipartiteVec S ψ) hψB_norm k0
  obtain ⟨A, hA, hA0⟩ := exists_unitary_mulVec_eq
    (Cslib.Quantum.ket (fun _ : {i // i ∈ S} ↦ false)) φS (Cslib.Quantum.norm_ket _) hφS
  obtain ⟨B, hB, hB0⟩ := exists_unitary_mulVec_eq
    (Cslib.Quantum.ket (fun _ : {j // j ∉ S} ↦ false)) φT (Cslib.Quantum.norm_ket _) hφT
  have hprod_eq :
      bipartiteVec S (WithLp.toLp 2 (prodUnitary S A B *ᵥ ket0.ofLp)) =
        Cslib.Quantum.prodState φS φT := by
    rw [bipartiteVec_prodUnitary_mulVec, bipartiteVec_ket_false,
      Cslib.Quantum.kronecker_mulVec_prodState]
    ext ⟨a, b⟩
    have ha := congrFun (congrArg WithLp.ofLp hA0) a
    have hb := congrFun (congrArg WithLp.ofLp hB0) b
    simpa [Cslib.Quantum.prodState_apply] using congrArg₂ (· * ·) ha hb
  have hdist_le : ‖WithLp.toLp 2 ((U - prodUnitary S A B) *ᵥ ket0.ofLp)‖ ≤ Real.sqrt ε := by
    have hvec_sub :
        WithLp.toLp 2 ((U - prodUnitary S A B) *ᵥ ket0.ofLp) =
          ψ - WithLp.toLp 2 (prodUnitary S A B *ᵥ ket0.ofLp) := by
      ext z
      simp [ψ, Matrix.sub_mulVec]
    rw [hvec_sub, ← norm_bipartiteVec S, bipartiteVec_sub, hprod_eq]
    rw [Real.le_sqrt (norm_nonneg _) hε_nonneg, hdist]
    by_cases hε2 : ε / 2 ≤ 1
    · have h1 : Real.sqrt (1 - ε / 2) ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam_bound
      have h2 : 1 - ε / 2 ≤ Real.sqrt (1 - ε / 2) := by
        have hnonneg : 0 ≤ 1 - ε / 2 := by linarith
        have hsq : (1 - ε / 2) ^ 2 ≤ 1 - ε / 2 := by nlinarith
        calc
          1 - ε / 2 = Real.sqrt ((1 - ε / 2) ^ 2) := (Real.sqrt_sq hnonneg).symm
          _ ≤ Real.sqrt (1 - ε / 2) := Real.sqrt_le_sqrt hsq
      linarith
    · have hsq0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
      linarith
  have hfid_ge : 1 - ε / 2 ≤ ‖inner ℂ ψ (WithLp.toLp 2 (prodUnitary S A B *ᵥ ket0.ofLp))‖ ^ 2 := by
    rw [← inner_bipartiteVec S, hprod_eq, hfid]
    exact hlam_bound
  exact ⟨A, B, hA, hB, hdist_le, hfid_ge⟩

end SingleProbeCertification

end Papers.arxiv_2606_23727
