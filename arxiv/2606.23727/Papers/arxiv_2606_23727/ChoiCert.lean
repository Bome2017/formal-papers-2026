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

public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2606_23727.CircuitCutting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Unitary Certification via the Choi--Jamiołkowski State

This module formalizes Section 4.4.2 (`sec:choi-bound`) of *Certifying Quantum Optimization and
Circuit Cutting by Using Quantum--Classical Moment Duality* (`arXiv:2606.23727`, `main.tex`),
together with concrete non-degenerate joint non-vacuity witnesses for the main results.

## Main definitions

* `Papers.arxiv_2606_23727.choiState`: the `2n`-qubit Choi state `|U⟩ = (I ⊗ U)|Φ⟩^{⊗n}`
  (`main.tex:645`).
* `Papers.arxiv_2606_23727.splitChoiEquiv`, `Papers.arxiv_2606_23727.bipartiteChoiVec`,
  `Papers.arxiv_2606_23727.choiMutualInfo`: bipartition of the doubled Hilbert space separating
  input and output registers of `S` from those of `Sᶜ`, and the Choi mutual information
  `I_Choi(S:T)` (`main.tex:647-653`).
* `Papers.arxiv_2606_23727.binaryEntropy`: binary Shannon entropy `h₂(p)` in bits.

## Main results

* `Papers.arxiv_2606_23727.inner_choiState_eq_trace`: Choi overlap identity
  `⟨U | V⟩ = 2^{-n} Tr(U† V)` (`main.tex:670`).
* `Papers.arxiv_2606_23727.choiMutualInfo_eq_zero_iff_exists_prodUnitary`: exact unitary
  factorization criterion `I_Choi(S:T) = 0 ↔ ∃ A_S, B_T unitary, U = A_S ⊗ B_T`
  (`main.tex:648-651`).
* `Papers.arxiv_2606_23727.global_unitary_approximation_from_choi`: Theorem 4.2
  (`thm:choi-unitary`, `main.tex:655-683`), proving
  `‖U - A_S ⊗ B_T‖_∞ ≤ 2^{(n+1)/2} √(1 - √(1 - ε/2))` from `I_Choi(S:T) ≤ ε` via polar-factor
  Frobenius projection and the binary-entropy bound.
* `Papers.arxiv_2606_23727.global_unitary_approximation_from_choi_simplified`: the simplified
  corollary `‖U - A_S ⊗ B_T‖_∞ ≤ 2^{n/2} √ε` (`main.tex:661, 682`).
* `Papers.arxiv_2606_23727.circuitCutting_nonvacuity_witness`: concrete non-degenerate joint
  non-vacuity witness for Theorem 4.1 and Theorem 4.2.
-/

public section

open Matrix Real
open scoped Kronecker ComplexOrder MatrixOrder

namespace Papers.arxiv_2606_23727

section ChoiState

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `2n`-qubit Choi state `|U⟩ = (I ⊗ U)|Φ⟩^{⊗n}` (Section 4.4.2, `main.tex:645`). -/
noncomputable def choiState (U : Matrix (V → Bool) (V → Bool) ℂ) :
    EuclideanSpace ℂ ((V → Bool) × (V → Bool)) :=
  WithLp.toLp 2 ((1 ⊗ₖ U) *ᵥ (Cslib.Quantum.maxEntangled (V → Bool)).ofLp)

/-- Entry formula `|U⟩_{(x, y)} = 2^{-n/2} U_{y, x}`. -/
theorem choiState_apply (U : Matrix (V → Bool) (V → Bool) ℂ) (x y : V → Bool) :
    (choiState U).ofLp (x, y) =
      U y x * (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) := by
  change ((1 ⊗ₖ U) *ᵥ (Cslib.Quantum.maxEntangled (V → Bool)).ofLp) (x, y) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp [Matrix.kroneckerMap_apply, Cslib.Quantum.maxEntangled_apply_self]
    · intro z _ hz
      simp [Matrix.kroneckerMap_apply, Cslib.Quantum.maxEntangled_apply_of_ne hz.symm]
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, hw.symm]
  · simp

/-- **Choi Overlap Identity (`main.tex:670`)**: `⟨U | V⟩ = 2^{-|V|} Tr(U† V)`. -/
theorem inner_choiState_eq_trace (U W : Matrix (V → Bool) (V → Bool) ℂ) :
    inner ℂ (choiState U) (choiState W) =
      (Uᴴ * W).trace / ((2 : ℂ) ^ Fintype.card V) := by
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    simp [Fintype.card_bool]
  have hpos : (0 : ℝ) ≤ (Fintype.card (V → Bool) : ℝ) := by positivity
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hterm : ∀ x y : V → Bool,
      inner ℂ ((choiState U).ofLp (x, y)) ((choiState W).ofLp (x, y)) =
        (star (U y x) * W y x) / ((2 : ℂ) ^ Fintype.card V) := fun x y ↦ by
    rw [choiState_apply, choiState_apply, RCLike.inner_apply, ← Complex.star_def, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) =
        (((2 : ℂ) ^ Fintype.card V)⁻¹) := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hpos, hcard]
      push_cast
      rfl
    calc
      W y x * (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (U y x))
          = (star (U y x) * W y x) *
              ((((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ)) := by
            rw [Complex.star_def]; ring
      _ = (star (U y x) * W y x) / ((2 : ℂ) ^ Fintype.card V) := by
            rw [hsq, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1

/-- For any unitary matrix `U`, its Choi state `|U⟩` has unit `L²` norm. -/
theorem norm_choiState {U : Matrix (V → Bool) (V → Bool) ℂ}
    (hU : U ∈ unitaryGroup (V → Bool) ℂ) :
    ‖choiState U‖ = 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hinner := inner_choiState_eq_trace U U
  rw [hUU, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool] at hinner
  have h2ne : ((2 : ℂ) ^ Fintype.card V) ≠ 0 := by positivity
  have h1 : inner ℂ (choiState U) (choiState U) = 1 := by
    rw [hinner]
    push_cast
    exact div_self h2ne
  have hsq : ‖choiState U‖ ^ 2 = 1 := by
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (choiState U)
    rw [h1] at h2
    simpa using h2.symm
  nlinarith [norm_nonneg (choiState U)]

/-- Canonical bipartition of the doubled `2n`-qubit Hilbert space separating both input and
output registers on `S` from those on `Sᶜ` (`main.tex:647`). -/
def splitChoiEquiv (S : Finset V) :
    ((V → Bool) × (V → Bool)) ≃
      (({i // i ∈ S} → Bool) × ({i // i ∈ S} → Bool)) ×
        (({j // j ∉ S} → Bool) × ({j // j ∉ S} → Bool)) where
  toFun p :=
    (((splitBitsEquiv S p.1).1, (splitBitsEquiv S p.2).1),
     ((splitBitsEquiv S p.1).2, (splitBitsEquiv S p.2).2))
  invFun q :=
    ((splitBitsEquiv S).symm (q.1.1, q.2.1),
     (splitBitsEquiv S).symm (q.1.2, q.2.2))
  left_inv p := by ext <;> simp
  right_inv q := by
    rcases q with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp

/-- The Choi state `|U⟩` reindexed across the doubled-register cut `(S, Sᶜ)`. -/
noncomputable def bipartiteChoiVec (S : Finset V) (U : Matrix (V → Bool) (V → Bool) ℂ) :
    EuclideanSpace ℂ
      ((({i // i ∈ S} → Bool) × ({i // i ∈ S} → Bool)) ×
        (({j // j ∉ S} → Bool) × ({j // j ∉ S} → Bool))) :=
  WithLp.toLp 2 fun q ↦ (choiState U).ofLp ((splitChoiEquiv S).symm q)

/-- Entry evaluation of `bipartiteChoiVec S U`. -/
theorem bipartiteChoiVec_apply (S : Finset V) (U : Matrix (V → Bool) (V → Bool) ℂ)
    (q : (({i // i ∈ S} → Bool) × ({i // i ∈ S} → Bool)) ×
      (({j // j ∉ S} → Bool) × ({j // j ∉ S} → Bool))) :
    (bipartiteChoiVec S U).ofLp q = (choiState U).ofLp ((splitChoiEquiv S).symm q) := by
  rfl

/-- `bipartiteChoiVec` preserves the `L²` norm. -/
theorem norm_bipartiteChoiVec (S : Finset V) (U : Matrix (V → Bool) (V → Bool) ℂ) :
    ‖bipartiteChoiVec S U‖ = ‖choiState U‖ := by
  have hsq : ‖bipartiteChoiVec S U‖ ^ 2 = ‖choiState U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (splitChoiEquiv S).symm _ _ (fun _ ↦ rfl)
  nlinarith [norm_nonneg (bipartiteChoiVec S U), norm_nonneg (choiState U)]

/-- Helper: cardinality identity `|V → Bool| = |S → Bool| * |Sᶜ → Bool|`. -/
private theorem card_bits_eq_mul (S : Finset V) :
    Fintype.card (V → Bool) =
      Fintype.card ({i // i ∈ S} → Bool) * Fintype.card ({j // j ∉ S} → Bool) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (splitBitsEquiv S)

/-- **Choi Factorization Identity (`main.tex:650`)**: For any operators `A` on `S` and `B` on `Sᶜ`,
the Choi state of `A ⊗ B` factorizes as `|A⟩ ⊗ |B⟩` across the doubled-register cut. -/
theorem bipartiteChoiVec_prodUnitary (S : Finset V)
    (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ) :
    bipartiteChoiVec S (prodUnitary S A B) =
      Cslib.Quantum.prodState (choiState A) (choiState B) := by
  ext ⟨⟨xS, yS⟩, ⟨xT, yT⟩⟩
  rw [bipartiteChoiVec_apply, Cslib.Quantum.prodState_apply]
  change (choiState (prodUnitary S A B)).ofLp
      ((splitBitsEquiv S).symm (xS, xT), (splitBitsEquiv S).symm (yS, yT)) = _
  rw [choiState_apply, choiState_apply, choiState_apply, prodUnitary_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsqrt : Real.sqrt (Fintype.card (V → Bool)) =
      Real.sqrt (Fintype.card ({i // i ∈ S} → Bool)) *
        Real.sqrt (Fintype.card ({j // j ∉ S} → Bool)) := by
    rw [card_bits_eq_mul S, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  rw [hsqrt, mul_inv]
  push_cast
  ring

/-- Quantum mutual information `I_Choi(S:T)` of the Choi state `|U⟩` across `(S, Sᶜ)`
(`main.tex:653`). -/
noncomputable def choiMutualInfo (S : Finset V) (U : Matrix (V → Bool) (V → Bool) ℂ) : ℝ :=
  bipartiteMutualInfo (Cslib.Quantum.pureState (bipartiteChoiVec S U))

/-- Entrywise multiplication of `prodUnitary` factors. -/
private theorem prodUnitary_mul (S : Finset V)
    (A₁ A₂ : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B₁ B₂ : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ) :
    prodUnitary S A₁ B₁ * prodUnitary S A₂ B₂ = prodUnitary S (A₁ * A₂) (B₁ * B₂) := by
  ext y z
  rw [Matrix.mul_apply, prodUnitary_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Fintype.sum_equiv (splitBitsEquiv S).symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [prodUnitary_apply, Equiv.apply_symm_apply]
  ring

omit [Fintype V] in
/-- Conjugate transpose of `prodUnitary`. -/
private theorem prodUnitary_conjTranspose (S : Finset V)
    (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ) :
    (prodUnitary S A B)ᴴ = prodUnitary S Aᴴ Bᴴ := by
  ext y z
  simp [conjTranspose_apply, prodUnitary_apply, star_mul, mul_comm]

/-- `prodUnitary S 1 1 = 1`. -/
private theorem prodUnitary_one_one (S : Finset V) :
    prodUnitary S (1 : Matrix ({i // i ∈ S} → Bool) _ ℂ)
      (1 : Matrix ({j // j ∉ S} → Bool) _ ℂ) = 1 := by
  ext y z
  rw [prodUnitary_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  have hiff : (y = z) ↔
      ((splitBitsEquiv S y).1 = (splitBitsEquiv S z).1 ∧
        (splitBitsEquiv S y).2 = (splitBitsEquiv S z).2) := by
    rw [← Prod.ext_iff, (splitBitsEquiv S).injective.eq_iff]
  by_cases h1 : (splitBitsEquiv S y).1 = (splitBitsEquiv S z).1 <;>
    by_cases h2 : (splitBitsEquiv S y).2 = (splitBitsEquiv S z).2 <;>
    simp [hiff, h1, h2]

/-- Reshaping a doubled-register vector on `α × α` into an `α × α` matrix with Choi scaling. -/
private noncomputable def unchoiMatrix {α : Type*} [Fintype α]
    (φ : EuclideanSpace ℂ (α × α)) : Matrix α α ℂ :=
  Matrix.of fun y x ↦ ((Real.sqrt (Fintype.card α) : ℝ) : ℂ) * φ.ofLp (x, y)

/-- `choiState (unchoiMatrix φ) = φ` for any `V`-qubit Choi vector `φ`. -/
private theorem choiState_unchoiMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (φ : EuclideanSpace ℂ ((α → Bool) × (α → Bool))) :
    choiState (unchoiMatrix φ) = φ := by
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card (α → Bool)) := by
    apply Real.sqrt_pos.mpr
    have : 0 < Fintype.card (α → Bool) := Fintype.card_pos
    exact_mod_cast this
  ext ⟨x, y⟩
  rw [choiState_apply]
  simp only [unchoiMatrix, Matrix.of_apply]
  rw [mul_comm (((Real.sqrt (Fintype.card (α → Bool))) : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one, mul_one]

/-- Helper: trace of `(unchoiMatrix φ)ᴴ * unchoiMatrix φ` equals `|α| * ‖φ‖²`. -/
private theorem trace_unchoiMatrix_conjTranspose_mul {α : Type*} [Fintype α]
    (φ : EuclideanSpace ℂ (α × α)) :
    ((unchoiMatrix φ)ᴴ * unchoiMatrix φ).trace =
      (Fintype.card α : ℂ) * ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
  have hnonneg : (0 : ℝ) ≤ (Fintype.card α : ℝ) := by positivity
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [conjTranspose_apply, unchoiMatrix, Matrix.of_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hsq : (((Real.sqrt (Fintype.card α) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)) = (Fintype.card α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg, Complex.ofReal_natCast]
  have hnorm : starRingEnd ℂ (φ.ofLp (x, y)) * φ.ofLp (x, y) = ((‖φ.ofLp (x, y)‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  calc
    starRingEnd ℂ (φ.ofLp (x, y)) * (Real.sqrt (Fintype.card α) : ℝ) *
        ((Real.sqrt (Fintype.card α) : ℝ) * φ.ofLp (x, y))
        = (((Real.sqrt (Fintype.card α) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)) *
            (starRingEnd ℂ (φ.ofLp (x, y)) * φ.ofLp (x, y)) := by ring
    _ = (Fintype.card α : ℂ) * ((‖φ.ofLp (x, y)‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]

/-- **Exact Unitary Factorization Criterion (`main.tex:648-651`)**: For a unitary `U` on `V`
qubits, `I_Choi(S:T) = 0` if and only if `U` factorizes as a tensor product `A_S ⊗ B_T` of
unitaries on `S` and `Sᶜ`. -/
theorem choiMutualInfo_eq_zero_iff_exists_prodUnitary (S : Finset V)
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ unitaryGroup (V → Bool) ℂ) :
    choiMutualInfo S U = 0 ↔
      ∃ (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
        (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ),
        A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ ∧
        B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ ∧
        U = prodUnitary S A B := by
  have hnorm : ‖bipartiteChoiVec S U‖ = 1 := by
    rw [norm_bipartiteChoiVec, norm_choiState hU]
  rw [choiMutualInfo, bipartiteMutualInfo_eq_zero_iff_exists_prodState _ hnorm]
  constructor
  · rintro ⟨φS, φT, hφS, hφT, hprod⟩
    let XS := unchoiMatrix φS
    let XT := unchoiMatrix φT
    have hU_eq : U = prodUnitary S XS XT := by
      have hchoi : bipartiteChoiVec S U = bipartiteChoiVec S (prodUnitary S XS XT) := by
        rw [hprod, bipartiteChoiVec_prodUnitary, choiState_unchoiMatrix, choiState_unchoiMatrix]
      have hpos : (0 : ℝ) < Real.sqrt (Fintype.card (V → Bool)) := by
        apply Real.sqrt_pos.mpr
        have : 0 < Fintype.card (V → Bool) := Fintype.card_pos
        exact_mod_cast this
      ext y x
      have h := congrFun (congrArg WithLp.ofLp hchoi) (splitChoiEquiv S (x, y))
      rw [bipartiteChoiVec_apply, bipartiteChoiVec_apply, Equiv.symm_apply_apply,
        choiState_apply, choiState_apply] at h
      have hne : (((Real.sqrt (Fintype.card (V → Bool)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hpos))
      exact mul_right_cancel₀ hne h
    have hUU : prodUnitary S (XSᴴ * XS) (XTᴴ * XT) = 1 := by
      have h1 : Uᴴ * U = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
      rw [hU_eq, prodUnitary_conjTranspose, prodUnitary_mul] at h1
      exact h1
    let a0 : {i // i ∈ S} → Bool := fun _ ↦ false
    let b0 : {j // j ∉ S} → Bool := fun _ ↦ false
    have hEntry : ∀ a a' b b',
        (XSᴴ * XS) a a' * (XTᴴ * XT) b b' =
          (if a = a' then (1 : ℂ) else 0) * (if b = b' then (1 : ℂ) else 0) := by
      intro a a' b b'
      have h := congrFun (congrFun hUU ((splitBitsEquiv S).symm (a, b)))
        ((splitBitsEquiv S).symm (a', b'))
      rw [prodUnitary_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply] at h
      have hiff : (splitBitsEquiv S).symm (a, b) = (splitBitsEquiv S).symm (a', b') ↔
          a = a' ∧ b = b' := by
        rw [(splitBitsEquiv S).symm.injective.eq_iff, Prod.mk.injEq]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simpa [hiff, ha, hb] using h
    have hdiag0 : (XSᴴ * XS) a0 a0 * (XTᴴ * XT) b0 b0 = 1 := by
      simpa using hEntry a0 a0 b0 b0
    have hcT_ne : (XTᴴ * XT) b0 b0 ≠ 0 := right_ne_zero_of_mul_eq_one hdiag0
    have hXS_smul : XSᴴ * XS = ((XTᴴ * XT) b0 b0)⁻¹ • (1 : Matrix _ _ ℂ) := by
      ext a a'
      have h := hEntry a a' b0 b0
      simp only [↓reduceIte, mul_one] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      calc
        (XSᴴ * XS) a a' = ((XSᴴ * XS) a a' * (XTᴴ * XT) b0 b0) * ((XTᴴ * XT) b0 b0)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hcT_ne, mul_one]
        _ = ((XTᴴ * XT) b0 b0)⁻¹ * if a = a' then 1 else 0 := by rw [h, mul_comm]
    have hcT_eq : (XTᴴ * XT) b0 b0 = 1 := by
      have htr1 : (XSᴴ * XS).trace = (Fintype.card ({i // i ∈ S} → Bool) : ℂ) := by
        simpa [XS, hφS] using trace_unchoiMatrix_conjTranspose_mul φS
      have htr2 : (XSᴴ * XS).trace =
          ((XTᴴ * XT) b0 b0)⁻¹ * (Fintype.card ({i // i ∈ S} → Bool) : ℂ) := by
        rw [hXS_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hcard_ne : (Fintype.card ({i // i ∈ S} → Bool) : ℂ) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hinv : ((XTᴴ * XT) b0 b0)⁻¹ = 1 := by
        have h : ((XTᴴ * XT) b0 b0)⁻¹ * (Fintype.card ({i // i ∈ S} → Bool) : ℂ) =
            1 * (Fintype.card ({i // i ∈ S} → Bool) : ℂ) := by
          rw [one_mul, ← htr2, htr1]
        exact mul_right_cancel₀ hcard_ne h
      calc
        (XTᴴ * XT) b0 b0 = (((XTᴴ * XT) b0 b0)⁻¹)⁻¹ := (inv_inv _).symm
        _ = 1 := by rw [hinv, inv_one]
    have hXS_unit : XS ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hXS_smul, hcT_eq, inv_one, one_smul]
    have hXT_unit : XT ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext b b'
      have ha0 : (XSᴴ * XS) a0 a0 = 1 := by
        rw [hXS_smul, hcT_eq, inv_one, one_smul, Matrix.one_apply_eq]
      have h := hEntry a0 a0 b b'
      simpa [ha0, Matrix.one_apply] using h
    exact ⟨XS, XT, hXS_unit, hXT_unit, hU_eq⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ⟨choiState A, choiState B, norm_choiState hA, norm_choiState hB,
      bipartiteChoiVec_prodUnitary S A B⟩

end ChoiState

section FrobeniusAndPolar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Re Tr(Mᴴ M) = ∑ i, j, ‖M i j‖²`. -/
theorem re_trace_conjTranspose_mul_self {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    (Mᴴ * M).trace.re = ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  have h1 : (∑ j : α, ((Mᴴ * M).diag j).re) = ∑ j : α, ∑ i : α, ‖M i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [conjTranspose_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, Finset.sum_comm]

/-- **Operator-Norm to Frobenius-Norm Bound (`main.tex:676`)**: `‖M‖_∞ ≤ ‖M‖_F`. -/
theorem opNorm_le_frobenius {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ Real.sqrt ((Mᴴ * M).trace.re) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have htr_nonneg : 0 ≤ (Mᴴ * M).trace.re := by
    rw [re_trace_conjTranspose_mul_self]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤
      (Real.sqrt ((Mᴴ * M).trace.re) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt htr_nonneg, re_trace_conjTranspose_mul_self,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (Matrix.toEuclideanCLM (𝕜 := ℂ) M v).ofLp i = ∑ j : α, M i j * v.ofLp j := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [hrow]
    have htri : ‖∑ j : α, M i j * v.ofLp j‖ ≤ ∑ j : α, ‖M i j‖ * ‖v.ofLp j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq (norm_mul _ _))
    have hcs : (∑ j : α, ‖M i j‖ * ‖v.ofLp j‖) ^ 2 ≤
        (∑ j : α, ‖M i j‖ ^ 2) * ∑ j : α, ‖v.ofLp j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖v.ofLp j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1

/-- Frobenius distance squared equals `2^|V|` times the squared Choi distance. -/
theorem frobenius_sq_eq_card_mul_norm_choiState_sub_sq
    (U X : Matrix (V → Bool) (V → Bool) ℂ) :
    ((U - X)ᴴ * (U - X)).trace.re =
      (2 : ℝ) ^ Fintype.card V * ‖choiState U - choiState X‖ ^ 2 := by
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    simp [Fintype.card_bool]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  rw [re_trace_conjTranspose_mul_self, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ‖U y x - X y x‖ ^ 2 =
    (2 : ℝ) ^ Fintype.card V * ‖(choiState U).ofLp (x, y) - (choiState X).ofLp (x, y)‖ ^ 2
  rw [choiState_apply, choiState_apply, ← sub_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), hcard]
  field_simp [ne_of_gt hpos]

/-- Helper: flattening an `α × α` matrix to a vector in `EuclideanSpace ℂ (α × α)` so its `L²`
norm equals the Frobenius norm. -/
private def frobVec {α : Type*} (M : Matrix α α ℂ) : EuclideanSpace ℂ (α × α) :=
  WithLp.toLp 2 fun p ↦ M p.1 p.2

private theorem norm_frobVec_eq {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    ‖frobVec M‖ = Real.sqrt ((Mᴴ * M).trace.re) := by
  have hsq : ‖frobVec M‖ ^ 2 = (Mᴴ * M).trace.re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, re_trace_conjTranspose_mul_self]
    rfl
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Helper: for any unitary `W` and positive semidefinite `P`, `Re Tr(Wᴴ P) ≤ Re Tr(P)`. -/
private theorem re_trace_unitary_conjTranspose_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {W P : Matrix α α ℂ} (hW : W ∈ unitaryGroup α ℂ) (hP : P.PosSemidef) :
    (Wᴴ * P).trace.re ≤ P.trace.re := by
  have hWW : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW
  have hnonneg : 0 ≤ (((1 - W)ᴴ * (1 - W)) * P).trace.re :=
    (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_conjTranspose_mul_self (1 - W)).trace_mul_nonneg hP)).1
  have hexp : (1 - W)ᴴ * (1 - W) = (2 : ℂ) • (1 : Matrix α α ℂ) - W - Wᴴ := by
    simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hWW, two_smul]
    abel
  rw [hexp, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.sub_re,
    smul_eq_mul, Complex.mul_re] at hnonneg
  have hsym : (Wᴴ * P).trace.re = (W * P).trace.re :=
    hP.isHermitian.re_trace_conjTranspose_mul W
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hnonneg
  linarith

/-- Helper: Frobenius expansion `Re Tr((X - U)ᴴ(X - U)) = Tr(Xᴴ X) + Tr(Uᴴ U) - 2 Re Tr(Uᴴ X)`. -/
private theorem frobenius_sub_sq {α : Type*} [Fintype α] (X U : Matrix α α ℂ) :
    ((X - U)ᴴ * (X - U)).trace.re =
      (Xᴴ * X).trace.re + (Uᴴ * U).trace.re - 2 * (Uᴴ * X).trace.re := by
  have hexp : (X - U)ᴴ * (X - U) = Xᴴ * X - Xᴴ * U - Uᴴ * X + Uᴴ * U := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hconj : (Xᴴ * U).trace.re = (Uᴴ * X).trace.re := by
    have h := congrArg Complex.re (Matrix.trace_conjTranspose (Uᴴ * X))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    simpa [Complex.star_def] using h
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.sub_re, hconj]
  ring

/-- **Polar-Factor Product Unitary Projection**: For any unitary `U` and any tensor-product
operator `X_S ⊗ X_T`, the polar-factor product unitary `V = A_S ⊗ B_T` satisfies
`‖U - V‖_F ≤ 2 ‖U - X_S ⊗ X_T‖_F`. -/
theorem exists_prodUnitary_frobenius_le_two_mul (S : Finset V)
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ unitaryGroup (V → Bool) ℂ)
    (XS : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
    (XT : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ) :
    ∃ (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
      (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ),
      A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ ∧
      B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ ∧
      Real.sqrt (((U - prodUnitary S A B)ᴴ * (U - prodUnitary S A B)).trace.re) ≤
        2 * Real.sqrt (((U - prodUnitary S XS XT)ᴴ * (U - prodUnitary S XS XT)).trace.re) := by
  obtain ⟨A, hA, hAP⟩ := Matrix.exists_unitary_polar XS
  obtain ⟨B, hB, hBP⟩ := Matrix.exists_unitary_polar XT
  let PS := CFC.sqrt (XSᴴ * XS)
  let PT := CFC.sqrt (XTᴴ * XT)
  have hPS : PS.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (XSᴴ * XS))
  have hPT : PT.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (XTᴴ * XT))
  let Vm := prodUnitary S A B
  let P := prodUnitary S PS PT
  let X := prodUnitary S XS XT
  have hV : Vm ∈ unitaryGroup (V → Bool) ℂ := prodUnitary_mem_unitaryGroup S hA hB
  have hVP : Vm * P = X := by
    rw [prodUnitary_mul, hAP, hBP]
  have hP : P.PosSemidef := by
    have hkr : (PS ⊗ₖ PT).PosSemidef := hPS.kronecker hPT
    have hsub : (PS ⊗ₖ PT).submatrix (splitBitsEquiv S) (splitBitsEquiv S) = P := by
      ext y z
      simp [P, prodUnitary_apply, Matrix.kroneckerMap_apply]
    rw [← hsub]
    exact hkr.submatrix (splitBitsEquiv S)
  have hVV : Vmᴴ * Vm = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hV
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  let W := Vmᴴ * U
  have hW : W ∈ unitaryGroup (V → Bool) ℂ := by
    have hV' : Vmᴴ ∈ unitaryGroup (V → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hV
    exact Submonoid.mul_mem _ hV' hU
  have htr_le : (Uᴴ * X).trace.re ≤ (Vmᴴ * X).trace.re := by
    have h1 : Vmᴴ * X = P := by
      rw [← hVP, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have h2 : Uᴴ * X = Wᴴ * P := by
      rw [← hVP, ← Matrix.mul_assoc]
      congr 1
      simp [W, Matrix.conjTranspose_mul]
    rw [h1, h2]
    exact re_trace_unitary_conjTranspose_mul_le hW hP
  have hXV_le_XU : ((X - Vm)ᴴ * (X - Vm)).trace.re ≤ ((X - U)ᴴ * (X - U)).trace.re := by
    rw [frobenius_sub_sq X Vm, frobenius_sub_sq X U, hVV, hUU]
    linarith
  have hXV_le : ‖frobVec (X - Vm)‖ ≤ ‖frobVec (U - X)‖ := by
    rw [norm_frobVec_eq, norm_frobVec_eq]
    have hsym : ((U - X)ᴴ * (U - X)).trace.re = ((X - U)ᴴ * (X - U)).trace.re := by
      have : U - X = -(X - U) := by abel
      rw [this, conjTranspose_neg, neg_mul_neg]
    rw [hsym]
    exact Real.sqrt_le_sqrt hXV_le_XU
  have htri : ‖frobVec (U - Vm)‖ ≤ 2 * ‖frobVec (U - X)‖ := by
    have hsplit : frobVec (U - Vm) = frobVec (U - X) + frobVec (X - Vm) := by
      ext ⟨i, j⟩
      simp [frobVec, sub_add_sub_cancel]
    calc
      ‖frobVec (U - Vm)‖ = ‖frobVec (U - X) + frobVec (X - Vm)‖ := by rw [hsplit]
      _ ≤ ‖frobVec (U - X)‖ + ‖frobVec (X - Vm)‖ := norm_add_le _ _
      _ ≤ 2 * ‖frobVec (U - X)‖ := by linarith
  rw [norm_frobVec_eq, norm_frobVec_eq] at htri
  exact ⟨A, B, hA, hB, htri⟩

end FrobeniusAndPolar

section BinaryEntropyBounds

/-- Binary Shannon entropy `h₂(p) = (-p log p - (1 - p) log (1 - p)) / log 2` in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- For any density matrix `ρ` and any eigenvalue index `k0`, `h₂(λ_{k0}) ≤ S(ρ)`. -/
theorem binaryEntropy_le_vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (k0 : α) :
    binaryEntropy (hρ.posSemidef.isHermitian.eigenvalues k0) ≤
      Cslib.Quantum.vonNeumannEntropy ρ := by
  let hH := hρ.posSemidef.isHermitian
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum1 : ∑ k : α, hH.eigenvalues k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hrest_sum : ∑ k ∈ Finset.univ.erase k0, hH.eigenvalues k = 1 - hH.eigenvalues k0 := by
    have h := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k0)
    linarith
  have hrest_le :
      Real.negMulLog (1 - hH.eigenvalues k0) ≤
        ∑ k ∈ Finset.univ.erase k0, Real.negMulLog (hH.eigenvalues k) := by
    calc
      Real.negMulLog (1 - hH.eigenvalues k0)
          = (∑ k ∈ Finset.univ.erase k0, hH.eigenvalues k) *
              (-Real.log (1 - hH.eigenvalues k0)) := by
            rw [hrest_sum, Real.negMulLog]; ring
      _ = ∑ k ∈ Finset.univ.erase k0,
            hH.eigenvalues k * (-Real.log (1 - hH.eigenvalues k0)) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.univ.erase k0, Real.negMulLog (hH.eigenvalues k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hp0 : 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg k
            by_cases hpk : hH.eigenvalues k = 0
            · simp [hpk]
            · have hp_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne hp0 (Ne.symm hpk)
              have hp_le : hH.eigenvalues k ≤ 1 - hH.eigenvalues k0 := by
                rw [← hrest_sum]
                exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) hk
              have hlog : Real.log (hH.eigenvalues k) ≤ Real.log (1 - hH.eigenvalues k0) :=
                Real.log_le_log hp_pos hp_le
              rw [Real.negMulLog]
              nlinarith
  rw [binaryEntropy, Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues hH,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ Real.negMulLog (hH.eigenvalues k))
      (Finset.mem_univ k0)]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)

/-- If a density matrix has `S(ρ) < 1` bit, then its maximum eigenvalue strictly exceeds `1/2`. -/
theorem half_lt_max_eigenvalue_of_vonNeumannEntropy_lt_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {ρ : Matrix α α ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hS : Cslib.Quantum.vonNeumannEntropy ρ < 1) :
    ∃ k0 : α,
      (∀ k : α, hρ.posSemidef.isHermitian.eigenvalues k ≤
        hρ.posSemidef.isHermitian.eigenvalues k0) ∧
      1 / 2 < hρ.posSemidef.isHermitian.eigenvalues k0 := by
  let hH := hρ.posSemidef.isHermitian
  obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨k0, fun k ↦ hk0_max k (Finset.mem_univ k), ?_⟩
  by_contra hle
  push Not at hle
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum1 : ∑ k : α, hH.eigenvalues k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hlb : Real.log 2 ≤ ∑ k : α, Real.negMulLog (hH.eigenvalues k) := by
    calc
      Real.log 2 = (∑ k : α, hH.eigenvalues k) * Real.log 2 := by rw [hsum1, one_mul]
      _ = ∑ k : α, hH.eigenvalues k * Real.log 2 := by rw [Finset.sum_mul]
      _ ≤ ∑ k : α, Real.negMulLog (hH.eigenvalues k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hp0 : 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg k
            by_cases hpk : hH.eigenvalues k = 0
            · simp [hpk]
            · have hp_pos : 0 < hH.eigenvalues k := lt_of_le_of_ne hp0 (Ne.symm hpk)
              have hp_le : hH.eigenvalues k ≤ 1 / 2 := (hk0_max k (Finset.mem_univ k)).trans hle
              have hlog : Real.log (hH.eigenvalues k) ≤ -Real.log 2 := by
                have h1 := Real.log_le_log hp_pos hp_le
                have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
                linarith
              rw [Real.negMulLog]
              nlinarith
  have hge1 : 1 ≤ Cslib.Quantum.vonNeumannEntropy ρ := by
    rw [Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues hH, one_le_div hlog2_pos]
    exact hlb
  linarith

/-- Helper: `log (4 * x) = 2 * log 2 + log x` for `x > 0`, giving
`-x log x ≥ x * (2 * log 2 + 1 - 4 * x)`. -/
private theorem negMulLog_ge_quad {x : ℝ} (hx : 0 < x) :
    x * (2 * Real.log 2 + 1 - 4 * x) ≤ Real.negMulLog x := by
  have hlog : Real.log (4 * x) ≤ 4 * x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  rw [Real.negMulLog]
  nlinarith

/-- Helper: if `1/2 < p ≤ 1` and `binaryEntropy p ≤ 3/4`, then `78 / 100 ≤ p`. -/
private theorem ge_78_100_of_binaryEntropy_le_three_fourths {p : ℝ}
    (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1) (hh : binaryEntropy p ≤ 3 / 4) :
    (78 / 100 : ℝ) ≤ p := by
  by_contra hlt
  push Not at hlt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h1mp : 0 < 1 - p := by linarith
  have hp_pos : 0 < p := by linarith
  have hhh : Real.negMulLog p + Real.negMulLog (1 - p) ≤ (3 / 4) * Real.log 2 := by
    rw [binaryEntropy, div_le_iff₀ hlog2_pos] at hh
    exact hh
  by_cases hp7 : p ≤ 7 / 10
  · have hlogp : Real.log (2 * p) ≤ 2 * p - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hlogq : Real.log (2 * (1 - p)) ≤ 2 * (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul (by norm_num) (ne_of_gt hp_pos)] at hlogp
    rw [Real.log_mul (by norm_num) (ne_of_gt h1mp)] at hlogq
    have hp_term : p * (Real.log 2 + 1 - 2 * p) ≤ Real.negMulLog p := by
      rw [Real.negMulLog]; nlinarith
    have hq_term : (1 - p) * (Real.log 2 + 1 - 2 * (1 - p)) ≤ Real.negMulLog (1 - p) := by
      rw [Real.negMulLog]; nlinarith
    nlinarith [sq_nonneg (2 * p - 1)]
  · push Not at hp7
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_lt : Real.sqrt 2 < 14143 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlog_s2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
      rw [Real.log_sqrt (by norm_num)]
    have hlogp : Real.log (Real.sqrt 2 * p) ≤ Real.sqrt 2 * p - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul (ne_of_gt hs2_pos) (ne_of_gt hp_pos), hlog_s2] at hlogp
    have hp_term : p * (Real.log 2 / 2 + 1 - Real.sqrt 2 * p) ≤ Real.negMulLog p := by
      rw [Real.negMulLog]; nlinarith
    have hq_term : (1 - p) * (2 * Real.log 2 + 1 - 4 * (1 - p)) ≤ Real.negMulLog (1 - p) :=
      negMulLog_ge_quad h1mp
    -- Combine: `(5/4 - 3/2 * p) * log 2 + 1 - √2 * p² - 4 * (1 - p)² ≤ 0`.
    -- On `(7/10, 78/100)`, `5/4 - 3/2 * p > 0`, and the concave quadratic in `p` is positive
    -- at both endpoints (`7/10` and `78/100`).
    have hquad_pos : 0 < (5 / 4 - 3 / 2 * p) * (0.6931471803 : ℝ) +
        1 - (14143 / 10000 : ℝ) * p ^ 2 - 4 * (1 - p) ^ 2 := by
      have hprod : 0 ≤ (p - 7 / 10) * (78 / 100 - p) := by nlinarith
      nlinarith
    have hcoeff : 0 < 5 / 4 - 3 / 2 * p := by linarith
    have hs2_sq : Real.sqrt 2 * p ^ 2 ≤ (14143 / 10000 : ℝ) * p ^ 2 := by
      nlinarith [sq_nonneg p]
    nlinarith

/-- **Key Elementary Inequality for Theorem 4.2**: For `p ∈ (1/2, 1]` with `h₂(p) ≤ 3/4`,
`4 (1 - √p) ≤ 1 - √(1 - h₂(p))`. -/
theorem four_mul_one_sub_sqrt_le_one_sub_sqrt_one_sub_binaryEntropy {p : ℝ}
    (hp_lo : 1 / 2 < p) (hp_hi : p ≤ 1) (hh : binaryEntropy p ≤ 3 / 4) :
    4 * (1 - Real.sqrt p) ≤ 1 - Real.sqrt (1 - binaryEntropy p) := by
  by_cases hp1 : p = 1
  · subst hp1
    simp [binaryEntropy]
  have hp_lt1 : p < 1 := lt_of_le_of_ne hp_hi hp1
  have hp_78 : (78 / 100 : ℝ) ≤ p := ge_78_100_of_binaryEntropy_le_three_fourths hp_lo hp_hi hh
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 6932 / 10000 := by
    have := Real.log_two_lt_d9
    linarith
  let t : ℝ := 1 - Real.sqrt p
  have ht_nonneg : 0 ≤ t := by
    have : Real.sqrt p ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hp_hi
    linarith
  have hsqrt_ge : (883 / 1000 : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have ht_le : t ≤ 117 / 1000 := by linarith
  have hp_eq : p = (1 - t) ^ 2 := by
    have : 1 - t = Real.sqrt p := by dsimp only [t]; ring
    rw [this, Real.sq_sqrt (by linarith)]
  have h1mp_eq : 1 - p = t * (2 - t) := by rw [hp_eq]; ring
  have hlogp : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hp_term : p * (1 - p) ≤ Real.negMulLog p := by
    rw [Real.negMulLog]; nlinarith
  have hq_term : (1 - p) * (2 * Real.log 2 + 1 - 4 * (1 - p)) ≤ Real.negMulLog (1 - p) :=
    negMulLog_ge_quad (by linarith)
  have hsum_lb : (1 - p) * (2 * Real.log 2 + 5 * p - 3) ≤
      Real.negMulLog p + Real.negMulLog (1 - p) := by
    nlinarith
  have hpoly_nonneg : 0 ≤ (2 - t) * (2 - 10 * t + 5 * t ^ 2) - Real.log 2 * (4 - 14 * t) := by
    have h414 : 0 < 4 - 14 * t := by linarith
    have hlog_step : Real.log 2 * (4 - 14 * t) ≤ (6932 / 10000 : ℝ) * (4 - 14 * t) := by
      nlinarith
    have hcube : 5 * t ^ 3 ≤ t ^ 2 := by
      have : t ^ 2 * (5 * t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)
      linarith
    have hquad : 0 ≤ (4 - 4 * (6932 / 10000 : ℝ)) -
        (22 - 14 * (6932 / 10000 : ℝ)) * t + 19 * t ^ 2 := by
      nlinarith [sq_nonneg (t - 117 / 1000)]
    nlinarith
  have hbound : 8 * t - 16 * t ^ 2 ≤ binaryEntropy p := by
    rw [binaryEntropy, le_div_iff₀ hlog2_pos]
    have halg : (1 - p) * (2 * Real.log 2 + 5 * p - 3) - (8 * t - 16 * t ^ 2) * Real.log 2 =
        t * ((2 - t) * (2 - 10 * t + 5 * t ^ 2) - Real.log 2 * (4 - 14 * t)) := by
      rw [h1mp_eq, hp_eq]; ring
    have hprod_nonneg :
        0 ≤ t * ((2 - t) * (2 - 10 * t + 5 * t ^ 2) - Real.log 2 * (4 - 14 * t)) :=
      mul_nonneg ht_nonneg hpoly_nonneg
    linarith
  have h1m4t_nonneg : 0 ≤ 1 - 4 * t := by linarith
  have hsqrt_le : Real.sqrt (1 - binaryEntropy p) ≤ 1 - 4 * t := by
    rw [Real.sqrt_le_left h1m4t_nonneg]
    nlinarith
  dsimp only [t] at hsqrt_le
  linarith

end BinaryEntropyBounds

section GlobalChoiTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Operator norm of any unitary matrix is at most `1`. -/
private theorem opNorm_le_one_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v]

/-- **Theorem 4.2 (Global Unitary Approximation from Choi State, `thm:choi-unitary`,
`main.tex:655-683`)**: Let `U` be a unitary on `V` qubits and `(S, Sᶜ)` a bipartition. If the
quantum mutual information of the Choi state `|U⟩` across the cut satisfies `I_Choi(S:T) ≤ ε`,
then there exist unitaries `A_S` on `S` and `B_T` on `Sᶜ` such that
`‖U - A_S ⊗ B_T‖_∞ ≤ 2^{(|V|+1)/2} √(1 - √(1 - ε/2))`. -/
theorem global_unitary_approximation_from_choi (S : Finset V)
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ unitaryGroup (V → Bool) ℂ) {ε : ℝ}
    (hMI : choiMutualInfo S U ≤ ε) :
    ∃ (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
      (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ),
      A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ ∧
      B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U - prodUnitary S A B)‖ ≤
        (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) *
          Real.sqrt (1 - Real.sqrt (1 - ε / 2)) := by
  have hRHS_nonneg : 0 ≤ (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) *
      Real.sqrt (1 - Real.sqrt (1 - ε / 2)) := by positivity
  -- Case 1a: `S = ∅` (trivial cut; `U` is already `1 ⊗ U`).
  by_cases hS_empty : S = ∅
  · let eT : (V → Bool) ≃ ({j // j ∉ S} → Bool) :=
      Equiv.arrowCongr
        { toFun := fun v ↦ ⟨v, by simp [hS_empty]⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
        (Equiv.refl Bool)
    let B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ := U.reindex eT eT
    have hB : B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ := by
      have hUU : Uᴴ * U = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext b b'
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [← Fintype.sum_equiv eT _ _ (fun _ ↦ rfl)]
      have hsum : (∑ x : V → Bool, Bᴴ b (eT x) * B (eT x) b') =
          (Uᴴ * U) (eT.symm b) (eT.symm b') := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [B, conjTranspose_apply]
      rw [hsum, hUU, Matrix.one_apply]
      exact if_congr eT.symm.injective.eq_iff rfl rfl
    have hprod_eq : prodUnitary S (1 : Matrix ({i // i ∈ S} → Bool) _ ℂ) B = U := by
      ext y z
      rw [prodUnitary_apply]
      have h1 : (splitBitsEquiv S y).1 = (splitBitsEquiv S z).1 := by
        ext ⟨i, hi⟩; simp [hS_empty] at hi
      have heT : ∀ w : V → Bool, eT.symm (splitBitsEquiv S w).2 = w := fun w ↦ by
        ext v; simp [eT, splitBitsEquiv_snd]
      rw [h1, Matrix.one_apply_eq, one_mul]
      change U (eT.symm (splitBitsEquiv S y).2) (eT.symm (splitBitsEquiv S z).2) = U y z
      rw [heT y, heT z]
    refine ⟨1, B, one_mem _, hB, ?_⟩
    rw [hprod_eq, sub_self, map_zero, norm_zero]
    exact hRHS_nonneg
  -- Case 1b: `Sᶜ = ∅` (trivial cut; `U` is already `U ⊗ 1`).
  by_cases hSc_empty : Sᶜ = ∅
  · have hmem : ∀ v : V, v ∈ S := fun v ↦ by
      by_contra hv
      have : v ∈ Sᶜ := Finset.mem_compl.mpr hv
      simp [hSc_empty] at this
    let eS : (V → Bool) ≃ ({i // i ∈ S} → Bool) :=
      Equiv.arrowCongr
        { toFun := fun v ↦ ⟨v, hmem v⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
        (Equiv.refl Bool)
    let A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ := U.reindex eS eS
    have hA : A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ := by
      have hUU : Uᴴ * U = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext a a'
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [← Fintype.sum_equiv eS _ _ (fun _ ↦ rfl)]
      have hsum : (∑ x : V → Bool, Aᴴ a (eS x) * A (eS x) a') =
          (Uᴴ * U) (eS.symm a) (eS.symm a') := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [A, conjTranspose_apply]
      rw [hsum, hUU, Matrix.one_apply]
      exact if_congr eS.symm.injective.eq_iff rfl rfl
    have hprod_eq : prodUnitary S A (1 : Matrix ({j // j ∉ S} → Bool) _ ℂ) = U := by
      ext y z
      rw [prodUnitary_apply]
      have h2 : (splitBitsEquiv S y).2 = (splitBitsEquiv S z).2 := by
        ext ⟨j, hj⟩; exact (hj (hmem j)).elim
      have heS : ∀ w : V → Bool, eS.symm (splitBitsEquiv S w).1 = w := fun w ↦ by
        ext v; simp [eS, splitBitsEquiv_fst]
      rw [h2, Matrix.one_apply_eq, mul_one]
      change U (eS.symm (splitBitsEquiv S y).1) (eS.symm (splitBitsEquiv S z).1) = U y z
      rw [heS y, heS z]
    refine ⟨A, 1, hA, one_mem _, ?_⟩
    rw [hprod_eq, sub_self, map_zero, norm_zero]
    exact hRHS_nonneg
  -- Now both `S` and `Sᶜ` are nonempty, hence `|V| ≥ 2`.
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hSc_ne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSc_empty
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have h2 : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc_ne
    have hsum := Finset.card_add_card_compl S
    omega
  -- Case 2: `ε ≥ 3 / 2`. Then `RHS ≥ 2 ≥ ‖U - 1‖_∞`.
  by_cases hε_big : 3 / 2 ≤ ε
  · refine ⟨1, 1, one_mem _, one_mem _, ?_⟩
    rw [prodUnitary_one_one, map_sub]
    have hnorm_le2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (V → Bool) (V → Bool) ℂ)‖ ≤ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := opNorm_le_one_of_mem_unitaryGroup hU
      have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (V → Bool) (V → Bool) ℂ)‖ ≤ 1 :=
        opNorm_le_one_of_mem_unitaryGroup (one_mem _)
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U -
            Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (V → Bool) (V → Bool) ℂ)‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ +
                ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (V → Bool) (V → Bool) ℂ)‖ :=
              norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hsqrt_le : Real.sqrt (1 - ε / 2) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hpow_ge : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (3 : ℝ) ≤ ((Fintype.card V + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ Fintype.card V + 1)
      linarith
    have htwo_eq : (2 : ℝ) = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (1 / 2) := by
      have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        have hadd : ((3 : ℝ) / 2) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
        rw [hadd, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h32, Real.sqrt_div (by norm_num), Real.sqrt_one, mul_assoc,
        mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), mul_one]
    have hRHS_ge2 : 2 ≤ (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) *
        Real.sqrt (1 - Real.sqrt (1 - ε / 2)) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (1 / 2) := htwo_eq
        _ ≤ (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) *
              Real.sqrt (1 - Real.sqrt (1 - ε / 2)) :=
            mul_le_mul hpow_ge (Real.sqrt_le_sqrt (by linarith))
              (Real.sqrt_nonneg _) (by positivity)
    exact hnorm_le2.trans hRHS_ge2
  -- Case 3: `ε < 3 / 2`. Use polar-factor Frobenius bound + binary entropy inequality.
  push Not at hε_big
  have hnormB : ‖bipartiteChoiVec S U‖ = 1 := by
    rw [norm_bipartiteChoiVec, norm_choiState hU]
  rw [choiMutualInfo, bipartiteMutualInfo_pureState _ hnormB] at hMI
  let ρS := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (bipartiteChoiVec S U))
  have hρS : Cslib.Quantum.IsDensityMatrix ρS :=
    isDensityMatrix_partialTraceRight (Cslib.Quantum.isDensityMatrix_pureState hnormB)
  have hS_le : Cslib.Quantum.vonNeumannEntropy ρS ≤ ε / 2 := by linarith
  have hS_lt1 : Cslib.Quantum.vonNeumannEntropy ρS < 1 := by linarith
  obtain ⟨k0, _, hlam_gt⟩ := half_lt_max_eigenvalue_of_vonNeumannEntropy_lt_one hρS hS_lt1
  let lam := hρS.posSemidef.isHermitian.eigenvalues k0
  have hlam_le1 : lam ≤ 1 := by
    have hsum1 : ∑ k, hρS.posSemidef.isHermitian.eigenvalues k = 1 := by
      have htr := hρS.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [hρS.trace_eq_one] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum] using hre.symm
    rw [← hsum1]
    exact Finset.single_le_sum (fun j _ ↦ hρS.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k0)
  have hh_le_S : binaryEntropy lam ≤ Cslib.Quantum.vonNeumannEntropy ρS :=
    binaryEntropy_le_vonNeumannEntropy hρS k0
  have hh_le_34 : binaryEntropy lam ≤ 3 / 4 := by linarith
  have hkey : 4 * (1 - Real.sqrt lam) ≤ 1 - Real.sqrt (1 - binaryEntropy lam) :=
    four_mul_one_sub_sqrt_le_one_sub_sqrt_one_sub_binaryEntropy hlam_gt hlam_le1 hh_le_34
  have hkey_eps : 4 * (1 - Real.sqrt lam) ≤ 1 - Real.sqrt (1 - ε / 2) := by
    have h1 : Real.sqrt (1 - ε / 2) ≤ Real.sqrt (1 - binaryEntropy lam) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  obtain ⟨φS, φT, _, _, _, _, hdist⟩ :=
    exists_prodState_inner_eq_sqrt_eigenvalue (bipartiteChoiVec S U) hnormB k0
  let XS := unchoiMatrix φS
  let XT := unchoiMatrix φT
  have hchoi_dist : ‖choiState U - choiState (prodUnitary S XS XT)‖ ^ 2 =
      2 * (1 - Real.sqrt lam) := by
    have h1 : ‖choiState U - choiState (prodUnitary S XS XT)‖ ^ 2 =
        ‖bipartiteChoiVec S U - Cslib.Quantum.prodState φS φT‖ ^ 2 := by
      rw [← choiState_unchoiMatrix φS, ← choiState_unchoiMatrix φT,
        ← bipartiteChoiVec_prodUnitary S XS XT]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_equiv (splitChoiEquiv S).symm _ _ fun q ↦ by
        simp [bipartiteChoiVec_apply]).symm
    rw [h1, hdist]
  obtain ⟨A, B, hA, hB, hfrob⟩ := exists_prodUnitary_frobenius_le_two_mul S hU XS XT
  refine ⟨A, B, hA, hB, ?_⟩
  have hop := opNorm_le_frobenius (U - prodUnitary S A B)
  refine hop.trans (hfrob.trans ?_)
  rw [frobenius_sq_eq_card_mul_norm_choiState_sub_sq, hchoi_dist]
  have h2_eq : 2 * Real.sqrt ((2 : ℝ) ^ Fintype.card V * (2 * (1 - Real.sqrt lam))) =
      (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) * Real.sqrt (4 * (1 - Real.sqrt lam)) := by
    have hpow : Real.sqrt ((2 : ℝ) ^ (Fintype.card V + 1)) =
        (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (Fintype.card V + 1),
        ← Real.rpow_mul (by norm_num)]
      ring_nf
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hinner : (2 : ℝ) ^ Fintype.card V * (2 * (1 - Real.sqrt lam)) =
        (2 : ℝ) ^ (Fintype.card V + 1) * (1 - Real.sqrt lam) := by
      rw [pow_succ]; ring
    rw [hinner, Real.sqrt_mul (by positivity), hpow, h4, ← mul_assoc,
      mul_comm (Real.sqrt 4), mul_assoc, ← Real.sqrt_mul (by norm_num)]
  rw [h2_eq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkey_eps) (by positivity)

/-- **Simplified Corollary of Theorem 4.2 (`main.tex:661, 682`)**: Under `I_Choi(S:T) ≤ ε`,
there exist unitaries `A_S` and `B_T` with `‖U - A_S ⊗ B_T‖_∞ ≤ 2^{|V|/2} √ε`. -/
theorem global_unitary_approximation_from_choi_simplified (S : Finset V)
    {U : Matrix (V → Bool) (V → Bool) ℂ} (hU : U ∈ unitaryGroup (V → Bool) ℂ) {ε : ℝ}
    (hMI : choiMutualInfo S U ≤ ε) :
    ∃ (A : Matrix ({i // i ∈ S} → Bool) ({i // i ∈ S} → Bool) ℂ)
      (B : Matrix ({j // j ∉ S} → Bool) ({j // j ∉ S} → Bool) ℂ),
      A ∈ unitaryGroup ({i // i ∈ S} → Bool) ℂ ∧
      B ∈ unitaryGroup ({j // j ∉ S} → Bool) ℂ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U - prodUnitary S A B)‖ ≤
        (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) * Real.sqrt ε := by
  obtain ⟨A, B, hA, hB, hbound⟩ := global_unitary_approximation_from_choi S hU hMI
  refine ⟨A, B, hA, hB, hbound.trans ?_⟩
  have hnormB : ‖bipartiteChoiVec S U‖ = 1 := by
    rw [norm_bipartiteChoiVec, norm_choiState hU]
  have hε_nonneg : 0 ≤ ε := by
    rw [choiMutualInfo, bipartiteMutualInfo_pureState _ hnormB] at hMI
    have hρS : Cslib.Quantum.IsDensityMatrix
        (Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (bipartiteChoiVec S U))) :=
      isDensityMatrix_partialTraceRight (Cslib.Quantum.isDensityMatrix_pureState hnormB)
    have := Cslib.Quantum.vonNeumannEntropy_nonneg hρS
    linarith
  have hpow : (2 : ℝ) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) * Real.sqrt 2 := by
    push_cast
    rw [add_div, Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
  rw [hpow, mul_assoc, ← Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  by_cases hε2 : ε / 2 ≤ 1
  · have hnonneg : 0 ≤ 1 - ε / 2 := by linarith
    have hsq : (1 - ε / 2) ^ 2 ≤ 1 - ε / 2 := by nlinarith
    have hsqrt_ge : 1 - ε / 2 ≤ Real.sqrt (1 - ε / 2) := by
      calc
        1 - ε / 2 = Real.sqrt ((1 - ε / 2) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ ≤ Real.sqrt (1 - ε / 2) := Real.sqrt_le_sqrt hsq
    linarith
  · have h0 : Real.sqrt (1 - ε / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [h0]
    linarith

end GlobalChoiTheorem

section NonVacuityWitnesses

/-- Helper: reindexing a unitary matrix along an equivalence preserves unitarity. -/
private theorem reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℂ}
    (hM : M ∈ unitaryGroup β ℂ) :
    M.reindex e.symm e.symm ∈ unitaryGroup α ℂ := by
  have hMM : Mᴴ * M = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hM
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  have hsum : (∑ b : β, (M.reindex e.symm e.symm)ᴴ a (e.symm b) *
      (M.reindex e.symm e.symm) (e.symm b) a') = (Mᴴ * M) (e a) (e a') := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [conjTranspose_apply]
  rw [hsum, hMM, Matrix.one_apply]
  exact if_congr e.injective.eq_iff rfl rfl

/-- **Joint Non-Vacuity Witness for Theorems 4.1 & 4.2**: On `2` qubits with non-trivial
bipartition `S = {0}` and non-identity product unitary `U = H ⊗ Z`, `U` is unitary with zero
single-probe and Choi mutual information, so both `proximity_to_product_unitaries` and
`global_unitary_approximation_from_choi` apply non-trivially with `ε = 0`. -/
theorem circuitCutting_nonvacuity_witness :
    let S : Finset (Fin 2) := {0}
    let eS : ({i : Fin 2 // i ∈ S} → Bool) ≃ Bool :=
      { toFun := fun f ↦ f ⟨0, by simp [S]⟩
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ by
          ext ⟨k, hk⟩; have h0 := Finset.mem_singleton.mp hk; subst h0; rfl
        right_inv := fun _ ↦ rfl }
    let eT : ({j : Fin 2 // j ∉ S} → Bool) ≃ Bool :=
      { toFun := fun f ↦ f ⟨1, by simp [S]⟩
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ by
          ext ⟨k, hk⟩
          fin_cases k
          · exact (hk (by simp [S])).elim
          · rfl
        right_inv := fun _ ↦ rfl }
    let H2 : Matrix Bool Bool ℂ :=
      Matrix.of fun a b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if a && b then -1 else 1
    let Z2 : Matrix Bool Bool ℂ :=
      Matrix.of fun a b ↦ if a = b then (if a then -1 else 1) else 0
    let A0 : Matrix ({i : Fin 2 // i ∈ S} → Bool) ({i : Fin 2 // i ∈ S} → Bool) ℂ :=
      H2.reindex eS.symm eS.symm
    let B0 : Matrix ({j : Fin 2 // j ∉ S} → Bool) ({j : Fin 2 // j ∉ S} → Bool) ℂ :=
      Z2.reindex eT.symm eT.symm
    let U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := prodUnitary S A0 B0
    U ∈ unitaryGroup (Fin 2 → Bool) ℂ ∧
      U ≠ 1 ∧
      choiMutualInfo S U = 0 ∧
      bipartiteMutualInfo
        (bipartiteMatrix S
          (Cslib.Quantum.pureState
            (WithLp.toLp 2 (U *ᵥ (Cslib.Quantum.ket (fun _ : Fin 2 ↦ false)).ofLp)))) = 0 := by
  intro S eS eT H2 Z2 A0 B0 U
  have hH_unit : H2 ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      push_cast
      norm_num
    cases a <;> cases b <;> simp [H2, conjTranspose_apply]
    · ring_nf; rw [hsq]; norm_num
    · ring_nf; rw [hsq]; norm_num
  have hZ_unit : Z2 ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases a <;> cases b <;> simp [Z2, conjTranspose_apply]
  have hA0 : A0 ∈ unitaryGroup ({i : Fin 2 // i ∈ S} → Bool) ℂ :=
    reindex_mem_unitaryGroup eS hH_unit
  have hB0 : B0 ∈ unitaryGroup ({j : Fin 2 // j ∉ S} → Bool) ℂ :=
    reindex_mem_unitaryGroup eT hZ_unit
  have hU : U ∈ unitaryGroup (Fin 2 → Bool) ℂ := prodUnitary_mem_unitaryGroup S hA0 hB0
  have hU_ne : U ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h (fun _ ↦ false)) (fun _ ↦ false)
    have hval : U (fun _ ↦ false) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [U, prodUnitary_apply, A0, B0, eS, eT, H2, Z2, splitBitsEquiv_fst, splitBitsEquiv_snd]
    rw [hval, Matrix.one_apply_eq] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : Real.sqrt 2 = 1 := by
      have := congrArg (· * Real.sqrt 2) hre
      rw [inv_mul_cancel₀ hs2, one_mul] at this
      exact this.symm
    have : (2 : ℝ) = 1 := by
      have := congrArg (· ^ 2) hsq
      rw [Real.sq_sqrt (by norm_num)] at this
      simp at this
    norm_num at this
  have hChoi0 : choiMutualInfo S U = 0 :=
    (choiMutualInfo_eq_zero_iff_exists_prodUnitary S hU).mpr ⟨A0, B0, hA0, hB0, rfl⟩
  have hSingle0 :
      bipartiteMutualInfo
        (bipartiteMatrix S
          (Cslib.Quantum.pureState
            (WithLp.toLp 2 (U *ᵥ (Cslib.Quantum.ket (fun _ : Fin 2 ↦ false)).ofLp)))) = 0 := by
    let ket0 : EuclideanSpace ℂ (Fin 2 → Bool) := Cslib.Quantum.ket (fun _ : Fin 2 ↦ false)
    let ψ : EuclideanSpace ℂ (Fin 2 → Bool) := WithLp.toLp 2 (U *ᵥ ket0.ofLp)
    have hψ_norm : ‖ψ‖ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ket0
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U ket0‖ = 1
      rw [h, Cslib.Quantum.norm_ket]
    have hψB_norm : ‖bipartiteVec S ψ‖ = 1 := by rw [norm_bipartiteVec, hψ_norm]
    rw [bipartiteMatrix_pureState, bipartiteMutualInfo_eq_zero_iff_exists_prodState _ hψB_norm]
    let φS : EuclideanSpace ℂ ({i : Fin 2 // i ∈ S} → Bool) :=
      WithLp.toLp 2 (A0 *ᵥ (Cslib.Quantum.ket (fun _ : {i : Fin 2 // i ∈ S} ↦ false)).ofLp)
    let φT : EuclideanSpace ℂ ({j : Fin 2 // j ∉ S} → Bool) :=
      WithLp.toLp 2 (B0 *ᵥ (Cslib.Quantum.ket (fun _ : {j : Fin 2 // j ∉ S} ↦ false)).ofLp)
    have hφS : ‖φS‖ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM A0).mp hA0
        (Cslib.Quantum.ket (fun _ ↦ false))
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A0 (Cslib.Quantum.ket (fun _ ↦ false))‖ = 1
      rw [h, Cslib.Quantum.norm_ket]
    have hφT : ‖φT‖ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM B0).mp hB0
        (Cslib.Quantum.ket (fun _ ↦ false))
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B0 (Cslib.Quantum.ket (fun _ ↦ false))‖ = 1
      rw [h, Cslib.Quantum.norm_ket]
    refine ⟨φS, φT, hφS, hφT, ?_⟩
    change bipartiteVec S (WithLp.toLp 2 (prodUnitary S A0 B0 *ᵥ ket0.ofLp)) = _
    rw [bipartiteVec_prodUnitary_mulVec, bipartiteVec_ket_false,
      Cslib.Quantum.kronecker_mulVec_prodState]
    ext ⟨a, b⟩
    simp [φS, φT, Cslib.Quantum.prodState_apply]
  exact ⟨hU, hU_ne, hChoi0, hSingle0⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_23727
