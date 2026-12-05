module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for "Ambient unitaries don't enable shallow group designs"

This module defines the fundamental quantum-information objects used throughout the formalization
of Maxwell West, M. Cerezo, and Martin Larocca, *"Ambient unitaries don't enable shallow group
designs"* (`arXiv:2608.13528`):

## Main definitions

* `Papers.arxiv_2608_13528.adMatrix`: adjoint unitary action `Ad_U(X) = U * X * Uᴴ`.
* `Papers.arxiv_2608_13528.momentChannel`: `k`-th moment channel
  `Φ_μ^(k)(X) = E_{U~μ} Ad_{U^{⊗k}}(X)`.
* `Papers.arxiv_2608_13528.haarMeasureOn`: normalized Haar probability measure `μ_G` on a compact
  subgroup `G ≤ U(H)`, pushed forward to `U(H)`.
* `Papers.arxiv_2608_13528.tensorId`, `Papers.arxiv_2608_13528.diamondNorm`: ancilla extension
  `Φ ⊗ id_m` and the diamond norm `‖Φ‖_◇ = sup_{m, ρ} ‖(Φ ⊗ id_m)(ρ)‖_1`.
* `Papers.arxiv_2608_13528.IsOrthogonalProjector`, `Papers.arxiv_2608_13528.rhoQ`: orthogonal
  projectors and normalized projector states `ρ_Q = Q / Tr(Q)`.
* `Papers.arxiv_2608_13528.IsEnsembleInvariant`: `μ`-invariance `Φ_μ^(k)(O) = O`.
* `Papers.arxiv_2608_13528.IsMaximallyEntangled`: maximally entangled bipartite state
  `Tr_2(|Ψ⟩⟨Ψ|) = d⁻¹ I`.
* `Papers.arxiv_2608_13528.hsProjLeft`: normalized Hilbert–Schmidt operator projection
  `P_L(O) = d_{\bar L}⁻¹ Tr_{\bar L}(O) ⊗ I_{\bar L}`.
* `Papers.arxiv_2608_13528.qGroup`: group-averaged overlap `q_G(V, L)`.
* `Papers.arxiv_2608_13528.pauliOTOC`: infinite-temperature averaged OTOC `F_{\bar L}(O)`.

## Main results

* `Papers.arxiv_2608_13528.traceNorm_kronecker`: multiplicativity of trace norm under Kronecker
  products `‖A ⊗ₖ B‖_1 = ‖A‖_1 * ‖B‖_1`.
* `Papers.arxiv_2608_13528.diamondNormSet_bddAbove`,
  `Papers.arxiv_2608_13528.traceNorm_le_diamondNorm`: well-posedness and basic bounds for the
  diamond norm.
* `Papers.arxiv_2608_13528.isDensityMatrix_momentChannel`: moment channels preserve density
  matrices.
* `Papers.arxiv_2608_13528.pauliOTOC_eq_hsProjLeft`: equality between the Pauli-averaged OTOC
  `F_{\bar L}(O)` and `d⁻¹ Tr(Oᴴ P_L(O))`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Adjoint action and tensor powers -/

section AdjointAndTensorPow

variable {ι ι' : Type*}

/-- The adjoint action `Ad_U(X) = U * X * Uᴴ` on matrices. -/
noncomputable def adMatrix [Fintype ι] (U : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  densityConj U

theorem adMatrix_apply [Fintype ι] (U X : Matrix ι ι ℂ) :
    adMatrix U X = U * X * Uᴴ :=
  densityConj_apply U X

theorem adMatrix_mul [Fintype ι] (U V X : Matrix ι ι ℂ) :
    adMatrix (U * V) X = adMatrix U (adMatrix V X) :=
  densityConj_mul U V X

theorem adMatrix_one [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    adMatrix (1 : Matrix ι ι ℂ) X = X :=
  densityConj_one X

theorem adMatrix_conjTranspose [Fintype ι] (U X : Matrix ι ι ℂ) :
    (adMatrix U X)ᴴ = adMatrix U Xᴴ := by
  simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem isHermitian_adMatrix [Fintype ι] (U : Matrix ι ι ℂ) {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) : (adMatrix U X).IsHermitian := by
  rw [IsHermitian, adMatrix_conjTranspose, hX.eq]

theorem posSemidef_adMatrix [Fintype ι] (U : Matrix ι ι ℂ) {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : (adMatrix U X).PosSemidef := by
  rw [adMatrix_apply]
  exact hX.mul_mul_conjTranspose_same U

theorem trace_adMatrix [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    (adMatrix U X).trace = X.trace := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  rw [adMatrix_apply, trace_mul_cycle, hUU, Matrix.one_mul]

theorem isDensityMatrix_adMatrix [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (adMatrix U ρ) := by
  rw [adMatrix_apply]
  exact hρ.conj_unitary hU

theorem adMatrix_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {U A : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hA : A ∈ unitaryGroup ι ℂ) :
    adMatrix U A ∈ unitaryGroup ι ℂ := by
  have hUh : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  rw [adMatrix_apply]
  exact (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hU hA) hUh

theorem conjTranspose_kroneckerPow (A : Matrix ι ι ℂ) (k : ℕ) :
    (kroneckerPow A k)ᴴ = kroneckerPow Aᴴ k := by
  ext x y
  simp only [conjTranspose_apply, kroneckerPow_apply, star_prod]

theorem kroneckerPow_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (k : ℕ) :
    kroneckerPow U k ∈ unitaryGroup (Fin k → ι) ℂ := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kroneckerPow, ← kroneckerPow_mul,
    hUU, kroneckerPow_one_matrix]

theorem kroneckerPow_adMatrix [Fintype ι] (U X : Matrix ι ι ℂ) (k : ℕ) :
    kroneckerPow (adMatrix U X) k = adMatrix (kroneckerPow U k) (kroneckerPow X k) := by
  simp only [adMatrix_apply, kroneckerPow_mul, conjTranspose_kroneckerPow]

theorem continuous_kroneckerPow_entry (k : ℕ) (x y : Fin k → ι) :
    Continuous (fun U : Matrix ι ι ℂ ↦ kroneckerPow U k x y) := by
  simp only [kroneckerPow_apply]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_apply (y i)).comp (continuous_apply (x i))

/-- Canonical equivalence `(Fin 2 → ι) ≃ ι × ι` sending `f` to `(f 0, f 1)`. -/
def pairEquiv (ι : Type*) : (Fin 2 → ι) ≃ ι × ι where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem kroneckerPow_two_reindex (A : Matrix ι ι ℂ) :
    (kroneckerPow A 2).submatrix (pairEquiv ι).symm (pairEquiv ι).symm = A ⊗ₖ A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kroneckerPow_apply, pairEquiv, Fin.prod_univ_two]

theorem reindex_kronecker_eq_kroneckerPow_two (A : Matrix ι ι ℂ) :
    (A ⊗ₖ A).submatrix (pairEquiv ι) (pairEquiv ι) = kroneckerPow A 2 := by
  ext x y
  simp [kroneckerPow_apply, pairEquiv, Fin.prod_univ_two]

theorem submatrix_adMatrix [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (U X : Matrix ι ι ℂ) :
    (adMatrix U X).submatrix e e = adMatrix (U.submatrix e e) (X.submatrix e e) := by
  simp only [adMatrix_apply, ← submatrix_mul_equiv _ _ e e e, conjTranspose_submatrix]

end AdjointAndTensorPow

/-! ### Trace norm of Kronecker products and diamond norm -/

section DiamondNorm

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ]

/-- Trace norm is multiplicative under Kronecker products: `‖A ⊗ₖ B‖₁ = ‖A‖₁ * ‖B‖₁`. -/
theorem traceNorm_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  have hmul : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have hsqA : CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A) = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hsqB : CFC.sqrt (Bᴴ * B) * CFC.sqrt (Bᴴ * B) = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg
  have hnnA : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hnnB : (CFC.sqrt (Bᴴ * B)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((Aᴴ * A) ⊗ₖ (Bᴴ * B)) = CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    have hprod : (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)) *
        (CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B)) = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
      rw [← mul_kronecker_mul, hsqA, hsqB]
    rw [← hprod]
    exact CFC.sqrt_mul_self _ (hnnA.kronecker hnnB).nonneg
  rw [hmul, hsqrt, trace_kronecker]
  have hA := Complex.nonneg_iff.mp hnnA.trace_nonneg
  have hB := Complex.nonneg_iff.mp hnnB.trace_nonneg
  rw [Complex.mul_re, ← hA.2, ← hB.2, mul_zero, sub_zero]

theorem traceNorm_one_fin_one : (1 : Matrix (Fin 1) (Fin 1) ℂ).traceNorm = 1 := by
  unfold Matrix.traceNorm
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 1 = 1 := by simp
  have hsqrt : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    have h := CFC.sqrt_mul_self (1 : Matrix (Fin 1) (Fin 1) ℂ) PosSemidef.one.nonneg
    rwa [Matrix.mul_one] at h
  rw [h1, hsqrt, trace_one]
  simp

theorem traceNorm_submatrix_equiv (e : ι' ≃ ι) (A : Matrix ι ι ℂ) :
    (A.submatrix e e).traceNorm = A.traceNorm := by
  let U : Matrix ι' ι ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hUU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, U]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, Matrix.one_apply]
    · intro b _ hb
      have : e b ≠ i := fun h ↦ hb (e.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · simp
  have hconj : A.submatrix e e = U * A * Uᴴ := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, U]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hconj, traceNorm_isometry_conj hUU]

/-- The matrix unit `E_{a, b}` with `1` at entry `(a, b)` and `0` elsewhere. -/
def matrixUnit (a b : ι) : Matrix ι ι ℂ :=
  Matrix.single a b 1

omit [Fintype ι] in
theorem matrixUnit_apply (a b i j : ι) :
    matrixUnit a b i j = if a = i ∧ b = j then 1 else 0 := by
  simp [matrixUnit, Matrix.single_apply]

theorem eq_sum_matrixUnit (X : Matrix ι ι ℂ) :
    X = ∑ a : ι, ∑ b : ι, X a b • matrixUnit a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixUnit, single, of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · simp

/-- The `(a, b)` ancilla block of a bipartite matrix `ρ` on `ι × κ`. -/
def ancillaBlock (ρ : Matrix (ι × κ) (ι × κ) ℂ) (a b : ι) : Matrix κ κ ℂ :=
  fun p q ↦ ρ (a, p) (b, q)

omit [DecidableEq ι] in
/-- Every ancilla block of a density matrix has trace norm at most `1`. -/
theorem traceNorm_ancillaBlock_le_one {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ)
    (a b : ι) : (ancillaBlock ρ a b).traceNorm ≤ 1 := by
  classical
  obtain ⟨U, hU, hmax, _⟩ := (ancillaBlock ρ a b).traceNorm_eq_max_re_trace
  rw [← hmax]
  let S : Matrix (ι × κ) (ι × κ) ℂ := CFC.sqrt ρ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_sq : Sᴴ * S = ρ := by
    rw [hS_herm]
    exact CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hentry : ∀ p q, ancillaBlock ρ a b p q = ∑ k : ι × κ, star (S k (a, p)) * S k (b, q) := by
    intro p q
    have h := congr_fun (congr_fun hS_sq (a, p)) (b, q)
    simpa only [ancillaBlock, Matrix.mul_apply, conjTranspose_apply] using h.symm
  let u : κ × (ι × κ) → ℂ := fun ⟨p, k⟩ ↦ ∑ q : κ, U q p * S k (a, q)
  let v : κ × (ι × κ) → ℂ := fun ⟨p, k⟩ ↦ S k (b, p)
  have htr : (Uᴴ * ancillaBlock ρ a b).trace = ∑ pk : κ × (ι × κ), star (u pk) * v pk := by
    rw [trace, Fintype.sum_prod_type]
    calc
      ∑ p : κ, (Uᴴ * ancillaBlock ρ a b) p p
        = ∑ p : κ, ∑ q : κ, star (U q p) * ∑ k : ι × κ, star (S k (a, q)) * S k (b, p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Matrix.mul_apply, conjTranspose_apply, hentry]
      _ = ∑ p : κ, ∑ k : ι × κ, (∑ q : κ, star (U q p) * star (S k (a, q))) * S k (b, p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ p : κ, ∑ k : ι × κ, star (u (p, k)) * v (p, k) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [u, v, star_sum, star_mul']
  have hnorm_u : ∑ pk : κ × (ι × κ), ‖u pk‖ ^ 2 = ∑ q : κ, (ρ (a, q) (a, q)).re := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ k : ι × κ, ∑ p : κ, ‖u (p, k)‖ ^ 2 = ∑ q : κ, ‖S k (a, q)‖ ^ 2 := by
      intro k
      let w : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun q ↦ S k (a, q))
      have hUh : Uᵀ ∈ unitaryGroup κ ℂ := by
        have hU2 : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        have h3 : (U * Uᴴ)ᵀ = 1 := by rw [hU2, Matrix.transpose_one]
        rwa [Matrix.transpose_mul, conjTranspose_transpose] at h3
      have hnorm := (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Uᵀ).mp hUh w
      have hsq : ‖toEuclideanCLM (𝕜 := ℂ) Uᵀ w‖ ^ 2 = ‖w‖ ^ 2 := by rw [hnorm]
      simp only [EuclideanSpace.norm_sq_eq] at hsq
      convert hsq using 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hent : u (p, k) = (toEuclideanCLM (𝕜 := ℂ) Uᵀ w).ofLp p := rfl
      rw [hent]
    simp_rw [hcol]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hdiag := congrArg Complex.re (congr_fun (congr_fun hS_sq (a, q)) (a, q))
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum] at hdiag
    rw [← hdiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (star (S k (a, q)) * S k (a, q)).re = ‖S k (a, q)‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  have hnorm_v : ∑ pk : κ × (ι × κ), ‖v pk‖ ^ 2 = ∑ p : κ, (ρ (b, p) (b, p)).re := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdiag := congrArg Complex.re (congr_fun (congr_fun hS_sq (b, p)) (b, p))
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum] at hdiag
    rw [← hdiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (star (S k (b, p)) * S k (b, p)).re = ‖S k (b, p)‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hmul.symm
  have hdiag_nonneg : ∀ x : ι × κ, 0 ≤ (ρ x x).re := fun x ↦
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg)).1
  have htr_le : ∀ c : ι, ∑ q : κ, (ρ (c, q) (c, q)).re ≤ 1 := by
    intro c
    have h1 : ∑ x : ι × κ, (ρ x x).re = 1 := by
      have := congrArg Complex.re hρ.trace_eq_one
      simpa only [trace, Matrix.diag, Complex.re_sum, Complex.one_re] using this
    rw [← h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun q _ ↦ hdiag_nonneg (i, q))
      (Finset.mem_univ c)
  have hcs : ‖(Uᴴ * ancillaBlock ρ a b).trace‖ ≤
      Real.sqrt (∑ pk, ‖u pk‖ ^ 2) * Real.sqrt (∑ pk, ‖v pk‖ ^ 2) := by
    rw [htr]
    calc
      ‖∑ pk : κ × (ι × κ), star (u pk) * v pk‖
        ≤ ∑ pk : κ × (ι × κ), ‖star (u pk) * v pk‖ := norm_sum_le _ _
      _ = ∑ pk : κ × (ι × κ), ‖u pk‖ * ‖v pk‖ := by
          refine Finset.sum_congr rfl fun pk _ ↦ by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ pk, ‖u pk‖ ^ 2) * Real.sqrt (∑ pk, ‖v pk‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc
    (Uᴴ * ancillaBlock ρ a b).trace.re ≤ ‖(Uᴴ * ancillaBlock ρ a b).trace‖ :=
      Complex.re_le_norm _
    _ ≤ Real.sqrt (∑ pk, ‖u pk‖ ^ 2) * Real.sqrt (∑ pk, ‖v pk‖ ^ 2) := hcs
    _ ≤ Real.sqrt 1 * Real.sqrt 1 := by
      rw [hnorm_u, hnorm_v]
      exact mul_le_mul (Real.sqrt_le_sqrt (htr_le a)) (Real.sqrt_le_sqrt (htr_le b))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by simp

/-- Extension `Φ ⊗ id_α` of a superoperator `Φ` by the identity on an ancilla space `α`. -/
noncomputable def tensorId (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix (ι × α) (ι × α) ℂ →ₗ[ℂ] Matrix (ι × α) (ι × α) ℂ where
  toFun ρ := ∑ a : ι, ∑ b : ι, Φ (matrixUnit a b) ⊗ₖ ancillaBlock ρ a b
  map_add' ρ σ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← kronecker_add]
    rfl
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← kronecker_smul]
    rfl

omit [Fintype κ] [DecidableEq κ] in
theorem tensorId_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    tensorId κ Φ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  have hA : A = ∑ a : ι, ∑ b : ι, A a b • matrixUnit a b := eq_sum_matrixUnit A
  have hblk : ∀ a b : ι, ancillaBlock (A ⊗ₖ B) a b = A a b • B := fun a b ↦ by
    ext p q; rfl
  simp only [tensorId, LinearMap.coe_mk, AddHom.coe_mk, hblk]
  calc
    ∑ a : ι, ∑ b : ι, Φ (matrixUnit a b) ⊗ₖ (A a b • B)
      = ∑ a : ι, ∑ b : ι, (A a b • Φ (matrixUnit a b)) ⊗ₖ B := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [kronecker_smul, smul_kronecker]
    _ = (∑ a : ι, ∑ b : ι, A a b • Φ (matrixUnit a b)) ⊗ₖ B := by
        ext ⟨i, p⟩ ⟨j, q⟩
        simp [Matrix.sum_apply, Finset.sum_mul]
    _ = Φ A ⊗ₖ B := by
        congr 1
        conv_rhs => rw [hA]
        simp [map_sum, map_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem tensorId_sub (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (Φ - Ψ) ρ = tensorId κ Φ ρ - tensorId κ Ψ ρ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [tensorId, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, Matrix.sub_apply,
    Matrix.sum_apply, kroneckerMap_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype κ] [DecidableEq κ] in
theorem tensorId_neg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    tensorId κ (-Φ) ρ = -tensorId κ Φ ρ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [tensorId, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, Matrix.neg_apply,
    Matrix.sum_apply, kroneckerMap_apply, neg_mul, Finset.sum_neg_distrib]

theorem traceNorm_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    calc
      (f x + ∑ y ∈ s, f y).traceNorm ≤ (f x).traceNorm + (∑ y ∈ s, f y).traceNorm :=
        traceNorm_add_le _ _
      _ ≤ (f x).traceNorm + ∑ y ∈ s, (f y).traceNorm := by linarith

theorem traceNorm_tensorId_le (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    (tensorId κ Φ ρ).traceNorm ≤ ∑ a : ι, ∑ b : ι, (Φ (matrixUnit a b)).traceNorm := by
  simp only [tensorId, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (∑ a : ι, ∑ b : ι, Φ (matrixUnit a b) ⊗ₖ ancillaBlock ρ a b).traceNorm
      ≤ ∑ a : ι, (∑ b : ι, Φ (matrixUnit a b) ⊗ₖ ancillaBlock ρ a b).traceNorm :=
        traceNorm_sum_le _ _
    _ ≤ ∑ a : ι, ∑ b : ι, (Φ (matrixUnit a b) ⊗ₖ ancillaBlock ρ a b).traceNorm :=
      Finset.sum_le_sum fun a _ ↦ traceNorm_sum_le _ _
    _ ≤ ∑ a : ι, ∑ b : ι, (Φ (matrixUnit a b)).traceNorm := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rw [traceNorm_kronecker]
      calc
        (Φ (matrixUnit a b)).traceNorm * (ancillaBlock ρ a b).traceNorm
          ≤ (Φ (matrixUnit a b)).traceNorm * 1 :=
            mul_le_mul_of_nonneg_left (traceNorm_ancillaBlock_le_one hρ a b) (traceNorm_nonneg _)
        _ = (Φ (matrixUnit a b)).traceNorm := mul_one _

/-- The set of trace-norm values `‖(Φ ⊗ id_m)(ρ)‖₁` over all finite ancilla dimensions `m` and
density matrices `ρ` on `ι × Fin m`. -/
def diamondNormSet (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Set ℝ :=
  {r : ℝ | ∃ (m : ℕ) (ρ : Matrix (ι × Fin m) (ι × Fin m) ℂ),
    IsDensityMatrix ρ ∧ r = (tensorId (Fin m) Φ ρ).traceNorm}

theorem diamondNormSet_bddAbove (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove (diamondNormSet Φ) :=
  ⟨∑ a : ι, ∑ b : ι, (Φ (matrixUnit a b)).traceNorm, by
    rintro r ⟨m, ρ, hρ, rfl⟩
    exact traceNorm_tensorId_le Φ hρ⟩

/-- The **diamond norm** `‖Φ‖_◇ = sup_{m, ρ} ‖(Φ ⊗ id_m)(ρ)‖₁` (Eq. (3) of `arXiv:2608.13528`),
where the supremum ranges over all finite-dimensional ancilla spaces `ℂ^m` and all quantum states
`ρ` on `ℂ^ι ⊗ ℂ^m`. -/
noncomputable def diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup (diamondNormSet Φ)

theorem le_diamondNorm_of_isDensityMatrix (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (m : ℕ)
    {ρ : Matrix (ι × Fin m) (ι × Fin m) ℂ} (hρ : IsDensityMatrix ρ) :
    (tensorId (Fin m) Φ ρ).traceNorm ≤ diamondNorm Φ :=
  le_csSup (diamondNormSet_bddAbove Φ) ⟨m, ρ, hρ, rfl⟩

theorem traceNorm_le_diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (Φ ρ).traceNorm ≤ diamondNorm Φ := by
  have h1 : IsDensityMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨PosSemidef.one, by simp⟩
  have hρ1 : IsDensityMatrix (ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    ⟨hρ.posSemidef.kronecker h1.posSemidef,
      by rw [trace_kronecker, hρ.trace_eq_one, h1.trace_eq_one, mul_one]⟩
  have hle := le_diamondNorm_of_isDensityMatrix Φ 1 hρ1
  rw [tensorId_kronecker, traceNorm_kronecker, traceNorm_one_fin_one, mul_one] at hle
  exact hle

theorem diamondNorm_nonneg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    0 ≤ diamondNorm Φ := by
  by_cases hne : (diamondNormSet Φ).Nonempty
  · obtain ⟨r, hr⟩ := hne
    rcases hr with ⟨m, ρ, hρ, rfl⟩
    exact (traceNorm_nonneg _).trans (le_diamondNorm_of_isDensityMatrix Φ m hρ)
  · simp [diamondNorm, Set.not_nonempty_iff_eq_empty.mp hne]

theorem diamondNorm_zero :
    diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
  apply le_antisymm _ (diamondNorm_nonneg _)
  by_cases hne : (diamondNormSet (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨m, ρ, _, rfl⟩
    have ht : tensorId (Fin m) (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) ρ = 0 := by
      simp [tensorId]
    rw [ht, traceNorm_zero]
  · simp [diamondNorm, Set.not_nonempty_iff_eq_empty.mp hne]

theorem diamondNorm_neg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (-Φ) = diamondNorm Φ := by
  unfold diamondNorm diamondNormSet
  congr 1
  ext r
  constructor <;> rintro ⟨m, ρ, hρ, rfl⟩
  · exact ⟨m, ρ, hρ, by rw [tensorId_neg, traceNorm_neg]⟩
  · exact ⟨m, ρ, hρ, by rw [tensorId_neg, traceNorm_neg]⟩

theorem diamondNorm_sub_comm (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondNorm (Φ - Ψ) = diamondNorm (Ψ - Φ) := by
  rw [← neg_sub Φ Ψ, diamondNorm_neg]

omit [Fintype κ] [DecidableEq κ] in
private theorem eq_sum_matrixUnit_kronecker_ancillaBlock (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ρ = ∑ a : ι, ∑ b : ι, matrixUnit a b ⊗ₖ ancillaBlock ρ a b := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, matrixUnit, single, of_apply, ancillaBlock]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · simp

private theorem isDensityMatrix_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (f : α ≃ β) {ρ : Matrix β β ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.submatrix f f) := by
  refine ⟨hρ.posSemidef.submatrix f, ?_⟩
  rw [← hρ.trace_eq_one]
  exact Fintype.sum_equiv f _ _ fun _ ↦ rfl

/-- Conjugating a superoperator by a unitary matrix leaves its diamond norm unchanged. -/
theorem diamondNorm_conj_unitary (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    diamondNorm ((adMatrix U).comp (Φ.comp (adMatrix Uᴴ))) = diamondNorm Φ := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hUU' : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hten : ∀ (m : ℕ) (ρ : Matrix (ι × Fin m) (ι × Fin m) ℂ),
      tensorId (Fin m) ((adMatrix U).comp (Φ.comp (adMatrix Uᴴ))) ρ =
        (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
          tensorId (Fin m) Φ
            ((Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ *
              (Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ) *
          (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
    intro m ρ
    have hρ := eq_sum_matrixUnit_kronecker_ancillaBlock ρ
    conv_lhs => rw [hρ]
    conv_rhs => rw [hρ]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [tensorId_kronecker, LinearMap.comp_apply, LinearMap.comp_apply,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, tensorId_kronecker, ← mul_kronecker_mul,
      Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.mul_one]
    simp only [adMatrix_apply]
  have hUiso : ∀ m : ℕ, (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
      (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := fun m ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hUU, Matrix.one_mul,
      one_kronecker_one]
  have hUhiso : ∀ m : ℕ, (Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
      (Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := fun m ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      ← mul_kronecker_mul, hUU', Matrix.one_mul, one_kronecker_one]
  have hUhU : ∀ m : ℕ, (Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := fun m ↦ by
    rw [← mul_kronecker_mul, hUU, Matrix.one_mul, one_kronecker_one]
  unfold diamondNorm diamondNormSet
  congr 1
  ext r
  constructor
  · rintro ⟨m, ρ, hρ, rfl⟩
    refine ⟨m, (Uᴴ ⊗ₖ 1) * ρ * (Uᴴ ⊗ₖ 1)ᴴ, hρ.conj_isometry (hUhiso m), ?_⟩
    rw [hten m ρ, traceNorm_isometry_conj (hUiso m)]
  · rintro ⟨m, ρ, hρ, rfl⟩
    refine ⟨m, (U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ, hρ.conj_isometry (hUiso m), ?_⟩
    rw [hten m _, traceNorm_isometry_conj (hUiso m)]
    congr 2
    have hc1 : (Uᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = U ⊗ₖ 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
    have hc2 : (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = Uᴴ ⊗ₖ 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one]
    rw [hc1, hc2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU m, Matrix.one_mul,
      Matrix.mul_assoc, hUhU m, Matrix.mul_one]

private theorem submatrix_finsetSum {α β γ : Type*} (s : Finset α) (f : α → Matrix β β ℂ)
    (g : γ → β) :
    (∑ x ∈ s, f x).submatrix g g = ∑ x ∈ s, (f x).submatrix g g := by
  ext i j
  simp [submatrix_apply, Matrix.sum_apply]

/-- Reindexing the basis `ι ≃ ι'` preserves the diamond norm of a superoperator. -/
theorem diamondNorm_reindex (e : ι' ≃ ι) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    let reind : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι' ι' ℂ :=
      { toFun := fun M ↦ M.submatrix e e
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun M ↦ M.submatrix e.symm e.symm
        left_inv := fun M ↦ by ext i j; simp
        right_inv := fun M ↦ by ext i j; simp }
    diamondNorm (reind.toLinearMap.comp (Φ.comp reind.symm.toLinearMap)) = diamondNorm Φ := by
  intro reind
  have hten : ∀ (m : ℕ) (ρ : Matrix (ι' × Fin m) (ι' × Fin m) ℂ),
      tensorId (Fin m) (reind.toLinearMap.comp (Φ.comp reind.symm.toLinearMap)) ρ =
        (tensorId (Fin m) Φ (ρ.submatrix (e.symm.prodCongr (Equiv.refl _))
          (e.symm.prodCongr (Equiv.refl _)))).submatrix
          (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
    intro m ρ
    have hρ := eq_sum_matrixUnit_kronecker_ancillaBlock ρ
    conv_lhs => rw [hρ]
    conv_rhs => rw [hρ]
    simp only [submatrix_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [tensorId_kronecker, LinearMap.comp_apply, LinearMap.comp_apply]
    have hsub : (matrixUnit a b ⊗ₖ ancillaBlock ρ a b).submatrix
        (e.symm.prodCongr (Equiv.refl _)) (e.symm.prodCongr (Equiv.refl _)) =
        (matrixUnit a b).submatrix e.symm e.symm ⊗ₖ ancillaBlock ρ a b := by
      ext ⟨i, p⟩ ⟨j, q⟩; rfl
    rw [hsub, tensorId_kronecker]
    ext ⟨i, p⟩ ⟨j, q⟩; rfl
  unfold diamondNorm diamondNormSet
  congr 1
  ext r
  constructor
  · rintro ⟨m, ρ, hρ, rfl⟩
    refine ⟨m, ρ.submatrix (e.symm.prodCongr (Equiv.refl _)) (e.symm.prodCongr (Equiv.refl _)),
      isDensityMatrix_submatrix_equiv _ hρ, ?_⟩
    rw [hten m ρ, traceNorm_submatrix_equiv]
  · rintro ⟨m, ρ, hρ, rfl⟩
    refine ⟨m, ρ.submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)),
      isDensityMatrix_submatrix_equiv _ hρ, ?_⟩
    rw [hten m _, traceNorm_submatrix_equiv]
    congr 2
    ext ⟨i, p⟩ ⟨j, q⟩
    simp

end DiamondNorm

/-! ### Unitary ensembles, moment channels, and compact-subgroup Haar measure -/

section MomentChannel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise continuity of `U ↦ Ad_{U^{⊗k}}(X)` on `unitaryGroup ι ℂ`. -/
theorem continuous_adMatrix_kroneckerPow_entry (k : ℕ) (X : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (i j : Fin k → ι) :
    Continuous (fun U : unitaryGroup ι ℂ ↦
      adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j) := by
  have hentry : ∀ p q : ι, Continuous (fun U : unitaryGroup ι ℂ ↦ (U : Matrix ι ι ℂ) p q) :=
    fun p q ↦ ((continuous_apply q).comp (continuous_apply p : Continuous fun M : Matrix ι ι ℂ ↦
      M p)).comp continuous_subtype_val
  simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerPow_apply]
  refine continuous_finsetSum _ fun a _ ↦ Continuous.mul ?_ ?_
  · refine continuous_finsetSum _ fun b _ ↦ Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun r _ ↦ hentry (i r) (b r)
  · exact Continuous.star (continuous_finsetProd _ fun r _ ↦ hentry (j r) (a r))

/-- Entrywise integrability of `U ↦ Ad_{U^{⊗k}}(X)` against any finite measure on `U(H)`. -/
theorem integrable_adMatrix_kroneckerPow_entry (μ : Measure (unitaryGroup ι ℂ))
    [IsFiniteMeasure μ] (k : ℕ) (X : Matrix (Fin k → ι) (Fin k → ι) ℂ) (i j : Fin k → ι) :
    Integrable (fun U : unitaryGroup ι ℂ ↦
      adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j) μ :=
  (continuous_adMatrix_kroneckerPow_entry k X i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `k`-th **moment channel** `Φ_μ^(k)(X) = E_{U~μ} Ad_{U^{⊗k}}(X)` (Eq. (1) of
`arXiv:2608.13528`), defined entrywise via the Bochner integral over `unitaryGroup ι ℂ`. -/
noncomputable def momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ →ₗ[ℂ] Matrix (Fin k → ι) (Fin k → ι) ℂ where
  toFun X i j := ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j ∂μ
  map_add' X Y := by
    ext i j
    simp only [map_add, Matrix.add_apply]
    exact integral_add (integrable_adMatrix_kroneckerPow_entry μ k X i j)
      (integrable_adMatrix_kroneckerPow_entry μ k Y i j)
  map_smul' c X := by
    ext i j
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

theorem momentChannel_apply (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ)
    (X : Matrix (Fin k → ι) (Fin k → ι) ℂ) (i j : Fin k → ι) :
    momentChannel μ k X i j = ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j ∂μ := by
  rfl

theorem trace_mul_momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ)
    (A X : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    (A * momentChannel μ k X).trace =
      ∫ U, (A * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace ∂μ := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, momentChannel_apply]
  have hint : ∀ i j, Integrable (fun U : unitaryGroup ι ℂ ↦
      A i j * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i) μ := fun i j ↦
    (integrable_adMatrix_kroneckerPow_entry μ k X j i).const_mul (A i j)
  calc
    ∑ i, ∑ j, A i j * ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ
      = ∑ i, ∑ j, ∫ U, A i j * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (integral_const_mul _ _).symm
    _ = ∑ i, ∫ U, ∑ j, A i j * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ U, ∑ i, ∑ j, A i j * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ :=
        (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm

theorem re_trace_mul_momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ)
    (A X : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    (A * momentChannel μ k X).trace.re =
      ∫ U, (A * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace.re ∂μ := by
  rw [trace_mul_momentChannel]
  have hint : Integrable (fun U : unitaryGroup ι ℂ ↦
      (A * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace) μ := by
    simp only [trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_adMatrix_kroneckerPow_entry μ k X j i).const_mul (A i j)
  exact (Complex.reCLM.integral_comp_comm hint).symm

theorem trace_momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] (k : ℕ)
    (X : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    (momentChannel μ k X).trace = X.trace := by
  have h := trace_mul_momentChannel μ k 1 X
  simp only [Matrix.one_mul] at h
  rw [h]
  have hconst : ∀ U : unitaryGroup ι ℂ,
      (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace = X.trace := fun U ↦
    trace_adMatrix (kroneckerPow_mem_unitaryGroup U.prop k) X
  simp_rw [hconst]
  simp

theorem posSemidef_momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ)
    {X : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hX : X.PosSemidef) :
    (momentChannel μ k X).PosSemidef := by
  have hHerm : (momentChannel μ k X).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, momentChannel_apply]
    have hconj : ∀ U : unitaryGroup ι ℂ,
        star (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i) =
          adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j := fun U ↦ by
      have hH := isHermitian_adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) hX.isHermitian
      exact congr_fun (congr_fun hH.eq i) j
    have hint := integrable_adMatrix_kroneckerPow_entry μ k X j i
    calc
      star (∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ)
        = (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i ∂μ) := rfl
      _ = ∫ U, (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X j i) ∂μ :=
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
      _ = ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦ hconj U)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ (momentChannel μ k X *ᵥ v) =
      ∫ U, star v ⬝ᵥ (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X *ᵥ v) ∂μ := by
    simp only [dotProduct, mulVec, momentChannel_apply]
    have hint : ∀ i j, Integrable (fun U : unitaryGroup ι ℂ ↦
        star (v i) * (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j * v j)) μ := fun i j ↦
      ((integrable_adMatrix_kroneckerPow_entry μ k X i j).mul_const (v j)).const_mul (star (v i))
    calc
      ∑ i, star (v i) * ∑ j, (∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j ∂μ) * v j
        = ∑ i, ∑ j, ∫ U, star (v i) *
            (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j * v j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
      _ = ∑ i, ∫ U, ∑ j, star (v i) *
            (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j * v j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ U, ∑ i, ∑ j, star (v i) *
            (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j * v j) ∂μ :=
          (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
      _ = ∫ U, ∑ i, star (v i) *
            ∑ j, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X i j * v j ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hquad]
  have hint : Integrable (fun U : unitaryGroup ι ℂ ↦
      star v ⬝ᵥ (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X *ᵥ v)) μ := by
    simp only [dotProduct, mulVec]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦
        (integrable_adMatrix_kroneckerPow_entry μ k X i j).mul_const (v j)).const_mul (star (v i))
  have hpt : ∀ U : unitaryGroup ι ℂ,
      0 ≤ star v ⬝ᵥ (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X *ᵥ v) := fun U ↦
    (posSemidef_adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) hX).dotProduct_mulVec_nonneg v
  rw [Complex.nonneg_iff]
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_nonneg fun U ↦ (Complex.nonneg_iff.mp (hpt U)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    have him : ∀ U : unitaryGroup ι ℂ,
        Complex.imCLM (star v ⬝ᵥ (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X *ᵥ v)) = 0 :=
      fun U ↦ (Complex.nonneg_iff.mp (hpt U)).2.symm
    simp_rw [him]
    simp

/-- Moment channels of probability ensembles map density matrices to density matrices. -/
theorem isDensityMatrix_momentChannel (μ : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ]
    (k : ℕ) {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (momentChannel μ k ρ) :=
  ⟨posSemidef_momentChannel μ k hρ.posSemidef,
    (trace_momentChannel μ k ρ).trans hρ.trace_eq_one⟩

/-- An operator `O` on `H^{⊗k}` is `μ`-invariant if `Φ_μ^(k)(O) = O`. -/
def IsEnsembleInvariant (μ : Measure (unitaryGroup ι ℂ)) [IsFiniteMeasure μ] (k : ℕ)
    (O : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  momentChannel μ k O = O

theorem IsEnsembleInvariant.eq {μ : Measure (unitaryGroup ι ℂ)} [IsFiniteMeasure μ] {k : ℕ}
    {O : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hO : IsEnsembleInvariant μ k O) :
    momentChannel μ k O = O :=
  hO

/-- The Haar probability measure `μ_G` on a compact subgroup `G ≤ U(H)`, pushed forward along the
subtype inclusion `G → U(H)`. -/
noncomputable def haarMeasureOn (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G] :
    Measure (unitaryGroup ι ℂ) :=
  Measure.map (Subtype.val : G → unitaryGroup ι ℂ) (TauCeti.haarProb G)

theorem haarMeasureOn_eq_map (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G] :
    haarMeasureOn G = Measure.map (Subtype.val : G → unitaryGroup ι ℂ) (TauCeti.haarProb G) := by
  rfl

instance isProbabilityMeasure_haarMeasureOn (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G] :
    IsProbabilityMeasure (haarMeasureOn G) :=
  (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.aemeasurable).mpr inferInstance

theorem integral_haarMeasureOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G]
    {f : unitaryGroup ι ℂ → E} (hf : Continuous f) :
    ∫ U, f U ∂(haarMeasureOn G) = ∫ g : G, f g ∂(TauCeti.haarProb G) :=
  integral_map continuous_subtype_val.aemeasurable hf.aestronglyMeasurable

theorem momentChannel_haarMeasureOn_apply (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G]
    (k : ℕ) (X : Matrix (Fin k → ι) (Fin k → ι) ℂ) (i j : Fin k → ι) :
    momentChannel (haarMeasureOn G) k X i j =
      ∫ g : G, adMatrix (kroneckerPow (g : Matrix ι ι ℂ) k) X i j ∂(TauCeti.haarProb G) :=
  integral_haarMeasureOn G (continuous_adMatrix_kroneckerPow_entry k X i j)

theorem isEnsembleInvariant_haarMeasureOn_of_forall (G : Subgroup (unitaryGroup ι ℂ))
    [CompactSpace G] (k : ℕ) {O : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hO : ∀ g : G, adMatrix (kroneckerPow (g : Matrix ι ι ℂ) k) O = O) :
    IsEnsembleInvariant (haarMeasureOn G) k O := by
  ext i j
  rw [momentChannel_haarMeasureOn_apply]
  have hconst : ∀ g : G, adMatrix (kroneckerPow (g : Matrix ι ι ℂ) k) O i j = O i j := fun g ↦
    congr_fun (congr_fun (hO g) i) j
  simp_rw [hconst]
  simp

end MomentChannel

/-! ### Orthogonal projectors, normalized projector states, and 2-outcome POVMs -/

section OrthogonalProjector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An **orthogonal projector** on `ℂ^ι`: a Hermitian idempotent matrix
(`Pᴴ = P` and `P * P = P`). -/
def IsOrthogonalProjector (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

omit [DecidableEq ι] in
theorem isOrthogonalProjector_iff {P : Matrix ι ι ℂ} :
    IsOrthogonalProjector P ↔ P.IsHermitian ∧ P * P = P :=
  Iff.rfl

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.submatrix {ι' : Type*} [Fintype ι'] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (e : ι' ≃ ι) :
    IsOrthogonalProjector (P.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_submatrix, hP.1.eq]
  · rw [submatrix_mul_equiv _ _ e e e, hP.2]

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    P.PosSemidef := by
  have : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
  rw [this]
  exact posSemidef_conjTranspose_mul_self P

theorem IsOrthogonalProjector.one_sub {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    IsOrthogonalProjector (1 - P) := by
  refine ⟨isHermitian_one.sub hP.1, ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, hP.2]
  abel

theorem IsOrthogonalProjector.adMatrix {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsOrthogonalProjector (adMatrix U P) := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  refine ⟨isHermitian_adMatrix U hP.1, ?_⟩
  simp only [adMatrix_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U (P * Uᴴ), hUU, Matrix.one_mul, ← Matrix.mul_assoc P P Uᴴ, hP.2]

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.kronecker {κ : Type*} [Fintype κ]
    {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) :
    IsOrthogonalProjector (P ⊗ₖ Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hP.1.eq, hQ.1.eq]
  · rw [← mul_kronecker_mul, hP.2, hQ.2]

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.trace_eq_sum_norm_sq {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) :
    P.trace.re = ∑ i : ι, ∑ j : ι, ‖P i j‖ ^ 2 := by
  have hsq : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
  conv_lhs => rw [hsq]
  simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.trace_re_pos {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hne : P ≠ 0) : 0 < P.trace.re := by
  rw [hP.trace_eq_sum_norm_sq]
  have hex : ∃ i j, P i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hex
  have hpos : 0 < ‖P i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have hinner : ‖P i j‖ ^ 2 ≤ ∑ k : ι, ‖P i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ‖P i k‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have houter : ∑ k : ι, ‖P i k‖ ^ 2 ≤ ∑ r : ι, ∑ k : ι, ‖P r k‖ ^ 2 :=
    Finset.single_le_sum (f := fun r ↦ ∑ k : ι, ‖P r k‖ ^ 2)
      (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith

omit [DecidableEq ι] in
theorem IsOrthogonalProjector.trace_ne_zero {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hne : P ≠ 0) : P.trace ≠ 0 :=
  fun h ↦ (hP.trace_re_pos hne).ne' (by rw [h]; rfl)

/-- The normalized density matrix `ρ_Q = Q / Tr(Q)` associated to a nonzero orthogonal projector
`Q`. -/
noncomputable def rhoQ (Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Q.trace)⁻¹ • Q

omit [DecidableEq ι] in
theorem rhoQ_eq_smul (Q : Matrix ι ι ℂ) : rhoQ Q = (Q.trace)⁻¹ • Q := by
  rfl

omit [DecidableEq ι] in
theorem isDensityMatrix_rhoQ {Q : Matrix ι ι ℂ} (hQ : IsOrthogonalProjector Q) (hne : Q ≠ 0) :
    IsDensityMatrix (rhoQ Q) := by
  have hpos := hQ.trace_re_pos hne
  have him : Q.trace.im = 0 := (Complex.nonneg_iff.mp hQ.posSemidef.trace_nonneg).2.symm
  have htr : Q.trace = (Q.trace.re : ℂ) := Complex.ext rfl him
  refine ⟨?_, ?_⟩
  · unfold rhoQ
    rw [htr, ← Complex.ofReal_inv]
    exact hQ.posSemidef.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩)
  · unfold rhoQ
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ (hQ.trace_ne_zero hne)]

omit [DecidableEq ι] in
theorem mul_rhoQ_self {Q : Matrix ι ι ℂ} (hQ : IsOrthogonalProjector Q) :
    Q * rhoQ Q = rhoQ Q := by
  simp only [rhoQ, Matrix.mul_smul, hQ.2]

/-- The 2-outcome projective POVM `{P, I - P}` with `false ↦ P` and `true ↦ I - P`. -/
def povmOfProjector {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) : POVM Bool ι where
  effect b := if b then 1 - P else P
  posSemidef b := by
    cases b
    · exact hP.posSemidef
    · exact hP.one_sub.posSemidef
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

theorem povmOfProjector_densityProb_false {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (ρ : Matrix ι ι ℂ) :
    (povmOfProjector hP).densityProb ρ false = (P * ρ).trace.re := by
  rfl

omit [DecidableEq ι] in
/-- Two orthogonal projectors satisfy `P ≤ Q` (in the Loewner order) whenever `Q * P = P`. -/
theorem IsOrthogonalProjector.le_of_mul_eq {P Q : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) (h : Q * P = P) :
    P ≤ Q := by
  rw [Matrix.le_iff]
  have hPQ : P * Q = P := by
    have := congrArg Matrix.conjTranspose h
    rwa [conjTranspose_mul, hP.1.eq, hQ.1.eq] at this
  have hsub : IsOrthogonalProjector (Q - P) := by
    refine ⟨hQ.1.sub hP.1, ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.2, hP.2, h, hPQ]
    abel
  exact hsub.posSemidef

omit [DecidableEq ι] in
/-- Two orthogonal projectors satisfy `P ≤ Q` whenever `ran(P) ⊆ ran(Q)`. -/
theorem IsOrthogonalProjector.le_of_range_subset {P Q : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hrange : ∀ v : ι → ℂ, ∃ w : ι → ℂ, P *ᵥ v = Q *ᵥ w) :
    P ≤ Q := by
  classical
  apply hP.le_of_mul_eq hQ
  ext i j
  obtain ⟨w, hw⟩ := hrange (Pi.single j 1)
  have hmul : (Q * P) *ᵥ Pi.single j 1 = P *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec, hQ.2]
  have := congr_fun hmul i
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using this

end OrthogonalProjector

/-! ### Maximally entangled states, Hilbert–Schmidt projection `P_L`, and Pauli OTOC -/

section BipartiteAndOTOC

variable {ι ιL ιR : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ιL] [DecidableEq ιL] [Fintype ιR] [DecidableEq ιR]

/-- A state `|Ψ⟩ ∈ ℂ^ι ⊗ ℂ^ι` is **maximally entangled** if its reduced density matrix on the
first subsystem is the maximally mixed state `d⁻¹ I`. -/
def IsMaximallyEntangled (ψ : EuclideanSpace ℂ (ι × ι)) : Prop :=
  partialTraceRight (pureState ψ) = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

theorem IsMaximallyEntangled.partialTraceRight_eq {ψ : EuclideanSpace ℂ (ι × ι)}
    (hψ : IsMaximallyEntangled ψ) :
    partialTraceRight (pureState ψ) = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) :=
  hψ

theorem isMaximallyEntangled_iff {ψ : EuclideanSpace ℂ (ι × ι)} :
    IsMaximallyEntangled ψ ↔
      partialTraceRight (pureState ψ) = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) :=
  Iff.rfl

theorem IsMaximallyEntangled.norm_eq_one [Nonempty ι] {ψ : EuclideanSpace ℂ (ι × ι)}
    (hψ : IsMaximallyEntangled ψ) : ‖ψ‖ = 1 := by
  have htr : (pureState ψ).trace = 1 := by
    rw [← trace_partialTraceRight, hψ, trace_smul, trace_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [trace_pureState] at htr
  have hsq : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast htr
  nlinarith [norm_nonneg ψ]

theorem IsMaximallyEntangled.isOrthogonalProjector_pureState [Nonempty ι]
    {ψ : EuclideanSpace ℂ (ι × ι)} (hψ : IsMaximallyEntangled ψ) :
    IsOrthogonalProjector (pureState ψ) := by
  have hn := hψ.norm_eq_one
  refine ⟨(posSemidef_pureState ψ).isHermitian, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, pureState_apply]
  have hsum : ∑ k : ι × ι, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
    have htr := trace_pureState ψ
    rw [hn, one_pow, Complex.ofReal_one] at htr
    simpa only [trace, Matrix.diag, pureState_apply, mul_comm] using htr
  calc
    ∑ k : ι × ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
      = ψ.ofLp i * (∑ k : ι × ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hsum, mul_one]

/-- The canonical Bell state `|Φ_d⟩` is maximally entangled. -/
theorem isMaximallyEntangled_maxEntangled [Nonempty ι] :
    IsMaximallyEntangled (maxEntangled ι) := by
  unfold IsMaximallyEntangled
  ext i j
  simp only [partialTraceRight_apply, pureState_apply, maxEntangled_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, mul_one]
      have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    · simp [hij, Ne.symm hij]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

/-- Applying `I ⊗ Ω` for any unitary `Ω` to `|Φ_d⟩` yields a maximally entangled state. -/
theorem isMaximallyEntangled_one_kronecker_unitary [Nonempty ι] {Ω : Matrix ι ι ℂ}
    (hΩ : Ω ∈ unitaryGroup ι ℂ) :
    IsMaximallyEntangled (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Ω) *ᵥ (maxEntangled ι).ofLp)) := by
  unfold IsMaximallyEntangled
  let ψ : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Ω) *ᵥ (maxEntangled ι).ofLp)
  have hpure : pureState ψ =
      ((1 : Matrix ι ι ℂ) ⊗ₖ Ω) * pureState (maxEntangled ι) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ Ω)ᴴ := by
    have h := densityConj_pureState ((1 : Matrix ι ι ℂ) ⊗ₖ Ω) (maxEntangled ι)
    rw [densityConj_apply] at h
    exact h.symm
  rw [hpure]
  have hΩΩ : Ωᴴ * Ω = 1 := (mem_unitaryGroup_iff').mp hΩ
  have hkraus := partialTraceRight_kraus (ι := ι) (κ := ι) {()} (fun _ ↦ Ω)
    (by simp [hΩΩ]) (pureState (maxEntangled ι))
  simp only [Finset.sum_singleton] at hkraus
  rw [hkraus]
  exact isMaximallyEntangled_maxEntangled

/-- For any `A, B : Matrix ι ι ℂ`, `(A ⊗ B)|Φ_d⟩ = (A Bᵀ ⊗ I)|Φ_d⟩`. -/
theorem kronecker_mulVec_maxEntangled (A B : Matrix ι ι ℂ) :
    (A ⊗ₖ B) *ᵥ (maxEntangled ι).ofLp = ((A * Bᵀ) ⊗ₖ 1) *ᵥ (maxEntangled ι).ofLp := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, maxEntangled_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, transpose_apply, Matrix.one_apply]
  have hL : ∑ a : ι, ∑ b : ι, A i a * B j b *
      (if a = b then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) =
      (∑ a : ι, A i a * B j a) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hR : ∑ a : ι, ∑ b : ι, (∑ k : ι, A i k * B a k) * (if j = b then (1 : ℂ) else 0) *
      (if a = b then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0) =
      (∑ k : ι, A i k * B j k) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      rw [Finset.sum_eq_single j]
      · simp [ha]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp
  exact hL.trans hR.symm

/-- If `W Ωᵀ Wᵀ = Ωᵀ`, then `(W ⊗ W)(I ⊗ Ω)|Φ_d⟩ = (I ⊗ Ω)|Φ_d⟩`. -/
theorem kronecker_mulVec_invariant_of_mul_transpose_mul {W Ω : Matrix ι ι ℂ}
    (h : W * Ωᵀ * Wᵀ = Ωᵀ) :
    (W ⊗ₖ W) *ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ Ω) *ᵥ (maxEntangled ι).ofLp) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ Ω) *ᵥ (maxEntangled ι).ofLp := by
  rw [Matrix.mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    kronecker_mulVec_maxEntangled W (W * Ω), kronecker_mulVec_maxEntangled 1 Ω,
    Matrix.transpose_mul, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The Hilbert–Schmidt orthogonal projection `P_L(O) = d_{\bar L}⁻¹ Tr_{\bar L}(O) ⊗ I_{\bar L}`
onto `L(H_L) ⊗ I_{\bar L}` (Eq. (9) of `arXiv:2608.13528`). -/
noncomputable def hsProjLeft (α β : Type*) [Fintype β] [DecidableEq β] :
    Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun O := ((Fintype.card β : ℂ)⁻¹) • (partialTraceRight O ⊗ₖ (1 : Matrix β β ℂ))
  map_add' O₁ O₂ := by
    rw [partialTraceRight_add, add_kronecker, smul_add]
  map_smul' c O := by
    rw [RingHom.id_apply, partialTraceRight_smul, smul_kronecker, smul_comm]

omit [Fintype ιL] [DecidableEq ιL] in
theorem hsProjLeft_apply (O : Matrix (ιL × ιR) (ιL × ιR) ℂ) :
    hsProjLeft ιL ιR O =
      ((Fintype.card ιR : ℂ)⁻¹) • (partialTraceRight O ⊗ₖ (1 : Matrix ιR ιR ℂ)) := by
  rfl

omit [Fintype ιL] [DecidableEq ιL] in
theorem hsProjLeft_kronecker_one [Nonempty ιR] (A : Matrix ιL ιL ℂ) :
    hsProjLeft ιL ιR (A ⊗ₖ (1 : Matrix ιR ιR ℂ)) = A ⊗ₖ (1 : Matrix ιR ιR ℂ) := by
  rw [hsProjLeft_apply, partialTraceRight_kronecker, trace_one, smul_kronecker, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

omit [Fintype ιL] [DecidableEq ιL] in
theorem hsProjLeft_idem [Nonempty ιR] (O : Matrix (ιL × ιR) (ιL × ιR) ℂ) :
    hsProjLeft ιL ιR (hsProjLeft ιL ιR O) = hsProjLeft ιL ιR O := by
  conv_lhs => rw [hsProjLeft_apply (O := O)]
  rw [map_smul, hsProjLeft_kronecker_one, ← hsProjLeft_apply]

omit [DecidableEq ιL] in
theorem trace_conjTranspose_mul_hsProjLeft (O₁ O₂ : Matrix (ιL × ιR) (ιL × ιR) ℂ) :
    (O₁ᴴ * hsProjLeft ιL ιR O₂).trace =
      ((Fintype.card ιR : ℂ)⁻¹) * ((partialTraceRight O₁)ᴴ * partialTraceRight O₂).trace := by
  rw [hsProjLeft_apply, Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  rw [trace_mul_comm, trace_kronecker_one_mul, trace_mul_comm]
  have hpt : partialTraceRight O₁ᴴ = (partialTraceRight O₁)ᴴ := by
    ext i j
    simp only [partialTraceRight_apply, conjTranspose_apply, star_sum]
  rw [hpt]

/-- The group-averaged overlap `q_G(V, L) = E_{W ~ μ_G} d⁻¹ Tr[Ad_W(V)ᴴ P_L(Ad_W(V))]`
(Eq. (10) of `arXiv:2608.13528`). -/
noncomputable def qGroup (G : Subgroup (unitaryGroup (ιL × ιR) ℂ)) [CompactSpace G]
    (V : Matrix (ιL × ιR) (ιL × ιR) ℂ) : ℝ :=
  ∫ W : G, (((Fintype.card (ιL × ιR) : ℝ)⁻¹) *
    ((adMatrix (W : Matrix (ιL × ιR) (ιL × ιR) ℂ) V)ᴴ *
      hsProjLeft ιL ιR (adMatrix (W : Matrix (ιL × ιR) (ιL × ιR) ℂ) V)).trace.re)
    ∂(TauCeti.haarProb G)

theorem qGroup_eq_integral (G : Subgroup (unitaryGroup (ιL × ιR) ℂ)) [CompactSpace G]
    (V : Matrix (ιL × ιR) (ιL × ιR) ℂ) :
    qGroup G V =
      ∫ W : G, (((Fintype.card (ιL × ιR) : ℝ)⁻¹) *
        ((adMatrix (W : Matrix (ιL × ιR) (ιL × ιR) ℂ) V)ᴴ *
          hsProjLeft ιL ιR (adMatrix (W : Matrix (ιL × ιR) (ιL × ιR) ℂ) V)).trace.re)
        ∂(TauCeti.haarProb G) := by
  rfl

/-- The infinite-temperature out-of-time-order correlator (OTOC) averaged over the Pauli group on
the complement subsystem `mR` qubits (Eq. (15) of `arXiv:2608.13528`). -/
noncomputable def pauliOTOC {mR : ℕ} (O : Matrix (ιL × (Fin mR → Bool)) (ιL × (Fin mR → Bool)) ℂ) :
    ℝ :=
  ((4 ^ mR : ℝ)⁻¹) * ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
    ((Fintype.card (ιL × (Fin mR → Bool)) : ℝ)⁻¹) *
      (Oᴴ * ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
        ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ).trace.re

/-- Eq. (14)–(15) identity: the Pauli-averaged OTOC `F_{\bar L}(O)` equals
`d⁻¹ Re Tr[Oᴴ P_L(O)]`. -/
theorem pauliOTOC_eq_hsProjLeft {mR : ℕ}
    (O : Matrix (ιL × (Fin mR → Bool)) (ιL × (Fin mR → Bool)) ℂ) :
    pauliOTOC O =
      ((Fintype.card (ιL × (Fin mR → Bool)) : ℝ)⁻¹) *
        (Oᴴ * hsProjLeft ιL (Fin mR → Bool) O).trace.re := by
  have htwirl :
      ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
          ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
            ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ =
        (2 ^ mR : ℂ) • (partialTraceRight O ⊗ₖ (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ)) := by
    let e := Equiv.prodComm ιL (Fin mR → Bool)
    have h0 := sum_pauliTwirl_kronecker_one (ι := Fin mR) (κ := ιL) (O.submatrix e.symm e.symm)
    have hpt : partialTraceLeft (O.submatrix e.symm e.symm) = partialTraceRight O := by
      ext i j; simp [partialTraceLeft_apply, partialTraceRight_apply, e]
    rw [hpt, Fintype.card_fin] at h0
    ext ⟨i, y⟩ ⟨j, y'⟩
    have hent := congr_fun (congr_fun h0 (y, i)) (y', j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
      Matrix.one_apply] at hent ⊢
    rw [mul_comm (partialTraceRight O i j), ← hent]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one,
      kroneckerMap_apply, submatrix_apply, Matrix.one_apply, e, Equiv.prodComm_symm]
    refine Fintype.sum_equiv (Equiv.prodComm ιL (Fin mR → Bool)) _ _ fun ⟨a₁, b₁⟩ ↦ ?_
    congr 1
    · refine Fintype.sum_equiv (Equiv.prodComm ιL (Fin mR → Bool)) _ _ fun ⟨a₂, b₂⟩ ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
      by_cases h : i = a₂ <;> simp [h]
    · simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
      exact mul_comm _ _
  have h4 : (4 ^ mR : ℂ) = (2 ^ mR : ℂ) * (2 ^ mR : ℂ) := by
    rw [← mul_pow]; norm_num
  have hcard : (Fintype.card (Fin mR → Bool) : ℂ) = 2 ^ mR := by
    simp
  have hsum :
      ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
          (Oᴴ * ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
            ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ).trace =
        (4 ^ mR : ℂ) * (Oᴴ * hsProjLeft ιL (Fin mR → Bool) O).trace := by
    calc
      ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
          (Oᴴ * ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
            ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ).trace
        = (Oᴴ * ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
            ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
              ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ).trace := by
          simp only [Matrix.mul_assoc, Finset.mul_sum, trace_sum]
      _ = (Oᴴ * ((2 ^ mR : ℂ) •
            (partialTraceRight O ⊗ₖ (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ)))).trace := by
          rw [htwirl]
      _ = (4 ^ mR : ℂ) * (Oᴴ * hsProjLeft ιL (Fin mR → Bool) O).trace := by
          rw [hsProjLeft_apply, hcard, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
            smul_eq_mul, smul_eq_mul, h4, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  unfold pauliOTOC
  have hre : ∑ a : Fin mR → Bool, ∑ b : Fin mR → Bool,
      (Oᴴ * ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b) * O *
        ((1 : Matrix ιL ιL ℂ) ⊗ₖ pauliString a b)ᴴ).trace.re =
      (4 ^ mR : ℝ) * (Oᴴ * hsProjLeft ιL (Fin mR → Bool) O).trace.re := by
    have := congrArg Complex.re hsum
    simpa only [Complex.re_sum, Complex.mul_re, show ((4 ^ mR : ℂ)).re = (4 ^ mR : ℝ) by norm_cast,
      show ((4 ^ mR : ℂ)).im = 0 by norm_cast, zero_mul, sub_zero] using this
  simp_rw [← Finset.mul_sum]
  rw [hre]
  have h4ne : (4 ^ mR : ℝ) ≠ 0 := by positivity
  field_simp [h4ne]

end BipartiteAndOTOC

end Papers.arxiv_2608_13528
