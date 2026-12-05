module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Anna Pappa, "Verified
   delegated quantum computation requires techniques beyond cut-and-choose", arXiv:2603.09368,
   https://arxiv.org/abs/2603.09368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Information Foundations for Cut-and-Choose VDQC Lower Bounds

This module provides the finite-dimensional quantum-information primitives and real-analysis
inequalities used throughout the formalization of `arXiv:2603.09368` ("Verified delegated quantum
computation requires techniques beyond cut-and-choose" by Fabian Wiesner and Anna Pappa).

Building on `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
`Cslib.Quantum.rootFidelity`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.POVM`, and
`Matrix.traceNorm` from `CslibFrontier`, we establish:

* Squared Uhlmann fidelity `fidelity ρ σ := (rootFidelity ρ σ) ^ 2` and its symmetry, nonnegativity
  (`rootFidelity_nonneg`), `[0, 1]` bounds, pure-state evaluation, and orthogonal-block additivity
  of `rootFidelity`.
* Exact trace distance of two pure states, unit trace norm of density matrices
  (`traceNorm_of_isDensityMatrix`), Kronecker multiplicativity of `Matrix.traceNorm`, and
  orthogonal-block additivity of `Matrix.traceNorm` and `traceDistance`.
* The protocol output space `OutputBasis k := Option (Fin k → Bool)` combining accepted `k`-qubit
  outputs with an orthogonal abort state `|⊥⟩⟨⊥|`, together with exact fidelity and trace-distance
  evaluations for honest and dishonest mixed outputs.
* Multi-qubit `|+⟩^{\otimes k}` states, the last-qubit phase-gate attack
  `I_2^{\otimes (k - 1)} ⊗ P(α)`, its numerical-range lower bound `cos (α / 2) ^ 2`, and `n`-fold
  tensor products of pure states and density matrices.
* Countable Jensen inequality for `x ↦ √(1 - c ^ x)`, Bernoulli's inequality `(1 - s)^N ≥ 1 - N s`
  for real `N ≥ 1`, and Cauchy–Schwarz maximization of `(√p a + √(1 - p) b)²`.
-/

public section

namespace Papers.arxiv_2603_09368

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Squared Uhlmann fidelity and trace-norm helpers -/

section FidelityAndTraceNorm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Squared Uhlmann fidelity `F(ρ, σ) = (Tr √(√ρ σ √ρ))²`, matching the convention of
`arXiv:2603.09368` (Definition 1, footnote 3). -/
noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.rootFidelity ρ σ ^ 2

/-- Squared Uhlmann fidelity is nonnegative. -/
theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

/-- Root fidelity is nonnegative. -/
theorem rootFidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ rootFidelity ρ σ :=
  Matrix.traceNorm_nonneg _

/-- The trace norm of any positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_eq_trace_re_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  unfold Matrix.traceNorm
  rw [hA.isHermitian.eq, CFC.sqrt_unique (a := A * A) (b := A) rfl hA.nonneg]

/-- The trace norm of a density matrix is `1`. -/
theorem traceNorm_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  rw [traceNorm_eq_trace_re_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

/-- Root fidelity is symmetric. -/
theorem rootFidelity_comm (ρ σ : Matrix ι ι ℂ) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  have hP : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  calc
    rootFidelity ρ σ = (CFC.sqrt ρ * CFC.sqrt σ)ᴴ.traceNorm :=
      (Matrix.traceNorm_conjTranspose _).symm
    _ = (CFC.sqrt σ * CFC.sqrt ρ).traceNorm := by rw [conjTranspose_mul, hP, hQ]
    _ = rootFidelity σ ρ := rfl

/-- Squared fidelity is symmetric. -/
theorem fidelity_comm (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = fidelity σ ρ := by
  rw [fidelity, fidelity, rootFidelity_comm ρ σ]

/-- Scaling positive semidefinite matrices scales `rootFidelity` by the product of square roots. -/
theorem rootFidelity_real_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ((a : ℂ) • ρ) ((b : ℂ) • σ) = Real.sqrt a * Real.sqrt b * rootFidelity ρ σ := by
  have hsqrt (c : ℝ) (hc : 0 ≤ c) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
      CFC.sqrt ((c : ℂ) • A) = ((Real.sqrt c : ℝ) : ℂ) • CFC.sqrt A := by
    have hsqrtA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hnn : (((Real.sqrt c : ℝ) : ℂ) • CFC.sqrt A).PosSemidef := by
      have h := hsqrtA.smul (Real.sqrt_nonneg c)
      rwa [← Complex.coe_smul] at h
    apply CFC.sqrt_unique _ hnn.nonneg
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hc,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  unfold rootFidelity
  rw [hsqrt a ha ρ hρ, hsqrt b hb σ hσ, smul_mul_smul_comm,
    Matrix.traceNorm_smul, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]

/-- Root fidelity of two density matrices is at most `1`. -/
theorem rootFidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ 1 := by
  let P := CFC.sqrt ρ
  let Q := CFC.sqrt σ
  have hP : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  obtain ⟨U, hU, hF, _⟩ := Matrix.traceNorm_eq_max_re_trace (P * Q)
  change (Uᴴ * (P * Q)).trace.re = rootFidelity ρ σ at hF
  let A := P * U
  have hA : A * Aᴴ = ρ := by
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    dsimp only [A]
    rw [conjTranspose_mul, hP, ← Matrix.mul_assoc, Matrix.mul_assoc P, hUU, Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg
  have hB : Q * Qᴴ = σ := by
    rw [hQ]
    exact CFC.sqrt_mul_sqrt_self _ hσ.posSemidef.nonneg
  have hf : (Q * Aᴴ).trace.re = rootFidelity ρ σ := by
    rw [trace_mul_comm]
    simpa only [A, conjTranspose_mul, hP, Matrix.mul_assoc] using hF
  have h'f : (A * Qᴴ).trace.re = rootFidelity ρ σ := by
    rw [← conjTranspose_conjTranspose (A * Qᴴ), trace_conjTranspose,
      Complex.star_def, Complex.conj_re, conjTranspose_mul, conjTranspose_conjTranspose, hf]
  have hsub : ((A - Q) * (A - Q)ᴴ).trace.re = 2 - 2 * rootFidelity ρ σ := by
    simp only [conjTranspose_sub, sub_mul, mul_sub, trace_sub, Complex.sub_re,
      hA, hB, hf, h'f, hρ.trace_eq_one, hσ.trace_eq_one, Complex.one_re]
    ring
  have hnonneg : 0 ≤ 2 - 2 * rootFidelity ρ σ :=
    hsub ▸ (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (A - Q)).trace_nonneg).1
  linarith

/-- Squared fidelity of two density matrices is at most `1`. -/
theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  have h1 := rootFidelity_le_one hρ hσ
  have h0 := rootFidelity_nonneg ρ σ
  unfold fidelity
  nlinarith

/-- Root fidelity of a density matrix with itself is `1`. -/
theorem rootFidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    rootFidelity ρ ρ = 1 := by
  unfold rootFidelity
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, traceNorm_of_isDensityMatrix hρ]

/-- Squared fidelity of a density matrix with itself is `1`. -/
theorem fidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    fidelity ρ ρ = 1 := by
  rw [fidelity, rootFidelity_self hρ, one_pow]

/-- The trace norm of a pure state `|ψ⟩⟨ψ|` equals `‖ψ‖²`. -/
theorem traceNorm_pureState (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).traceNorm = ‖ψ‖ ^ 2 := by
  rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_pureState ψ), trace_pureState,
    Complex.ofReal_re]

/-- For unit vectors `ψ` and `φ`, `rootFidelity (pureState ψ) (pureState φ) = ‖⟪ψ, φ⟫‖`. -/
theorem rootFidelity_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  have hsqrt_pure (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
      CFC.sqrt (pureState u) = pureState u :=
    CFC.sqrt_unique (pureState_mul_self_of_norm_eq_one u hu) (posSemidef_pureState u).nonneg
  unfold rootFidelity
  rw [hsqrt_pure ψ hψ, hsqrt_pure φ hφ]
  have hprod : pureState ψ * pureState φ =
      inner ℂ ψ φ • Matrix.vecMulVec ψ.ofLp (star φ.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have houter : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp)).traceNorm = 1 := by
    unfold Matrix.traceNorm
    have hψ_sum : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hψ] at h
      simpa [Pi.star_apply, mul_comm] using h
    have hgram : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp))ᴴ *
        Matrix.vecMulVec ψ.ofLp (star φ.ofLp) = pureState φ := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        pureState_apply, star_mul', star_star]
      calc
        ∑ k : ι, star (ψ.ofLp k) * φ.ofLp i * (ψ.ofLp k * star (φ.ofLp j))
            = φ.ofLp i * star (φ.ofLp j) * ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = φ.ofLp i * star (φ.ofLp j) * 1 := by rw [hψ_sum]
        _ = φ.ofLp i * star (φ.ofLp j) := mul_one _
    rw [hgram, hsqrt_pure φ hφ, trace_pureState, hφ, one_pow, Complex.ofReal_one, Complex.one_re]
  rw [hprod, Matrix.traceNorm_smul, houter, mul_one]

/-- For unit vectors `ψ` and `φ`, `fidelity (pureState ψ) (pureState φ) = ‖⟪ψ, φ⟫‖²`. -/
theorem fidelity_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ ^ 2 := by
  rw [fidelity, rootFidelity_pureState hψ hφ]

/-- Exact trace distance between two pure states:
`traceDistance (pureState ψ) (pureState φ) = √(1 - ‖⟪ψ, φ⟫‖²)`. -/
theorem traceDistance_pureState {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hub : traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    have h := traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
    rwa [rootFidelity_pureState hψ hφ] at h
  refine le_antisymm hub ?_
  let c : ℂ := inner ℂ ψ φ
  let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  change s ≤ traceDistance (pureState ψ) (pureState φ)
  have hc_le : ‖c‖ ≤ 1 := by
    calc
      ‖c‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hs_nonneg : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  by_cases hs0 : s = 0
  · rw [hs0]
    exact traceDistance_nonneg _ _
  have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hs_nonneg
  let w : EuclideanSpace ℂ ι := φ - c • ψ
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have hw_inner : inner ℂ ψ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hψψ, mul_one, c, sub_self]
  have hw_norm_sq : ‖w‖ ^ 2 = s ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖φ‖ ^ 2 - 2 * (inner ℂ φ (c • ψ)).re + ‖c • ψ‖ ^ 2 := by
      simpa [w] using norm_sub_sq (𝕜 := ℂ) φ (c • ψ)
    have h2 : inner ℂ φ (c • ψ) = c * star c := by
      rw [inner_smul_right, ← inner_conj_symm φ ψ]
      rfl
    have h3 : (c * star c).re = ‖c‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hφ, one_pow, h2, h3, norm_smul, hψ, mul_one] at h1
    linarith [hs_sq]
  have hw_norm : ‖w‖ = s := by
    nlinarith [norm_nonneg w, hs_pos]
  let e2 : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • w
  have he2_norm : ‖e2‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs_pos.le), hw_norm, inv_mul_cancel₀ hs_pos.ne']
  have he2e2 : inner ℂ e2 e2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he2_norm]
    norm_num
  have he2_orth : inner ℂ ψ e2 = 0 := by
    rw [inner_smul_right, hw_inner, mul_zero]
  have he2ψ : inner ℂ e2 ψ = 0 := by
    rw [← inner_conj_symm, he2_orth, map_zero]
  let η : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hη_norm : ‖η‖ = 1 := by
    by_cases hc0 : c = 0
    · simp [η, hc0]
    · simp only [η, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc0)]
  have hη_mul : η * (‖c‖ : ℂ) = c := by
    by_cases hc0 : c = 0
    · simp [η, hc0]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      simp only [η, hc0, ↓reduceIte, div_mul_cancel₀ _ hnorm_ne]
  let a : ℝ := Real.sqrt ((1 + s) / 2)
  let b : ℝ := Real.sqrt ((1 - s) / 2)
  have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖c‖])
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
  have hab : 2 * a * b = ‖c‖ := by
    have hprod : (2 * a * b) ^ 2 = ‖c‖ ^ 2 := by
      calc
        (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = 4 * ((1 + s) / 2) * ((1 - s) / 2) := by rw [ha_sq, hb_sq]
        _ = 1 - s ^ 2 := by ring
        _ = ‖c‖ ^ 2 := by linarith [hs_sq]
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg c)).mp hprod
  let v : EuclideanSpace ℂ ι := ((a : ℂ) • ψ) - ((b : ℂ) * star η) • e2
  have hv_norm : ‖v‖ = 1 := by
    have horth : inner ℂ ((a : ℂ) • ψ) (((b : ℂ) * star η) • e2) = 0 := by
      rw [inner_smul_left, inner_smul_right, he2_orth, mul_zero, mul_zero]
    have hsq : ‖v‖ ^ 2 = 1 := by
      have h1 := norm_sub_sq (𝕜 := ℂ) ((a : ℂ) • ψ) (((b : ℂ) * star η) • e2)
      rw [horth, map_zero, norm_smul, norm_smul, hψ, he2_norm, mul_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_star, hη_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, ha_sq, hb_sq] at h1
      linarith
    nlinarith [norm_nonneg v]
  let E : Matrix ι ι ℂ := pureState v
  have hE_psd : E.PosSemidef := posSemidef_pureState v
  have hEE : E * E = E := pureState_mul_self_of_norm_eq_one v hv_norm
  have h1E_psd : (1 - E).PosSemidef := by
    have hherm : (1 - E).IsHermitian := isHermitian_one.sub hE_psd.isHermitian
    have hidem : (1 - E) * (1 - E) = 1 - E := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hEE]
      abel
    have hfac : 1 - E = (1 - E)ᴴ * (1 - E) := by rw [hherm.eq, hidem]
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  let M : POVM Bool ι :=
    { effect := fun x => bif x then 1 - E else E
      posSemidef := fun x => by cases x <;> simpa using ‹_›
      sum_effect := by rw [Fintype.sum_bool]; simp }
  have hhel := M.abs_sum_densityProb_sub_le_traceDistance {false}
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  simp only [Finset.sum_singleton, POVM.densityProb_pureState] at hhel
  have hprob_v (u : EuclideanSpace ℂ ι) : M.prob u false = ‖inner ℂ v u‖ ^ 2 := by
    change (star u.ofLp ⬝ᵥ (pureState v *ᵥ u.ofLp)).re = ‖inner ℂ v u‖ ^ 2
    have hvec : star u.ofLp ⬝ᵥ (pureState v *ᵥ u.ofLp) = star (inner ℂ v u) * inner ℂ v u := by
      simp only [dotProduct, mulVec, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hvec, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hvψ : ‖inner ℂ v ψ‖ ^ 2 = a ^ 2 := by
    have h1 : inner ℂ v ψ = (a : ℂ) := by
      simp only [v, inner_sub_left, inner_smul_left, hψψ, mul_one, he2ψ, mul_zero, sub_zero,
        Complex.conj_ofReal]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hvφ : ‖inner ℂ v φ‖ ^ 2 = b ^ 2 := by
    have hφ_decomp : φ = c • ψ + (s : ℂ) • e2 := by
      dsimp only [e2, w]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
        one_smul]
      abel
    have h1 : inner ℂ v φ = η * ((a * ‖c‖ - b * s : ℝ) : ℂ) := by
      rw [hφ_decomp]
      simp only [v, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
        hψψ, he2e2, he2_orth, he2ψ, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
        map_mul, Complex.star_def, Complex.conj_conj, mul_zero, mul_one]
      conv_lhs => rw [← hη_mul]
      ring
    have h2 : a * ‖c‖ - b * s = b := by
      calc
        a * ‖c‖ - b * s = a * (2 * a * b) - b * s := by rw [hab]
        _ = b * (2 * a ^ 2 - s) := by ring
        _ = b * (2 * ((1 + s) / 2) - s) := by rw [ha_sq]
        _ = b := by ring
    rw [h1, h2, norm_mul, hη_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdiff : M.prob ψ false - M.prob φ false = s := by
    rw [hprob_v, hprob_v, hvψ, hvφ, ha_sq, hb_sq]
    ring
  calc
    s = M.prob ψ false - M.prob φ false := hdiff.symm
    _ ≤ |M.prob ψ false - M.prob φ false| := le_abs_self _
    _ ≤ traceDistance (pureState ψ) (pureState φ) := hhel

/-! ### Kronecker multiplicativity, reindexing invariance, and block-diagonal additivity -/

/-- The trace norm is multiplicative under Kronecker products: `(A ⊗ₖ B).traceNorm = A.traceNorm *
B.traceNorm`. -/
theorem traceNorm_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  have hA : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB : (CFC.sqrt (Bᴴ * B)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    apply CFC.sqrt_unique _ (hA.kronecker hB).nonneg
    rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg,
      conjTranspose_kronecker, mul_kronecker_mul]
  rw [hsqrt, Matrix.trace_kronecker]
  have hA_im : (CFC.sqrt (Aᴴ * A)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm
  have hB_im : (CFC.sqrt (Bᴴ * B)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm
  simp [Complex.mul_re, hA_im, hB_im]

/-- Tensoring on the left with a density matrix preserves trace distance:
`traceDistance (ν ⊗ₖ φ) (ν ⊗ₖ χ) = traceDistance φ χ`. -/
theorem traceDistance_kronecker_left {ν : Matrix ι ι ℂ} (hν : IsDensityMatrix ν)
    (φ χ : Matrix κ κ ℂ) :
    traceDistance (ν ⊗ₖ φ) (ν ⊗ₖ χ) = traceDistance φ χ := by
  unfold traceDistance
  have hsub : ν ⊗ₖ φ - ν ⊗ₖ χ = ν ⊗ₖ (φ - χ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [mul_sub]
  rw [hsub, traceNorm_kronecker, traceNorm_of_isDensityMatrix hν, one_mul]

/-- Tensoring on the right with a density matrix preserves trace distance:
`traceDistance (φ ⊗ₖ ν) (χ ⊗ₖ ν) = traceDistance φ χ`. -/
theorem traceDistance_kronecker_right (φ χ : Matrix ι ι ℂ) {ν : Matrix κ κ ℂ}
    (hν : IsDensityMatrix ν) :
    traceDistance (φ ⊗ₖ ν) (χ ⊗ₖ ν) = traceDistance φ χ := by
  unfold traceDistance
  have hsub : φ ⊗ₖ ν - χ ⊗ₖ ν = (φ - χ) ⊗ₖ ν := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [sub_mul]
  rw [hsub, traceNorm_kronecker, traceNorm_of_isDensityMatrix hν, mul_one]

/-- Reindexing a matrix along an equivalence is conjugation by a permutation unitary. -/
private theorem reindex_eq_conj_perm (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    let P : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
    Pᴴ * P = 1 ∧ Matrix.reindex e e A = P * A * Pᴴ := by
  let P : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ (e i)) h
  · ext k l
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have hmul : ∑ j : ι, (P * A) k j * Pᴴ j l = (P * A) k (e.symm l) * Pᴴ (e.symm l) l := by
      refine Finset.sum_eq_single (e.symm l) ?_ ?_
      · intro j _ hj
        have hne : e j ≠ l := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [P, conjTranspose_apply, hne]
      · intro h; exact absurd (Finset.mem_univ (e.symm l)) h
    rw [hmul, Matrix.mul_apply]
    have hmul2 : ∑ i : ι, P k i * A i (e.symm l) = P k (e.symm k) * A (e.symm k) (e.symm l) := by
      refine Finset.sum_eq_single (e.symm k) ?_ ?_
      · intro i _ hi
        have hne : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
        simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ (e.symm k)) h
    rw [hmul2]
    simp [P, conjTranspose_apply]

/-- Reindexing along a bijection preserves `Matrix.traceNorm`. -/
theorem traceNorm_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  obtain ⟨hP, hrew⟩ := reindex_eq_conj_perm e A
  rw [hrew, Matrix.traceNorm_isometry_conj hP]

/-- Reindexing along a bijection preserves `traceDistance`. -/
theorem traceDistance_reindex (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    traceDistance (Matrix.reindex e e A) (Matrix.reindex e e B) = traceDistance A B := by
  unfold traceDistance
  have hsub : Matrix.reindex e e A - Matrix.reindex e e B = Matrix.reindex e e (A - B) := by
    ext k l; simp [Matrix.reindex_apply]
  rw [hsub, traceNorm_reindex]

/-- Reindexing along a bijection preserves `rootFidelity` on positive semidefinite matrices. -/
theorem rootFidelity_reindex (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = rootFidelity ρ σ := by
  have hsqrt_re (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
      CFC.sqrt (Matrix.reindex e e A) = Matrix.reindex e e (CFC.sqrt A) := by
    have hsqrtA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hnn : (Matrix.reindex e e (CFC.sqrt A)).PosSemidef := hsqrtA.submatrix e.symm
    apply CFC.sqrt_unique _ hnn.nonneg
    change (Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt A)) *
        (Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt A)) = Matrix.reindexAlgEquiv ℂ ℂ e A
    rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  unfold rootFidelity
  rw [hsqrt_re ρ hρ, hsqrt_re σ hσ]
  change (Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt ρ) *
      Matrix.reindexAlgEquiv ℂ ℂ e (CFC.sqrt σ)).traceNorm = _
  rw [← map_mul]
  exact traceNorm_reindex e (CFC.sqrt ρ * CFC.sqrt σ)

/-- The trace norm of a block-diagonal matrix `fromBlocks A 0 0 B` is the sum of the block trace
norms. -/
theorem traceNorm_fromBlocks_diag (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A 0 0 B).traceNorm = A.traceNorm + B.traceNorm := by
  unfold Matrix.traceNorm
  have hA : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB : (CFC.sqrt (Bᴴ * B)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((Matrix.fromBlocks A 0 0 B)ᴴ * Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B)) := by
    apply CFC.sqrt_unique _ (Matrix.fromBlocks_posSemidef_diagonal _ _ hA hB).nonneg
    rw [Matrix.fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  rw [hsqrt]
  have htr : (Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B))).trace =
      (CFC.sqrt (Aᴴ * A)).trace + (CFC.sqrt (Bᴴ * B)).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, Complex.add_re]

/-- `rootFidelity` is additive on orthogonal (block-diagonal) positive semidefinite matrices
(`arXiv:2603.09368`, lines 298–301). -/
theorem rootFidelity_fromBlocks_diag {P₁ Q₁ : Matrix ι ι ℂ} {P₂ Q₂ : Matrix κ κ ℂ}
    (hP₁ : P₁.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hP₂ : P₂.PosSemidef) (hQ₂ : Q₂.PosSemidef) :
    rootFidelity (Matrix.fromBlocks P₁ 0 0 P₂) (Matrix.fromBlocks Q₁ 0 0 Q₂) =
      rootFidelity P₁ Q₁ + rootFidelity P₂ Q₂ := by
  have hsqrt_blk (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
      (hA : A.PosSemidef) (hB : B.PosSemidef) :
      CFC.sqrt (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
    have hsqrtA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hsqrtB : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    apply CFC.sqrt_unique _ (Matrix.fromBlocks_posSemidef_diagonal _ _ hsqrtA hsqrtB).nonneg
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  unfold rootFidelity
  rw [hsqrt_blk P₁ P₂ hP₁ hP₂, hsqrt_blk Q₁ Q₂ hQ₁ hQ₂, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact traceNorm_fromBlocks_diag (CFC.sqrt P₁ * CFC.sqrt Q₁) (CFC.sqrt P₂ * CFC.sqrt Q₂)

end FidelityAndTraceNorm

/-! ### Output Hilbert space `ℂ^{2^k} ⊕ ℂ|⊥⟩` with orthogonal abort state -/

section OutputSpace

/-- Computational basis of a `k`-qubit register (`2^k` basis states). -/
abbrev QubitBasis (k : ℕ) : Type := Fin k → Bool

/-- Computational basis of the protocol output space `ℂ^{2^k} ⊕ ℂ|⊥⟩`: `some x` spans the
accepted `k`-qubit space and `none` is the orthogonal abort state `|⊥⟩`. -/
abbrev OutputBasis (k : ℕ) : Type := Option (QubitBasis k)

/-- Embed a `k`-qubit operator `ρ` into the accepted subspace of `OutputBasis k`, vanishing on
`|⊥⟩`. -/
def embedAccept {k : ℕ} (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    Matrix (OutputBasis k) (OutputBasis k) ℂ
  | some x, some y => ρ x y
  | _, _ => 0

/-- The orthogonal abort density matrix `|⊥⟩⟨⊥|` on `OutputBasis k`. -/
noncomputable def abortState (k : ℕ) : Matrix (OutputBasis k) (OutputBasis k) ℂ :=
  pureState (ket (none : OutputBasis k))

/-- Convex mixture `p · embedAccept ρ + (1 - p) · |⊥⟩⟨⊥|` representing the ideal VDQC output
with accept probability `p ∈ [0, 1]`. -/
noncomputable def idealMixture {k : ℕ} (p : ℝ) (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    Matrix (OutputBasis k) (OutputBasis k) ℂ :=
  (p : ℂ) • embedAccept ρ + ((1 - p : ℝ) : ℂ) • abortState k

private def outputEquivSumUnit (k : ℕ) : OutputBasis k ≃ QubitBasis k ⊕ Unit where
  toFun
    | some x => Sum.inl x
    | none => Sum.inr ()
  invFun
    | Sum.inl x => some x
    | Sum.inr () => none
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨⟩ <;> rfl

private theorem reindex_embedAccept_add_abort {k : ℕ}
    (A : Matrix (QubitBasis k) (QubitBasis k) ℂ) (a : ℂ) :
    Matrix.reindex (outputEquivSumUnit k) (outputEquivSumUnit k)
        (embedAccept A + a • abortState k) =
      Matrix.fromBlocks A 0 0 (Matrix.of fun (_ _ : Unit) => a) := by
  ext x y
  rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;>
    simp [Matrix.reindex_apply, outputEquivSumUnit, embedAccept, abortState, pureState_apply,
      ket_apply]

/-- Embedding a positive semidefinite matrix into `OutputBasis k` preserves positive
semidefiniteness. -/
theorem posSemidef_embedAccept {k : ℕ} {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ}
    (hρ : ρ.PosSemidef) : (embedAccept ρ).PosSemidef := by
  have hblock : (Matrix.fromBlocks ρ 0 0 (0 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.fromBlocks_posSemidef_diagonal ρ 0 hρ PosSemidef.zero
  have hrew : Matrix.reindex (outputEquivSumUnit k) (outputEquivSumUnit k) (embedAccept ρ) =
      Matrix.fromBlocks ρ 0 0 (0 : Matrix Unit Unit ℂ) := by
    have h := reindex_embedAccept_add_abort ρ 0
    have h0 : (Matrix.of fun (_ _ : Unit) => (0 : ℂ)) = (0 : Matrix Unit Unit ℂ) := rfl
    simpa [h0] using h
  have hsub := hblock.submatrix (outputEquivSumUnit k)
  convert hsub using 1
  ext x y
  have := congrFun (congrFun hrew (outputEquivSumUnit k x)) (outputEquivSumUnit k y)
  simpa [Matrix.reindex_apply] using this

/-- Embedding a density matrix into `OutputBasis k` produces a density matrix. -/
theorem isDensityMatrix_embedAccept {k : ℕ} {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (embedAccept ρ) where
  posSemidef := posSemidef_embedAccept hρ.posSemidef
  trace_eq_one := by
    rw [Matrix.trace, Fintype.sum_option]
    simpa [embedAccept, Matrix.trace] using hρ.trace_eq_one

/-- `abortState k` is a density matrix. -/
theorem isDensityMatrix_abortState (k : ℕ) : IsDensityMatrix (abortState k) :=
  isDensityMatrix_pureState (norm_ket (none : OutputBasis k))

/-- `idealMixture p ρ` is a density matrix whenever `p ∈ [0, 1]` and `ρ` is a density matrix. -/
theorem isDensityMatrix_idealMixture {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (idealMixture p ρ) where
  posSemidef := by
    unfold idealMixture
    refine PosSemidef.add ?_ ?_
    · have h := (posSemidef_embedAccept hρ.posSemidef).smul hp0
      rwa [← Complex.coe_smul] at h
    · have h := (isDensityMatrix_abortState k).posSemidef.smul (sub_nonneg.mpr hp1)
      rwa [← Complex.coe_smul] at h
  trace_eq_one := by
    unfold idealMixture
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      (isDensityMatrix_embedAccept hρ).trace_eq_one,
      (isDensityMatrix_abortState k).trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast
    ring

/-- Exact squared fidelity between two accepted/abort mixtures:
`F(p₁ ρ₁ + (1 - p₁)|⊥⟩⟨⊥|, p₂ ρ₂ + (1 - p₂)|⊥⟩⟨⊥|) = (√(p₁ p₂ F(ρ₁, ρ₂)) + √((1-p₁)(1-p₂)))²`
(`arXiv:2603.09368`, lines 298–305). -/
theorem fidelity_idealMixture {k : ℕ} {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    {ρ₁ ρ₂ : Matrix (QubitBasis k) (QubitBasis k) ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) :
    fidelity (idealMixture p₁ ρ₁) (idealMixture p₂ ρ₂) =
      (Real.sqrt (p₁ * p₂ * fidelity ρ₁ ρ₂) + Real.sqrt ((1 - p₁) * (1 - p₂))) ^ 2 := by
  let e := outputEquivSumUnit k
  have h1_psd : (idealMixture p₁ ρ₁).PosSemidef := by
    unfold idealMixture
    have ha := (posSemidef_embedAccept hρ₁).smul hp₁0
    have hb := (isDensityMatrix_abortState k).posSemidef.smul (sub_nonneg.mpr hp₁1)
    rw [← Complex.coe_smul] at ha hb
    exact ha.add hb
  have h2_psd : (idealMixture p₂ ρ₂).PosSemidef := by
    unfold idealMixture
    have ha := (posSemidef_embedAccept hρ₂).smul hp₂0
    have hb := (isDensityMatrix_abortState k).posSemidef.smul (sub_nonneg.mpr hp₂1)
    rw [← Complex.coe_smul] at ha hb
    exact ha.add hb
  have h1_rew : Matrix.reindex e e (idealMixture p₁ ρ₁) =
      Matrix.fromBlocks ((p₁ : ℂ) • ρ₁) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₁ : ℝ) : ℂ)) := by
    have hsmul : (p₁ : ℂ) • embedAccept ρ₁ = embedAccept ((p₁ : ℂ) • ρ₁) := by
      ext x y; cases x <;> cases y <;> simp [embedAccept]
    simpa [idealMixture, hsmul] using
      reindex_embedAccept_add_abort ((p₁ : ℂ) • ρ₁) ((1 - p₁ : ℝ) : ℂ)
  have h2_rew : Matrix.reindex e e (idealMixture p₂ ρ₂) =
      Matrix.fromBlocks ((p₂ : ℂ) • ρ₂) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₂ : ℝ) : ℂ)) := by
    have hsmul : (p₂ : ℂ) • embedAccept ρ₂ = embedAccept ((p₂ : ℂ) • ρ₂) := by
      ext x y; cases x <;> cases y <;> simp [embedAccept]
    simpa [idealMixture, hsmul] using
      reindex_embedAccept_add_abort ((p₂ : ℂ) • ρ₂) ((1 - p₂ : ℝ) : ℂ)
  have h11 : ((p₁ : ℂ) • ρ₁).PosSemidef := by
    have h := hρ₁.smul hp₁0; rwa [← Complex.coe_smul] at h
  have h21 : ((p₂ : ℂ) • ρ₂).PosSemidef := by
    have h := hρ₂.smul hp₂0; rwa [← Complex.coe_smul] at h
  have hscalar (a : ℝ) (ha : 0 ≤ a) :
      (Matrix.of (fun (_ _ : Unit) => (a : ℂ))).PosSemidef := by
    have heq : (Matrix.of (fun (_ _ : Unit) => (a : ℂ))) = (a : ℝ) • (1 : Matrix Unit Unit ℂ) := by
      ext ⟨⟩ ⟨⟩; simp [Complex.real_smul]
    rw [heq]
    exact PosSemidef.one.smul ha
  have hrf_scalar : rootFidelity (Matrix.of (fun (_ _ : Unit) => ((1 - p₁ : ℝ) : ℂ)))
      (Matrix.of (fun (_ _ : Unit) => ((1 - p₂ : ℝ) : ℂ))) =
      Real.sqrt ((1 - p₁) * (1 - p₂)) := by
    have heq1 : (Matrix.of (fun (_ _ : Unit) => ((1 - p₁ : ℝ) : ℂ))) =
        ((1 - p₁ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by ext ⟨⟩ ⟨⟩; simp
    have heq2 : (Matrix.of (fun (_ _ : Unit) => ((1 - p₂ : ℝ) : ℂ))) =
        ((1 - p₂ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by ext ⟨⟩ ⟨⟩; simp
    rw [heq1, heq2, rootFidelity_real_smul (sub_nonneg.mpr hp₁1) (sub_nonneg.mpr hp₂1)
      PosSemidef.one PosSemidef.one]
    have h1dm : IsDensityMatrix (1 : Matrix Unit Unit ℂ) :=
      { posSemidef := PosSemidef.one, trace_eq_one := by simp [Matrix.trace] }
    rw [rootFidelity_self h1dm, mul_one, ← Real.sqrt_mul (sub_nonneg.mpr hp₁1)]
  have hrf : rootFidelity (idealMixture p₁ ρ₁) (idealMixture p₂ ρ₂) =
      Real.sqrt (p₁ * p₂ * fidelity ρ₁ ρ₂) + Real.sqrt ((1 - p₁) * (1 - p₂)) := by
    rw [← rootFidelity_reindex e h1_psd h2_psd, h1_rew, h2_rew,
      rootFidelity_fromBlocks_diag h11 h21 (hscalar _ (sub_nonneg.mpr hp₁1))
        (hscalar _ (sub_nonneg.mpr hp₂1)),
      rootFidelity_real_smul hp₁0 hp₂0 hρ₁ hρ₂, hrf_scalar]
    congr 1
    rw [fidelity, Real.sqrt_mul (mul_nonneg hp₁0 hp₂0), Real.sqrt_mul hp₁0,
      Real.sqrt_sq (rootFidelity_nonneg ρ₁ ρ₂)]
  rw [fidelity, hrf]

/-- Honest fidelity formula: `F(p · embedAccept ρ + (1 - p)|⊥⟩⟨⊥|, embedAccept ρ) = p`
(`arXiv:2603.09368`, equation (5)). -/
theorem fidelity_honest_accept {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ} (hρ : IsDensityMatrix ρ) :
    fidelity (idealMixture p ρ) (embedAccept ρ) = p := by
  have h1 : embedAccept ρ = idealMixture 1 ρ := by
    unfold idealMixture
    simp
  rw [h1, fidelity_idealMixture hp0 hp1 zero_le_one le_rfl hρ.posSemidef hρ.posSemidef,
    fidelity_self hρ]
  simp only [mul_one, sub_self, mul_zero, Real.sqrt_zero, add_zero]
  exact Real.sq_sqrt hp0

/-- Exact trace distance between two accepted/abort mixtures:
`traceDistance (idealMixture p₁ ρ₁) (idealMixture p₂ ρ₂) =
  (1/2)‖p₁ ρ₁ - p₂ ρ₂‖₁ + (1/2)|p₁ - p₂|` (`arXiv:2603.09368`, lines 388–391). -/
theorem traceDistance_idealMixture {k : ℕ} (p₁ p₂ : ℝ)
    (ρ₁ ρ₂ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    traceDistance (idealMixture p₁ ρ₁) (idealMixture p₂ ρ₂) =
      traceDistance ((p₁ : ℂ) • ρ₁) ((p₂ : ℂ) • ρ₂) + |p₁ - p₂| / 2 := by
  let e := outputEquivSumUnit k
  have h1 : Matrix.reindex e e (idealMixture p₁ ρ₁) =
      Matrix.fromBlocks ((p₁ : ℂ) • ρ₁) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₁ : ℝ) : ℂ)) := by
    have hsmul : (p₁ : ℂ) • embedAccept ρ₁ = embedAccept ((p₁ : ℂ) • ρ₁) := by
      ext x y; cases x <;> cases y <;> simp [embedAccept]
    simpa [idealMixture, hsmul] using
      reindex_embedAccept_add_abort ((p₁ : ℂ) • ρ₁) ((1 - p₁ : ℝ) : ℂ)
  have h2 : Matrix.reindex e e (idealMixture p₂ ρ₂) =
      Matrix.fromBlocks ((p₂ : ℂ) • ρ₂) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₂ : ℝ) : ℂ)) := by
    have hsmul : (p₂ : ℂ) • embedAccept ρ₂ = embedAccept ((p₂ : ℂ) • ρ₂) := by
      ext x y; cases x <;> cases y <;> simp [embedAccept]
    simpa [idealMixture, hsmul] using
      reindex_embedAccept_add_abort ((p₂ : ℂ) • ρ₂) ((1 - p₂ : ℝ) : ℂ)
  rw [← traceDistance_reindex e, h1, h2]
  unfold traceDistance
  have hsub :
      Matrix.fromBlocks ((p₁ : ℂ) • ρ₁) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₁ : ℝ) : ℂ)) -
      Matrix.fromBlocks ((p₂ : ℂ) • ρ₂) 0 0 (Matrix.of fun (_ _ : Unit) => ((1 - p₂ : ℝ) : ℂ)) =
      Matrix.fromBlocks ((p₁ : ℂ) • ρ₁ - (p₂ : ℂ) • ρ₂) 0 0
        (Matrix.of fun (_ _ : Unit) => ((p₂ - p₁ : ℝ) : ℂ)) := by
    ext x y
    rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;> simp
  rw [hsub, traceNorm_fromBlocks_diag]
  have hscalar : (Matrix.of (fun (_ _ : Unit) => ((p₂ - p₁ : ℝ) : ℂ))).traceNorm = |p₁ - p₂| := by
    have heq : (Matrix.of (fun (_ _ : Unit) => ((p₂ - p₁ : ℝ) : ℂ))) =
        ((p₂ - p₁ : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by ext ⟨⟩ ⟨⟩; simp
    have h1dm : IsDensityMatrix (1 : Matrix Unit Unit ℂ) :=
      { posSemidef := PosSemidef.one, trace_eq_one := by simp [Matrix.trace] }
    rw [heq, Matrix.traceNorm_smul, traceNorm_of_isDensityMatrix h1dm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hscalar, add_div]

/-- Honest trace distance formula:
`traceDistance (idealMixture p ρ) (embedAccept ρ) = 1 - p` (`arXiv:2603.09368`, line 381). -/
theorem traceDistance_honest_accept {k : ℕ} {p : ℝ} (hp1 : p ≤ 1)
    {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ} (hρ : IsDensityMatrix ρ) :
    traceDistance (idealMixture p ρ) (embedAccept ρ) = 1 - p := by
  have h1 : embedAccept ρ = idealMixture 1 ρ := by
    unfold idealMixture
    simp
  rw [h1, traceDistance_idealMixture]
  unfold traceDistance
  have hsub : (p : ℂ) • ρ - ((1 : ℝ) : ℂ) • ρ = (((p - 1 : ℝ) : ℂ)) • ρ := by
    rw [← sub_smul, Complex.ofReal_sub]
  rw [hsub, Matrix.traceNorm_smul, traceNorm_of_isDensityMatrix hρ, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hp1)]
  ring

/-- Lower bound for dishonest mixture trace distance (`arXiv:2603.09368`, lines 392–400):
for every `p ∈ ℝ` and `pD ≥ 0`,
`traceDistance (idealMixture pD σ) (idealMixture p ρ) ≥ pD * traceDistance σ ρ`,
with equality at `p = pD`. -/
theorem traceDistance_idealMixture_ge {k : ℕ} {pD : ℝ} (hpD : 0 ≤ pD) (p : ℝ)
    (σ : Matrix (QubitBasis k) (QubitBasis k) ℂ)
    {ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ} (hρ : IsDensityMatrix ρ) :
    pD * traceDistance σ ρ ≤ traceDistance (idealMixture pD σ) (idealMixture p ρ) := by
  rw [traceDistance_idealMixture]
  unfold traceDistance
  have htri : ((pD : ℂ) • (σ - ρ)).traceNorm ≤
      ((pD : ℂ) • σ - (p : ℂ) • ρ).traceNorm + (((p - pD : ℝ) : ℂ) • ρ).traceNorm := by
    have hsplit : (pD : ℂ) • (σ - ρ) =
        ((pD : ℂ) • σ - (p : ℂ) • ρ) + (((p - pD : ℝ) : ℂ) • ρ) := by
      rw [smul_sub, Complex.ofReal_sub, sub_smul]
      abel
    rw [hsplit]
    exact Matrix.traceNorm_add_le _ _
  rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg hpD, Matrix.traceNorm_smul,
    traceNorm_of_isDensityMatrix hρ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm] at htri
  linarith

end OutputSpace

/-! ### Single- and multi-qubit `|+⟩`, `|+_α⟩`, phase gate `P(α)`, and numerical range -/

section QubitStatesAndPhaseGate

/-- The single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` state. -/
noncomputable def plusState : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The phase-rotated state `|+_α⟩ = (|0⟩ + e^{iα}|1⟩) / √2`. -/
noncomputable def plusPhaseState (α : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then Complex.exp (Complex.I * α) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The single-qubit phase gate `P(α) = diag(1, e^{iα})`. -/
noncomputable def phaseGate (α : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (Complex.I * α) else 1

/-- Entrywise formula for `phaseGate α`. -/
theorem phaseGate_apply (α : ℝ) (a b : Bool) :
    phaseGate α a b = if a = b then (if a then Complex.exp (Complex.I * α) else 1) else 0 := by
  by_cases h : a = b <;> simp [phaseGate, h]

/-- `plusState` has unit norm. -/
theorem norm_plusState : ‖plusState‖ = 1 := by
  have hsq : ‖plusState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [plusState, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg plusState]

/-- `plusPhaseState α` has unit norm. -/
theorem norm_plusPhaseState (α : ℝ) : ‖plusPhaseState α‖ = 1 := by
  have hsq : ‖plusPhaseState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [plusPhaseState, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true, norm_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (plusPhaseState α)]

/-- `phaseGate α` is unitary. -/
theorem phaseGate_mem_unitaryGroup (α : ℝ) : phaseGate α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold phaseGate
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext b
  cases b
  · simp
  · simp only [↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]

/-- `P(α) |+⟩ = |+_α⟩`. -/
theorem phaseGate_mulVec_plusState (α : ℝ) :
    (phaseGate α).toEuclideanLin plusState = plusPhaseState α := by
  ext b
  change (phaseGate α *ᵥ plusState.ofLp) b = (plusPhaseState α).ofLp b
  cases b <;> simp [phaseGate, plusState, plusPhaseState, Matrix.mulVec_diagonal]

/-- Exact overlap `‖⟪+, +_α⟫‖² = cos(α / 2)²`. -/
theorem norm_inner_plusState_plusPhaseState_sq (α : ℝ) :
    ‖inner ℂ plusState (plusPhaseState α)‖ ^ 2 = Real.cos (α / 2) ^ 2 := by
  have hin : inner ℂ plusState (plusPhaseState α) = (1 + Complex.exp (Complex.I * α)) / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [plusState, plusPhaseState, WithLp.ofLp_toLp, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, ↓reduceIte, Bool.false_eq_true]
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv,
        Complex.ofReal_ofNat]
    calc
      Complex.exp (Complex.I * α) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = (1 + Complex.exp (Complex.I * α)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = (1 + Complex.exp (Complex.I * α)) / 2 := by rw [hinv, div_eq_mul_inv]
  rw [hin, norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm]
  rw [Complex.normSq_apply]
  have hre : (1 + Complex.exp (Complex.I * α)).re = 1 + Real.cos α := by
    rw [Complex.add_re, Complex.one_re, mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I_re]
  have him : (1 + Complex.exp (Complex.I * α)).im = Real.sin α := by
    rw [Complex.add_im, Complex.one_im, zero_add, mul_comm Complex.I (α : ℂ),
      Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at h
  have hsc := Real.sin_sq_add_cos_sq α
  nlinarith [hcos, hsc]

/-- Exact trace distance `traceDistance |+_α⟩⟨+_α| |+⟩⟨+| = |sin (α / 2)|`
(`arXiv:2603.09368`, line 404). -/
theorem traceDistance_plusPhase_plus (α : ℝ) :
    traceDistance (pureState (plusPhaseState α)) (pureState plusState) = |Real.sin (α / 2)| := by
  rw [traceDistance_comm, traceDistance_pureState norm_plusState (norm_plusPhaseState α),
    norm_inner_plusState_plusPhaseState_sq, ← Real.sin_sq, Real.sqrt_sq_eq_abs]

/-- The `k`-qubit uniform superposition `|+⟩^{\otimes k}`. -/
noncomputable def plusTensor (k : ℕ) : EuclideanSpace ℂ (QubitBasis k) :=
  WithLp.toLp 2 fun _ => (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ)

/-- The `k`-qubit state `|+⟩^{\otimes (k - 1)} ⊗ |+_α⟩` obtained by applying `P(α)` to the last
qubit of `|+⟩^{\otimes k}`. -/
noncomputable def plusPhaseTensor (k : ℕ) (hk : 0 < k) (α : ℝ) :
    EuclideanSpace ℂ (QubitBasis k) :=
  WithLp.toLp 2 fun x =>
    (if x ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Complex.exp (Complex.I * α) else 1) *
      (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ)

/-- The last-qubit phase gate `I_2^{\otimes (k - 1)} ⊗ P(α)` on `k` qubits. -/
noncomputable def lastQubitPhaseGate (k : ℕ) (hk : 0 < k) (α : ℝ) :
    Matrix (QubitBasis k) (QubitBasis k) ℂ :=
  Matrix.diagonal fun x =>
    if x ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Complex.exp (Complex.I * α) else 1

/-- Entrywise formula for `lastQubitPhaseGate k hk α`. -/
theorem lastQubitPhaseGate_apply (k : ℕ) (hk : 0 < k) (α : ℝ) (x y : QubitBasis k) :
    lastQubitPhaseGate k hk α x y =
      if x = y then
        (if x ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Complex.exp (Complex.I * α) else 1)
      else 0 := by
  by_cases h : x = y <;> simp [lastQubitPhaseGate, h]

/-- `plusTensor k` has unit norm. -/
theorem norm_plusTensor (k : ℕ) : ‖plusTensor k‖ = 1 := by
  have hsq : ‖plusTensor k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusTensor, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (plusTensor k)]

/-- `plusPhaseTensor k hk α` has unit norm. -/
theorem norm_plusPhaseTensor (k : ℕ) (hk : 0 < k) (α : ℝ) : ‖plusPhaseTensor k hk α‖ = 1 := by
  have hsq : ‖plusPhaseTensor k hk α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : QubitBasis k) :
        ‖(plusPhaseTensor k hk α).ofLp x‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
      simp only [plusPhaseTensor, WithLp.ofLp_toLp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      split_ifs <;>
        simp [Complex.norm_exp_I_mul_ofReal, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (plusPhaseTensor k hk α)]

/-- `lastQubitPhaseGate k hk α` is unitary. -/
theorem lastQubitPhaseGate_mem_unitaryGroup (k : ℕ) (hk : 0 < k) (α : ℝ) :
    lastQubitPhaseGate k hk α ∈ Matrix.unitaryGroup (QubitBasis k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold lastQubitPhaseGate
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext x
  by_cases hx : x ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = true
  · simp [hx, Complex.conj_mul', Complex.norm_exp_I_mul_ofReal]
  · simp [hx]

/-- Applying `lastQubitPhaseGate k hk α` to `plusTensor k` yields `plusPhaseTensor k hk α`. -/
theorem lastQubitPhaseGate_mulVec_plusTensor (k : ℕ) (hk : 0 < k) (α : ℝ) :
    (lastQubitPhaseGate k hk α).toEuclideanLin (plusTensor k) = plusPhaseTensor k hk α := by
  ext x
  change (lastQubitPhaseGate k hk α *ᵥ (plusTensor k).ofLp) x = (plusPhaseTensor k hk α).ofLp x
  simp [lastQubitPhaseGate, plusTensor, plusPhaseTensor, Matrix.mulVec_diagonal]

/-- Basis equivalence splitting `Fin k → Bool` into the first `k - 1` qubits and the last qubit. -/
def qubitSplitEquiv (k : ℕ) (hk : 0 < k) : QubitBasis k ≃ QubitBasis (k - 1) × Bool where
  toFun x := (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le k 1)⟩,
    x ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
  invFun p i :=
    if h : i.1 < k - 1 then p.1 ⟨i.1, h⟩ else p.2
  left_inv x := by
    funext i
    by_cases h : i.1 < k - 1
    · simp [h]
    · have hi : i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
        Fin.ext (show i.1 = k - 1 by have := i.2; omega)
      subst hi
      simp
  right_inv p := by
    ext i
    · simp [i.2]
    · simp

/-- Under `qubitSplitEquiv`, `pureState (plusTensor k)` factors as
`pureState (plusTensor (k - 1)) ⊗ₖ pureState plusState`. -/
theorem reindex_pureState_plusTensor (k : ℕ) (hk : 0 < k) :
    Matrix.reindex (qubitSplitEquiv k hk) (qubitSplitEquiv k hk) (pureState (plusTensor k)) =
      pureState (plusTensor (k - 1)) ⊗ₖ pureState plusState := by
  have hpow : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt ((2 : ℝ) ^ (k - 1)) * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity), ← pow_succ, Nat.sub_add_cancel hk]
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pureState_apply, kroneckerMap_apply,
    plusTensor, plusState, Complex.star_def, hpow, mul_inv, Complex.ofReal_mul, map_mul,
    Complex.conj_ofReal]
  ring

/-- Under `qubitSplitEquiv`, `pureState (plusPhaseTensor k hk α)` factors as
`pureState (plusTensor (k - 1)) ⊗ₖ pureState (plusPhaseState α)`. -/
theorem reindex_pureState_plusPhaseTensor (k : ℕ) (hk : 0 < k) (α : ℝ) :
    Matrix.reindex (qubitSplitEquiv k hk) (qubitSplitEquiv k hk)
        (pureState (plusPhaseTensor k hk α)) =
      pureState (plusTensor (k - 1)) ⊗ₖ pureState (plusPhaseState α) := by
  have hpow : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt ((2 : ℝ) ^ (k - 1)) * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity), ← pow_succ, Nat.sub_add_cancel hk]
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  have hlast₁ : (qubitSplitEquiv k hk).symm (x₁, b₁) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = b₁ := by
    simp [qubitSplitEquiv]
  have hlast₂ : (qubitSplitEquiv k hk).symm (x₂, b₂) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = b₂ := by
    simp [qubitSplitEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pureState_apply, kroneckerMap_apply,
    plusPhaseTensor, plusTensor, plusPhaseState, hlast₁, hlast₂, hpow, mul_inv, Complex.ofReal_mul]
  cases b₁ <;> cases b₂ <;> simp [star_mul'] <;> ring

/-- Exact fidelity `F(|+⟩^{\otimes(k-1)} ⊗ |+_α⟩, |+⟩^{\otimes k}) = cos(α / 2)²`. -/
theorem fidelity_plusPhaseTensor_plusTensor (k : ℕ) (hk : 0 < k) (α : ℝ) :
    fidelity (pureState (plusPhaseTensor k hk α)) (pureState (plusTensor k)) =
      Real.cos (α / 2) ^ 2 := by
  rw [fidelity_pureState (norm_plusPhaseTensor k hk α) (norm_plusTensor k),
    ← inner_conj_symm (plusPhaseTensor k hk α) (plusTensor k), RCLike.norm_conj]
  have hin : inner ℂ (plusTensor k) (plusPhaseTensor k hk α) =
      inner ℂ plusState (plusPhaseState α) := by
    have hpow : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt ((2 : ℝ) ^ (k - 1)) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity), ← pow_succ, Nat.sub_add_cancel hk]
    have hinv : (((Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ (k - 1)))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ (k - 1))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hreidx : inner ℂ (plusTensor k) (plusPhaseTensor k hk α) =
        ∑ p : QubitBasis (k - 1) × Bool,
          (plusPhaseTensor k hk α).ofLp ((qubitSplitEquiv k hk).symm p) *
            star ((plusTensor k).ofLp ((qubitSplitEquiv k hk).symm p)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact (Equiv.sum_comp (qubitSplitEquiv k hk).symm _).symm
    rw [hreidx, Fintype.sum_prod_type]
    have hinner_b (x : QubitBasis (k - 1)) :
        ∑ b : Bool, (plusPhaseTensor k hk α).ofLp ((qubitSplitEquiv k hk).symm (x, b)) *
            star ((plusTensor k).ofLp ((qubitSplitEquiv k hk).symm (x, b))) =
          ((2 : ℂ) ^ (k - 1))⁻¹ * inner ℂ plusState (plusPhaseState α) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool, Fintype.sum_bool]
      have ht : (qubitSplitEquiv k hk).symm (x, true)
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = true := by
        simp [qubitSplitEquiv]
      have hf : (qubitSplitEquiv k hk).symm (x, false)
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = false := by
        simp [qubitSplitEquiv]
      simp only [plusPhaseTensor, plusTensor, plusState, plusPhaseState, ht, hf, ↓reduceIte,
        Bool.false_eq_true, Pi.star_apply, Complex.star_def, hpow, mul_inv, Complex.ofReal_mul,
        map_mul, Complex.conj_ofReal]
      rw [← hinv]
      ring
    simp_rw [hinner_b]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℂ) ^ (k - 1) ≠ 0), one_mul]
  rw [hin, norm_inner_plusState_plusPhaseState_sq]

/-- Exact trace distance `traceDistance (|+⟩^{\otimes(k-1)} ⊗ |+_α⟩) |+⟩^{\otimes k} =
|sin (α / 2)|` (`arXiv:2603.09368`, lines 383 & 605). -/
theorem traceDistance_plusPhaseTensor_plusTensor (k : ℕ) (hk : 0 < k) (α : ℝ) :
    traceDistance (pureState (plusPhaseTensor k hk α)) (pureState (plusTensor k)) =
      |Real.sin (α / 2)| := by
  rw [← traceDistance_reindex (qubitSplitEquiv k hk), reindex_pureState_plusPhaseTensor k hk α,
    reindex_pureState_plusTensor k hk,
    traceDistance_kronecker_left (isDensityMatrix_pureState (norm_plusTensor (k - 1))),
    traceDistance_plusPhase_plus α]

/-- Numerical-range lower bound for any diagonal `{1, e^{iα}}`-eigenvalue operator
(`arXiv:2603.09368`, lines 234–241): for any predicate `p : ι → Prop` and any unit vector `u`,
`‖⟪u, diag(if p i then e^{iα} else 1) u⟫‖² ≥ cos(α / 2)²`. -/
theorem norm_inner_diagPhase_sq_ge_cos_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (α : ℝ)
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    Real.cos (α / 2) ^ 2 ≤
      ‖inner ℂ u (WithLp.toLp 2 (Matrix.diagonal (fun i =>
        if p i then Complex.exp (Complex.I * α) else 1) *ᵥ u.ofLp))‖ ^ 2 := by
  let S0 : Finset ι := Finset.univ.filter (fun i => ¬ p i)
  let S1 : Finset ι := Finset.univ.filter p
  let lam : ℝ := ∑ i ∈ S0, ‖u.ofLp i‖ ^ 2
  let mu : ℝ := ∑ i ∈ S1, ‖u.ofLp i‖ ^ 2
  have hsum : lam + mu = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h1
    have h2 : ∑ i : ι, ‖u.ofLp i‖ ^ 2 = lam + mu := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i => ‖u.ofLp i‖ ^ 2)).symm
    linarith
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmu0 : 0 ≤ mu := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hin : inner ℂ u (WithLp.toLp 2 (Matrix.diagonal (fun i =>
        if p i then Complex.exp (Complex.I * α) else 1) *ᵥ u.ofLp)) =
      (lam : ℂ) + (mu : ℂ) * Complex.exp (Complex.I * α) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ p
      (fun i => (Matrix.diagonal (fun j => if p j then Complex.exp (Complex.I * α) else 1) *ᵥ
        u.ofLp) i * star (u.ofLp i))).symm
    change ∑ i : ι, (Matrix.diagonal (fun j => if p j then Complex.exp (Complex.I * α) else 1) *ᵥ
        u.ofLp) i * star (u.ofLp i) = _
    rw [hsplit, add_comm]
    congr 1
    · push_cast [lam]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnp : ¬ p i := (Finset.mem_filter.mp hi).2
      simp only [Matrix.mulVec_diagonal, hnp, ↓reduceIte, one_mul, Complex.star_def,
        Complex.mul_conj']
    · push_cast [mu]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hp : p i := (Finset.mem_filter.mp hi).2
      simp only [Matrix.mulVec_diagonal, hp, ↓reduceIte, Complex.star_def]
      calc
        Complex.exp (Complex.I * α) * u.ofLp i * starRingEnd ℂ (u.ofLp i)
            = (u.ofLp i * starRingEnd ℂ (u.ofLp i)) * Complex.exp (Complex.I * α) := by ring
        _ = ((‖u.ofLp i‖ : ℂ) ^ 2) * Complex.exp (Complex.I * α) := by
            rw [Complex.mul_conj']
  rw [hin, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((lam : ℂ) + (mu : ℂ) * Complex.exp (Complex.I * α)).re = lam + mu * Real.cos α := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I_re]
  have him : ((lam : ℂ) + (mu : ℂ) * Complex.exp (Complex.I * α)).im = mu * Real.sin α := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I (α : ℂ),
      Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at h
  have hsc := Real.sin_sq_add_cos_sq α
  have hcos_le : Real.cos (α / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (α / 2)
  have h4 : 4 * lam * mu ≤ 1 := by nlinarith [sq_nonneg (lam - mu)]
  have hexpand : (lam + mu * Real.cos α) * (lam + mu * Real.cos α) +
      (mu * Real.sin α) * (mu * Real.sin α) =
      1 - 4 * lam * mu * (1 - Real.cos (α / 2) ^ 2) := by
    have hsum_sq : (lam + mu) ^ 2 = 1 := by rw [hsum, one_pow]
    calc
      (lam + mu * Real.cos α) * (lam + mu * Real.cos α) + (mu * Real.sin α) * (mu * Real.sin α)
          = lam ^ 2 + 2 * lam * mu * Real.cos α + mu ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by
            ring
      _ = lam ^ 2 + 2 * lam * mu * (2 * Real.cos (α / 2) ^ 2 - 1) + mu ^ 2 * 1 := by
            rw [hsc, hcos]
      _ = (lam + mu) ^ 2 - 4 * lam * mu * (1 - Real.cos (α / 2) ^ 2) := by ring
      _ = 1 - 4 * lam * mu * (1 - Real.cos (α / 2) ^ 2) := by rw [hsum_sq]
  rw [hexpand]
  nlinarith [hcos_le, h4]

end QubitStatesAndPhaseGate

/-! ### `n`-fold tensor products of pure states and density matrices -/

section TensorProducts

/-- Computational basis of `n` registers of `k` qubits (`2^{kn}` basis states). -/
abbrev RegBasis (k n : ℕ) : Type := Fin n → QubitBasis k

/-- `n`-fold tensor product of pure states `χ : Fin n → ℂ^ι` on `ℂ^{Fin n → ι}`. -/
noncomputable def tensorPureState {n : ℕ} {ι : Type*} (χ : Fin n → EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin n → ι) :=
  WithLp.toLp 2 fun x => ∏ j : Fin n, (χ j).ofLp (x j)

/-- `n`-fold tensor product of matrices `M : Fin n → Matrix ι ι ℂ`. -/
def tensorMatrix {n : ℕ} {ι : Type*} (M : Fin n → Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun x y => ∏ j : Fin n, M j (x j) (y j)

/-- Inner product of `n`-fold tensor product pure states factors as the product of inner
products. -/
theorem inner_tensorPureState {n : ℕ} {ι : Type*} [Fintype ι]
    (u v : Fin n → EuclideanSpace ℂ ι) :
    inner ℂ (tensorPureState u) (tensorPureState v) = ∏ j : Fin n, inner ℂ (u j) (v j) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tensorPureState,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j a => (v j).ofLp a * star ((u j).ofLp a)).symm

/-- Norm of an `n`-fold tensor product pure state is the product of norms. -/
theorem norm_tensorPureState {n : ℕ} {ι : Type*} [Fintype ι]
    (u : Fin n → EuclideanSpace ℂ ι) :
    ‖tensorPureState u‖ = ∏ j : Fin n, ‖u j‖ := by
  have h := inner_tensorPureState u u
  have hsq : ‖tensorPureState u‖ ^ 2 = (∏ j : Fin n, ‖u j‖) ^ 2 := by
    apply Complex.ofReal_injective
    have hlhs : ((‖tensorPureState u‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (tensorPureState u) (tensorPureState u) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hlhs, h, Complex.ofReal_pow, Complex.ofReal_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [inner_self_eq_norm_sq_to_K]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp hsq

/-- `tensorMatrix` of pure states equals `pureState` of `tensorPureState`. -/
theorem tensorMatrix_pureState {n : ℕ} {ι : Type*} (u : Fin n → EuclideanSpace ℂ ι) :
    tensorMatrix (fun j => pureState (u j)) = pureState (tensorPureState u) := by
  ext x y
  simp [tensorMatrix, pureState_apply, tensorPureState, Finset.prod_mul_distrib]

/-- `tensorMatrix` preserves positive semidefiniteness. -/
theorem posSemidef_tensorMatrix {n : ℕ} {ι : Type*} [Finite ι]
    {M : Fin n → Matrix ι ι ℂ} (hM : ∀ j, (M j).PosSemidef) :
    (tensorMatrix M).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  induction n with
  | zero =>
    have heq : tensorMatrix M = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [tensorMatrix]
    rw [heq]
    exact PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> rfl }
    have hkron : (M 0 ⊗ₖ tensorMatrix (fun j : Fin n => M j.succ)).PosSemidef :=
      (hM 0).kronecker (ih fun j => hM j.succ)
    have hsub := hkron.submatrix e
    convert hsub using 1
    ext x y
    simp [tensorMatrix, e, Fin.prod_univ_succ]

/-- `tensorMatrix` of density matrices is a density matrix. -/
theorem isDensityMatrix_tensorMatrix {n : ℕ} {ι : Type*} [Fintype ι]
    {M : Fin n → Matrix ι ι ℂ} (hM : ∀ j, IsDensityMatrix (M j)) :
    IsDensityMatrix (tensorMatrix M) where
  posSemidef := posSemidef_tensorMatrix fun j => (hM j).posSemidef
  trace_eq_one := by
    rw [Matrix.trace]
    have hprod : ∑ x : Fin n → ι, ∏ j : Fin n, M j (x j) (x j) =
        ∏ j : Fin n, ∑ a : ι, M j a a :=
      (Fintype.prod_sum fun j a => M j a a).symm
    change ∑ x : Fin n → ι, ∏ j : Fin n, M j (x j) (x j) = 1
    rw [hprod]
    exact Finset.prod_eq_one fun j _ => (hM j).trace_eq_one

end TensorProducts

/-! ### Elementary real-analysis inequalities (Jensen, Bernoulli, Cauchy–Schwarz) -/

section RealInequalities

/-- Cauchy–Schwarz maximization (`arXiv:2603.09368`, line 310):
for `p ∈ [0, 1]` and `a, b ≥ 0`, `(√p · a + √(1 - p) · b)² ≤ a² + b²`. -/
theorem cauchy_schwarz_sqrt_mix {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Real.sqrt p * a + Real.sqrt (1 - p) * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have h0 : 0 ≤ (Real.sqrt p * b - Real.sqrt (1 - p) * a) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have h2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp1)
  nlinarith

/-- Bernoulli's inequality for real exponents `N ≥ 1` (`arXiv:2603.09368`, lines 322 & 408):
for `0 ≤ s ≤ 1` and `1 ≤ N`, `1 - N * s ≤ (1 - s) ^ N`. -/
theorem one_sub_mul_le_rpow {s N : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hN : 1 ≤ N) :
    1 - N * s ≤ (1 - s) ^ N := by
  by_cases h1 : s = 1
  · subst h1
    rw [sub_self, Real.zero_rpow (by linarith : N ≠ 0)]
    linarith
  have hpos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 h1)
  by_cases hs0' : s = 0
  · subst hs0'
    simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
  let g : ℝ → ℝ := fun t => (1 - t) ^ N
  have hcont : ContinuousOn g (Set.Icc 0 s) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl hne))
  have hderiv : ∀ t ∈ Set.Ioo 0 s, HasDerivAt g (-N * (1 - t) ^ (N - 1)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hr := hd.rpow_const (Or.inl h1t.ne') (p := N)
    convert hr using 1
    ring
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g _ hs_pos hcont hderiv
  have hc1 : 1 - c ≤ 1 := by linarith [hc.1]
  have hc0 : 0 ≤ 1 - c := by linarith [hc.2]
  have hpow_le : (1 - c) ^ (N - 1) ≤ 1 :=
    Real.rpow_le_one hc0 hc1 (sub_nonneg.mpr hN)
  have hslope : -N ≤ -N * (1 - c) ^ (N - 1) := by nlinarith
  have hgs : g s - g 0 = s * (-N * (1 - c) ^ (N - 1)) := by
    rw [hmv, sub_zero]
    field_simp [hs_pos.ne']
  have hg0 : g 0 = 1 := by simp [g]
  nlinarith [hgs, hg0, hslope]

/-- Supporting-line bound for the concave function `f(x) = √(1 - c^x)` when `0 < c < 1` and
`0 < N`: for all `x ≥ 0`, `√(1 - c^x) ≤ √(1 - c^N) + f'(N) * (x - N)`. -/
private theorem sqrt_one_sub_rpow_le_tangent {c N x : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hN : 0 < N) (hx : 0 ≤ x) :
    Real.sqrt (1 - c ^ x) ≤
      Real.sqrt (1 - c ^ N) +
        ((-Real.log c) * c ^ N / (2 * Real.sqrt (1 - c ^ N))) * (x - N) := by
  let a : ℝ := -Real.log c
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hc0 hc1)
  let f : ℝ → ℝ := fun t => Real.sqrt (1 - c ^ t)
  let df : ℝ → ℝ := fun t => a * c ^ t / (2 * Real.sqrt (1 - c ^ t))
  have hlt1 : ∀ {t : ℝ}, 0 < t → c ^ t < 1 := fun ht => Real.rpow_lt_one hc0.le hc1 ht
  have hderiv : ∀ t, 0 < t → HasDerivAt f (df t) t := by
    intro t ht
    have hsub_pos : 0 < 1 - c ^ t := sub_pos.mpr (hlt1 ht)
    have hpow : HasDerivAt (fun y : ℝ => c ^ y) (Real.log c * 1 * c ^ t) t :=
      (hasDerivAt_id t).const_rpow hc0
    have h1 : HasDerivAt (fun y : ℝ => 1 - c ^ y) (-(Real.log c * 1 * c ^ t)) t :=
      hpow.const_sub 1
    have hsq := h1.sqrt hsub_pos.ne'
    convert hsq using 1
    dsimp only [df, a]
    ring
  have hdf_anti : ∀ {s t : ℝ}, 0 < s → s ≤ t → df t ≤ df s := by
    intro s t hs hst
    have hcs : c ^ t ≤ c ^ s := Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hst
    have hden_s : 0 < 2 * Real.sqrt (1 - c ^ s) := by
      have := Real.sqrt_pos.mpr (sub_pos.mpr (hlt1 hs))
      linarith
    have hden_le : 2 * Real.sqrt (1 - c ^ s) ≤ 2 * Real.sqrt (1 - c ^ t) := by
      have := Real.sqrt_le_sqrt (by linarith : 1 - c ^ s ≤ 1 - c ^ t)
      linarith
    have hnum_le : a * c ^ t ≤ a * c ^ s := mul_le_mul_of_nonneg_left hcs ha_pos.le
    calc
      a * c ^ t / (2 * Real.sqrt (1 - c ^ t))
          ≤ a * c ^ s / (2 * Real.sqrt (1 - c ^ t)) :=
            div_le_div_of_nonneg_right hnum_le (by linarith)
      _ ≤ a * c ^ s / (2 * Real.sqrt (1 - c ^ s)) :=
            div_le_div_of_nonneg_left (by positivity) hden_s hden_le
  have hcont : ContinuousOn f (Set.Ici 0) := by
    intro t _
    exact ((continuousAt_const.sub (Real.continuousAt_const_rpow hc0.ne')).sqrt).continuousWithinAt
  rcases lt_trichotomy x N with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f df hlt
      (hcont.mono fun t ht => hx.trans ht.1)
      (fun t ht => hderiv t (lt_of_le_of_lt hx ht.1))
    have hle : df N ≤ df ξ := hdf_anti (lt_of_le_of_lt hx hξ.1) hξ.2.le
    have hdiff : f N - f x = (N - x) * df ξ := by
      rw [hmv]
      field_simp [(sub_pos.mpr hlt).ne']
    nlinarith [hdiff, hle]
  · simp
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f df hgt
      (hcont.mono fun t ht => hN.le.trans ht.1)
      (fun t ht => hderiv t (hN.trans ht.1))
    have hle : df ξ ≤ df N := hdf_anti hN hξ.1.le
    have hdiff : f x - f N = (x - N) * df ξ := by
      rw [hmv]
      field_simp [(sub_pos.mpr hgt).ne']
    nlinarith [hdiff, hle]

/-- Countable Jensen inequality for `n ↦ √(1 - c^n)` (`arXiv:2603.09368`, equation (3)):
for any probability distribution `Ω : ℕ → ℝ` with finite expectation `N = ∑' n, n * Ω n` and any
`c ∈ [0, 1]`, `∑' n, Ω n * √(1 - c^n) ≤ √(1 - c^N)`. -/
theorem jensen_sqrt_one_sub_rpow {Ω : ℕ → ℝ} (hΩ_nn : ∀ n, 0 ≤ Ω n)
    (hΩ_sum : Summable Ω) (hΩ_one : ∑' n, Ω n = 1)
    (hN_sum : Summable (fun n : ℕ => (n : ℝ) * Ω n))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∑' n : ℕ, Ω n * Real.sqrt (1 - c ^ n) ≤
      Real.sqrt (1 - c ^ (∑' n : ℕ, (n : ℝ) * Ω n)) := by
  let N : ℝ := ∑' n : ℕ, (n : ℝ) * Ω n
  have hN_nn : 0 ≤ N := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (hΩ_nn n)
  have hterm_le_Ω (n : ℕ) : Ω n * Real.sqrt (1 - c ^ n) ≤ Ω n := by
    have hle1 : Real.sqrt (1 - c ^ n) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [pow_nonneg hc0 n])
    nlinarith [hΩ_nn n]
  have hterm_nn (n : ℕ) : 0 ≤ Ω n * Real.sqrt (1 - c ^ n) :=
    mul_nonneg (hΩ_nn n) (Real.sqrt_nonneg _)
  have hsum_lhs : Summable (fun n : ℕ => Ω n * Real.sqrt (1 - c ^ n)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le_Ω hΩ_sum
  by_cases hN0 : N = 0
  · have hzero : ∀ n : ℕ, 0 < n → Ω n = 0 := by
      intro n hn
      have hle : (n : ℝ) * Ω n ≤ N :=
        Summable.le_tsum hN_sum n (fun m _ => mul_nonneg (Nat.cast_nonneg m) (hΩ_nn m))
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      nlinarith [hΩ_nn n]
    have hlhs : ∑' n : ℕ, Ω n * Real.sqrt (1 - c ^ n) = 0 := by
      have hfn : (fun n : ℕ => Ω n * Real.sqrt (1 - c ^ n)) = fun _ => 0 := by
        funext n
        cases n with
        | zero => simp
        | succ m => rw [hzero (m + 1) (Nat.succ_pos m), zero_mul]
      rw [hfn, tsum_zero]
    rw [hlhs]
    exact Real.sqrt_nonneg _
  have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
  by_cases hc0' : c = 0
  · subst hc0'
    change ∑' n : ℕ, Ω n * Real.sqrt (1 - (0 : ℝ) ^ n) ≤ Real.sqrt (1 - (0 : ℝ) ^ N)
    rw [Real.zero_rpow hN_pos.ne', sub_zero, Real.sqrt_one]
    calc
      ∑' n : ℕ, Ω n * Real.sqrt (1 - (0 : ℝ) ^ n) ≤ ∑' n : ℕ, Ω n :=
        hsum_lhs.tsum_le_tsum hterm_le_Ω hΩ_sum
      _ = 1 := hΩ_one
  by_cases hc1' : c = 1
  · subst hc1'
    simp
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc0')
  have hc_lt1 : c < 1 := lt_of_le_of_ne hc1 hc1'
  let slope : ℝ := (-Real.log c) * c ^ N / (2 * Real.sqrt (1 - c ^ N))
  have hbound (n : ℕ) :
      Ω n * Real.sqrt (1 - c ^ n) ≤
        (Real.sqrt (1 - c ^ N) - slope * N) * Ω n + slope * ((n : ℝ) * Ω n) := by
    have htan := sqrt_one_sub_rpow_le_tangent hc_pos hc_lt1 hN_pos (Nat.cast_nonneg n)
    rw [Real.rpow_natCast] at htan
    have hmul := mul_le_mul_of_nonneg_left htan (hΩ_nn n)
    linarith
  have hsum_rhs : Summable (fun n : ℕ =>
      (Real.sqrt (1 - c ^ N) - slope * N) * Ω n + slope * ((n : ℝ) * Ω n)) :=
    (hΩ_sum.mul_left _).add (hN_sum.mul_left _)
  calc
    ∑' n : ℕ, Ω n * Real.sqrt (1 - c ^ n)
        ≤ ∑' n : ℕ, ((Real.sqrt (1 - c ^ N) - slope * N) * Ω n + slope * ((n : ℝ) * Ω n)) :=
          hsum_lhs.tsum_le_tsum hbound hsum_rhs
    _ = (Real.sqrt (1 - c ^ N) - slope * N) * (∑' n : ℕ, Ω n) +
          slope * (∑' n : ℕ, (n : ℝ) * Ω n) := by
          rw [Summable.tsum_add (hΩ_sum.mul_left _) (hN_sum.mul_left _),
            tsum_mul_left, tsum_mul_left]
    _ = Real.sqrt (1 - c ^ N) := by
          rw [hΩ_one]
          change (Real.sqrt (1 - c ^ N) - slope * N) * 1 + slope * N = Real.sqrt (1 - c ^ N)
          ring

end RealInequalities

end Papers.arxiv_2603_09368
