module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.Foundations
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Hierarchy of Quantum Distance Measures and Preliminary Metric Predicates

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Section 2.3 and Section 3.1):

1. **Geometric distances**: `hilbertSpaceDist`, `transitionProb`, `projectiveTransitionProb`,
   `fubiniStudyTensor`, and `fubiniStudyDist_ofNeZero`.
2. **Operational trace distance**: `traceDist`, metric properties, unitary invariance, CPTP and
   partial-trace contractivity, POVM total-variation bound, and pure-state formula
   `traceDist_pureStateMat` (`D_tr(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ|φ⟩|²) = sin d_FS`).
3. **Quantum fidelity and Bures distance**: `fidelity`, `buresDist`, `buresDistPure`,
   `buresDistPure_eq_two_mul_sin_half`, metric laws, and pure-state Fuchs–van de Graaf bounds
   `pure_fuchs_van_de_graaf`.
4. **Entanglement-sensitive distance and Section 3.1 metric predicates**: `entanglementEntropy`,
   `entanglementDist`, `entanglementDist_triangle`, and `IsProjectiveMetric`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 2.3
and Subsection 3.1.
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexOrder InnerProductSpace Kronecker LinearAlgebra.Projectivization MatrixOrder

namespace Papers.arxiv_2603_00406

/-! ### 1. Geometric Distances on Hilbert and Projective Spaces -/

section GeometricDistances

/-- Hilbert-space Euclidean norm distance `‖ψ - φ‖`. -/
def hilbertSpaceDist {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) : ℝ := ‖ψ - φ‖
theorem hilbertSpaceDist_def {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    hilbertSpaceDist ψ φ = ‖ψ - φ‖ := by unfold hilbertSpaceDist; rfl

theorem hilbertSpaceDist_neg_unit {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) : hilbertSpaceDist (-ψ) ψ = 2 := by
  unfold hilbertSpaceDist
  rw [show -ψ - ψ = (-2 : ℂ) • ψ by rw [sub_eq_add_neg]; module,
    norm_smul, norm_neg, Complex.norm_ofNat, hψ, mul_one]

/-- Transition probability `|⟨ψ | φ⟩|²` between Hilbert-space vectors. -/
def transitionProb {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) : ℝ := ‖⟪ψ, φ⟫_ℂ‖ ^ 2
theorem transitionProb_def {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    transitionProb ψ φ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by unfold transitionProb; rfl

/-- Projective transition probability `|⟨ψ | φ⟩|²` on `ComplexProjectiveSpace n`. -/
def projectiveTransitionProb {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2

theorem projectiveTransitionProb_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    projectiveTransitionProb p q = TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2 := by
  unfold projectiveTransitionProb; rfl

@[simp, grind =]
theorem projectiveTransitionProb_mk {n : ℕ}
    (v w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projectiveTransitionProb (TauCeti.ComplexProjectiveSpace.mk n v)
        (TauCeti.ComplexProjectiveSpace.mk n w) =
      transitionProb (v : EuclideanSpace ℂ (Fin (n + 1))) w := by
  rw [projectiveTransitionProb_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  unfold transitionProb; rfl

theorem projectiveTransitionProb_nonneg {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    0 ≤ projectiveTransitionProb p q := by rw [projectiveTransitionProb_def]; exact sq_nonneg _

theorem projectiveTransitionProb_le_one {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    projectiveTransitionProb p q ≤ 1 := by
  rw [projectiveTransitionProb_def]
  nlinarith [TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q,
    TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q]

theorem fubiniStudyDist_ofNeZero {n : ℕ} {ψ φ : EuclideanSpace ℂ (Fin (n + 1))}
    (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (TauCeti.ComplexProjectiveSpace.ofNeZero ψ hψ)
        (TauCeti.ComplexProjectiveSpace.ofNeZero φ hφ) =
      Real.arccos (‖⟪ψ, φ⟫_ℂ‖ / (‖ψ‖ * ‖φ‖)) := by
  rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    TauCeti.ComplexProjectiveSpace.ofNeZero_def, TauCeti.ComplexProjectiveSpace.ofNeZero_def,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  simp only [NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  congr 1; ring

/-- Fubini–Study quadratic form `‖δψ‖² - |⟨ψ | δψ⟩|²` at a representative `ψ`. -/
def fubiniStudyTensor {ι : Type*} [Fintype ι] (ψ δψ : EuclideanSpace ℂ ι) : ℝ :=
  ‖δψ‖ ^ 2 - ‖⟪ψ, δψ⟫_ℂ‖ ^ 2
theorem fubiniStudyTensor_def {ι : Type*} [Fintype ι] (ψ δψ : EuclideanSpace ℂ ι) :
    fubiniStudyTensor ψ δψ = ‖δψ‖ ^ 2 - ‖⟪ψ, δψ⟫_ℂ‖ ^ 2 := by unfold fubiniStudyTensor; rfl

theorem fubiniStudyTensor_nonneg {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (δψ : EuclideanSpace ℂ ι) : 0 ≤ fubiniStudyTensor ψ δψ := by
  have hcs : ‖⟪ψ, δψ⟫_ℂ‖ ≤ ‖δψ‖ := (norm_inner_le_norm ψ δψ).trans_eq (by rw [hψ, one_mul])
  unfold fubiniStudyTensor; nlinarith [norm_nonneg ⟪ψ, δψ⟫_ℂ, norm_nonneg δψ]

theorem fubiniStudyTensor_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ δψ : EuclideanSpace ℂ ι) :
    fubiniStudyTensor (Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ)
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U δψ) = fubiniStudyTensor ψ δψ := by
  unfold fubiniStudyTensor; rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]

end GeometricDistances

/-! ### 2. Trace Distance and Pure-State Formula -/

section TraceDistance

/-- Trace distance `D_tr(ρ, σ) = (1 / 2) ‖ρ - σ‖₁` between matrices in `Matrix ι ι ℂ`. -/
def traceDist {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : ℝ := (1 / 2 : ℝ) * (ρ - σ).traceNorm

theorem traceDist_def {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) :
    traceDist ρ σ = (1 / 2 : ℝ) * (ρ - σ).traceNorm := by unfold traceDist; rfl

theorem traceDist_nonneg {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : 0 ≤ traceDist ρ σ := by
  rw [traceDist_def]; exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

@[simp, grind =]
theorem traceDist_self {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : traceDist ρ ρ = 0 := by
  simp [traceDist_def]

theorem traceDist_comm {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) :
    traceDist ρ σ = traceDist σ ρ := by
  rw [traceDist_def, traceDist_def, ← neg_sub ρ σ, Matrix.traceNorm_neg]

@[simp, grind =]
theorem traceDist_eq_zero_iff {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ} :
    traceDist ρ σ = 0 ↔ ρ = σ := by
  rw [traceDist_def, mul_eq_zero, or_iff_right (by norm_num), Matrix.traceNorm_eq_zero_iff,
    sub_eq_zero]

theorem traceDist_triangle {ι : Type*} [Fintype ι] (ρ σ τ : Matrix ι ι ℂ) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  rw [traceDist_def, traceDist_def, traceDist_def, ← mul_add, show ρ - τ = (ρ - σ) + (σ - τ) by
    abel]
  exact mul_le_mul_of_nonneg_left (Matrix.traceNorm_add_le _ _) (by norm_num)

theorem traceDist_le_one {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : traceDist ρ σ ≤ 1 := by
  rw [traceDist_def]
  have htri : (ρ - σ).traceNorm ≤ ρ.traceNorm + σ.traceNorm := by
    rw [sub_eq_add_neg]; simpa only [Matrix.traceNorm_neg] using Matrix.traceNorm_add_le ρ (-σ)
  rw [hρ.posSemidef.traceNorm_eq_re_trace, hσ.posSemidef.traceNorm_eq_re_trace,
    hρ.re_trace, hσ.re_trace] at htri; linarith

@[simp, grind =]
theorem traceDist_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    traceDist ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ)
        ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ) = traceDist ρ σ := by
  have hUs : ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ)ᴴ := rfl
  rw [traceDist_def, traceDist_def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← hUs,
    Matrix.traceNorm_mul_unitary _ (star U), Matrix.traceNorm_unitary_mul U]

theorem traceDist_apply_le_of_isPositiveTracePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsPositiveTracePreserving Φ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ := by
  rw [traceDist_def, traceDist_def, ← map_sub]
  exact mul_le_mul_of_nonneg_left (hΦ.traceNorm_apply_le (hρ.sub hσ)) (by norm_num)

theorem traceDist_krausChannel_le {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] (Φ : KrausChannel ι κ α)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceDist (Φ.apply ρ) (Φ.apply σ) ≤ traceDist ρ σ := by
  simpa only [KrausChannel.toLinearMap_apply] using
    traceDist_apply_le_of_isPositiveTracePreserving Φ.isCPTP.to_isPositiveTracePreserving hρ hσ

theorem traceDist_partialTraceRight_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceDist ρ.partialTraceRight σ.partialTraceRight ≤ traceDist ρ σ := by
  have hsub : ρ.partialTraceRight - σ.partialTraceRight = (ρ - σ).partialTraceRight := by
    ext i j; simp [Matrix.partialTraceRight_apply, Finset.sum_sub_distrib]
  rw [traceDist_def, traceDist_def, hsub]
  exact mul_le_mul_of_nonneg_left (traceNorm_partialTraceRight_le (ρ - σ)) (by norm_num)

theorem traceDist_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceDist ρ.partialTraceLeft σ.partialTraceLeft ≤ traceDist ρ σ := by
  have hsub : ρ.partialTraceLeft - σ.partialTraceLeft = (ρ - σ).partialTraceLeft := by
    ext i j; simp [Matrix.partialTraceLeft_apply, Finset.sum_sub_distrib]
  rw [traceDist_def, traceDist_def, hsub]
  exact mul_le_mul_of_nonneg_left (traceNorm_partialTraceLeft_le (ρ - σ)) (by norm_num)

theorem half_sum_abs_bornProb_sub_le_traceDist {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (E : POVM ι α) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (1 / 2 : ℝ) * ∑ m, |bornProb E ρ m - bornProb E σ m| ≤ traceDist ρ σ := by
  rw [traceDist_def]
  exact mul_le_mul_of_nonneg_left (sum_abs_bornProb_sub_le_traceNorm E hρ hσ) (by norm_num)

private lemma pureStateMat_eq_of_norm_inner_eq_one {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (h : ‖⟪ψ, φ⟫_ℂ‖ = 1) :
    pureStateMat ψ = pureStateMat φ := by
  let c : ℂ := ⟪φ, ψ⟫_ℂ
  have hc : ‖c‖ = 1 := by rwa [norm_inner_symm]
  have hre : RCLike.re ⟪ψ, c • φ⟫_ℂ = 1 := by
    rw [inner_smul_right, ← inner_conj_symm ψ φ]
    change RCLike.re (c * starRingEnd ℂ c) = 1
    rw [mul_comm, RCLike.conj_mul, hc]; norm_num
  have hsq : ‖ψ - c • φ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, norm_smul, hc, hψ, hφ]; ring
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)), pureStateMat_unit_smul hc]

private lemma pureStateMat_sandwich_eq {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureStateMat ψ * pureStateMat φ * pureStateMat ψ =
      ((‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • pureStateMat ψ := by
  rw [pureStateMat_mul_pureStateMat, Matrix.smul_mul]
  have hmul : Matrix.vecMulVec ψ.ofLp (star φ.ofLp) * pureStateMat ψ =
      ⟪φ, ψ⟫_ℂ • pureStateMat ψ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, pureStateMat_apply, Matrix.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul,
      RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, smul_smul]; conv_lhs => rw [← inner_conj_symm ψ φ, RCLike.conj_mul, norm_inner_symm]
  norm_cast

theorem traceDist_pureStateMat {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDist (pureStateMat ψ) (pureStateMat φ) = Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by
  classical
  set P := pureStateMat ψ; set Q := pureStateMat φ; set A := P - Q
  set r : ℝ := ‖⟪ψ, φ⟫_ℂ‖ ^ 2; set s : ℝ := Real.sqrt (1 - r)
  have hcs : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm ψ φ).trans_eq (by rw [hψ, hφ, one_mul])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rcases hcs.eq_or_lt with heq | hlt
  · rw [show traceDist P Q = 0 from by
        dsimp [P, Q]; rw [pureStateMat_eq_of_norm_inner_eq_one hψ hφ heq, traceDist_self],
      show s = 0 from by simp [s, r, heq]]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ])
  have hA : A.IsHermitian := (isHermitian_pureStateMat ψ).sub (isHermitian_pureStateMat φ)
  have hPP : P * P = P := pureStateMat_sq_of_norm_eq_one hψ
  have hQQ : Q * Q = Q := pureStateMat_sq_of_norm_eq_one hφ
  have hPQP : P * Q * P = (r : ℂ) • P := by simpa only [P, Q, r] using pureStateMat_sandwich_eq ψ φ
  have hQPQ : Q * P * Q = (r : ℂ) • Q := by
    simpa only [P, Q, r, norm_inner_symm] using pureStateMat_sandwich_eq φ ψ
  have hAA : A ^ 2 = P + Q - P * Q - Q * P := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hQQ]; abel
  have hA3 : A ^ 3 = ((s ^ 2 : ℝ) : ℂ) • A := by
    rw [pow_succ, hAA, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hPP, hQQ, hPQP, hQPQ,
      Matrix.mul_assoc P Q Q, hQQ, Matrix.mul_assoc Q P P, hPP,
      Real.sq_sqrt (by nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ])]
    ext i j; simp only [A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  have heig (i : ι) : hA.eigenvalues i ^ 3 = s ^ 2 * hA.eigenvalues i := by
    have hpoly0 : cfc (fun x : ℝ ↦ (x ^ 3 - s ^ 2 * x) ^ 2) A = 0 := by
      rw [cfc_pow (fun x : ℝ ↦ x ^ 3 - s ^ 2 * x) 2 A,
        cfc_sub (fun x : ℝ ↦ x ^ 3) (fun x : ℝ ↦ s ^ 2 * x) A,
        cfc_pow_id A 3 hA.isSelfAdjoint, cfc_const_mul (s ^ 2) (fun x : ℝ ↦ x) A,
        cfc_id' ℝ A hA.isSelfAdjoint, RCLike.real_smul_eq_coe_smul (K := ℂ), hA3]; simp
    have htr0 : ∑ j : ι, (hA.eigenvalues j ^ 3 - s ^ 2 * hA.eigenvalues j) ^ 2 = 0 := by
      have ht := congrArg (fun M : Matrix ι ι ℂ ↦ RCLike.re M.trace) hpoly0
      rwa [hA.trace_cfc, map_sum, Matrix.trace_zero, map_zero] at ht
    linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
      htr0 i (Finset.mem_univ i))]
  have hterm (i : ι) : s * |hA.eigenvalues i| = hA.eigenvalues i ^ 2 := by
    rcases eq_or_ne (hA.eigenvalues i) 0 with h0 | hne
    · simp [h0]
    · have hsq : hA.eigenvalues i ^ 2 = s ^ 2 := mul_right_cancel₀ hne (by linarith [heig i])
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hs0, sq]
  have hPQ_tr : (P * Q).trace = (r : ℂ) := by
    rw [pureStateMat_mul_pureStateMat, Matrix.trace_smul, smul_eq_mul]
    have hv : (Matrix.vecMulVec ψ.ofLp (star φ.ofLp)).trace = ⟪φ, ψ⟫_ℂ := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hv]; conv_lhs => rw [← inner_conj_symm ψ φ, RCLike.conj_mul, norm_inner_symm]
    norm_cast
  have hA2_tr : RCLike.re (A ^ 2).trace = 2 * s ^ 2 := by
    rw [hAA, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, trace_pureStateMat, hψ,
      trace_pureStateMat, hφ, hPQ_tr, Matrix.trace_mul_comm Q P, hPQ_tr,
      Real.sq_sqrt (by nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ])]; simp; ring
  have hmul : s * A.traceNorm = 2 * s ^ 2 := by
    calc s * A.traceNorm = ∑ i : ι, s * |hA.eigenvalues i| := by
          rw [hA.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
      _ = ∑ i : ι, hA.eigenvalues i ^ 2 := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = RCLike.re (A ^ 2).trace := by
          have ht := hA.trace_cfc (fun x : ℝ ↦ x ^ 2)
          rw [cfc_pow_id A 2 hA.isSelfAdjoint] at ht
          simpa only [map_sum, RCLike.ofReal_re] using congrArg RCLike.re ht.symm
      _ = 2 * s ^ 2 := hA2_tr
  rw [traceDist_def, mul_left_cancel₀ hs_pos.ne' (by linarith : s * A.traceNorm = s * (2 * s))]
  ring

/-- Pure-state trace distance formula: `D_tr(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = d_ch(p, q) = sin(d_FS(p, q))`. -/
theorem traceDist_pureDensityMatrix {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    traceDist (pureDensityMatrix p) (pureDensityMatrix q) =
      TauCeti.ComplexProjectiveSpace.chordalDist p q := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [pureDensityMatrix_mk, pureDensityMatrix_mk,
    traceDist_pureStateMat (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere w),
    TauCeti.ComplexProjectiveSpace.chordalDist_def, TauCeti.ComplexProjectiveSpace.innerNorm_mk]

theorem traceDist_pureDensityMatrix_eq_sin {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    traceDist (pureDensityMatrix p) (pureDensityMatrix q) =
      Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  rw [traceDist_pureDensityMatrix, TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]

end TraceDistance

/-! ### 3. Quantum Fidelity and Bures Distance -/

section FidelityAndBures

/-- Uhlmann quantum fidelity `F(ρ, σ) = (Re Tr √(√ρ σ √ρ))²`. -/
def fidelity {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace) ^ 2

theorem fidelity_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = (RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace) ^ 2 := by
  unfold fidelity; rfl

theorem fidelity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    0 ≤ fidelity ρ σ := by rw [fidelity_def]; exact sq_nonneg _

theorem fidelity_eq_traceNorm_sqrt_mul_sqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (_hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ = (CFC.sqrt ρ * CFC.sqrt σ).traceNorm ^ 2 := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  set X : Matrix ι ι ℂ := CFC.sqrt σ * CFC.sqrt ρ
  have hsand : CFC.sqrt ρ * σ * CFC.sqrt ρ = Xᴴ * X := by
    calc CFC.sqrt ρ * σ * CFC.sqrt ρ
        = CFC.sqrt ρ * (CFC.sqrt σ * CFC.sqrt σ) * CFC.sqrt ρ := by
          rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
      _ = Xᴴ * X := by simp only [X, Matrix.conjTranspose_mul, hS.eq, hT.eq, Matrix.mul_assoc]
  have habs : CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ) = CFC.abs X := by
    rw [hsand, CFC.abs, Matrix.star_eq_conjTranspose]
  have hsvd := LinearMap.singularValues_eq_of_norm_apply_eq (Matrix.norm_toEuclideanLin_abs X)
  have htn : RCLike.re (CFC.abs X).trace = (CFC.sqrt ρ * CFC.sqrt σ).traceNorm := by
    rw [← (Matrix.posSemidef_abs X).traceNorm_eq_re_trace, Matrix.traceNorm_eq_sum_singularValues,
      hsvd, ← Matrix.traceNorm_eq_sum_singularValues,
      ← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ), Matrix.conjTranspose_mul,
      hS.eq, hT.eq]
  rw [fidelity_def, habs, htn]

theorem sqrt_fidelity_eq_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Real.sqrt (fidelity ρ σ) = (CFC.sqrt ρ * CFC.sqrt σ).traceNorm := by
  rw [fidelity_eq_traceNorm_sqrt_mul_sqrt_sq hρ hσ, Real.sqrt_sq (Matrix.traceNorm_nonneg _)]

theorem fidelity_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ = fidelity σ ρ := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  rw [fidelity_eq_traceNorm_sqrt_mul_sqrt_sq hρ hσ, fidelity_eq_traceNorm_sqrt_mul_sqrt_sq hσ hρ,
    ← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ), Matrix.conjTranspose_mul,
    hS.eq, hT.eq]

@[simp]
theorem fidelity_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : fidelity ρ ρ = 1 := by
  rw [fidelity_eq_traceNorm_sqrt_mul_sqrt_sq hρ.posSemidef hρ.posSemidef,
    CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hρ.posSemidef.traceNorm_eq_re_trace,
    hρ.re_trace, one_pow]

private lemma cfc_sqrt_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * CFC.sqrt A * (U : Matrix ι ι ℂ)ᴴ := by
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hB : ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).PosSemidef :=
    (Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self hUU).mpr hA
  rw [CFC.sqrt_eq_real_sqrt ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) hB.nonneg,
    CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    Matrix.cfc_conj_of_conjTranspose_mul_self hUU Real.sqrt_zero A]

@[simp, grind =]
theorem fidelity_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ)
        ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ) = fidelity ρ σ := by
  have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hUs : ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ)ᴴ := rfl
  have hprod : ((U : Matrix ι ι ℂ) * CFC.sqrt ρ * (U : Matrix ι ι ℂ)ᴴ) *
      ((U : Matrix ι ι ℂ) * CFC.sqrt σ * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (CFC.sqrt ρ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
        CFC.sqrt σ) * (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
  rw [fidelity_eq_traceNorm_sqrt_mul_sqrt_sq (hρ.mul_mul_conjTranspose_same _)
      (hσ.mul_mul_conjTranspose_same _), fidelity_eq_traceNorm_sqrt_mul_sqrt_sq hρ hσ,
    cfc_sqrt_unitary_conj U hρ, cfc_sqrt_unitary_conj U hσ, hprod, hUU, Matrix.mul_one, ← hUs,
    Matrix.traceNorm_mul_unitary _ (star U), Matrix.traceNorm_unitary_mul U]

theorem fidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    fidelity ρ σ ≤ 1 := by
  obtain ⟨P, hP, hPpos⟩ := Matrix.exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt σ)
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  set A := P * CFC.sqrt ρ; set B := CFC.sqrt σ
  have hnormsq (M : Matrix ι ι ℂ) : ∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2 = RCLike.re (Mᴴ * M).trace := by
    rw [Fintype.sum_prod_type, Matrix.trace, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, RCLike.re_to_complex]; norm_cast
  have hPP : Pᴴ * P = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hP
  have hA1 : ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2 = 1 := by
    rw [hnormsq, show Aᴴ * A = CFC.sqrt ρ * (Pᴴ * P) * CFC.sqrt ρ by
      simp only [A, Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc], hPP, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hρ.re_trace]
  have hB1 : ∑ p : ι × ι, ‖B p.2 p.1‖ ^ 2 = 1 := by
    have hsw : ∑ p : ι × ι, ‖B p.2 p.1‖ ^ 2 = ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    rw [hsw, hnormsq, show Bᴴ * B = σ by
      rw [show Bᴴ = B from hT.eq, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg], hσ.re_trace]
  have hsqrt : Real.sqrt (fidelity ρ σ) ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    calc Real.sqrt (fidelity ρ σ)
        = RCLike.re (P * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
          rw [sqrt_fidelity_eq_traceNorm hρ.posSemidef hσ.posSemidef,
            ← Matrix.traceNorm_unitary_mul ⟨P, hP⟩, hPpos.traceNorm_eq_re_trace]
      _ = ∑ i : ι, ∑ j : ι, RCLike.re (A i j * B j i) := by
          rw [← Matrix.mul_assoc]; simp [A, B, Matrix.trace, Matrix.mul_apply]
      _ ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖B j i‖ := Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ (RCLike.re_le_norm _).trans_eq (norm_mul _ _)
      _ = ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
          (Fintype.sum_prod_type fun p : ι × ι ↦ ‖A p.1 p.2‖ * ‖B p.2 p.1‖).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.2 p.1‖)
  rw [hA1, hB1, mul_one] at hcs
  calc fidelity ρ σ = Real.sqrt (fidelity ρ σ) ^ 2 := (Real.sq_sqrt (fidelity_nonneg ρ σ)).symm
    _ ≤ (∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    _ ≤ 1 := hcs

@[simp, grind =]
theorem fidelity_pureDensityMatrix {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    fidelity (pureDensityMatrix p) (pureDensityMatrix q) =
      TauCeti.ComplexProjectiveSpace.innerNorm p q ^ 2 := by
  have h1 := fidelity_eq_traceNorm_sqrt_mul_sqrt_sq
    (posSemidef_pureDensityMatrix p) (posSemidef_pureDensityMatrix q)
  rw [cfc_sqrt_pureDensityMatrix, cfc_sqrt_pureDensityMatrix] at h1
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [h1, pureDensityMatrix_mk, pureDensityMatrix_mk, pureStateMat_mul_pureStateMat,
    Matrix.traceNorm_smul, TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  let v' := (v : EuclideanSpace ℂ (Fin (n + 1))).ofLp
  let w' := (w : EuclideanSpace ℂ (Fin (n + 1))).ofLp
  let X := Matrix.vecMulVec v' (star w')
  have hXX : Xᴴ * X = pureStateMat (w : EuclideanSpace ℂ (Fin (n + 1))) := by
    have hv1 : ∑ k : Fin (n + 1), v' k * star (v' k) = 1 := by
      have hvn : ((‖(v : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [norm_eq_of_mem_sphere v]; norm_num
      rw [← hvn, EuclideanSpace.norm_sq_eq]
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, RCLike.star_def, v']
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.mul_conj]; rfl
    ext i j
    simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      pureStateMat_apply, star_mul]
    calc ∑ k : Fin (n + 1), star (star (w' i)) * star (v' k) * (v' k * star (w' j))
        = (∑ k : Fin (n + 1), v' k * star (v' k)) * (w' i * star (w' j)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
      _ = w' i * star (w' j) := by rw [hv1, one_mul]
  have habs : CFC.abs X = pureStateMat (w : EuclideanSpace ℂ (Fin (n + 1))) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, hXX,
      cfc_sqrt_pureStateMat_fin (norm_eq_of_mem_sphere w)]
  have hsvd := LinearMap.singularValues_eq_of_norm_apply_eq (Matrix.norm_toEuclideanLin_abs X)
  have hX1 : X.traceNorm = 1 := by
    rw [Matrix.traceNorm_eq_sum_singularValues, ← hsvd, ← Matrix.traceNorm_eq_sum_singularValues,
      habs, (posSemidef_pureStateMat _).traceNorm_eq_re_trace, trace_pureStateMat,
      norm_eq_of_mem_sphere w]; simp
  rw [hX1, mul_one]

/-- Mixed-state Bures distance `d_B(ρ, σ) = √(2 (1 - √F(ρ, σ)))`. -/
def buresDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (fidelity ρ σ)))

theorem buresDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    buresDist ρ σ = Real.sqrt (2 * (1 - Real.sqrt (fidelity ρ σ))) := by unfold buresDist; rfl

/-- Pure-state Bures distance `d_B(p, q) = √(2 (1 - |⟨ψ|φ⟩|))` on `ComplexProjectiveSpace n`. -/
def buresDistPure {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q))

theorem buresDistPure_def {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q = Real.sqrt (2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)) := by
  unfold buresDistPure; rfl

@[simp, grind =]
theorem buresDist_pureDensityMatrix {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDist (pureDensityMatrix p) (pureDensityMatrix q) = buresDistPure p q := by
  rw [buresDist_def, buresDistPure_def, fidelity_pureDensityMatrix,
    Real.sqrt_sq (TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q)]

theorem buresDistPure_eq_two_mul_sin_half {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q = 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2) := by
  rw [buresDistPure_def, ← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p q]
  have hcos : 1 - Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) =
      2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2)
    rw [show 2 * (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2) =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q by ring, Real.cos_sq'] at hc2; linarith
  rw [hcos, show 2 * (2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2) ^ 2) =
    (2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2)) ^ 2 by ring]
  refine Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_))
  · exact div_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q) (by norm_num)
  · linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q, Real.pi_pos]

theorem buresDistPure_nonneg {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    0 ≤ buresDistPure p q := by rw [buresDistPure_def]; exact Real.sqrt_nonneg _

@[simp, grind =]
theorem buresDistPure_self {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p p = 0 := by simp [buresDistPure_def]

theorem buresDistPure_comm {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p q = buresDistPure q p := by
  rw [buresDistPure_def, buresDistPure_def, TauCeti.ComplexProjectiveSpace.innerNorm_comm]

@[simp, grind =]
theorem buresDistPure_eq_zero_iff {n : ℕ} {p q : TauCeti.ComplexProjectiveSpace n} :
    buresDistPure p q = 0 ↔ p = q := by
  have hnn : 0 ≤ 2 * (1 - TauCeti.ComplexProjectiveSpace.innerNorm p q) := by
    linarith [TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q]
  rw [buresDistPure_def, Real.sqrt_eq_zero hnn]
  exact ⟨fun h ↦ TauCeti.ComplexProjectiveSpace.innerNorm_eq_one_iff.mp (by linarith),
    fun h ↦ by subst h; simp⟩

theorem buresDistPure_triangle {n : ℕ} (p q r : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure p r ≤ buresDistPure p q + buresDistPure q r := by
  rw [buresDistPure_eq_two_mul_sin_half, buresDistPure_eq_two_mul_sin_half,
    buresDistPure_eq_two_mul_sin_half]
  have hpq0 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q
  have hqr0 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg q r
  have hpr0 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p r
  have hpq1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q
  have hqr1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two q r
  have htri := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r
  let α := TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q / 2
  let β := TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r / 2
  have hsin : Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r / 2) ≤
      Real.sin (α + β) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by dsimp [α, β]; linarith) (by dsimp [α, β]; linarith)
  have hα0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [α]; linarith) (by dsimp [α]; linarith [Real.pi_pos])
  have hβ0 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [β]; linarith) (by dsimp [β]; linarith [Real.pi_pos])
  rw [Real.sin_add] at hsin; nlinarith [Real.cos_le_one α, Real.cos_le_one β]

@[simp, grind =]
theorem buresDistPure_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p q : TauCeti.ComplexProjectiveSpace n) :
    buresDistPure (U • p) (U • q) = buresDistPure p q := by
  rw [buresDistPure_def, buresDistPure_def, TauCeti.ComplexProjectiveSpace.innerNorm_smul]

theorem buresDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    0 ≤ buresDist ρ σ := by rw [buresDist_def]; exact Real.sqrt_nonneg _

@[simp, grind =]
theorem buresDist_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : buresDist ρ ρ = 0 := by
  simp [buresDist_def, fidelity_self hρ]

theorem buresDist_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    buresDist ρ σ = buresDist σ ρ := by rw [buresDist_def, buresDist_def, fidelity_comm hρ hσ]

/-- Pure-state Fuchs–van de Graaf bounds: `1 - √F ≤ D_tr = √(1 - F)`. -/
theorem pure_fuchs_van_de_graaf {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    1 - Real.sqrt (fidelity (pureDensityMatrix p) (pureDensityMatrix q)) ≤
        traceDist (pureDensityMatrix p) (pureDensityMatrix q) ∧
      traceDist (pureDensityMatrix p) (pureDensityMatrix q) ≤
        Real.sqrt (1 - fidelity (pureDensityMatrix p) (pureDensityMatrix q)) := by
  have hc0 := TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q
  have hc1 := TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q
  rw [fidelity_pureDensityMatrix, Real.sqrt_sq hc0, traceDist_pureDensityMatrix,
    TauCeti.ComplexProjectiveSpace.chordalDist_def]
  refine ⟨?_, le_rfl⟩
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - TauCeti.ComplexProjectiveSpace.innerNorm p q)]
  exact Real.sqrt_le_sqrt (by nlinarith)

end FidelityAndBures

/-! ### 4. Entanglement-Sensitive Distance and Preliminary Metric Predicates -/

section EntanglementDistanceAndPredicates

/-- Kronecker product of two unitary matrices as an element of `Matrix.unitaryGroup (ι × κ) ℂ`.
-/
def kronUnitary {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (UA : Matrix.unitaryGroup ι ℂ) (UB : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨(UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have hA : (UA : Matrix ι ι ℂ) * (UA : Matrix ι ι ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem UA.2
    have hB : (UB : Matrix κ κ ℂ) * (UB : Matrix κ κ ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem UB.2
    rw [hA, hB, Matrix.one_kronecker_one]⟩
@[simp, grind =]
theorem kronUnitary_coe {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (UA : Matrix.unitaryGroup ι ℂ) (UB : Matrix.unitaryGroup κ ℂ) :
    (kronUnitary UA UB : Matrix (ι × κ) (ι × κ) ℂ) =
      (UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ) := by unfold kronUnitary; rfl

/-- Entanglement entropy `E(ψ) = S(Tr_B(|ψ⟩⟨ψ|))` on bipartite vectors. -/
def entanglementEntropyVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) : ℝ := (pureStateMat ψ).partialTraceRight.vonNeumannEntropy
theorem entanglementEntropyVec_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    entanglementEntropyVec ψ = (pureStateMat ψ).partialTraceRight.vonNeumannEntropy := by
  unfold entanglementEntropyVec; rfl

theorem entanglementEntropyVec_local_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (UA : Matrix.unitaryGroup ι ℂ) (UB : Matrix.unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    entanglementEntropyVec (Matrix.UnitaryGroup.toLinearIsometryEquiv (kronUnitary UA UB) ψ) =
      entanglementEntropyVec ψ := by
  unfold entanglementEntropyVec kronUnitary; rw [pureStateMat_unitary_conj]; dsimp only
  rw [partialTraceRight_kronecker_conj_unitary]
  have hUA : (UA : Matrix ι ι ℂ)ᴴ * (UA : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem UA.2
  exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hUA _

/-- Entanglement entropy `E([ψ]) = S(Tr_B(|ψ⟩⟨ψ|))` on bipartite projective rays. -/
def entanglementEntropy (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) : ℝ :=
  (reducedDensityLeft m n p).vonNeumannEntropy

theorem entanglementEntropy_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementEntropy m n p = (reducedDensityLeft m n p).vonNeumannEntropy := by
  unfold entanglementEntropy; rfl

theorem entanglementEntropy_bipartiteRay {m n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1) :
    entanglementEntropy m n (bipartiteRay ψ) =
      entanglementEntropyVec (ψ : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) := by
  rw [entanglementEntropy_def, reducedDensityLeft_def, bipartiteDensity_bipartiteRay]
  unfold entanglementEntropyVec; rfl

theorem entanglementEntropy_nonneg (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    0 ≤ entanglementEntropy m n p := by
  rw [entanglementEntropy_def]
  exact (isDensityMatrix_reducedDensityLeft m n p).vonNeumannEntropy_nonneg

theorem entanglementEntropy_le_log (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementEntropy m n p ≤ Real.log (m + 1) := by
  rw [entanglementEntropy_def]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    (isDensityMatrix_reducedDensityLeft m n p).vonNeumannEntropy_le_log_card

theorem IsSeparableRay.entanglementEntropy_eq_zero {m n : ℕ}
    {p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)} (hp : IsSeparableRay m n p) :
    entanglementEntropy m n p = 0 := by
  rw [isSeparableRay_def] at hp
  obtain ⟨ψA, ψB, rfl⟩ := hp
  rw [entanglementEntropy_def, reducedDensityLeft_def, bipartiteDensity_bipartiteRay,
    pureStateMat_ketProd, Matrix.partialTraceRight_kronecker, trace_pureStateMat,
    norm_eq_of_mem_sphere ψB]
  simp only [one_pow, Complex.ofReal_one, one_smul]
  let W : Matrix (Fin (m + 1)) (Fin 1) ℂ := Matrix.of fun i _ ↦ ψA.1 i
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      W]
    have hnorm : ((‖(ψA : EuclideanSpace ℂ (Fin (m + 1)))‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [norm_eq_of_mem_sphere ψA]; norm_num
    rw [← hnorm, EuclideanSpace.norm_sq_eq]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ RCLike.conj_mul _
  have hmat : pureStateMat (ψA : EuclideanSpace ℂ (Fin (m + 1))) =
      W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ := by
    ext i j; simp [W, pureStateMat_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmat, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

@[simp]
theorem entanglementEntropy_bellPlusRay : entanglementEntropy 1 1 bellPlusRay = Real.log 2 := by
  rw [entanglementEntropy_def, reducedDensityLeft_bellPlusRay]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))

@[simp]
theorem entanglementEntropy_bellMinusRay : entanglementEntropy 1 1 bellMinusRay = Real.log 2 := by
  rw [entanglementEntropy_def, reducedDensityLeft_bellMinusRay]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))

/-- Entanglement-sensitive distance `d_E(p, q) = √(d_FS(p, q)² + |E(p) - E(q)|²)`. -/
def entanglementDist (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) : ℝ :=
  Real.sqrt (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
    |entanglementEntropy m n p - entanglementEntropy m n q| ^ 2)

theorem entanglementDist_def (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementDist m n p q = Real.sqrt (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
      |entanglementEntropy m n p - entanglementEntropy m n q| ^ 2) := by
  unfold entanglementDist; rfl

theorem entanglementDist_nonneg (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    0 ≤ entanglementDist m n p q := by rw [entanglementDist_def]; exact Real.sqrt_nonneg _

@[simp, grind =]
theorem entanglementDist_self (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementDist m n p p = 0 := by simp [entanglementDist_def]

theorem entanglementDist_comm (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementDist m n p q = entanglementDist m n q p := by
  rw [entanglementDist_def, entanglementDist_def,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm, abs_sub_comm]

@[simp, grind =]
theorem entanglementDist_eq_zero_iff {m n : ℕ}
    {p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)} :
    entanglementDist m n p q = 0 ↔ p = q := by
  have hnn : 0 ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
      |entanglementEntropy m n p - entanglementEntropy m n q| ^ 2 := by positivity
  rw [entanglementDist_def, Real.sqrt_eq_zero hnn]
  refine ⟨fun h ↦ TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_zero_iff.mp
    (sq_eq_zero_iff.mp ?_), fun h ↦ by subst h; simp⟩
  linarith [sq_nonneg |entanglementEntropy m n p - entanglementEntropy m n q|,
    sq_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)]

theorem entanglementDist_triangle (m n : ℕ)
    (p q r : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementDist m n p r ≤ entanglementDist m n p q + entanglementDist m n q r := by
  rw [entanglementDist_def, entanglementDist_def, entanglementDist_def]
  set a₁ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q
  set b₁ := |entanglementEntropy m n p - entanglementEntropy m n q|
  set a₂ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r
  set b₂ := |entanglementEntropy m n q - entanglementEntropy m n r|
  have ha := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r
  have hb := abs_sub_le (entanglementEntropy m n p) (entanglementEntropy m n q)
    (entanglementEntropy m n r)
  have h1 := add_le_add
    (pow_le_pow_left₀ (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p r) ha 2)
    (pow_le_pow_left₀ (abs_nonneg _) hb 2)
  have hmul0 : 0 ≤ a₁ * a₂ + b₁ * b₂ := add_nonneg
    (mul_nonneg (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg q r))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcross : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    refine (sq_le_sq₀ hmul0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    ?_
  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]; linarith

/-- Non-negativity of a candidate projective distance `d`. -/
def IsNonnegDist {α : Type*} (d : α → α → ℝ) : Prop := ∀ p q, 0 ≤ d p q
theorem isNonnegDist_def {α : Type*} (d : α → α → ℝ) :
    IsNonnegDist d ↔ ∀ p q, 0 ≤ d p q := Iff.rfl

/-- Symmetry of a candidate projective distance `d`. -/
def IsSymmDist {α : Type*} (d : α → α → ℝ) : Prop := ∀ p q, d p q = d q p
theorem isSymmDist_def {α : Type*} (d : α → α → ℝ) :
    IsSymmDist d ↔ ∀ p q, d p q = d q p := Iff.rfl

/-- Positive-definiteness (`d p q = 0 → p = q`) of a candidate projective distance `d`. -/
def IsPosDefDist {α : Type*} (d : α → α → ℝ) : Prop := ∀ p q, d p q = 0 → p = q
theorem isPosDefDist_def {α : Type*} (d : α → α → ℝ) :
    IsPosDefDist d ↔ ∀ p q, d p q = 0 → p = q := Iff.rfl

/-- Non-degeneracy (`d p q = 0 ↔ p = q`) of a candidate projective distance `d`. -/
def IsNonDegenerateDist {α : Type*} (d : α → α → ℝ) : Prop := ∀ p q, d p q = 0 ↔ p = q
theorem isNonDegenerateDist_def {α : Type*} (d : α → α → ℝ) :
    IsNonDegenerateDist d ↔ ∀ p q, d p q = 0 ↔ p = q := Iff.rfl

/-- Triangle inequality for a candidate projective distance `d`. -/
def IsTriangleDist {α : Type*} (d : α → α → ℝ) : Prop := ∀ p q r, d p r ≤ d p q + d q r
theorem isTriangleDist_def {α : Type*} (d : α → α → ℝ) :
    IsTriangleDist d ↔ ∀ p q r, d p r ≤ d p q + d q r := Iff.rfl

/-- Metric predicate for a candidate projective distance `d` on `α`. -/
def IsProjectiveMetric {α : Type*} (d : α → α → ℝ) : Prop :=
  IsNonnegDist d ∧ IsSymmDist d ∧ IsNonDegenerateDist d ∧ IsTriangleDist d

theorem isProjectiveMetric_iff {α : Type*} (d : α → α → ℝ) :
    IsProjectiveMetric d ↔
      IsNonnegDist d ∧ IsSymmDist d ∧ IsNonDegenerateDist d ∧ IsTriangleDist d := by
  unfold IsProjectiveMetric; exact Iff.rfl

theorem isProjectiveMetric_fubiniStudyDist (n : ℕ) :
    IsProjectiveMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) :=
  ⟨TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm,
    fun _ _ ↦ TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_zero_iff,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle⟩

theorem isProjectiveMetric_buresDistPure (n : ℕ) : IsProjectiveMetric (buresDistPure (n := n)) :=
  ⟨buresDistPure_nonneg, buresDistPure_comm, fun _ _ ↦ buresDistPure_eq_zero_iff,
    buresDistPure_triangle⟩

theorem isProjectiveMetric_entanglementDist (m n : ℕ) :
    IsProjectiveMetric (entanglementDist m n) :=
  ⟨entanglementDist_nonneg m n, entanglementDist_comm m n,
    fun _ _ ↦ entanglementDist_eq_zero_iff, entanglementDist_triangle m n⟩

end EntanglementDistanceAndPredicates

end Papers.arxiv_2603_00406
