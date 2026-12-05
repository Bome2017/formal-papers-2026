module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22670.Algorithm
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Polynomial.PositiveRayBound
import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Acceleration (Oracle A), RPP-CA Equivalence, and Repaired Lemma 5

Formalization of the distributed Chebyshev acceleration scheme `CACC` (Oracle A), its exact
polynomial realization via shifted Chebyshev filter polynomials, equivalence between one RPP-CA
update and an RPP primal step with normalized preconditioned consensus matrix, sharp scalar
Chebyshev and exponential bounds, and repaired eigengap bounds for both spectrum normalizations in
*Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy
Protection* (`arXiv:2602.22670v1`), formalized under standard Lean axioms.

## Main declarations

* **Chebyshev parameters & filter polynomial**: `chebEigRatio`, `one_le_chebEigRatio`,
  `chebParamC`, `one_lt_chebParamC`, `chebDeg`, `two_le_chebDeg`, `chebFilterPoly`,
  `chebFilterPoly_eval`, `chebFilterPoly_eval_zero`.
* **Oracle A (`CACC`) & RPP-CA equivalence**: `caccBSeq`, `caccSSeq`, `caccOutput`,
  `caccBSeq_eq_eval_T`, `caccSSeq_eq_kronIdMap`, `caccOutput_eq_kronIdMap`, `caccSSeq_distributed`,
  `chebPrecondMatrix`, `isHermitian_chebPrecondMatrix`, `chebNormMatrix`,
  `isHermitian_chebNormMatrix`, `rppCaStep_iff_rppStep`.
* **Scalar Chebyshev & exponential bounds**: `chebPaperBound`, `sq_93_div_43_le_chebPaperBound`,
  `exp_two_mul_le_one_add_div_one_sub`, `cosh_sqrt_two_mul_ge`, `eval_T_real_mono_of_one_le`.
* **Repaired Lemma 5**: `repaired_lemma5_sum_norm`, `repaired_lemma5_max_norm`.

## Source correspondence

Corresponds to `root.tex`, Section 3.3 and Section 4:
* Chebyshev parameter choices and polynomial `P_τ(x)`: `chebEigRatio`, `chebParamC`, `chebDeg`,
  `chebFilterPoly`, `chebPrecondMatrix`, `chebNormMatrix`.
* Oracle A (`CACC`) and distributed RPP-CA step: `caccBSeq`, `caccSSeq`, `caccOutput`,
  `caccBSeq_eq_eval_T`, `caccSSeq_eq_kronIdMap`, `caccOutput_eq_kronIdMap`, `caccSSeq_distributed`,
  `rppCaStep_iff_rppStep`.
* Lemma 5 and Appendix proof estimates: `chebPaperBound`, `repaired_lemma5_sum_norm`,
  `repaired_lemma5_max_norm`.

## Formalization Notes

* **Boundary `κ_P = 1`**: For consensus matrices with identical nonzero eigenvalues (such as the
  complete graph `K_3`), `c = (κ_P + 1) / (κ_P - 1)` divides by zero and `τ = ⌈√κ_P⌉ = 1`, so
  `1 < κ_P` is required in Lemma 5.
* **Spectrum normalization & contraction factor**: The Appendix proof of Lemma 5 assumes the
  nonzero spectrum of `P` lies in `[1 - c⁻¹, 1 + c⁻¹]` (corresponding to `λ_1^P + λ_{N-1}^P = 2`),
  whereas Section 3.3 uses `λ_1^P = 1`. In addition, the Appendix proof writes
  `((κ_P - 1)/(κ_P + 1))^τ ≤ e⁻¹` in place of the sharp bound `((√κ_P - 1)/(√κ_P + 1))^τ ≤ e⁻²`.
  Under `1 < κ_P`, the bound `κ_L ≤ chebPaperBound` holds for both normalizations
  (`repaired_lemma5_sum_norm` and `repaired_lemma5_max_norm`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Chebyshev Parameters, Filter Polynomial, and Oracle A (`CACC`) -/

section OracleA

/-- Consensus matrix eigengap `κ_P = λ_1(P) / λ_{N-1}(P)` for `2 ≤ N`. -/
noncomputable def chebEigRatio {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) : ℝ :=
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  Matrix.largestEigenvalue hP / Matrix.secondSmallestEigenvalue hP (by simpa using hN)

theorem chebEigRatio_def {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) :
    chebEigRatio hP hN =
      Matrix.largestEigenvalue hP / Matrix.secondSmallestEigenvalue hP (by simpa using hN) :=
  rfl

/-- Every consensus matrix on `N ≥ 2` agents satisfies `1 ≤ κ_P`. -/
theorem one_le_chebEigRatio {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hN : 2 ≤ N) :
    1 ≤ chebEigRatio hP.isHermitian hN := by
  have : NeZero N := ⟨by omega⟩
  rw [chebEigRatio_def]
  have hpos : 0 < Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
      (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  exact (one_le_div hpos).mpr
    (Matrix.secondSmallestEigenvalue_le_largestEigenvalue hP.isHermitian (by simpa using hN))

theorem chebEigRatio_pos {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsConsensusMatrix P) (hN : 2 ≤ N) :
    0 < chebEigRatio hP.isHermitian hN :=
  zero_lt_one.trans_le (one_le_chebEigRatio hP hN)

/-- Chebyshev shift parameter `c = (κ_P + 1) / (κ_P - 1)`. -/
noncomputable def chebParamC (κP : ℝ) : ℝ := (κP + 1) / (κP - 1)

theorem chebParamC_def (κP : ℝ) : chebParamC κP = (κP + 1) / (κP - 1) := rfl

theorem one_lt_chebParamC {κP : ℝ} (hκ : 1 < κP) : 1 < chebParamC κP := by
  rw [chebParamC_def, one_lt_div (sub_pos.mpr hκ)]
  linarith

/-- Chebyshev polynomial degree `τ = ⌈√κ_P⌉`. -/
noncomputable def chebDeg (κP : ℝ) : ℕ := Nat.ceil (Real.sqrt κP)

theorem chebDeg_def (κP : ℝ) : chebDeg κP = Nat.ceil (Real.sqrt κP) := rfl

theorem two_le_chebDeg {κP : ℝ} (hκ : 1 < κP) : 2 ≤ chebDeg κP := by
  rw [chebDeg_def]
  have h1 : (1 : ℝ) < Real.sqrt κP := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hlt : 1 < Nat.ceil (Real.sqrt κP) := Nat.lt_ceil.mpr (by simpa using h1)
  omega

/-- Chebyshev acceleration filter polynomial
`p_τ(X) = 1 - T_τ(c)⁻¹ * T_τ(c * (1 - X))`. -/
noncomputable def chebFilterPoly (τ : ℕ) (c : ℝ) : Polynomial ℝ :=
  1 - Polynomial.C (((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹) *
    (Polynomial.Chebyshev.T ℝ τ).comp (Polynomial.C c * (1 - Polynomial.X))

theorem chebFilterPoly_def (τ : ℕ) (c : ℝ) :
    chebFilterPoly τ c =
      1 - Polynomial.C (((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹) *
        (Polynomial.Chebyshev.T ℝ τ).comp (Polynomial.C c * (1 - Polynomial.X)) := rfl

theorem chebFilterPoly_eval (τ : ℕ) (c x : ℝ) :
    (chebFilterPoly τ c).eval x =
      1 - ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
        (Polynomial.Chebyshev.T ℝ τ).eval (c * (1 - x)) := by
  simp [chebFilterPoly_def]

@[simp, grind =] theorem chebFilterPoly_eval_zero {τ : ℕ} {c : ℝ}
    (hc : (Polynomial.Chebyshev.T ℝ τ).eval c ≠ 0) :
    (chebFilterPoly τ c).eval 0 = 0 := by
  rw [chebFilterPoly_eval, sub_zero, mul_one, inv_mul_cancel₀ hc, sub_self]

/-- Scalar normalization sequence `b^t` generated by Chebyshev acceleration. -/
def caccBSeq (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c
  | t + 2 => 2 * c * caccBSeq c (t + 1) - caccBSeq c t

@[simp, grind =] theorem caccBSeq_zero (c : ℝ) : caccBSeq c 0 = 1 := rfl

@[simp, grind =] theorem caccBSeq_one (c : ℝ) : caccBSeq c 1 = c := rfl

@[simp, grind =] theorem caccBSeq_succ_succ (c : ℝ) (t : ℕ) :
    caccBSeq c (t + 2) = 2 * c * caccBSeq c (t + 1) - caccBSeq c t := rfl

/-- Vector sequence `s^t` generated by Chebyshev acceleration on `AgentVec N d`. -/
noncomputable def caccSSeq {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (s : AgentVec N d) : ℕ → AgentVec N d
  | 0 => s
  | 1 => c • s - c • Matrix.kronIdMap P s
  | t + 2 => (2 * c) • caccSSeq P c s (t + 1) - caccSSeq P c s t -
      (2 * c) • Matrix.kronIdMap P (caccSSeq P c s (t + 1))

@[simp, grind =] theorem caccSSeq_zero {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (s : AgentVec N d) : caccSSeq P c s 0 = s := rfl

@[simp, grind =] theorem caccSSeq_one {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (s : AgentVec N d) :
    caccSSeq P c s 1 = c • s - c • Matrix.kronIdMap P s := rfl

@[simp, grind =] theorem caccSSeq_succ_succ {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (s : AgentVec N d) (t : ℕ) :
    caccSSeq P c s (t + 2) =
      (2 * c) • caccSSeq P c s (t + 1) - caccSSeq P c s t -
        (2 * c) • Matrix.kronIdMap P (caccSSeq P c s (t + 1)) := rfl

/-- Output `s - (b^τ)⁻¹ • s^τ` of `τ` rounds of Chebyshev acceleration. -/
noncomputable def caccOutput {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (τ : ℕ)
    (s : AgentVec N d) : AgentVec N d :=
  s - (caccBSeq c τ)⁻¹ • caccSSeq P c s τ

theorem caccOutput_def {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (τ : ℕ)
    (s : AgentVec N d) :
    caccOutput P c τ s = s - (caccBSeq c τ)⁻¹ • caccSSeq P c s τ := rfl

@[simp, grind =] theorem caccOutput_apply {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (τ : ℕ) (s : AgentVec N d) (i : Fin N) :
    caccOutput P c τ s i = s i - (caccBSeq c τ)⁻¹ • caccSSeq P c s τ i := rfl

/-- Exact Chebyshev evaluation identity `b^t = T_t(c)`. -/
theorem caccBSeq_eq_eval_T (c : ℝ) (t : ℕ) :
    caccBSeq c t = (Polynomial.Chebyshev.T ℝ t).eval c := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more t ih0 ih1 =>
    have h2 : ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 := by push_cast; ring
    have h1 : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
    rw [caccBSeq_succ_succ, ih0, ih1, h2, Polynomial.Chebyshev.T_add_two, ← h1]
    simp

/-- Exact matrix-polynomial realization `s^t = (T_t(c (1 - P)) ⊗ I_d) s`. -/
theorem caccSSeq_eq_kronIdMap {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (s : AgentVec N d) (t : ℕ) :
    caccSSeq P c s t = Matrix.kronIdMap
      (Polynomial.aeval P ((Polynomial.Chebyshev.T ℝ t).comp (Polynomial.C c * (1 - Polynomial.X))))
      s := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul, smul_sub]
  | more t ih0 ih1 =>
    have h2 : ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 := by push_cast; ring
    have h1 : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
    let q : Polynomial ℝ := Polynomial.C c * (1 - Polynomial.X)
    have hpoly : (Polynomial.Chebyshev.T ℝ (t + 2 : ℕ)).comp q =
        2 * q * (Polynomial.Chebyshev.T ℝ (t + 1 : ℕ)).comp q -
          (Polynomial.Chebyshev.T ℝ (t : ℕ)).comp q := by
      rw [h2, Polynomial.Chebyshev.T_add_two, ← h1]
      simp [q, Polynomial.sub_comp, Polynomial.mul_comp]
    have h2q : Polynomial.aeval P (2 * q) = (2 * c) • (1 - P) := by
      have h2q_poly : 2 * q = Polynomial.C (2 * c) * (1 - Polynomial.X) := by
        dsimp only [q]
        rw [← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul]
      rw [h2q_poly, map_mul, Polynomial.aeval_C, map_sub, map_one, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [caccSSeq_succ_succ, ih0, ih1, hpoly, map_sub, map_mul, h2q,
      Matrix.kronIdMap_sub, Matrix.kronIdMap_mul, LinearMap.sub_apply, LinearMap.comp_apply,
      Matrix.kronIdMap_smul, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, smul_sub]
    dsimp only [q]
    abel

/-- Exact filter-polynomial identity `CACC(s, P, τ) = (p_τ(P) ⊗ I_d) s`. -/
theorem caccOutput_eq_kronIdMap {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (τ : ℕ) (s : AgentVec N d) :
    caccOutput P c τ s = Matrix.kronIdMap (Polynomial.aeval P (chebFilterPoly τ c)) s := by
  rw [caccOutput_def, caccBSeq_eq_eval_T, caccSSeq_eq_kronIdMap, chebFilterPoly_def]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul]

/-- Distributed nodewise execution of `caccSSeq` over closed graph neighborhoods
`insert i (G.neighborFinset i)` for any neighbor-sparse matrix `P`. -/
theorem caccSSeq_distributed {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {P : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G P)
    (c : ℝ) (s : AgentVec N d) (i : Fin N) :
    caccSSeq P c s 0 i = s i ∧
    caccSSeq P c s 1 i =
      c • caccSSeq P c s 0 i -
        c • ∑ j ∈ insert i (G.neighborFinset i), P i j • caccSSeq P c s 0 j ∧
    ∀ t : ℕ, caccSSeq P c s (t + 2) i =
      (2 * c) • caccSSeq P c s (t + 1) i - caccSSeq P c s t i -
        (2 * c) • ∑ j ∈ insert i (G.neighborFinset i), P i j • caccSSeq P c s (t + 1) j := by
  refine ⟨rfl, ?_, fun t ↦ ?_⟩
  · simp only [caccSSeq_one, caccSSeq_zero, PiLp.sub_apply, PiLp.smul_apply]
    rw [Matrix.kronIdMap_apply, hsp.sum_eq_insert_neighborFinset i (fun j ↦ s j)]
  · simp only [caccSSeq_succ_succ, PiLp.sub_apply, PiLp.smul_apply]
    rw [Matrix.kronIdMap_apply,
      hsp.sum_eq_insert_neighborFinset i (fun j ↦ caccSSeq P c s (t + 1) j)]

/-- Unnormalized Chebyshev preconditioner matrix `P_τ(P) = chebFilterPoly τ c (P)`. -/
noncomputable def chebPrecondMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : ℕ) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Polynomial.aeval P (chebFilterPoly τ c)

theorem chebPrecondMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (τ : ℕ) (c : ℝ) :
    chebPrecondMatrix P τ c = Polynomial.aeval P (chebFilterPoly τ c) := rfl

theorem isHermitian_aeval_of_isHermitian {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (p : Polynomial ℝ) : (Polynomial.aeval P p).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hP.pow n).smul (IsSelfAdjoint.all a)

theorem isHermitian_chebPrecondMatrix {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (c : ℝ) :
    (chebPrecondMatrix P τ c).IsHermitian :=
  isHermitian_aeval_of_isHermitian hP (chebFilterPoly τ c)

theorem caccOutput_eq_kronIdMap_chebPrecondMatrix {N d : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (τ : ℕ) (s : AgentVec N d) :
    caccOutput P c τ s = Matrix.kronIdMap (chebPrecondMatrix P τ c) s :=
  caccOutput_eq_kronIdMap P c τ s

/-- Normalized Chebyshev consensus matrix `L = (λ_1(P_τ(P)))⁻¹ • P_τ(P)`. -/
noncomputable def chebNormMatrix {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))⁻¹ •
    chebPrecondMatrix P τ c

theorem chebNormMatrix_def {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (c : ℝ) :
    chebNormMatrix hP τ c =
      (Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))⁻¹ •
        chebPrecondMatrix P τ c := rfl

theorem isHermitian_chebNormMatrix {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (c : ℝ) :
    (chebNormMatrix hP τ c).IsHermitian :=
  (isHermitian_chebPrecondMatrix hP τ c).smul (IsSelfAdjoint.all _)

/-- Exact equivalence between one RPP-CA update using `caccOutput` with parameters `(α, β, ρ)`
and one RPP primal step over `chebNormMatrix` with scaled `(β * λ_1(P_τ), ρ * λ_1(P_τ))`. -/
theorem rppCaStep_iff_rppStep {N d : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (τ : ℕ) (c : ℝ)
    (hlam : 0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β ρ : ℝ) (xk dk ek rk xNext : AgentVec N d) :
    (let yk := xk + dk + ek
     let z := stackedGrad g xk + ρ • caccOutput P c τ yk + rk
     xNext = xk - α • z + β • caccOutput P c τ z) ↔
      xNext = xk - Matrix.kronIdMap
        (matG α (β * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))
          (chebNormMatrix hP τ c))
        (stackedGrad g xk + rk +
          (ρ * Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c)) •
            Matrix.kronIdMap (chebNormMatrix hP τ c) (xk + dk + ek)) := by
  dsimp only
  set lam1 := Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c)
  have hL : lam1 • chebNormMatrix hP τ c = chebPrecondMatrix P τ c := by
    rw [chebNormMatrix_def, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hcacc : ∀ w : AgentVec N d,
      caccOutput P c τ w = lam1 • Matrix.kronIdMap (chebNormMatrix hP τ c) w := fun w ↦ by
    rw [caccOutput_eq_kronIdMap_chebPrecondMatrix, ← hL, Matrix.kronIdMap_smul,
      LinearMap.smul_apply]
  have hrho : (ρ * lam1) • Matrix.kronIdMap (chebNormMatrix hP τ c) (xk + dk + ek) =
      ρ • caccOutput P c τ (xk + dk + ek) := by
    rw [hcacc, smul_smul]
  have hmatG : matG α (β * lam1) (chebNormMatrix hP τ c) =
      α • (1 : Matrix (Fin N) (Fin N) ℝ) - β • chebPrecondMatrix P τ c := by
    rw [matG_def, ← hL, smul_smul]
  set z := stackedGrad g xk + ρ • caccOutput P c τ (xk + dk + ek) + rk
  have hz : stackedGrad g xk + rk +
      (ρ * lam1) • Matrix.kronIdMap (chebNormMatrix hP τ c) (xk + dk + ek) = z := by
    rw [hrho]
    dsimp only [z]
    abel
  rw [hz, hmatG, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul, Matrix.kronIdMap_id,
    Matrix.kronIdMap_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, ← caccOutput_eq_kronIdMap_chebPrecondMatrix]
  constructor <;> intro h <;> rw [h] <;> abel

end OracleA

/-! ### 2. Scalar Chebyshev and Exponential Bounds -/

section ScalarBounds

/-- Asymptotic Chebyshev eigengap bound `((e^{1/2} + e^{-1/2}) / (e^{1/2} - e^{-1/2}))^2`. -/
noncomputable def chebPaperBound : ℝ :=
  ((Real.exp (1 / 2) + Real.exp (-(1 / 2))) /
    (Real.exp (1 / 2) - Real.exp (-(1 / 2)))) ^ 2

theorem chebPaperBound_def :
    chebPaperBound =
      ((Real.exp (1 / 2) + Real.exp (-(1 / 2))) /
        (Real.exp (1 / 2) - Real.exp (-(1 / 2)))) ^ 2 := rfl

/-- Equivalent single-exponential form `((e + 1) / (e - 1))^2` of `chebPaperBound`. -/
theorem chebPaperBound_eq_exp_one :
    chebPaperBound = ((Real.exp 1 + 1) / (Real.exp 1 - 1)) ^ 2 := by
  rw [chebPaperBound_def]
  set a : ℝ := Real.exp (1 / 2)
  have ha_pos : 0 < a := Real.exp_pos (1 / 2)
  have ha_sq : a * a = Real.exp 1 := by
    dsimp only [a]
    rw [← Real.exp_add]
    norm_num
  have ha_inv : Real.exp (-(1 / 2)) = a⁻¹ := Real.exp_neg (1 / 2)
  have ha_mul_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
  have hfrac : (a + a⁻¹) / (a - a⁻¹) = (Real.exp 1 + 1) / (Real.exp 1 - 1) := by
    have h1 : (a + a⁻¹) * a = Real.exp 1 + 1 := by
      rw [add_mul, ha_sq, inv_mul_cancel₀ ha_pos.ne']
    have h2 : (a - a⁻¹) * a = Real.exp 1 - 1 := by
      rw [sub_mul, ha_sq, inv_mul_cancel₀ ha_pos.ne']
    have hden1 : a - a⁻¹ ≠ 0 := by
      intro h0
      have ha_eq_inv : a = a⁻¹ := sub_eq_zero.mp h0
      have hsq1 : a * a = 1 := by
        calc a * a = a * a⁻¹ := by conv_lhs => rhs; rw [ha_eq_inv]
          _ = 1 := mul_inv_cancel₀ ha_pos.ne'
      linarith [ha_sq, Real.exp_one_gt_two]
    have hden2 : Real.exp 1 - 1 ≠ 0 := by linarith [Real.exp_one_gt_two]
    rw [← h1, ← h2]
    field_simp [ha_pos.ne', hden1, hden2]
  rw [ha_inv, hfrac]

/-- Lower numerical bound `(93 / 43)^2 ≤ chebPaperBound`. -/
theorem sq_93_div_43_le_chebPaperBound : (93 / 43 : ℝ) ^ 2 ≤ chebPaperBound := by
  rw [chebPaperBound_eq_exp_one]
  have he1 : 1 < Real.exp 1 := lt_trans one_lt_two Real.exp_one_gt_two
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr he1
  have hsub_le : Real.exp 1 - 1 ≤ 43 / 25 := by linarith
  have hinv : (25 / 43 : ℝ) ≤ (Real.exp 1 - 1)⁻¹ := by
    rw [show (25 / 43 : ℝ) = (43 / 25 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) hsub_pos).mpr hsub_le
  have hratio : (93 / 43 : ℝ) ≤ (Real.exp 1 + 1) / (Real.exp 1 - 1) := by
    have hid1 : (Real.exp 1 + 1) / (Real.exp 1 - 1) = 1 + 2 * (Real.exp 1 - 1)⁻¹ := by
      field_simp [hsub_pos.ne']
      ring
    have hid2 : (93 / 43 : ℝ) = 1 + 2 * (25 / 43 : ℝ) := by norm_num
    rw [hid1, hid2]
    linarith
  exact pow_le_pow_left₀ (by norm_num) hratio 2

/-- For `u ∈ [0, 1)`, `exp (2 * u) ≤ (1 + u) / (1 - u)`. -/
theorem exp_two_mul_le_one_add_div_one_sub {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Real.exp (2 * u) ≤ (1 + u) / (1 - u) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-2 * t) - (1 - t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - (1 + 2 * t) * Real.exp (-2 * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * t)) t := by
      convert hlin.exp using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hprod := (h1.fun_mul h2).fun_sub h3
    convert hprod using 1
    ring
  have hmono : Monotone g :=
    monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]
      have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-2 * t)).le
      have hid : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
        rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
      linarith
  have hg0 : g 0 ≤ g u := hmono hu.1
  have hg0_val : g 0 = 0 := by simp [g]
  rw [hg0_val] at hg0
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hineq : 1 - u ≤ (1 + u) * Real.exp (-2 * u) := by
    dsimp only [g] at hg0
    linarith
  have hmul := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (2 * u)).le
  have hid : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero]
  rw [mul_assoc, hid, mul_one] at hmul
  exact (le_div_iff₀ h1u).mpr (by linarith)

private lemma two_add_sq_le_exp_add_exp_neg (x : ℝ) :
    2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → 2 + t ^ 2 ≤ Real.exp t + Real.exp (-t) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [neg_sq, add_comm] using hnonneg (-x) (neg_nonneg.mpr hx)
  intro t ht
  let f1 : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hf1_deriv : ∀ y : ℝ, HasDerivAt f1 (Real.exp y + Real.exp (-y) - 2) y := fun y ↦ by
    have hneg : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have hlin : HasDerivAt (fun z : ℝ ↦ (2 : ℝ) * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    convert ((Real.hasDerivAt_exp y).fun_sub hneg).fun_sub hlin using 1
    ring
  have hf1_mono : Monotone f1 :=
    monotone_of_deriv_nonneg (fun y ↦ (hf1_deriv y).differentiableAt) fun y ↦ by
      rw [(hf1_deriv y).deriv]
      have hpos : 0 < Real.exp y := Real.exp_pos y
      have hsq : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
      have hid : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
      rw [hid]
      have hmul : 2 ≤ Real.exp y + (Real.exp y)⁻¹ := by
        have h1 : 2 * Real.exp y ≤ Real.exp y * Real.exp y + 1 := by nlinarith
        have h2 : 2 ≤ (Real.exp y * Real.exp y + 1) / Real.exp y := (le_div_iff₀ hpos).mpr h1
        have h3 : (Real.exp y * Real.exp y + 1) / Real.exp y = Real.exp y + (Real.exp y)⁻¹ := by
          field_simp [hpos.ne']
        linarith
      linarith
  let f2 : ℝ → ℝ := fun y ↦ Real.exp y + Real.exp (-y) - 2 - y ^ 2
  have hf2_deriv : ∀ y : ℝ, HasDerivAt f2 (f1 y) y := fun y ↦ by
    have hneg : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hconst : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 y := hasDerivAt_const y (2 : ℝ)
    convert (((Real.hasDerivAt_exp y).fun_add hneg).fun_sub hconst).fun_sub hsq using 1
    dsimp only [f1]
    ring
  have hf2_mono : MonotoneOn f2 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf2_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf2_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
      rw [(hf2_deriv y).deriv]
      rw [interior_Ici] at hy
      have h0 : f1 0 ≤ f1 y := hf1_mono (le_of_lt hy)
      have hf1_0 : f1 0 = 0 := by simp [f1]
      linarith
  have hle : f2 0 ≤ f2 t := hf2_mono Set.self_mem_Ici ht ht
  have hf2_0 : f2 0 = 0 := by dsimp only [f2]; norm_num
  dsimp only [f2] at hle
  linarith

/-- Hyperbolic quadratic lower bound
`1 + t^2 ≤ (exp (√2 * t) + exp (-(√2 * t))) / 2`. -/
theorem cosh_sqrt_two_mul_ge (t : ℝ) :
    1 + t ^ 2 ≤ (Real.exp (Real.sqrt 2 * t) + Real.exp (-(Real.sqrt 2 * t))) / 2 := by
  have h := two_add_sq_le_exp_add_exp_neg (Real.sqrt 2 * t)
  have hsq : (Real.sqrt 2 * t) ^ 2 = 2 * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq] at h
  linarith

/-- Monotonicity of `T_n` on `[1, ∞)`. -/
theorem eval_T_real_mono_of_one_le (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Polynomial.Chebyshev.T ℝ n).eval x ≤ (Polynomial.Chebyshev.T ℝ n).eval y := by
  let r : ℝ → ℝ := fun z ↦ z + Real.sqrt (z ^ 2 - 1)
  have hr_ge : ∀ {z : ℝ}, 1 ≤ z → 1 ≤ r z := fun {z} hz ↦ by
    dsimp only [r]
    linarith [Real.sqrt_nonneg (z ^ 2 - 1)]
  have hr_half : ∀ {z : ℝ}, 1 ≤ z → (r z + (r z)⁻¹) / 2 = z := fun {z} hz ↦ by
    have hzsq : 0 ≤ z ^ 2 - 1 := by nlinarith
    have hr_pos : 0 < r z := zero_lt_one.trans_le (hr_ge hz)
    have hprod : r z * (z - Real.sqrt (z ^ 2 - 1)) = 1 := by
      dsimp only [r]
      calc (z + Real.sqrt (z ^ 2 - 1)) * (z - Real.sqrt (z ^ 2 - 1))
          = z ^ 2 - (Real.sqrt (z ^ 2 - 1)) ^ 2 := by ring
        _ = z ^ 2 - (z ^ 2 - 1) := by rw [Real.sq_sqrt hzsq]
        _ = 1 := by ring
    have hinv : (r z)⁻¹ = z - Real.sqrt (z ^ 2 - 1) := by
      exact inv_eq_of_mul_eq_one_right hprod
    rw [hinv]
    dsimp only [r]
    ring
  have hr1 : 1 ≤ r x := hr_ge hx
  have hr2 : 1 ≤ r y := hr_ge (hx.trans hxy)
  have hr12 : r x ≤ r y := by
    dsimp only [r]
    have hsq : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq]
  have hy : 1 ≤ y := hx.trans hxy
  rw [← hr_half hx, ← hr_half hy,
    Polynomial.eval_T_real_half_add_inv n (zero_lt_one.trans_le hr1).ne',
    Polynomial.eval_T_real_half_add_inv n (zero_lt_one.trans_le hr2).ne']
  have hr1_pos : 0 < r x := zero_lt_one.trans_le hr1
  have hr2_pos : 0 < r y := zero_lt_one.trans_le hr2
  have hid : (r y ^ n + (r y)⁻¹ ^ n) - (r x ^ n + (r x)⁻¹ ^ n) =
      (r y ^ n - r x ^ n) * (1 - (r x * r y)⁻¹ ^ n) := by
    have h1 : r y ^ n * (r x * r y)⁻¹ ^ n = (r x)⁻¹ ^ n := by
      rw [← mul_pow, mul_inv, mul_left_comm, mul_inv_cancel₀ hr2_pos.ne', mul_one]
    have h2 : r x ^ n * (r x * r y)⁻¹ ^ n = (r y)⁻¹ ^ n := by
      rw [← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr1_pos.ne', one_mul]
    linear_combination h1 - h2
  have hpow : 0 ≤ r y ^ n - r x ^ n :=
    sub_nonneg.mpr (pow_le_pow_left₀ hr1_pos.le hr12 n)
  have hprod_ge : 1 ≤ r x * r y := one_le_mul_of_one_le_of_one_le hr1 hr2
  have hinv_le : (r x * r y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod_ge
  have hinv_pow : 0 ≤ 1 - (r x * r y)⁻¹ ^ n :=
    sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr (mul_pos hr1_pos hr2_pos).le) hinv_le)
  have hdiff : 0 ≤ (r y ^ n + (r y)⁻¹ ^ n) - (r x ^ n + (r x)⁻¹ ^ n) := by
    rw [hid]
    exact mul_nonneg hpow hinv_pow
  linarith

end ScalarBounds

/-! ### 3. Spectral Bridge and Repaired Lemma 5 -/

section RepairedLemma5

private lemma isConsensusMatrix_eigenvalues_zero_or_mem {N : ℕ} [NeZero N]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) (hN : 2 ≤ N) (i : Fin N) :
    hP.isHermitian.eigenvalues i = 0 ∨
      (Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) ≤
          hP.isHermitian.eigenvalues i ∧
        hP.isHermitian.eigenvalues i ≤ Matrix.largestEigenvalue hP.isHermitian) := by
  let hPh := hP.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  set k : Fin (Fintype.card (Fin N)) := e.symm i
  have heig : hPh.eigenvalues i = hPh.eigenvalues₀ k := by
    simp [k, e, Matrix.IsHermitian.eigenvalues]
  have hup : hPh.eigenvalues i ≤ Matrix.largestEigenvalue hPh := by
    rw [heig, Matrix.largestEigenvalue_def]
    exact hPh.eigenvalues₀_antitone (Fin.zero_le k)
  by_cases hlt : k.val < N - 1
  · right
    refine ⟨?_, hup⟩
    rw [heig, Matrix.secondSmallestEigenvalue_def]
    exact hPh.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp; (conv_rhs => rw [hcard]); omega))
  · left
    have hkeq : k = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    by_contra hne
    have hpos_i : 0 < hPh.eigenvalues i :=
      lt_of_le_of_ne (hP.posSemidef.eigenvalues_nonneg i) (Ne.symm hne)
    have h2pos : 0 < Matrix.secondSmallestEigenvalue hPh (by simpa using hN) :=
      Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
        (fun v hv a b ↦ (hP.mulVec_eq_zero_iff v).mp hv a b) (by simpa using hN)
    have hall_pos : ∀ j : Fin N, 0 < hPh.eigenvalues j := fun j ↦ by
      by_cases hj : (e.symm j).val < N - 1
      · have hle : Matrix.secondSmallestEigenvalue hPh (by simpa using hN) ≤ hPh.eigenvalues j := by
          change _ ≤ hPh.eigenvalues₀ (e.symm j)
          rw [Matrix.secondSmallestEigenvalue_def]
          exact hPh.eigenvalues₀_antitone
            (Fin.le_def.mpr (by dsimp; (conv_rhs => rw [hcard]); omega))
        exact h2pos.trans_le hle
      · have hj_eq : e.symm j = k := by
          rw [hkeq]
          exact Fin.ext (by simp; omega)
        have hji : j = i := e.symm.injective hj_eq
        simpa [hji] using hpos_i
    have hpd : P.PosDef := hPh.posDef_iff_eigenvalues_pos.mpr hall_pos
    have h1_ne : (fun _ : Fin N ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      norm_num at this
    have hpos_dot : 0 < (star (fun _ : Fin N ↦ (1 : ℝ))) ⬝ᵥ (P *ᵥ fun _ ↦ 1) :=
      hpd.dotProduct_mulVec_pos h1_ne
    rw [hP.mulVec_one, dotProduct_zero] at hpos_dot
    exact lt_irrefl 0 hpos_dot

private lemma dotProduct_mulVec_unitary_diag {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℝ) (d y : Fin N → ℝ) :
    y ⬝ᵥ (((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d *
        star (U : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y) =
      ∑ k, d k * ((star (U : Matrix (Fin N) (Fin N) ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (U : Matrix (Fin N) (Fin N) ℝ)ᵀ = star (U : Matrix (Fin N) (Fin N) ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hUs]
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (y : Fin N → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ))ᵀ =
      hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma eigenvectorBasis_dotProduct_eq_one {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (k : Fin N) :
    (⇑(hM.eigenvectorBasis k) : Fin N → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis k) = 1 := by
  have h : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [dotProduct, sq] using h

private lemma isConsensusMatrix_aeval_poly {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hP : IsConsensusMatrix P) (p : Polynomial ℝ) (hp0 : p.eval 0 = 0)
    {c_low c_high : ℝ} (hc_pos : 0 < c_low)
    (hspec : ∀ i : Fin N, hP.isHermitian.eigenvalues i ≠ 0 →
      c_low ≤ p.eval (hP.isHermitian.eigenvalues i) ∧
        p.eval (hP.isHermitian.eigenvalues i) ≤ c_high)
    (hQh : (Polynomial.aeval P p).IsHermitian :=
      isHermitian_aeval_of_isHermitian hP.isHermitian p) :
    IsConsensusMatrix (Polynomial.aeval P p) ∧
    c_low ≤ Matrix.secondSmallestEigenvalue hQh (by simpa using hN) ∧
    Matrix.largestEigenvalue hQh ≤ c_high ∧
    0 < Matrix.largestEigenvalue hQh := by
  let hPh := hP.isHermitian
  let U : Matrix (Fin N) (Fin N) ℝ := hPh.eigenvectorUnitary
  let d : Fin N → ℝ := fun i ↦ p.eval (hPh.eigenvalues i)
  have hUinv : star U = U⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_ |>.symm
    exact Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  have hPspec : P = U * Matrix.diagonal hPh.eigenvalues * U⁻¹ := by
    rw [← hUinv]
    exact isHermitian_spectral_form hPh
  have hQspec : Polynomial.aeval P p = U * Matrix.diagonal d * star U := by
    rw [hUinv]
    exact Matrix.aeval_conj_diagonal Unitary.isUnit_coe hPh.eigenvalues hPspec p
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    by_cases hi : hPh.eigenvalues i = 0
    · dsimp only [d]; rw [hi, hp0]
    · exact (hc_pos.trans_le (hspec i hi).1).le
  have hd_zero_iff : ∀ i, d i = 0 ↔ hPh.eigenvalues i = 0 := fun i ↦ by
    by_cases hi : hPh.eigenvalues i = 0
    · simp [d, hi, hp0]
    · exact iff_of_false (hc_pos.trans_le (hspec i hi).1).ne' hi
  have hQpsd : (Polynomial.aeval P p).PosSemidef := by
    rw [hQspec]
    exact posSemidef_eigenvectorUnitary_conj hPh hd_nn
  have hker : ∀ x : Fin N → ℝ, Polynomial.aeval P p *ᵥ x = 0 ↔ ∀ i j, x i = x j := fun x ↦ by
    have hQdot : Polynomial.aeval P p *ᵥ x = 0 ↔ x ⬝ᵥ (Polynomial.aeval P p *ᵥ x) = 0 := by
      simpa [star_trivial] using (hQpsd.dotProduct_mulVec_zero_iff (x := x)).symm
    have hPdot : P *ᵥ x = 0 ↔ x ⬝ᵥ (P *ᵥ x) = 0 := by
      simpa [star_trivial] using (hP.posSemidef.dotProduct_mulVec_zero_iff (x := x)).symm
    have hqQ : x ⬝ᵥ (Polynomial.aeval P p *ᵥ x) =
        ∑ i, d i * ((star U *ᵥ x) i) ^ 2 := by
      conv_lhs => rw [hQspec]
      exact dotProduct_mulVec_unitary_diag hPh.eigenvectorUnitary d x
    have hqP : x ⬝ᵥ (P *ᵥ x) = ∑ i, hPh.eigenvalues i * ((star U *ᵥ x) i) ^ 2 := by
      conv_lhs => rw [isHermitian_spectral_form hPh]
      exact dotProduct_mulVec_unitary_diag hPh.eigenvectorUnitary hPh.eigenvalues x
    have hdot_iff : x ⬝ᵥ (Polynomial.aeval P p *ᵥ x) = 0 ↔ x ⬝ᵥ (P *ᵥ x) = 0 := by
      rw [hqQ, hqP, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hd_nn i) (sq_nonneg _),
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (hP.posSemidef.eigenvalues_nonneg i) (sq_nonneg _)]
      refine forall₂_congr fun i _ ↦ ?_
      simp [mul_eq_zero, hd_zero_iff i]
    exact (hQdot.trans hdot_iff).trans (hPdot.symm.trans (hP.mulVec_eq_zero_iff x))
  have hQcons : IsConsensusMatrix (Polynomial.aeval P p) := ⟨hQpsd, hker⟩
  have hsand : ∀ y : Fin N → ℝ, ∑ i, y i = 0 →
      c_low * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Polynomial.aeval P p *ᵥ y) ∧
        y ⬝ᵥ (Polynomial.aeval P p *ᵥ y) ≤ c_high * (y ⬝ᵥ y) := fun y hy ↦ by
    have hqQ : y ⬝ᵥ (Polynomial.aeval P p *ᵥ y) = ∑ i, d i * ((star U *ᵥ y) i) ^ 2 := by
      conv_lhs => rw [hQspec]
      exact dotProduct_mulVec_unitary_diag hPh.eigenvectorUnitary d y
    have hzero_of_eig0 : ∀ i : Fin N, hPh.eigenvalues i = 0 →
        (star (hPh.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ y) i = 0 := fun i hi ↦ by
      have hconst := (hP.mulVec_eq_zero_iff ⇑(hPh.eigenvectorBasis i)).mp
        (by rw [hPh.mulVec_eigenvectorBasis, hi, zero_smul])
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ j, (star (hPh.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) i j) * y j
          = ∑ j, hPh.eigenvectorBasis i j * y j := by simp
        _ = hPh.eigenvectorBasis i 0 * ∑ j, y j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hconst j 0]
        _ = 0 := by rw [hy, mul_zero]
    rw [dotProduct_self_eq_sum_star_eigenvectorUnitary hPh y, hqQ, Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun i _ ↦ ?_
    · by_cases hi : hPh.eigenvalues i = 0
      · dsimp only [U]
        rw [hzero_of_eig0 i hi]
        simp
      · exact mul_le_mul_of_nonneg_right (hspec i hi).1 (sq_nonneg _)
    · by_cases hi : hPh.eigenvalues i = 0
      · dsimp only [U]
        rw [hzero_of_eig0 i hi]
        simp
      · exact mul_le_mul_of_nonneg_right (hspec i hi).2 (sq_nonneg _)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have heig_bounds : ∀ k : Fin (Fintype.card (Fin N)), hQh.eigenvalues₀ k ≠ 0 →
      c_low ≤ hQh.eigenvalues₀ k ∧ hQh.eigenvalues₀ k ≤ c_high := fun k hk ↦ by
    let i := e k
    let v : Fin N → ℝ := ⇑(hQh.eigenvectorBasis i)
    have hv_norm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_eq_one hQh i
    have hv_eig : Polynomial.aeval P p *ᵥ v = hQh.eigenvalues₀ k • v := by
      have hi : hQh.eigenvalues i = hQh.eigenvalues₀ k := by
        simp [i, e, Matrix.IsHermitian.eigenvalues]
      rw [← hi]
      exact hQh.mulVec_eigenvectorBasis i
    have hv_sum : ∑ j, v j = 0 := by
      have h0 : v ⬝ᵥ (Polynomial.aeval P p *ᵥ fun _ ↦ 1) = 0 := by
        rw [hQcons.mulVec_one, dotProduct_zero]
      have h1 : v ⬝ᵥ (Polynomial.aeval P p *ᵥ fun _ ↦ 1) = hQh.eigenvalues₀ k * ∑ j, v j := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQcons.isSymm, hv_eig,
          smul_dotProduct, smul_eq_mul]
        simp [dotProduct]
      exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_left hk
    have hq : v ⬝ᵥ (Polynomial.aeval P p *ᵥ v) = hQh.eigenvalues₀ k := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    simpa [hv_norm, hq] using hsand v hv_sum
  have h2pos : 0 < Matrix.secondSmallestEigenvalue hQh (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hQcons.posSemidef hQcons.mulVec_one
      (fun x hx a b ↦ (hQcons.mulVec_eq_zero_iff x).mp hx a b) (by simpa using hN)
  have hmax_pos : 0 < Matrix.largestEigenvalue hQh :=
    h2pos.trans_le (Matrix.secondSmallestEigenvalue_le_largestEigenvalue hQh (by simpa using hN))
  refine ⟨hQcons, ?_, ?_, hmax_pos⟩
  · rw [Matrix.secondSmallestEigenvalue_def]
    exact (heig_bounds ⟨Fintype.card (Fin N) - 2, by simp; omega⟩ h2pos.ne').1
  · rw [Matrix.largestEigenvalue_def]
    exact (heig_bounds ⟨0, Fintype.card_pos⟩ hmax_pos.ne').2

private lemma isConsensusMatrix_smul {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : IsConsensusMatrix Q) {a : ℝ} (ha : 0 < a) : IsConsensusMatrix (a • Q) := by
  refine ⟨hQ.posSemidef.smul ha.le, fun x ↦ ?_⟩
  rw [Matrix.smul_mulVec, smul_eq_zero_iff_right ha.ne']
  exact hQ.mulVec_eq_zero_iff x

private lemma largestEigenvalue_smul {N : ℕ} [NeZero N] {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (haQ : (a • Q).IsHermitian := hQ.smul (IsSelfAdjoint.all a)) :
    Matrix.largestEigenvalue haQ = a * Matrix.largestEigenvalue hQ := by
  rw [largestEigenvalue_eq_maxEigenvalue, largestEigenvalue_eq_maxEigenvalue]
  obtain ⟨i₁, hi₁⟩ := hQ.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : Fin N → ℝ := ⇑(hQ.eigenvectorBasis i₁)
  have hu_norm : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_eq_one hQ i₁
  have hu_eig : u ⬝ᵥ ((a • Q) *ᵥ u) = a * hQ.maxEigenvalue := by
    rw [Matrix.smul_mulVec, hQ.mulVec_eigenvectorBasis i₁, hi₁, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hu_norm, mul_one]
  have hge : a * hQ.maxEigenvalue ≤ haQ.maxEigenvalue := by
    have hup := haQ.dotProduct_le_maxEigenvalue_mul u
    rw [hu_eig, hu_norm, mul_one] at hup
    exact hup
  obtain ⟨i₂, hi₂⟩ := haQ.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : Fin N → ℝ := ⇑(haQ.eigenvectorBasis i₂)
  have hv_norm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_eq_one haQ i₂
  have hv_eig : v ⬝ᵥ ((a • Q) *ᵥ v) = haQ.maxEigenvalue := by
    rw [haQ.mulVec_eigenvectorBasis i₂, hi₂, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hle : haQ.maxEigenvalue ≤ a * hQ.maxEigenvalue := by
    have hup := mul_le_mul_of_nonneg_left (hQ.dotProduct_le_maxEigenvalue_mul v) ha
    rw [hv_norm, mul_one, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hv_eig] at hup
    exact hup
  exact le_antisymm hle hge

private lemma secondSmallestEigenvalue_smul {N : ℕ} [NeZero N] {Q : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hQ : IsConsensusMatrix Q) {a : ℝ} (ha : 0 < a)
    (haQ : (a • Q).IsHermitian := hQ.isHermitian.smul (IsSelfAdjoint.all a)) :
    Matrix.secondSmallestEigenvalue haQ (by simpa using hN) =
      a * Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) := by
  have haQ_cons : IsConsensusMatrix (a • Q) := isConsensusMatrix_smul hQ ha
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin N
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hmem_orth : ∀ {A : Matrix (Fin N) (Fin N) ℝ} (_ : IsConsensusMatrix A)
      (v : Fin N → ℝ), ∑ i, v i = 0 →
      R *ᵥ (Rᵀ *ᵥ v) = v ∧ (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) = v ⬝ᵥ v :=
    fun {A} _ v hv_sum ↦ by
      have hproj : Matrix.consensusProjMatrix (Fin N) *ᵥ v = v := by
        ext i
        rw [Matrix.consensusProjMatrix_mulVec_apply, hv_sum, zero_div, sub_zero]
      refine ⟨(hR.mulVec_transpose_mulVec v).trans hproj, ?_⟩
      have h0 : Matrix.consensusUnitVec (Fin N) ⬝ᵥ v = 0 := by
        rw [Matrix.dotProduct_consensusUnitVec_eq_div, hv_sum, zero_div]
      simpa [h0] using (hR.dotProduct_self_eq_sq_add v).symm
  have heig_sum_zero : ∀ {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsConsensusMatrix A)
      (i : Fin N) (hpos : 0 < hA.isHermitian.eigenvalues i),
      ∑ j, (⇑(hA.isHermitian.eigenvectorBasis i) : Fin N → ℝ) j = 0 := fun {A} hA i hpos ↦ by
    let v : Fin N → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
    have h0 : v ⬝ᵥ (A *ᵥ fun _ ↦ 1) = 0 := by rw [hA.mulVec_one, dotProduct_zero]
    have h1 : v ⬝ᵥ (A *ᵥ fun _ ↦ 1) = hA.isHermitian.eigenvalues i * ∑ j, v j := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isSymm,
        hA.isHermitian.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, v]
    exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_left hpos.ne'
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨Fintype.card (Fin N) - 2, by simp; omega⟩
  let iQ := e k₀
  have hQ_pos : 0 < Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hQ.posSemidef hQ.mulVec_one
      (fun v hv a b ↦ (hQ.mulVec_eq_zero_iff v).mp hv a b) (by simpa using hN)
  have hiQ_eq : hQ.isHermitian.eigenvalues iQ =
      Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) := by
    simp [iQ, e, Matrix.IsHermitian.eigenvalues, Matrix.secondSmallestEigenvalue_def, k₀]
  let u : Fin N → ℝ := ⇑(hQ.isHermitian.eigenvectorBasis iQ)
  have hu_norm : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_eq_one hQ.isHermitian iQ
  have hu_sum : ∑ j, u j = 0 := heig_sum_zero hQ iQ (hiQ_eq ▸ hQ_pos)
  obtain ⟨huR, huR_norm⟩ := hmem_orth hQ u hu_sum
  have hle : Matrix.secondSmallestEigenvalue haQ (by simpa using hN) ≤
      a * Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) := by
    have hsand := (Matrix.reducedMatrix_rayleigh_sandwich haQ_cons.posSemidef haQ_cons.mulVec_one
      (fun v hv a b ↦ (haQ_cons.mulVec_eq_zero_iff v).mp hv a b) (by simpa using hN) hR (Rᵀ *ᵥ u)).1
    have hquad : (Rᵀ *ᵥ u) ⬝ᵥ ((Rᵀ * (a • Q) * R) *ᵥ (Rᵀ *ᵥ u)) =
        a * Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, huR,
        Matrix.smul_mulVec, hQ.isHermitian.mulVec_eigenvectorBasis iQ, hiQ_eq, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_norm, mul_one]
    rw [huR_norm, hu_norm, mul_one, hquad] at hsand
    exact hsand
  let iaQ := e k₀
  have haQ_pos : 0 < Matrix.secondSmallestEigenvalue haQ (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos haQ_cons.posSemidef haQ_cons.mulVec_one
      (fun v hv a b ↦ (haQ_cons.mulVec_eq_zero_iff v).mp hv a b) (by simpa using hN)
  have hiaQ_eq : haQ.eigenvalues iaQ = Matrix.secondSmallestEigenvalue haQ (by simpa using hN) := by
    simp [iaQ, e, Matrix.IsHermitian.eigenvalues, Matrix.secondSmallestEigenvalue_def, k₀]
  let v : Fin N → ℝ := ⇑(haQ.eigenvectorBasis iaQ)
  have hv_norm : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_eq_one haQ iaQ
  have hv_sum : ∑ j, v j = 0 := heig_sum_zero haQ_cons iaQ (hiaQ_eq ▸ haQ_pos)
  obtain ⟨hvR, hvR_norm⟩ := hmem_orth haQ_cons v hv_sum
  have hge : a * Matrix.secondSmallestEigenvalue hQ.isHermitian (by simpa using hN) ≤
      Matrix.secondSmallestEigenvalue haQ (by simpa using hN) := by
    have hsand := (Matrix.reducedMatrix_rayleigh_sandwich hQ.posSemidef hQ.mulVec_one
      (fun v hv a b ↦ (hQ.mulVec_eq_zero_iff v).mp hv a b) (by simpa using hN) hR (Rᵀ *ᵥ v)).1
    have hquad : a * ((Rᵀ *ᵥ v) ⬝ᵥ ((Rᵀ * Q * R) *ᵥ (Rᵀ *ᵥ v))) =
        Matrix.secondSmallestEigenvalue haQ (by simpa using hN) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hvR,
        ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec,
        haQ.mulVec_eigenvectorBasis iaQ, hiaQ_eq, dotProduct_smul, smul_eq_mul,
        hv_norm, mul_one]
    rw [hvR_norm, hv_norm, mul_one] at hsand
    nlinarith [mul_le_mul_of_nonneg_left hsand ha.le]
  exact le_antisymm hle hge

theorem chebEigRatio_chebNormMatrix_eq {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hN : 2 ≤ N) (τ : ℕ) (c : ℝ)
    (hQ : IsConsensusMatrix (chebPrecondMatrix P τ c))
    (hlam : 0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c)) :
    chebEigRatio (isHermitian_chebNormMatrix hP τ c) hN =
      chebEigRatio (isHermitian_chebPrecondMatrix hP τ c) hN := by
  rw [chebEigRatio_def, chebEigRatio_def]
  have h1 : Matrix.largestEigenvalue (isHermitian_chebNormMatrix hP τ c) =
      (Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))⁻¹ *
        Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c) :=
    largestEigenvalue_smul (isHermitian_chebPrecondMatrix hP τ c) (inv_pos.mpr hlam).le
      (isHermitian_chebNormMatrix hP τ c)
  have h2 :
      Matrix.secondSmallestEigenvalue (isHermitian_chebNormMatrix hP τ c) (by simpa using hN) =
        (Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP τ c))⁻¹ *
          Matrix.secondSmallestEigenvalue
            (isHermitian_chebPrecondMatrix hP τ c) (by simpa using hN) :=
    secondSmallestEigenvalue_smul hN hQ (inv_pos.mpr hlam) (isHermitian_chebNormMatrix hP τ c)
  rw [h1, h2, mul_div_mul_left _ _ (inv_ne_zero hlam.ne')]

private lemma eval_T_chebParamC_hyperbolic {κP : ℝ} (hκ : 1 < κP) :
    let τ := chebDeg κP
    let c := chebParamC κP
    let u := (Real.sqrt κP)⁻¹
    let r := (1 + u) / (1 - u)
    0 < u ∧ u < 1 ∧ u ^ 2 = κP⁻¹ ∧ 1 ≤ r ∧ (r + r⁻¹) / 2 = c ∧
      (Polynomial.Chebyshev.T ℝ τ).eval c = (r ^ τ + r⁻¹ ^ τ) / 2 ∧
      Real.exp 2 ≤ r ^ τ ∧
      0 < (Polynomial.Chebyshev.T ℝ τ).eval c := by
  intro τ c u r
  have hκ_pos : 0 < κP := zero_lt_one.trans hκ
  have hsqrt_gt1 : 1 < Real.sqrt κP := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hu_pos : 0 < u := inv_pos.mpr (zero_lt_one.trans hsqrt_gt1)
  have hu_lt1 : u < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hu_sq : u ^ 2 = κP⁻¹ := by
    dsimp only [u]
    rw [inv_pow, Real.sq_sqrt hκ_pos.le]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt1
  have hr_ge1 : 1 ≤ r := (one_le_div h1u_pos).mpr (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hhalf : (r + r⁻¹) / 2 = c := by
    dsimp only [r, c]
    rw [inv_div, chebParamC_def]
    have h1u_add : 0 < 1 + u := by positivity
    have h1u2 : 1 - u ^ 2 = (κP - 1) / κP := by
      rw [hu_sq]
      field_simp [hκ_pos.ne']
    have h1u2_add : 1 + u ^ 2 = (κP + 1) / κP := by
      rw [hu_sq]
      field_simp [hκ_pos.ne']
    have hdiv : ((1 + u) / (1 - u) + (1 - u) / (1 + u)) / 2 = (1 + u ^ 2) / (1 - u ^ 2) := by
      field_simp [h1u_pos.ne', h1u_add.ne', (by nlinarith : 1 - u ^ 2 ≠ 0)]
      ring
    rw [hdiv, h1u2, h1u2_add]
    field_simp [hκ_pos.ne', (sub_pos.mpr hκ).ne']
  have hT : (Polynomial.Chebyshev.T ℝ τ).eval c = (r ^ τ + r⁻¹ ^ τ) / 2 := by
    rw [← hhalf]
    exact Polynomial.eval_T_real_half_add_inv τ hr_pos.ne'
  have hexp_r : Real.exp (2 * u) ≤ r := exp_two_mul_le_one_add_div_one_sub ⟨hu_pos.le, hu_lt1⟩
  have hτ_ge : Real.sqrt κP ≤ (τ : ℝ) := Nat.le_ceil (Real.sqrt κP)
  have h2_le : 2 ≤ 2 * (τ : ℝ) * u := by
    have h1 : 1 ≤ (τ : ℝ) * u := by
      dsimp only [u]
      rw [← div_eq_mul_inv, one_le_div (zero_lt_one.trans hsqrt_gt1)]
      exact hτ_ge
    linarith
  have hexp_pow : Real.exp 2 ≤ r ^ τ := by
    calc Real.exp 2 ≤ Real.exp (2 * (τ : ℝ) * u) := Real.exp_le_exp.mpr h2_le
      _ = Real.exp ((τ : ℝ) * (2 * u)) := by ring_nf
      _ = (Real.exp (2 * u)) ^ τ := Real.exp_nat_mul (2 * u) τ
      _ ≤ r ^ τ := pow_le_pow_left₀ (Real.exp_pos _).le hexp_r τ
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ τ).eval c := by
    rw [hT]
    positivity
  exact ⟨hu_pos, hu_lt1, hu_sq, hr_ge1, hhalf, hT, hexp_pow, hT_pos⟩

private lemma repaired_lemma5_of_eig_sandwich {N : ℕ} [NeZero N]
    {P : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hP : IsConsensusMatrix P)
    {τ : ℕ} {c c_low c_high : ℝ} (hc_pos : 0 < c_low)
    (hc_bound : c_high / c_low ≤ chebPaperBound)
    (hT_ne : (Polynomial.Chebyshev.T ℝ τ).eval c ≠ 0)
    (hspec : ∀ i : Fin N, hP.isHermitian.eigenvalues i ≠ 0 →
      c_low ≤ (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ∧
        (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ≤ c_high) :
    IsConsensusMatrix (chebPrecondMatrix P τ c) ∧
    0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ c) ∧
    IsConsensusMatrix (chebNormMatrix hP.isHermitian τ c) ∧
    Matrix.largestEigenvalue (isHermitian_chebNormMatrix hP.isHermitian τ c) = 1 ∧
    chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian τ c) hN ≤ chebPaperBound := by
  have hp0 : (chebFilterPoly τ c).eval 0 = 0 := chebFilterPoly_eval_zero hT_ne
  obtain ⟨hQcons, hQlow, hQhigh, hlam1_pos⟩ :=
    isConsensusMatrix_aeval_poly hN hP (chebFilterPoly τ c) hp0 hc_pos hspec
      (isHermitian_chebPrecondMatrix hP.isHermitian τ c)
  have hQcons' : IsConsensusMatrix (chebPrecondMatrix P τ c) := hQcons
  have hLcons : IsConsensusMatrix (chebNormMatrix hP.isHermitian τ c) :=
    isConsensusMatrix_smul hQcons' (inv_pos.mpr hlam1_pos)
  have hLmax : Matrix.largestEigenvalue (isHermitian_chebNormMatrix hP.isHermitian τ c) = 1 :=
    (largestEigenvalue_smul (isHermitian_chebPrecondMatrix hP.isHermitian τ c)
      (inv_pos.mpr hlam1_pos).le (isHermitian_chebNormMatrix hP.isHermitian τ c)).trans
      (inv_mul_cancel₀ hlam1_pos.ne')
  have hratio_eq : chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian τ c) hN =
      chebEigRatio (isHermitian_chebPrecondMatrix hP.isHermitian τ c) hN :=
    chebEigRatio_chebNormMatrix_eq hP.isHermitian hN τ c hQcons' hlam1_pos
  have hratio_le : chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian τ c) hN ≤
      chebPaperBound := by
    rw [hratio_eq, chebEigRatio_def]
    have hc_high_nn : 0 ≤ c_high :=
      (hc_pos.trans_le (hQlow.trans ((Matrix.secondSmallestEigenvalue_le_largestEigenvalue
        (isHermitian_chebPrecondMatrix hP.isHermitian τ c) (by simpa using hN)).trans hQhigh))).le
    have hdiv_le : Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ c) /
        Matrix.secondSmallestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ c)
          (by simpa using hN) ≤ c_high / c_low :=
      div_le_div₀ hc_high_nn hQhigh hc_pos hQlow
    exact hdiv_le.trans hc_bound
  exact ⟨hQcons', hlam1_pos, hLcons, hLmax, hratio_le⟩

/-- Chebyshev-preconditioned eigengap bound under the sum spectrum normalization
`λ_1(P) + λ_{N-1}(P) = 2`. -/
theorem repaired_lemma5_sum_norm {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hP : IsConsensusMatrix P)
    (hκ : 1 < chebEigRatio hP.isHermitian hN)
    (hsum : Matrix.largestEigenvalue hP.isHermitian +
      Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) = 2) :
    let τ := chebDeg (chebEigRatio hP.isHermitian hN)
    let c := chebParamC (chebEigRatio hP.isHermitian hN)
    IsConsensusMatrix (chebPrecondMatrix P τ c) ∧
    0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ c) ∧
    IsConsensusMatrix (chebNormMatrix hP.isHermitian τ c) ∧
    Matrix.largestEigenvalue (isHermitian_chebNormMatrix hP.isHermitian τ c) = 1 ∧
    chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian τ c) hN ≤ chebPaperBound := by
  intro τ c
  set κP := chebEigRatio hP.isHermitian hN
  set lam1 := Matrix.largestEigenvalue hP.isHermitian
  set lamN1 := Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)
  have hlamN1_pos : 0 < lamN1 := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hκP_def : κP = lam1 / lamN1 := chebEigRatio_def hP.isHermitian hN
  have hlam_lt : lamN1 < lam1 := by
    rw [hκP_def, one_lt_div hlamN1_pos] at hκ
    exact hκ
  have hc_eq : c = 2 / (lam1 - lamN1) := by
    dsimp only [c]
    rw [chebParamC_def]
    change (lam1 / lamN1 + 1) / (lam1 / lamN1 - 1) = 2 / (lam1 - lamN1)
    have hdiff_ne : lam1 - lamN1 ≠ 0 := (sub_pos.mpr hlam_lt).ne'
    field_simp [hlamN1_pos.ne', hdiff_ne]
    linarith
  obtain ⟨_, _, _, _, _, hT, hexp_pow, hT_pos⟩ := eval_T_chebParamC_hyperbolic hκ
  set r := (1 + (Real.sqrt κP)⁻¹) / (1 - (Real.sqrt κP)⁻¹)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he1_le_e2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have he1_le_rτ : Real.exp 1 ≤ r ^ τ := he1_le_e2.trans hexp_pow
  have hrecip_le : Real.exp 1 + (Real.exp 1)⁻¹ ≤ r ^ τ + r⁻¹ ^ τ := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hrτ_pos : 0 < r ^ τ := (Real.exp_pos 2).trans_le hexp_pow
    have hinv_pow : r⁻¹ ^ τ = (r ^ τ)⁻¹ := inv_pow r τ
    rw [hinv_pow]
    have hid : (r ^ τ + (r ^ τ)⁻¹) - (Real.exp 1 + (Real.exp 1)⁻¹) =
        (r ^ τ - Real.exp 1) * (1 - (Real.exp 1 * r ^ τ)⁻¹) := by
      have hprod : (Real.exp 1 * r ^ τ)⁻¹ = (Real.exp 1)⁻¹ * (r ^ τ)⁻¹ := by rw [mul_inv]
      rw [hprod]
      field_simp [he_pos.ne', hrτ_pos.ne']
      ring
    have hprod_ge : 1 ≤ Real.exp 1 * r ^ τ :=
      one_le_mul_of_one_le_of_one_le he1 (he1.trans he1_le_rτ)
    have hdiff : 0 ≤ (r ^ τ + (r ^ τ)⁻¹) - (Real.exp 1 + (Real.exp 1)⁻¹) := by
      rw [hid]
      exact mul_nonneg (sub_nonneg.mpr he1_le_rτ) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hprod_ge))
    linarith
  set y : ℝ := 2 / (Real.exp 1 + (Real.exp 1)⁻¹)
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := by
    rw [div_lt_one (by positivity)]
    have hexp_inv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
    linarith [Real.exp_one_gt_two]
  have hT_inv_le : ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ ≤ y := by
    rw [hT, inv_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hrecip_le
  have hc_low_pos : 0 < 1 - y := sub_pos.mpr hy_lt1
  have hspec : ∀ i : Fin N, hP.isHermitian.eigenvalues i ≠ 0 →
      1 - y ≤ (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ∧
        (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ≤ 1 + y := fun i hi ↦ by
    rcases isConsensusMatrix_eigenvalues_zero_or_mem hP hN i with h0 | ⟨hlo, hhi⟩
    · exact (hi h0).elim
    · have harg : |c * (1 - hP.isHermitian.eigenvalues i)| ≤ 1 := by
        rw [hc_eq, abs_le]
        have hdiff_pos : 0 < lam1 - lamN1 := sub_pos.mpr hlam_lt
        have heq1 : 2 / (lam1 - lamN1) * (1 - hP.isHermitian.eigenvalues i) =
            (lam1 + lamN1 - 2 * hP.isHermitian.eigenvalues i) / (lam1 - lamN1) := by
          rw [hsum]
          field_simp [hdiff_pos.ne']
        rw [heq1]
        constructor
        · rw [le_div_iff₀ hdiff_pos]
          linarith
        · rw [div_le_one hdiff_pos]
          linarith
      have hTabs := Polynomial.Chebyshev.abs_eval_T_real_le_one τ harg
      rw [chebFilterPoly_eval]
      have hmul_le : |((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
          (Polynomial.Chebyshev.T ℝ τ).eval (c * (1 - hP.isHermitian.eigenvalues i))| ≤ y := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
        calc ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
              |(Polynomial.Chebyshev.T ℝ τ).eval (c * (1 - hP.isHermitian.eigenvalues i))|
            ≤ ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hTabs (inv_pos.mpr hT_pos).le
          _ = ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ := mul_one _
          _ ≤ y := hT_inv_le
      rcases abs_le.mp hmul_le with ⟨hl, hr⟩
      constructor <;> linarith
  have hy_eq : (1 + y) / (1 - y) = chebPaperBound := by
    rw [chebPaperBound_def]
    set a : ℝ := Real.exp (1 / 2)
    have ha_pos : 0 < a := Real.exp_pos (1 / 2)
    have ha_sq : a * a = Real.exp 1 := by
      dsimp only [a]; rw [← Real.exp_add]; norm_num
    have ha_inv_sq : a⁻¹ * a⁻¹ = (Real.exp 1)⁻¹ := by
      rw [← mul_inv, ha_sq]
    have ha_inv : Real.exp (-(1 / 2)) = a⁻¹ := Real.exp_neg (1 / 2)
    have hnum : Real.exp 1 + (Real.exp 1)⁻¹ + 2 = (a + a⁻¹) ^ 2 := by
      rw [← ha_inv_sq, ← ha_sq]
      calc a * a + a⁻¹ * a⁻¹ + 2 = a * a + a⁻¹ * a⁻¹ + 2 * (a * a⁻¹) := by
            rw [mul_inv_cancel₀ ha_pos.ne', mul_one]
        _ = (a + a⁻¹) ^ 2 := by ring
    have hden : Real.exp 1 + (Real.exp 1)⁻¹ - 2 = (a - a⁻¹) ^ 2 := by
      rw [← ha_inv_sq, ← ha_sq]
      calc a * a + a⁻¹ * a⁻¹ - 2 = a * a + a⁻¹ * a⁻¹ - 2 * (a * a⁻¹) := by
            rw [mul_inv_cancel₀ ha_pos.ne', mul_one]
        _ = (a - a⁻¹) ^ 2 := by ring
    have he_sum_pos : Real.exp 1 + (Real.exp 1)⁻¹ ≠ 0 := by positivity
    have ha_diff_ne : a - a⁻¹ ≠ 0 := by
      intro h0
      have ha_eq_inv : a = a⁻¹ := sub_eq_zero.mp h0
      have hsq1 : a * a = 1 := by
        calc a * a = a * a⁻¹ := by conv_lhs => rhs; rw [ha_eq_inv]
          _ = 1 := mul_inv_cancel₀ ha_pos.ne'
      linarith [ha_sq, Real.exp_one_gt_two]
    have hden_ne : Real.exp 1 + (Real.exp 1)⁻¹ - 2 ≠ 0 := by
      rw [hden]
      exact pow_ne_zero 2 ha_diff_ne
    dsimp only [y]
    rw [ha_inv]
    calc (1 + 2 / (Real.exp 1 + (Real.exp 1)⁻¹)) / (1 - 2 / (Real.exp 1 + (Real.exp 1)⁻¹))
        = (Real.exp 1 + (Real.exp 1)⁻¹ + 2) / (Real.exp 1 + (Real.exp 1)⁻¹ - 2) := by
            field_simp [he_sum_pos, hden_ne]
      _ = (a + a⁻¹) ^ 2 / (a - a⁻¹) ^ 2 := by rw [hnum, hden]
      _ = ((a + a⁻¹) / (a - a⁻¹)) ^ 2 := (div_pow _ _ 2).symm
  exact repaired_lemma5_of_eig_sandwich hN hP hc_low_pos hy_eq.le hT_pos.ne' hspec

private lemma cheb_max_norm_tail_bound {κP : ℝ} (hκ : 1 < κP) :
    let τ := chebDeg κP
    let c := chebParamC κP
    (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) / (Polynomial.Chebyshev.T ℝ τ).eval c ≤
      Real.exp (-7 / 12) + Real.exp (-2) := by
  intro τ c
  obtain ⟨hu_pos, hu_lt1, hu_sq, hr_ge1, _, hT, hexp_pow, _⟩ := eval_T_chebParamC_hyperbolic hκ
  set u := (Real.sqrt κP)⁻¹
  set r := (1 + u) / (1 - u)
  set s := Real.exp (Real.sqrt 2 * u)
  have hs_ge1 : 1 ≤ s := Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  have hcosh : 1 + κP⁻¹ ≤ (s + s⁻¹) / 2 := by
    rw [← hu_sq, show s⁻¹ = Real.exp (-(Real.sqrt 2 * u)) from (Real.exp_neg _).symm]
    exact cosh_sqrt_two_mul_ge u
  have hT_up : (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) ≤ (s ^ τ + s⁻¹ ^ τ) / 2 := by
    have h1 : 1 ≤ 1 + κP⁻¹ := by linarith [inv_pos.mpr (zero_lt_one.trans hκ)]
    have hmono := eval_T_real_mono_of_one_le τ h1 hcosh
    rwa [Polynomial.eval_T_real_half_add_inv τ hs_pos.ne'] at hmono
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hrτ_pos : 0 < r ^ τ := pow_pos hr_pos τ
  have hden_ge : r ^ τ ≤ r ^ τ + r⁻¹ ^ τ := by
    linarith [pow_nonneg (inv_nonneg.mpr hr_pos.le) τ]
  have hdiv : (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) / (Polynomial.Chebyshev.T ℝ τ).eval c ≤
      (s ^ τ + s⁻¹ ^ τ) / r ^ τ := by
    rw [hT]
    have hdiv1 : (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) / ((r ^ τ + r⁻¹ ^ τ) / 2) ≤
        ((s ^ τ + s⁻¹ ^ τ) / 2) / ((r ^ τ + r⁻¹ ^ τ) / 2) :=
      div_le_div_of_nonneg_right hT_up (by positivity)
    have hdiv2 : ((s ^ τ + s⁻¹ ^ τ) / 2) / ((r ^ τ + r⁻¹ ^ τ) / 2) =
        (s ^ τ + s⁻¹ ^ τ) / (r ^ τ + r⁻¹ ^ τ) := by field_simp
    have hdiv3 : (s ^ τ + s⁻¹ ^ τ) / (r ^ τ + r⁻¹ ^ τ) ≤ (s ^ τ + s⁻¹ ^ τ) / r ^ τ :=
      div_le_div_of_nonneg_left (by positivity) hrτ_pos hden_ge
    exact hdiv1.trans (hdiv2.trans_le hdiv3)
  have hsqrt2_lt : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hexp_r : Real.exp (2 * u) ≤ r := exp_two_mul_le_one_add_div_one_sub ⟨hu_pos.le, hu_lt1⟩
  have hτ_ge : Real.sqrt κP ≤ (τ : ℝ) := Nat.le_ceil (Real.sqrt κP)
  have hτu_ge1 : 1 ≤ (τ : ℝ) * u := by
    dsimp only [u]
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact hτ_ge
  have hs_div_r : s / r ≤ Real.exp (-(7 / 12) * u) := by
    have hsr : s / r ≤ Real.exp (Real.sqrt 2 * u) / Real.exp (2 * u) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_r
    have hsub : Real.exp (Real.sqrt 2 * u) / Real.exp (2 * u) =
        Real.exp ((Real.sqrt 2 - 2) * u) := by
      rw [← Real.exp_sub]
      ring_nf
    have hexp_le : (Real.sqrt 2 - 2) * u ≤ -(7 / 12) * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
    exact hsr.trans (hsub ▸ Real.exp_le_exp.mpr hexp_le)
  have hterm1 : s ^ τ / r ^ τ ≤ Real.exp (-7 / 12) := by
    rw [← div_pow]
    have h1 : (s / r) ^ τ ≤ (Real.exp (-(7 / 12) * u)) ^ τ :=
      pow_le_pow_left₀ (div_nonneg hs_pos.le hr_pos.le) hs_div_r τ
    have h2 : (Real.exp (-(7 / 12) * u)) ^ τ = Real.exp (-(7 / 12) * ((τ : ℝ) * u)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h3 : -(7 / 12 : ℝ) * ((τ : ℝ) * u) ≤ -7 / 12 := by nlinarith
    exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
  have hterm2 : s⁻¹ ^ τ / r ^ τ ≤ Real.exp (-2) := by
    have hsinv : s⁻¹ ^ τ ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hs_ge1)
    have h1 : s⁻¹ ^ τ / r ^ τ ≤ 1 / r ^ τ := div_le_div_of_nonneg_right hsinv hrτ_pos.le
    have h2 : (r ^ τ)⁻¹ ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos 2) hexp_pow
    exact h1.trans (by simpa [one_div] using h2)
  calc (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) / (Polynomial.Chebyshev.T ℝ τ).eval c
      ≤ (s ^ τ + s⁻¹ ^ τ) / r ^ τ := hdiv
    _ = s ^ τ / r ^ τ + s⁻¹ ^ τ / r ^ τ := add_div _ _ _
    _ ≤ Real.exp (-7 / 12) + Real.exp (-2) := add_le_add hterm1 hterm2

private lemma numerical_max_norm_bound :
    0 < 1 - (Real.exp (-7 / 12) + Real.exp (-2)) ∧
      (1 + 2 * Real.exp (-2)) / (1 - (Real.exp (-7 / 12) + Real.exp (-2))) ≤ chebPaperBound := by
  have hsum4 : ∑ i ∈ Finset.range 4, (7 / 12 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp (7 / 12) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsum4_val :
      (∑ i ∈ Finset.range 4, (7 / 12 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 18523 / 10368 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  rw [hsum4_val] at hsum4
  have hexp_neg712 : Real.exp (-7 / 12) ≤ 10368 / 18523 := by
    have hneg : Real.exp (-7 / 12) = (Real.exp (7 / 12))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [hneg, show (10368 / 18523 : ℝ) = (18523 / 10368 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hsum4
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg2 : Real.exp (-2) ≤ 100 / 729 := by
    have hsq : (729 / 100 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]
      calc (729 / 100 : ℝ) = (27 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he_gt.le 2
    rw [Real.exp_neg, show (100 / 729 : ℝ) = (729 / 100 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hsq
  have hc_low_gt : (4090105 / 13503267 : ℝ) ≤ 1 - (Real.exp (-7 / 12) + Real.exp (-2)) := by
    linarith
  have hc_low_pos : 0 < 1 - (Real.exp (-7 / 12) + Real.exp (-2)) :=
    lt_of_lt_of_le (by norm_num) hc_low_gt
  have hc_high_le : 1 + 2 * Real.exp (-2) ≤ 929 / 729 := by linarith
  have hratio_le : (1 + 2 * Real.exp (-2)) / (1 - (Real.exp (-7 / 12) + Real.exp (-2))) ≤
      (93 / 43 : ℝ) ^ 2 := by
    have h1 : (1 + 2 * Real.exp (-2)) / (1 - (Real.exp (-7 / 12) + Real.exp (-2))) ≤
        (929 / 729 : ℝ) / (4090105 / 13503267 : ℝ) :=
      div_le_div₀ (by positivity) hc_high_le (by norm_num) hc_low_gt
    have h2 : (929 / 729 : ℝ) / (4090105 / 13503267 : ℝ) ≤ (93 / 43 : ℝ) ^ 2 := by norm_num
    exact h1.trans h2
  exact ⟨hc_low_pos, hratio_le.trans sq_93_div_43_le_chebPaperBound⟩

/-- Chebyshev-preconditioned eigengap bound under the top-eigenvalue normalization `λ_1(P) = 1`. -/
theorem repaired_lemma5_max_norm {N : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin N) ℝ}
    (hN : 2 ≤ N) (hP : IsConsensusMatrix P)
    (hκ : 1 < chebEigRatio hP.isHermitian hN)
    (hmax : Matrix.largestEigenvalue hP.isHermitian = 1) :
    let τ := chebDeg (chebEigRatio hP.isHermitian hN)
    let c := chebParamC (chebEigRatio hP.isHermitian hN)
    IsConsensusMatrix (chebPrecondMatrix P τ c) ∧
    0 < Matrix.largestEigenvalue (isHermitian_chebPrecondMatrix hP.isHermitian τ c) ∧
    IsConsensusMatrix (chebNormMatrix hP.isHermitian τ c) ∧
    Matrix.largestEigenvalue (isHermitian_chebNormMatrix hP.isHermitian τ c) = 1 ∧
    chebEigRatio (isHermitian_chebNormMatrix hP.isHermitian τ c) hN ≤ chebPaperBound := by
  intro τ c
  set κP := chebEigRatio hP.isHermitian hN
  set lamN1 := Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN)
  have hlamN1_pos : 0 < lamN1 := Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
    (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hlamN1_eq : lamN1 = κP⁻¹ := by
    have hdef : κP = Matrix.largestEigenvalue hP.isHermitian / lamN1 :=
      chebEigRatio_def hP.isHermitian hN
    rw [hmax, one_div] at hdef
    rw [hdef, inv_inv]
  obtain ⟨_, _, _, _, _, hT, hexp_pow, hT_pos⟩ := eval_T_chebParamC_hyperbolic hκ
  set r := (1 + (Real.sqrt κP)⁻¹) / (1 - (Real.sqrt κP)⁻¹)
  have htail := cheb_max_norm_tail_bound hκ
  obtain ⟨hc_low_pos, hbound⟩ := numerical_max_norm_bound
  set c_low : ℝ := 1 - (Real.exp (-7 / 12) + Real.exp (-2))
  set c_high : ℝ := 1 + 2 * Real.exp (-2)
  have hT_inv_le : ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ ≤ 2 * Real.exp (-2) := by
    rw [hT, inv_div]
    have hden_ge : Real.exp 2 ≤ r ^ τ + r⁻¹ ^ τ := by
      have hr_pos : 0 < r := by
        have hκ_pos : 0 < κP := zero_lt_one.trans hκ
        have hsqrt_gt1 : 1 < Real.sqrt κP := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one hκ
        have hu_lt1 : (Real.sqrt κP)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
        exact div_pos (by positivity) (sub_pos.mpr hu_lt1)
      linarith [pow_nonneg (inv_nonneg.mpr hr_pos.le) τ]
    have h1 : 2 / (r ^ τ + r⁻¹ ^ τ) ≤ 2 / Real.exp 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 2) hden_ge
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg] at h1
    exact h1
  have hspec : ∀ i : Fin N, hP.isHermitian.eigenvalues i ≠ 0 →
      c_low ≤ (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ∧
        (chebFilterPoly τ c).eval (hP.isHermitian.eigenvalues i) ≤ c_high := fun i hi ↦ by
    rcases isConsensusMatrix_eigenvalues_zero_or_mem hP hN i with h0 | ⟨hlo, hhi⟩
    · exact (hi h0).elim
    · rw [hmax] at hhi
      change lamN1 ≤ hP.isHermitian.eigenvalues i at hlo
      rw [hlamN1_eq] at hlo
      set x := c * (1 - hP.isHermitian.eigenvalues i)
      have hc_pos : 0 < c := zero_lt_one.trans (one_lt_chebParamC hκ)
      have hx_le : x ≤ 1 + κP⁻¹ := by
        have hx_up : x ≤ c * (1 - κP⁻¹) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hlo 1) hc_pos.le
        have hκ_pos : 0 < κP := zero_lt_one.trans hκ
        have hκ1 : κP - 1 ≠ 0 := (sub_pos.mpr hκ).ne'
        have heq : c * (1 - κP⁻¹) = 1 + κP⁻¹ := by
          dsimp only [c]
          rw [chebParamC_def]
          change (κP + 1) / (κP - 1) * (1 - κP⁻¹) = 1 + κP⁻¹
          field_simp [hκ_pos.ne', hκ1]
        linarith
      have hTx_up : (Polynomial.Chebyshev.T ℝ τ).eval x ≤
          (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) := by
        by_cases hx1 : x ≤ 1
        · have hx_nn : 0 ≤ x := mul_nonneg hc_pos.le (sub_nonneg.mpr hhi)
          have h1 : (Polynomial.Chebyshev.T ℝ τ).eval x ≤ 1 :=
            (abs_le.mp (Polynomial.Chebyshev.abs_eval_T_real_le_one τ
              (abs_le.mpr ⟨by linarith, hx1⟩))).2
          have h2 : 1 ≤ (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) :=
            Polynomial.Chebyshev.one_le_eval_T_real τ
              (by linarith [inv_pos.mpr (zero_lt_one.trans hκ)])
          exact h1.trans h2
        · push Not at hx1
          exact eval_T_real_mono_of_one_le τ hx1.le hx_le
      have hTx_lo : -1 ≤ (Polynomial.Chebyshev.T ℝ τ).eval x := by
        by_cases hx1 : x ≤ 1
        · have hx_nn : 0 ≤ x := mul_nonneg hc_pos.le (sub_nonneg.mpr hhi)
          exact (abs_le.mp (Polynomial.Chebyshev.abs_eval_T_real_le_one τ
            (abs_le.mpr ⟨by linarith, hx1⟩))).1
        · push Not at hx1
          have h1 : 1 ≤ (Polynomial.Chebyshev.T ℝ τ).eval x :=
            Polynomial.Chebyshev.one_le_eval_T_real τ hx1.le
          linarith
      rw [chebFilterPoly_eval]
      have hlow_term : ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
          (Polynomial.Chebyshev.T ℝ τ).eval x ≤ Real.exp (-7 / 12) + Real.exp (-2) := by
        calc ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ * (Polynomial.Chebyshev.T ℝ τ).eval x
            ≤ ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
                (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) :=
              mul_le_mul_of_nonneg_left hTx_up (inv_pos.mpr hT_pos).le
          _ = (Polynomial.Chebyshev.T ℝ τ).eval (1 + κP⁻¹) /
                (Polynomial.Chebyshev.T ℝ τ).eval c := by ring
          _ ≤ Real.exp (-7 / 12) + Real.exp (-2) := htail
      have hup_term : -(((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
          (Polynomial.Chebyshev.T ℝ τ).eval x) ≤ 2 * Real.exp (-2) := by
        have h1 : -(((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ *
            (Polynomial.Chebyshev.T ℝ τ).eval x) ≤
            ((Polynomial.Chebyshev.T ℝ τ).eval c)⁻¹ := by
          have hmul := mul_le_mul_of_nonneg_left hTx_lo (inv_pos.mpr hT_pos).le
          linarith
        exact h1.trans hT_inv_le
      dsimp only [c_low, c_high]
      constructor <;> [linarith; linarith]
  exact repaired_lemma5_of_eig_sandwich hN hP hc_low_pos hbound hT_pos.ne' hspec

end RepairedLemma5

end Papers.arxiv_2602_22670
