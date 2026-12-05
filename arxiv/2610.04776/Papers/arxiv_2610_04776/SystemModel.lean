module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Cell-Free MIMO System, Compression, and Deterministic-Equivalent Definitions

This module formalizes Section 2 ("System Model") and the deterministic-equivalent (DE)
expressions of Section 3 from Li, Adve, Bahceci, and Ahmed (`arXiv:2610.04776v1`):

* Access channel decomposition `h_{ru} = hHat_{ru} + e_{ru}`, received signal `y_r`,
  compressed signal `ζ_r = y_r + q_r`, and cluster-level CPU combining `xHat_u` on
  `Fin M × ↥(C u)` via `Matrix.blockDiagonal` (Eqs. (1)–(4)).
* Instantaneous effective signal-to-interference-plus-quantization-and-noise ratio `SIQNR_u`,
  effective noise `EN_u`, interference `Intf_u`, and achievable rate `R_u = log_2(1 + SIQNR_u)`
  (Eqs. (5)–(7)).
* Per-antenna Gaussian test-channel quantization model: received variance `σ²_{y_{r,m}}`,
  equal-rate fronthaul allocation equivalence `l_{r,m} = L_r / M ↔ σ²_{q_{r,m}} = κ_r σ²_{y_{r,m}}`,
  diagonal distortion matrix `K_r^D = κ_r I_M`, and Hadamard representation
  `Σ_{q_r} = K_r^D ⊙ (...)` (Eqs. (8)–(11)).
* Proper complex Gaussian channel laws via `TauCeti.Probability.properComplexGaussianMeasure` and
  a concrete non-degenerate multi-AP multi-user witness.
* Deterministic-equivalent component definitions (`sgnlDE`, `nsDE`, `impfDE`, `intfDE`,
  `qn1DE`–`qn4DE`, `siqnrDE`, `rateDE`), incorporating the repaired `p_u` factor in `sgnlDE` and
  the `∑_{r ∈ C_u}` sum in `qn4DE`.

## Main declarations

* `Papers.arxiv_2610_04776.clusterVec`, `Papers.arxiv_2610_04776.clusterBlockDiag`:
  vertical cluster vector concatenation and block-diagonal covariance matrices.
* `Papers.arxiv_2610_04776.estimateSymbol`, `Papers.arxiv_2610_04776.effectiveNoise`,
  `Papers.arxiv_2610_04776.interference`, `Papers.arxiv_2610_04776.siqnr`,
  `Papers.arxiv_2610_04776.achievableRate`: CPU combining and instantaneous SIQNR/rate.
* `Papers.arxiv_2610_04776.distortionFactor`, `Papers.arxiv_2610_04776.distortionCov`,
  `Papers.arxiv_2610_04776.fronthaulAntennaRate_eq_iff`,
  `Papers.arxiv_2610_04776.distortionCov_eq_diagonal`: rate-distortion quantization model.
* `Papers.arxiv_2610_04776.sgnlDE`, `Papers.arxiv_2610_04776.nsDE`,
  `Papers.arxiv_2610_04776.impfDE`, `Papers.arxiv_2610_04776.intfDE`,
  `Papers.arxiv_2610_04776.qn1DE`, `Papers.arxiv_2610_04776.qn2DE`,
  `Papers.arxiv_2610_04776.qn3DE`, `Papers.arxiv_2610_04776.qn4DE`,
  `Papers.arxiv_2610_04776.siqnrDE`, `Papers.arxiv_2610_04776.rateDE`: DE expressions.
* `Papers.arxiv_2610_04776.hasLaw_estimatedChannel`,
  `Papers.arxiv_2610_04776.hasLaw_clusterNormalizedAndEstimatedChannel`,
  `Papers.arxiv_2610_04776.exists_systemModel_witness`: Gaussian laws and non-vacuity witness.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Eq. `\label{eqn:channel_model}` (L185–191): `estimatedChannel`, `channelError`,
    `accessChannel`, `hasLaw_estimatedChannel`.
  - L194–204: `receivedSignal`, `compressedSignal`.
  - Eq. `\label{eqn:estimate_symbol}` (L355–360): `clusterVec`, `clusterBlockDiag`,
    `estimateSymbol`, `estimateSymbol_eq_clusterVec`.
  - Eq. `\label{eqn:siqnr}` (L365–378): `effectiveNoise`, `interference`, `siqnr`,
    `achievableRate`.
  - Eq. `\label{eqn:rate_distortion_relation}` (L387–405): `perAntennaReceivedVar`,
    `fronthaulAntennaRate`, `distortionFactor`, `distortionVar`,
    `fronthaulAntennaRate_eq_iff`, `diagonalGainMatrix`, `distortionCov`,
    `distortionCov_eq_diagonal`.
  - Eq. `\label{eqn:de_siqnr}`–`\label{eq:QN4u}` (L452–507): `sgnlDE`–`qn4DE`, `siqnrDE`,
    `rateDE`.

## Formalization Notes

* Eq. (457) of `GC2026_FINAL_Oct2.tex` omits `p_u` in `sgnlDE`; `sgnlDE` includes the repaired
  `p u` factor (verified by Section 4 Eq. (532)).
* Eq. (503) of `GC2026_FINAL_Oct2.tex` omits `∑_{r ∈ C_u}` in `qn4DE`; `qn4DE` includes the
  repaired `∑ r ∈ C` sum (verified by Section 4 Eq. (537)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_04776

section ClusterOperations

variable {R : Type*} {M : ℕ}

/-- Vertical concatenation of per-AP vectors `v r ∈ ℂ^M` over a serving cluster `S ⊆ R`,
indexed by `Fin M × ↥S` to align natively with `Matrix.blockDiagonal`. -/
def clusterVec (S : Finset R) (v : R → Fin M → ℂ) : Fin M × ↥S → ℂ :=
  fun x ↦ v x.2.1 x.1

/-- Definitional equality for `clusterVec`. -/
lemma clusterVec_def (S : Finset R) (v : R → Fin M → ℂ) :
    clusterVec S v = fun x ↦ v x.2.1 x.1 := by
  rfl

@[simp]
lemma clusterVec_apply (S : Finset R) (v : R → Fin M → ℂ) (m : Fin M) (r : ↥S) :
    clusterVec S v (m, r) = v r.1 m := by
  rfl

@[simp]
lemma clusterVec_add (S : Finset R) (v₁ v₂ : R → Fin M → ℂ) :
    clusterVec S (v₁ + v₂) = clusterVec S v₁ + clusterVec S v₂ := by
  ext ⟨m, r⟩; rfl

@[simp]
lemma clusterVec_smul (S : Finset R) (c : ℂ) (v : R → Fin M → ℂ) :
    clusterVec S (fun r ↦ c • v r) = c • clusterVec S v := by
  ext ⟨m, r⟩; rfl

/-- Block-diagonal concatenation `diag{A_r}_{r ∈ S}` over a serving cluster `S ⊆ R`. -/
def clusterBlockDiag [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M × ↥S) (Fin M × ↥S) ℂ :=
  Matrix.blockDiagonal (fun r : ↥S ↦ A r.1)

/-- Definitional equality for `clusterBlockDiag`. -/
lemma clusterBlockDiag_def [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S A = Matrix.blockDiagonal (fun r : ↥S ↦ A r.1) := by
  rfl

@[simp]
lemma clusterBlockDiag_apply_same [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) (m₁ m₂ : Fin M) (r : ↥S) :
    clusterBlockDiag S A (m₁, r) (m₂, r) = A r.1 m₁ m₂ := by
  simp [clusterBlockDiag]

@[simp]
lemma clusterBlockDiag_apply_ne [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) (m₁ m₂ : Fin M) {r₁ r₂ : ↥S} (h : r₁ ≠ r₂) :
    clusterBlockDiag S A (m₁, r₁) (m₂, r₂) = 0 := by
  simp [clusterBlockDiag, Matrix.blockDiagonal_apply, h]

@[simp]
lemma clusterBlockDiag_add [DecidableEq R] (S : Finset R)
    (A B : R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S (A + B) = clusterBlockDiag S A + clusterBlockDiag S B := by
  rw [clusterBlockDiag_def, clusterBlockDiag_def, clusterBlockDiag_def, ← Matrix.blockDiagonal_add]
  rfl

@[simp]
lemma clusterBlockDiag_smul [DecidableEq R] (S : Finset R) (c : ℂ)
    (A : R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S (fun r ↦ c • A r) = c • clusterBlockDiag S A := by
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  by_cases h : r₁ = r₂
  · subst h; simp
  · simp [h]

lemma clusterBlockDiag_mul [DecidableEq R] (S : Finset R)
    (A B : R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S (fun r ↦ A r * B r) = clusterBlockDiag S A * clusterBlockDiag S B := by
  rw [clusterBlockDiag_def, clusterBlockDiag_def, clusterBlockDiag_def]
  exact Matrix.blockDiagonal_mul (fun r : ↥S ↦ A r.1) (fun r : ↥S ↦ B r.1)

lemma clusterBlockDiag_one [DecidableEq R] (S : Finset R) :
    clusterBlockDiag S (fun _ ↦ (1 : Matrix (Fin M) (Fin M) ℂ)) = 1 := by
  rw [clusterBlockDiag_def]
  exact Matrix.blockDiagonal_one

lemma clusterBlockDiag_conjTranspose [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) :
    (clusterBlockDiag S A)ᴴ = clusterBlockDiag S (fun r ↦ (A r)ᴴ) := by
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  by_cases h : r₁ = r₂
  · subst h; simp
  · simp [h, Ne.symm h]

lemma clusterBlockDiag_sum [DecidableEq R] {ι : Type*} (S : Finset R) (t : Finset ι)
    (A : ι → R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S (fun r ↦ ∑ i ∈ t, A i r) = ∑ i ∈ t, clusterBlockDiag S (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
      by_cases h : r₁ = r₂ <;> simp [h]
  | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [← ih]
      ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
      by_cases h : r₁ = r₂
      · subst h; simp
      · simp [h]

lemma clusterBlockDiag_hadamard [DecidableEq R] (S : Finset R)
    (A B : R → Matrix (Fin M) (Fin M) ℂ) :
    clusterBlockDiag S (fun r ↦ A r ⊙ B r) = clusterBlockDiag S A ⊙ clusterBlockDiag S B := by
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  by_cases h : r₁ = r₂
  · subst h; simp
  · simp [h]

lemma clusterBlockDiag_trace [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) :
    (clusterBlockDiag S A).trace = ∑ r ∈ S, (A r).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type_right]
  calc ∑ r : ↥S, ∑ m : Fin M, clusterBlockDiag S A (m, r) (m, r)
      = ∑ r : ↥S, (A r.1).trace := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp
    _ = ∑ r ∈ S, (A r).trace := S.sum_coe_sort (fun r ↦ (A r).trace)

lemma clusterBlockDiag_mulVec [DecidableEq R] (S : Finset R)
    (A : R → Matrix (Fin M) (Fin M) ℂ) (v : R → Fin M → ℂ) :
    clusterBlockDiag S A *ᵥ clusterVec S v = clusterVec S (fun r ↦ A r *ᵥ v r) := by
  ext ⟨m, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, clusterVec_apply]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun m' _ ↦ ?_; simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    simp [clusterBlockDiag_apply_ne S A m m' hr'.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma star_clusterVec_dotProduct_clusterVec (S : Finset R) (u v : R → Fin M → ℂ) :
    star (clusterVec S u) ⬝ᵥ clusterVec S v = ∑ r ∈ S, star (u r) ⬝ᵥ v r := by
  simp only [dotProduct, Pi.star_apply, clusterVec_apply, Fintype.sum_prod_type_right]
  exact S.sum_coe_sort (fun r ↦ ∑ m : Fin M, star (u r m) * v r m)

lemma star_clusterVec_dotProduct_clusterBlockDiag_mulVec [DecidableEq R] (S : Finset R)
    (u v : R → Fin M → ℂ) (A : R → Matrix (Fin M) (Fin M) ℂ) :
    star (clusterVec S u) ⬝ᵥ (clusterBlockDiag S A *ᵥ clusterVec S v) =
      ∑ r ∈ S, star (u r) ⬝ᵥ (A r *ᵥ v r) := by
  rw [clusterBlockDiag_mulVec, star_clusterVec_dotProduct_clusterVec]

lemma clusterBlockDiag_posSemidef [DecidableEq R] (S : Finset R)
    {A : R → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ r ∈ S, (A r).PosSemidef) :
    (clusterBlockDiag S A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
    simp only [Matrix.conjTranspose_apply]
    by_cases h : r₁ = r₂
    · subst h; simp [(hA r₁.1 r₁.2).isHermitian.apply]
    · simp [h, Ne.symm h]
  · intro x
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type_right]
    have hterm : ∀ r : ↥S,
        (∑ m₁ : Fin M, star (x (m₁, r)) *
          ∑ r' : ↥S, ∑ m₂ : Fin M, clusterBlockDiag S A (m₁, r) (m₂, r') * x (m₂, r')) =
        star (fun m ↦ x (m, r)) ⬝ᵥ (A r.1 *ᵥ fun m ↦ x (m, r)) := by
      intro r
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp [Matrix.mulVec, dotProduct]
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun m₂ _ ↦ by
          simp [clusterBlockDiag_apply_ne S A m₁ m₂ hr'.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hsum : (∑ r : ↥S, ∑ m₁ : Fin M, star (x (m₁, r)) *
        ∑ r' : ↥S, ∑ m₂ : Fin M, clusterBlockDiag S A (m₁, r) (m₂, r') * x (m₂, r')) =
        ∑ r : ↥S, star (fun m ↦ x (m, r)) ⬝ᵥ (A r.1 *ᵥ fun m ↦ x (m, r)) :=
      Finset.sum_congr rfl fun r _ ↦ hterm r
    rw [hsum]
    exact Finset.sum_nonneg fun r _ ↦ (hA r.1 r.2).dotProduct_mulVec_nonneg (fun m ↦ x (m, r))

lemma cfcSqrt_clusterBlockDiag [DecidableEq R] (S : Finset R)
    {A : R → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ r ∈ S, (A r).PosSemidef) :
    CFC.sqrt (clusterBlockDiag S A) = clusterBlockDiag S (fun r ↦ CFC.sqrt (A r)) := by
  have hsqrt_psd : ∀ r ∈ S, (CFC.sqrt (A r)).PosSemidef := fun r _ ↦
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A r))
  have hnonneg : 0 ≤ clusterBlockDiag S (fun r ↦ CFC.sqrt (A r)) :=
    Matrix.nonneg_iff_posSemidef.mpr (clusterBlockDiag_posSemidef S hsqrt_psd)
  refine CFC.sqrt_unique ?_ hnonneg
  rw [← clusterBlockDiag_mul]
  ext ⟨m₁, r₁⟩ ⟨m₂, r₂⟩
  by_cases h : r₁ = r₂
  · subst h
    simp only [clusterBlockDiag_apply_same]
    rw [CFC.sqrt_mul_sqrt_self (A r₁.1) (Matrix.nonneg_iff_posSemidef.mpr (hA r₁.1 r₁.2))]
  · simp [h]

lemma star_dotProduct_vecMulVec_self_mulVec {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec y (star y) *ᵥ x) = ((‖star y ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : star x ⬝ᵥ (Matrix.vecMulVec y (star y) *ᵥ x) =
      (star x ⬝ᵥ y) * (star y ⬝ᵥ x) := by
    calc
      star x ⬝ᵥ (Matrix.vecMulVec y (star y) *ᵥ x)
          = ∑ i, star (x i) * ∑ j, y i * star (y j) * x j := by
              simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      _ = ∑ i, ∑ j, (star (x i) * y i) * (star (y j) * x j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (star x ⬝ᵥ y) * (star y ⬝ᵥ x) := by
            rw [dotProduct, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            rfl
  have hconj : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
    simp [dotProduct, mul_comm]
  rw [hmul, hconj, RCLike.star_def, RCLike.conj_mul]
  norm_cast

lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (y : ι → ℂ) :
    (Matrix.vecMulVec y (star y)).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · intro x
    rw [star_dotProduct_vecMulVec_self_mulVec, RCLike.nonneg_iff]
    exact ⟨sq_nonneg _, Complex.ofReal_im (‖star y ⬝ᵥ x‖ ^ 2)⟩

lemma posSemidef_diagonalGainMatrix_hadamard {κ : ℝ} (hκ : 0 ≤ κ)
    {B : Matrix (Fin M) (Fin M) ℂ} (hB : B.PosSemidef) :
    (((κ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ⊙ B).PosSemidef := by
  have hdiag : ((κ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ⊙ B =
      Matrix.diagonal (fun m ↦ ((κ * (B m m).re : ℝ) : ℂ)) := by
    ext m₁ m₂
    rw [Matrix.hadamard_apply]
    by_cases h : m₁ = m₂
    · subst h
      have him : (B m₁ m₁).im = 0 := by
        have := congrArg Complex.im (hB.isHermitian.apply m₁ m₁)
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.diagonal_apply_eq, Complex.ofReal_mul]
      exact congrArg ((κ : ℂ) * ·) (Complex.ext rfl (by simp [him]))
    · simp [h]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro m
  have hnn : 0 ≤ (B m m).re := RCLike.nonneg_iff.mp (hB.diag_nonneg (i := m)) |>.1
  rw [RCLike.nonneg_iff]
  exact ⟨mul_nonneg hκ hnn, by simp⟩

lemma re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  have h_eq : (A * B).trace = (CFC.sqrt B * A * CFC.sqrt B).trace :=
    (hB.trace_sqrt_mul_mul_sqrt A).symm
  have hherm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    have hmul := hA.mul_mul_conjTranspose_same (CFC.sqrt B)
    rwa [hherm.eq] at hmul
  rw [h_eq, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ RCLike.nonneg_iff.mp (hsand.diag_nonneg (i := i)) |>.1

end ClusterOperations

section ChannelAndSignalModel

variable {R U : Type*} {M : ℕ}

/-- Estimated channel vector `hHat_{ru} = Ψ_{ru}^{1/2} g_{ru}` (Eq. (1)). -/
def estimatedChannel (Ψ : Matrix (Fin M) (Fin M) ℂ) (g : Fin M → ℂ) : Fin M → ℂ :=
  CFC.sqrt Ψ *ᵥ g

/-- Channel estimation error vector `e_{ru} = Ψtilde_{ru}^{1/2} gtilde_{ru}` (Eq. (1)). -/
def channelError (Ψtilde : Matrix (Fin M) (Fin M) ℂ) (gtilde : Fin M → ℂ) : Fin M → ℂ :=
  CFC.sqrt Ψtilde *ᵥ gtilde

/-- True uplink access channel `h_{ru} = hHat_{ru} + e_{ru}` (Eq. (1)). -/
def accessChannel (Ψ Ψtilde : Matrix (Fin M) (Fin M) ℂ) (g gtilde : Fin M → ℂ) : Fin M → ℂ :=
  estimatedChannel Ψ g + channelError Ψtilde gtilde

/-- Received signal vector at AP `r`: `y_r = ∑_{u ∈ U} h_{ru} x_u + n_r` (Eq. (2)). -/
def receivedSignal [Fintype U] (h : U → Fin M → ℂ) (x : U → ℂ) (n : Fin M → ℂ) : Fin M → ℂ :=
  (∑ u : U, x u • h u) + n

/-- Compressed signal vector seen at the CPU: `ζ_r = y_r + q_r` (Eq. (3)). -/
def compressedSignal (y q : Fin M → ℂ) : Fin M → ℂ :=
  y + q

/-- CPU linear symbol estimate `xHat_u = ∑_{r ∈ C_u} w_{ru}^H ζ_r` (Eq. (4)). -/
def estimateSymbol (C : Finset R) (w ζ : R → Fin M → ℂ) : ℂ :=
  ∑ r ∈ C, star (w r) ⬝ᵥ ζ r

lemma estimatedChannel_def (Ψ : Matrix (Fin M) (Fin M) ℂ) (g : Fin M → ℂ) :
    estimatedChannel Ψ g = CFC.sqrt Ψ *ᵥ g := by rfl

lemma channelError_def (Ψtilde : Matrix (Fin M) (Fin M) ℂ) (gtilde : Fin M → ℂ) :
    channelError Ψtilde gtilde = CFC.sqrt Ψtilde *ᵥ gtilde := by rfl

lemma accessChannel_def (Ψ Ψtilde : Matrix (Fin M) (Fin M) ℂ) (g gtilde : Fin M → ℂ) :
    accessChannel Ψ Ψtilde g gtilde = estimatedChannel Ψ g + channelError Ψtilde gtilde := by rfl

lemma receivedSignal_def [Fintype U] (h : U → Fin M → ℂ) (x : U → ℂ) (n : Fin M → ℂ) :
    receivedSignal h x n = (∑ u : U, x u • h u) + n := by rfl

lemma compressedSignal_def (y q : Fin M → ℂ) :
    compressedSignal y q = y + q := by rfl

lemma estimateSymbol_def (C : Finset R) (w ζ : R → Fin M → ℂ) :
    estimateSymbol C w ζ = ∑ r ∈ C, star (w r) ⬝ᵥ ζ r := by rfl

/-- Concatenated form of the estimated symbol at the CPU (Eq. (4)). -/
theorem estimateSymbol_eq_clusterVec [Fintype U] (C : Finset R)
    (w : R → Fin M → ℂ) (hHat e : R → U → Fin M → ℂ) (x : U → ℂ) (n q : R → Fin M → ℂ) :
    estimateSymbol C w (fun r ↦
      compressedSignal (receivedSignal (fun u' ↦ hHat r u' + e r u') x (n r)) (q r)) =
      star (clusterVec C w) ⬝ᵥ
        ((∑ u' : U, x u' • (clusterVec C (fun r ↦ hHat r u') + clusterVec C (fun r ↦ e r u'))) +
          clusterVec C n + clusterVec C q) := by
  have hdot : ∀ (r : R),
      star (w r) ⬝ᵥ
        compressedSignal (receivedSignal (fun u' ↦ hHat r u' + e r u') x (n r)) (q r) =
      (∑ u' : U, x u' * (star (w r) ⬝ᵥ (hHat r u' + e r u'))) +
        star (w r) ⬝ᵥ n r + star (w r) ⬝ᵥ q r := by
    intro r
    simp only [compressedSignal_def, receivedSignal_def, dotProduct_add, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  rw [estimateSymbol_def]
  simp_rw [hdot, Finset.sum_add_distrib, Finset.sum_comm (s := C) (t := Finset.univ)]
  have hs1 : (∑ u' : U, ∑ r ∈ C, x u' * (star (w r) ⬝ᵥ (hHat r u' + e r u'))) =
      star (clusterVec C w) ⬝ᵥ
        (∑ u' : U, x u' • (clusterVec C (fun r ↦ hHat r u') + clusterVec C (fun r ↦ e r u'))) := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [← clusterVec_add, star_clusterVec_dotProduct_clusterVec]
    rfl
  have hs2 : (∑ r ∈ C, star (w r) ⬝ᵥ n r) = star (clusterVec C w) ⬝ᵥ clusterVec C n :=
    (star_clusterVec_dotProduct_clusterVec C w n).symm
  have hs3 : (∑ r ∈ C, star (w r) ⬝ᵥ q r) = star (clusterVec C w) ⬝ᵥ clusterVec C q :=
    (star_clusterVec_dotProduct_clusterVec C w q).symm
  rw [hs1, hs2, hs3, dotProduct_add, dotProduct_add]

/-- Effective noise power `EN_u` combining thermal noise, quantization distortion, and channel
estimation error covariances (Eq. (6)). -/
def effectiveNoise [DecidableEq R] [Fintype U] (C : Finset R) (w : R → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) : ℝ :=
  (star (clusterVec C w) ⬝ᵥ
    ((clusterBlockDiag C noiseCov + clusterBlockDiag C quantCov +
      ∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')) *ᵥ
      clusterVec C w)).re

lemma effectiveNoise_def [DecidableEq R] [Fintype U] (C : Finset R) (w : R → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) :
    effectiveNoise C w noiseCov quantCov Ψtilde p =
      (star (clusterVec C w) ⬝ᵥ
        ((clusterBlockDiag C noiseCov + clusterBlockDiag C quantCov +
          ∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')) *ᵥ
          clusterVec C w)).re := by
  rfl

/-- Per-AP decomposition of `effectiveNoise`. -/
theorem effectiveNoise_eq_sum [DecidableEq R] [Fintype U] (C : Finset R)
    (w : R → Fin M → ℂ) (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) :
    effectiveNoise C w noiseCov quantCov Ψtilde p =
      ∑ r ∈ C, (star (w r) ⬝ᵥ
        ((noiseCov r + quantCov r + ∑ u' : U, (p u' : ℂ) • Ψtilde r u') *ᵥ w r)).re := by
  rw [effectiveNoise_def]
  have hmat : clusterBlockDiag C noiseCov + clusterBlockDiag C quantCov +
      ∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u') =
      clusterBlockDiag C (fun r ↦ noiseCov r + quantCov r +
        ∑ u' : U, (p u' : ℂ) • Ψtilde r u') := by
    have h1 : (∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')) =
        clusterBlockDiag C (fun r ↦ ∑ u' : U, (p u' : ℂ) • Ψtilde r u') := by
      rw [clusterBlockDiag_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      exact (clusterBlockDiag_smul C (p u' : ℂ) (fun r ↦ Ψtilde r u')).symm
    rw [h1, ← clusterBlockDiag_add, ← clusterBlockDiag_add]
    rfl
  rw [hmat, star_clusterVec_dotProduct_clusterBlockDiag_mulVec, Complex.re_sum]

lemma effectiveNoise_nonneg [DecidableEq R] [Fintype U] (C : Finset R)
    (w : R → Fin M → ℂ) {noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ}
    {Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ}
    (hNoise : ∀ r ∈ C, (noiseCov r).PosSemidef) (hQuant : ∀ r ∈ C, (quantCov r).PosSemidef)
    (hΨt : ∀ r ∈ C, ∀ u' : U, (Ψtilde r u').PosSemidef) (hp : ∀ u' : U, 0 ≤ p u') :
    0 ≤ effectiveNoise C w noiseCov quantCov Ψtilde p := by
  rw [effectiveNoise_eq_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hpsd : (noiseCov r + quantCov r + ∑ u' : U, (p u' : ℂ) • Ψtilde r u').PosSemidef := by
    refine ((hNoise r hr).add (hQuant r hr)).add (Matrix.posSemidef_sum Finset.univ fun u' _ ↦ ?_)
    exact (hΨt r hr u').smul (by rw [RCLike.nonneg_iff]; exact ⟨hp u', by simp⟩)
  exact RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (w r)) |>.1

/-- Multi-user interference power `Intf_u` for user `u` (Eq. (7)). -/
def interference [Fintype U] [DecidableEq U] (C : Finset R) (w : R → Fin M → ℂ)
    (hHat : R → U → Fin M → ℂ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' ∈ Finset.univ.erase u,
    p u' * ‖star (clusterVec C w) ⬝ᵥ clusterVec C (fun r ↦ hHat r u')‖ ^ 2

lemma interference_def [Fintype U] [DecidableEq U] (C : Finset R) (w : R → Fin M → ℂ)
    (hHat : R → U → Fin M → ℂ) (p : U → ℝ) (u : U) :
    interference C w hHat p u =
      ∑ u' ∈ Finset.univ.erase u,
        p u' * ‖star (clusterVec C w) ⬝ᵥ clusterVec C (fun r ↦ hHat r u')‖ ^ 2 := by
  rfl

lemma interference_nonneg [Fintype U] [DecidableEq U] (C : Finset R) (w : R → Fin M → ℂ)
    (hHat : R → U → Fin M → ℂ) {p : U → ℝ} (hp : ∀ u' : U, 0 ≤ p u') (u : U) :
    0 ≤ interference C w hHat p u :=
  Finset.sum_nonneg fun u' _ ↦ mul_nonneg (hp u') (sq_nonneg _)

/-- Instantaneous effective SIQNR `γ_u` for user `u` (Eq. (5)). -/
def siqnr [DecidableEq R] [Fintype U] [DecidableEq U] (C : Finset R)
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  (p u * ‖star (clusterVec C w) ⬝ᵥ clusterVec C (fun r ↦ hHat r u)‖ ^ 2) /
    (effectiveNoise C w noiseCov quantCov Ψtilde p + interference C w hHat p u)

lemma siqnr_def [DecidableEq R] [Fintype U] [DecidableEq U] (C : Finset R)
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    (noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ)
    (Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    siqnr C w hHat noiseCov quantCov Ψtilde p u =
      (p u * ‖star (clusterVec C w) ⬝ᵥ clusterVec C (fun r ↦ hHat r u)‖ ^ 2) /
        (effectiveNoise C w noiseCov quantCov Ψtilde p + interference C w hHat p u) := by
  rfl

lemma siqnr_nonneg [DecidableEq R] [Fintype U] [DecidableEq U] (C : Finset R)
    (w : R → Fin M → ℂ) (hHat : R → U → Fin M → ℂ)
    {noiseCov quantCov : R → Matrix (Fin M) (Fin M) ℂ}
    {Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ}
    (hNoise : ∀ r ∈ C, (noiseCov r).PosSemidef) (hQuant : ∀ r ∈ C, (quantCov r).PosSemidef)
    (hΨt : ∀ r ∈ C, ∀ u' : U, (Ψtilde r u').PosSemidef) (hp : ∀ u' : U, 0 ≤ p u') (u : U) :
    0 ≤ siqnr C w hHat noiseCov quantCov Ψtilde p u :=
  div_nonneg (mul_nonneg (hp u) (sq_nonneg _))
    (add_nonneg (effectiveNoise_nonneg C w hNoise hQuant hΨt hp)
      (interference_nonneg C w hHat hp u))

/-- Achievable user spectral efficiency / rate `R_u = log_2(1 + γ_u)` (Section 2.1). -/
def achievableRate (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

lemma achievableRate_def (γ : ℝ) : achievableRate γ = Real.logb 2 (1 + γ) := by
  rfl

lemma achievableRate_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ achievableRate γ :=
  Real.logb_nonneg (by norm_num) (by linarith)

end ChannelAndSignalModel

section CompressionModel

variable {U : Type*} {M : ℕ}

/-- Conditional per-antenna received signal variance `σ²_{y_{r,m}}` at antenna `m` of AP `r`
(Eq. (9)). -/
def perAntennaReceivedVar [Fintype U] (hHat : U → Fin M → ℂ)
    (Ψtilde : U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (m : Fin M) : ℝ :=
  ((∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) + noiseCov)
    m m).re

lemma perAntennaReceivedVar_def [Fintype U] (hHat : U → Fin M → ℂ)
    (Ψtilde : U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (m : Fin M) :
    perAntennaReceivedVar hHat Ψtilde noiseCov p m =
      ((∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) + noiseCov)
        m m).re := by
  rfl

/-- Explicit real-scalar form of `perAntennaReceivedVar`. -/
theorem perAntennaReceivedVar_eq [Fintype U] (hHat : U → Fin M → ℂ)
    (Ψtilde : U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (m : Fin M) :
    perAntennaReceivedVar hHat Ψtilde noiseCov p m =
      (∑ u : U, p u * (‖hHat u m‖ ^ 2 + (Ψtilde u m m).re)) + (noiseCov m m).re := by
  rw [perAntennaReceivedVar_def, Matrix.add_apply, Complex.add_re, Matrix.sum_apply, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Matrix.add_apply,
    Complex.add_re, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma perAntennaReceivedVar_nonneg [Fintype U] (hHat : U → Fin M → ℂ)
    {Ψtilde : U → Matrix (Fin M) (Fin M) ℂ} {noiseCov : Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ}
    (hΨt : ∀ u : U, (Ψtilde u).PosSemidef) (hNoise : noiseCov.PosSemidef)
    (hp : ∀ u : U, 0 ≤ p u) (m : Fin M) :
    0 ≤ perAntennaReceivedVar hHat Ψtilde noiseCov p m := by
  rw [perAntennaReceivedVar_eq]
  have hdiag_t : ∀ u : U, 0 ≤ (Ψtilde u m m).re := fun u ↦
    RCLike.nonneg_iff.mp ((hΨt u).diag_nonneg (i := m)) |>.1
  have hdiag_n : 0 ≤ (noiseCov m m).re :=
    RCLike.nonneg_iff.mp (hNoise.diag_nonneg (i := m)) |>.1
  exact add_nonneg (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hp u) (add_nonneg (sq_nonneg _)
    (hdiag_t u))) hdiag_n

/-- Per-antenna Gaussian test-channel quantization rate `l_{r,m}` (Eq. (8)). -/
def fronthaulAntennaRate (Γq σySq σqSq : ℝ) : ℝ :=
  Real.logb 2 ((Γq * σySq + σqSq) / σqSq)

/-- Quantization distortion scaling factor `κ_r = Γ_q / (2^{L_r / M} - 1)` (L398). -/
def distortionFactor (Γq L : ℝ) (M : ℕ) : ℝ :=
  Γq / ((2 : ℝ) ^ (L / (M : ℝ)) - 1)

/-- Per-antenna distortion variance `σ²_{q_{r,m}} = Γ_q σ²_{y_{r,m}} / (2^{L_r / M} - 1)`
(Eq. (10)). -/
def distortionVar (Γq L σySq : ℝ) (M : ℕ) : ℝ :=
  distortionFactor Γq L M * σySq

lemma fronthaulAntennaRate_def (Γq σySq σqSq : ℝ) :
    fronthaulAntennaRate Γq σySq σqSq = Real.logb 2 ((Γq * σySq + σqSq) / σqSq) := by
  rfl

lemma distortionFactor_def (Γq L : ℝ) (M : ℕ) :
    distortionFactor Γq L M = Γq / ((2 : ℝ) ^ (L / (M : ℝ)) - 1) := by
  rfl

lemma distortionVar_def (Γq L σySq : ℝ) (M : ℕ) :
    distortionVar Γq L σySq M = distortionFactor Γq L M * σySq := by
  rfl

lemma distortionFactor_nonneg {Γq L : ℝ} {M : ℕ} (hΓ : 0 ≤ Γq) (hL : 0 < L) (hM : 0 < M) :
    0 ≤ distortionFactor Γq L M := by
  have hexp : 1 < (2 : ℝ) ^ (L / (M : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (div_pos hL (Nat.cast_pos.mpr hM))
  exact div_nonneg hΓ (sub_nonneg.mpr hexp.le)

/-- Rate-distortion equivalence: under equal fronthaul allocation `l_{r,m} = L_r / M`, the
per-antenna quantization variance equals `Γ_q σ²_{y_{r,m}} / (2^{L_r / M} - 1)` (Eqs. (8), (10)). -/
theorem fronthaulAntennaRate_eq_iff {Γq σySq σqSq L : ℝ} {M : ℕ}
    (hΓ : 0 < Γq) (hσy : 0 < σySq) (hσq : 0 < σqSq) (hL : 0 < L) (hM : 0 < M) :
    fronthaulAntennaRate Γq σySq σqSq = L / (M : ℝ) ↔
      σqSq = distortionVar Γq L σySq M := by
  have harg : 0 < (Γq * σySq + σqSq) / σqSq := by positivity
  have hpow : 1 < (2 : ℝ) ^ (L / (M : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (div_pos hL (Nat.cast_pos.mpr hM))
  have hsub_ne : (2 : ℝ) ^ (L / (M : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hpow.ne'
  rw [fronthaulAntennaRate_def, Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) harg,
    distortionVar_def, distortionFactor_def]
  constructor
  · intro h
    have hmul : (2 : ℝ) ^ (L / (M : ℝ)) * σqSq = Γq * σySq + σqSq := by
      have := congrArg (· * σqSq) h
      simpa [div_mul_cancel₀ _ hσq.ne'] using this
    have hfac : ((2 : ℝ) ^ (L / (M : ℝ)) - 1) * σqSq = Γq * σySq := by linarith
    field_simp [hsub_ne]
    linarith
  · intro h
    have hfac : ((2 : ℝ) ^ (L / (M : ℝ)) - 1) * σqSq = Γq * σySq := by
      rw [h]; field_simp [hsub_ne]
    have hmul : (2 : ℝ) ^ (L / (M : ℝ)) * σqSq = Γq * σySq + σqSq := by linarith
    exact (eq_div_iff hσq.ne').mpr hmul

/-- Diagonal distortion gain matrix `K_r^D = κ_r I_M` (L398). -/
def diagonalGainMatrix (κ : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  (κ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

lemma diagonalGainMatrix_def (κ : ℝ) (M : ℕ) :
    diagonalGainMatrix κ M = (κ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rfl

@[simp]
lemma diagonalGainMatrix_apply_same (κ : ℝ) (M : ℕ) (m : Fin M) :
    diagonalGainMatrix κ M m m = (κ : ℂ) := by
  simp [diagonalGainMatrix]

@[simp]
lemma diagonalGainMatrix_apply_ne (κ : ℝ) (M : ℕ) {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    diagonalGainMatrix κ M m₁ m₂ = 0 := by
  simp [diagonalGainMatrix, h]

/-- Hadamard representation of the quantization distortion covariance at AP `r` (Eq. (11)):
`Σ_{q_r} = K_r^D ⊙ (∑_{u ∈ U} p_u (hHat_{ru} hHat_{ru}^H + Ψtilde_{ru}) + Σ_{n_r})`. -/
def distortionCov [Fintype U] (κ : ℝ) (hHat : U → Fin M → ℂ)
    (Ψtilde : U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  diagonalGainMatrix κ M ⊙
    (∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) + noiseCov)

lemma distortionCov_def [Fintype U] (κ : ℝ) (hHat : U → Fin M → ℂ)
    (Ψtilde : U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) :
    distortionCov κ hHat Ψtilde noiseCov p =
      diagonalGainMatrix κ M ⊙
        (∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) +
          noiseCov) := by
  rfl

/-- Agreement of the Hadamard representation (Eq. (11)) with the diagonal matrix of per-antenna
distortion variances `diag{σ²_{q_{r,m}}}_{m=1}^M`. -/
theorem distortionCov_eq_diagonal [Fintype U] (Γq L : ℝ) (hHat : U → Fin M → ℂ)
    {Ψtilde : U → Matrix (Fin M) (Fin M) ℂ} {noiseCov : Matrix (Fin M) (Fin M) ℂ} (p : U → ℝ)
    (hΨt : ∀ u : U, (Ψtilde u).IsHermitian) (hNoise : noiseCov.IsHermitian) :
    distortionCov (distortionFactor Γq L M) hHat Ψtilde noiseCov p =
      Matrix.diagonal (fun m ↦
        (distortionVar Γq L (perAntennaReceivedVar hHat Ψtilde noiseCov p m) M : ℂ)) := by
  ext m₁ m₂
  rw [distortionCov_def, Matrix.hadamard_apply]
  by_cases h : m₁ = m₂
  · subst h
    simp only [diagonalGainMatrix_apply_same, Matrix.diagonal_apply_eq, distortionVar_def,
      Complex.ofReal_mul]
    congr 1
    rw [perAntennaReceivedVar_def]
    have hHerm : (∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) +
        noiseCov).IsHermitian := by
      refine Matrix.IsHermitian.add ?_ hNoise
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_add, (hΨt u).eq]
      congr 2
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have him : ((∑ u : U, (p u : ℂ) •
        (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) + noiseCov) m₁ m₁).im = 0 := by
      have := congrArg Complex.im (hHerm.apply m₁ m₁)
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  · simp [h]

lemma distortionCov_posSemidef [Fintype U] {κ : ℝ} (hκ : 0 ≤ κ) (hHat : U → Fin M → ℂ)
    {Ψtilde : U → Matrix (Fin M) (Fin M) ℂ} {noiseCov : Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ}
    (hΨt : ∀ u : U, (Ψtilde u).PosSemidef) (hNoise : noiseCov.PosSemidef)
    (hp : ∀ u : U, 0 ≤ p u) :
    (distortionCov κ hHat Ψtilde noiseCov p).PosSemidef := by
  have hdiag : distortionCov κ hHat Ψtilde noiseCov p =
      Matrix.diagonal (fun m ↦ ((κ * perAntennaReceivedVar hHat Ψtilde noiseCov p m : ℝ) : ℂ)) := by
    ext m₁ m₂
    rw [distortionCov_def, Matrix.hadamard_apply]
    by_cases h : m₁ = m₂
    · subst h
      simp only [diagonalGainMatrix_apply_same, Matrix.diagonal_apply_eq, Complex.ofReal_mul]
      congr 1
      rw [perAntennaReceivedVar_def]
      have hHerm : (∑ u : U, (p u : ℂ) • (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) +
          noiseCov).IsHermitian := by
        refine Matrix.IsHermitian.add ?_ hNoise.isHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_add, (hΨt u).isHermitian.eq]
        congr 2
        ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      have him : ((∑ u : U, (p u : ℂ) •
          (Matrix.vecMulVec (hHat u) (star (hHat u)) + Ψtilde u) + noiseCov) m₁ m₁).im = 0 := by
        have := congrArg Complex.im (hHerm.apply m₁ m₁)
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
    · simp [h]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro m
  have hnn := mul_nonneg hκ (perAntennaReceivedVar_nonneg hHat hΨt hNoise hp m)
  rw [RCLike.nonneg_iff]
  exact ⟨hnn, by simp⟩

end CompressionModel

section DeterministicEquivalents

variable {R U : Type*} {M : ℕ}

/-- Deterministic equivalent of desired signal power `Sgnl_u^o` (repaired Eq. (457) with
transmit power `p_u`). -/
def sgnlDE (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (u : U) : ℝ :=
  (p u / ((M * C.card : ℕ) : ℝ) ^ 2) * (∑ r ∈ C, ((Ψ r u).trace).re) ^ 2

/-- Deterministic equivalent of thermal noise power `Ns_u^o` (Eq. (459)). -/
def nsDE (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) : ℝ :=
  (1 / ((M * C.card : ℕ) : ℝ) ^ 2) * ∑ r ∈ C, ((Ψ r u * noiseCov r).trace).re

/-- Deterministic equivalent of channel imperfection power `Impf_u^o` (Eqs. (461)–(462)). -/
def impfDE [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' : U, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) * ∑ r ∈ C, ((Ψ r u * Ψtilde r u').trace).re

/-- Deterministic equivalent of multi-user interference power `Intf_u^o` (Eqs. (465)–(467)). -/
def intfDE [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' ∈ Finset.univ.erase u,
    (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) * ∑ r ∈ C, ((Ψ r u * Ψ r u').trace).re

/-- Deterministic equivalent of quantization noise from thermal noise `QN_{1,u}^o`
(Eqs. (475)–(478)). -/
def qn1DE (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) : ℝ :=
  (1 / ((M * C.card : ℕ) : ℝ) ^ 2) *
    ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ noiseCov r)).trace).re

/-- Deterministic equivalent of quantization noise from channel error `QN_{2,u}^o`
(Eqs. (484)–(487)). -/
def qn2DE [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' : U, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) *
    ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')).trace).re

/-- Deterministic equivalent of quantization noise from interfering users `QN_{3,u}^o`
(Eqs. (493)–(496)). -/
def qn3DE [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) : ℝ :=
  ∑ u' ∈ Finset.univ.erase u, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) *
    ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u')).trace).re

/-- Deterministic equivalent of self-channel quantization noise `QN_{4,u}^o` (repaired Eq. (503)
with summation over `r ∈ C`). -/
def qn4DE (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) : ℝ :=
  (2 * p u / ((M * C.card : ℕ) : ℝ) ^ 2) *
    ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u)).trace).re

/-- Deterministic equivalent SIQNR `γ_u^o` (Eq. (454)). -/
def siqnrDE [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  sgnlDE M C Ψ p u /
    (nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
      qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u +
      qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u)

/-- Deterministic equivalent user data rate `R_u^o = log_2(1 + γ_u^o)` (L507). -/
def rateDE [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) : ℝ :=
  achievableRate (siqnrDE M C Ψ Ψtilde κ noiseCov p u)

lemma sgnlDE_def (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (p : U → ℝ) (u : U) :
    sgnlDE M C Ψ p u = (p u / ((M * C.card : ℕ) : ℝ) ^ 2) * (∑ r ∈ C, ((Ψ r u).trace).re) ^ 2 := by
  rfl

lemma nsDE_def (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) :
    nsDE M C Ψ noiseCov u =
      (1 / ((M * C.card : ℕ) : ℝ) ^ 2) * ∑ r ∈ C, ((Ψ r u * noiseCov r).trace).re := by
  rfl

lemma impfDE_def [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    impfDE M C Ψ Ψtilde p u =
      ∑ u' : U, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((Ψ r u * Ψtilde r u').trace).re := by
  rfl

lemma intfDE_def [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    intfDE M C Ψ p u =
      ∑ u' ∈ Finset.univ.erase u,
        (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) * ∑ r ∈ C, ((Ψ r u * Ψ r u').trace).re := by
  rfl

lemma qn1DE_def (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) :
    qn1DE M C Ψ κ noiseCov u =
      (1 / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ noiseCov r)).trace).re := by
  rfl

lemma qn2DE_def [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) :
    qn2DE M C Ψ Ψtilde κ p u =
      ∑ u' : U, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψtilde r u')).trace).re := by
  rfl

lemma qn3DE_def [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U) :
    qn3DE M C Ψ κ p u =
      ∑ u' ∈ Finset.univ.erase u, (p u' / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u')).trace).re := by
  rfl

lemma qn4DE_def (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) :
    qn4DE M C Ψ κ p u =
      (2 * p u / ((M * C.card : ℕ) : ℝ) ^ 2) *
        ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u)).trace).re := by
  rfl

lemma siqnrDE_def [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    siqnrDE M C Ψ Ψtilde κ noiseCov p u =
      sgnlDE M C Ψ p u /
        (nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
          qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u +
          qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u) := by
  rfl

lemma rateDE_def [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U) :
    rateDE M C Ψ Ψtilde κ noiseCov p u =
      achievableRate (siqnrDE M C Ψ Ψtilde κ noiseCov p u) := by
  rfl

lemma sgnlDE_nonneg (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ)
    {p : U → ℝ} (u : U) (hp : 0 ≤ p u) : 0 ≤ sgnlDE M C Ψ p u := by
  rw [sgnlDE_def]; positivity

lemma nsDE_nonneg (M : ℕ) (C : Finset R) {Ψ : R → U → Matrix (Fin M) (Fin M) ℂ}
    {noiseCov : R → Matrix (Fin M) (Fin M) ℂ} (u : U)
    (hΨ : ∀ r ∈ C, (Ψ r u).PosSemidef) (hN : ∀ r ∈ C, (noiseCov r).PosSemidef) :
    0 ≤ nsDE M C Ψ noiseCov u := by
  rw [nsDE_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun r hr ↦ re_trace_mul_nonneg_of_posSemidef (hΨ r hr) (hN r hr))

lemma impfDE_nonneg [Fintype U] (M : ℕ) (C : Finset R)
    {Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨt : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hp : ∀ u', 0 ≤ p u') :
    0 ≤ impfDE M C Ψ Ψtilde p u := by
  rw [impfDE_def]
  refine Finset.sum_nonneg fun u' _ ↦ mul_nonneg (div_nonneg (hp u') (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun r hr ↦ re_trace_mul_nonneg_of_posSemidef (hΨ r hr) (hΨt r hr u')

lemma intfDE_nonneg [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    {Ψ : R → U → Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) (hp : ∀ u', 0 ≤ p u') :
    0 ≤ intfDE M C Ψ p u := by
  rw [intfDE_def]
  refine Finset.sum_nonneg fun u' _ ↦ mul_nonneg (div_nonneg (hp u') (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun r hr ↦ re_trace_mul_nonneg_of_posSemidef (hΨ r hr u) (hΨ r hr u')

lemma qn1DE_nonneg (M : ℕ) (C : Finset R) {Ψ : R → U → Matrix (Fin M) (Fin M) ℂ}
    {κ : R → ℝ} {noiseCov : R → Matrix (Fin M) (Fin M) ℂ} (u : U)
    (hΨ : ∀ r ∈ C, (Ψ r u).PosSemidef) (hκ : ∀ r ∈ C, 0 ≤ κ r)
    (hN : ∀ r ∈ C, (noiseCov r).PosSemidef) :
    0 ≤ qn1DE M C Ψ κ noiseCov u := by
  rw [qn1DE_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr ↦ ?_)
  rw [diagonalGainMatrix_def]
  exact re_trace_mul_nonneg_of_posSemidef (hΨ r hr)
    (posSemidef_diagonalGainMatrix_hadamard (hκ r hr) (hN r hr))

lemma qn2DE_nonneg [Fintype U] (M : ℕ) (C : Finset R)
    {Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ} {κ : R → ℝ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨt : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hκ : ∀ r ∈ C, 0 ≤ κ r) (hp : ∀ u', 0 ≤ p u') :
    0 ≤ qn2DE M C Ψ Ψtilde κ p u := by
  rw [qn2DE_def]
  refine Finset.sum_nonneg fun u' _ ↦ mul_nonneg (div_nonneg (hp u') (sq_nonneg _)) ?_
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [diagonalGainMatrix_def]
  exact re_trace_mul_nonneg_of_posSemidef (hΨ r hr)
    (posSemidef_diagonalGainMatrix_hadamard (hκ r hr) (hΨt r hr u'))

lemma qn3DE_nonneg [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    {Ψ : R → U → Matrix (Fin M) (Fin M) ℂ} {κ : R → ℝ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) (hκ : ∀ r ∈ C, 0 ≤ κ r) (hp : ∀ u', 0 ≤ p u') :
    0 ≤ qn3DE M C Ψ κ p u := by
  rw [qn3DE_def]
  refine Finset.sum_nonneg fun u' _ ↦ mul_nonneg (div_nonneg (hp u') (sq_nonneg _)) ?_
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [diagonalGainMatrix_def]
  exact re_trace_mul_nonneg_of_posSemidef (hΨ r hr u)
    (posSemidef_diagonalGainMatrix_hadamard (hκ r hr) (hΨ r hr u'))

lemma qn4DE_nonneg (M : ℕ) (C : Finset R) {Ψ : R → U → Matrix (Fin M) (Fin M) ℂ}
    {κ : R → ℝ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, (Ψ r u).PosSemidef) (hκ : ∀ r ∈ C, 0 ≤ κ r) (hp : 0 ≤ p u) :
    0 ≤ qn4DE M C Ψ κ p u := by
  rw [qn4DE_def]
  refine mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _))
    (Finset.sum_nonneg fun r hr ↦ ?_)
  rw [diagonalGainMatrix_def]
  exact re_trace_mul_nonneg_of_posSemidef (hΨ r hr)
    (posSemidef_diagonalGainMatrix_hadamard (hκ r hr) (hΨ r hr))

lemma siqnrDE_nonneg [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    {Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ}
    {κ : R → ℝ} {noiseCov : R → Matrix (Fin M) (Fin M) ℂ} {p : U → ℝ} (u : U)
    (hΨ : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) (hΨt : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hN : ∀ r ∈ C, (noiseCov r).PosSemidef) (hκ : ∀ r ∈ C, 0 ≤ κ r) (hp : ∀ u', 0 ≤ p u') :
    0 ≤ siqnrDE M C Ψ Ψtilde κ noiseCov p u := by
  rw [siqnrDE_def]
  refine div_nonneg (sgnlDE_nonneg M C Ψ u (hp u)) ?_
  have h1 := nsDE_nonneg M C u (fun r hr ↦ hΨ r hr u) hN
  have h2 := impfDE_nonneg M C u (fun r hr ↦ hΨ r hr u) hΨt hp
  have h3 := intfDE_nonneg M C u hΨ hp
  have h4 := qn1DE_nonneg M C u (fun r hr ↦ hΨ r hr u) hκ hN
  have h5 := qn2DE_nonneg M C u (fun r hr ↦ hΨ r hr u) hΨt hκ hp
  have h6 := qn3DE_nonneg M C u hΨ hκ hp
  have h7 := qn4DE_nonneg M C u (fun r hr ↦ hΨ r hr u) hκ (hp u)
  linarith

end DeterministicEquivalents

section GaussianLaws

open TauCeti TauCeti.Probability

/-- If `g ~ CN(0, I_M)` and `Ψ` is positive semidefinite, then `estimatedChannel Ψ ∘ g` has
proper complex Gaussian law `CN(0, Ψ)`. -/
theorem hasLaw_estimatedChannel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {g : Ω → Fin M → ℂ} {Ψ : Matrix (Fin M) (Fin M) ℂ}
    (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) (1 : Matrix (Fin M) (Fin M) ℂ)) P)
    (hΨ : Ψ.PosSemidef) :
    HasLaw (fun ω ↦ estimatedChannel Ψ (g ω)) (properComplexGaussianMeasure 0 Ψ) P := by
  have haff := hg.affine_properComplexGaussianMeasure Matrix.PosSemidef.one (CFC.sqrt Ψ) 0
  have hherm : (CFC.sqrt Ψ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ψ)).isHermitian
  have hcov : CFC.sqrt Ψ * (1 : Matrix (Fin M) (Fin M) ℂ) * (CFC.sqrt Ψ)ᴴ = Ψ := by
    rw [Matrix.mul_one, hherm.eq, CFC.sqrt_mul_sqrt_self Ψ hΨ.nonneg]
  simpa only [estimatedChannel_def, Matrix.mulVec_zero, add_zero, hcov] using haff

/-- If `z ~ CN(0, M_u^{-1} I_{M_u})` and `Ψ_r` are positive semidefinite over `r ∈ C`, then
the normalized cluster channel `b = Ψ_C^{1/2} z` has law `CN(0, M_u^{-1} Ψ_C)` and
`√M_u • b` has law `CN(0, Ψ_C)` (Section 3, L422). -/
theorem hasLaw_clusterNormalizedAndEstimatedChannel {Ω R : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DecidableEq R] {M : ℕ} (C : Finset R)
    {z : Ω → Fin M × ↥C → ℂ} {Ψ : R → Matrix (Fin M) (Fin M) ℂ}
    (hΨ : ∀ r ∈ C, (Ψ r).PosSemidef)
    (hz : HasLaw z (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    HasLaw (fun ω ↦ CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z ω)
      (properComplexGaussianMeasure 0
        ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • clusterBlockDiag C Ψ)) P ∧
    HasLaw (fun ω ↦
        (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • (CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z ω))
      (properComplexGaussianMeasure 0 (clusterBlockDiag C Ψ)) P := by
  have hbd : (clusterBlockDiag C Ψ).PosSemidef := clusterBlockDiag_posSemidef C hΨ
  have hcov_one :
      (((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) •
        (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ))).PosSemidef := by
    have hc : (0 : ℂ) ≤ Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹ := by
      rw [RCLike.nonneg_iff]
      exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _), by simp⟩
    exact Matrix.PosSemidef.one.smul hc
  have hherm : (CFC.sqrt (clusterBlockDiag C Ψ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (clusterBlockDiag C Ψ))).isHermitian
  have hsq : CFC.sqrt (clusterBlockDiag C Ψ) * CFC.sqrt (clusterBlockDiag C Ψ) =
      clusterBlockDiag C Ψ :=
    CFC.sqrt_mul_sqrt_self (clusterBlockDiag C Ψ) hbd.nonneg
  have hb : HasLaw (fun ω ↦ CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z ω)
      (properComplexGaussianMeasure 0
        ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • clusterBlockDiag C Ψ)) P := by
    have haff := hz.affine_properComplexGaussianMeasure hcov_one (CFC.sqrt (clusterBlockDiag C Ψ)) 0
    have hcov : CFC.sqrt (clusterBlockDiag C Ψ) *
        ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) •
          (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)) *
        (CFC.sqrt (clusterBlockDiag C Ψ))ᴴ =
        (Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • clusterBlockDiag C Ψ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hherm.eq, hsq]
    simpa only [Matrix.mulVec_zero, add_zero, hcov] using haff
  refine ⟨hb, ?_⟩
  by_cases hM : M * C.card = 0
  · have haff := hz.affine_properComplexGaussianMeasure hcov_one
      ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • CFC.sqrt (clusterBlockDiag C Ψ)) 0
    have hz_eq : (fun ω ↦ (Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
        (CFC.sqrt (clusterBlockDiag C Ψ) *ᵥ z ω)) =
        fun ω ↦ ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • CFC.sqrt (clusterBlockDiag C Ψ)) *ᵥ
          z ω + 0 := by
      ext ω x; simp [Matrix.smul_mulVec]
    have hempty : IsEmpty (Fin M × ↥C) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact hM
    have hμ :
        properComplexGaussianMeasure
            (((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
              CFC.sqrt (clusterBlockDiag C Ψ)) *ᵥ 0 + 0)
            (((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • CFC.sqrt (clusterBlockDiag C Ψ)) *
              ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) •
                (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)) *
              ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • CFC.sqrt (clusterBlockDiag C Ψ))ᴴ) =
          properComplexGaussianMeasure 0 (clusterBlockDiag C Ψ) := by
      congr 1
      · ext i; exact hempty.elim i
      · ext i j; exact hempty.elim i
    rw [hz_eq, ← hμ]
    exact haff
  · have hpos : (0 : ℝ) < (M * C.card : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hcov_b :
        ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • clusterBlockDiag C Ψ).PosSemidef := by
      have hc : (0 : ℂ) ≤ Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹ := by
        rw [RCLike.nonneg_iff]
        exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _), by simp⟩
      exact hbd.smul hc
    have haff := hb.affine_properComplexGaussianMeasure hcov_b
      ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)) 0
    have hcov : ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
          (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)) *
        ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • clusterBlockDiag C Ψ) *
        ((Real.sqrt ((M * C.card : ℕ) : ℝ) : ℂ) •
          (1 : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ))ᴴ =
        clusterBlockDiag C Ψ := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
        mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, hcov]
      using haff

/-- Concrete non-vacuity witness for the Section 2 system and compression model on `2` APs, `2`
users, `2` antennas per AP, non-scalar PSD correlations, positive powers, and positive fronthaul
limits. -/
theorem exists_systemModel_witness :
    ∃ (Ψ Ψtilde : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (noiseCov : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ) (L : Fin 2 → ℝ) (Γq : ℝ)
      (C : Fin 2 → Finset (Fin 2)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (hHat : Fin 2 → Fin 2 → Ω → Fin 2 → ℂ),
      (∀ r u, (Ψ r u).PosSemidef) ∧ (∀ r u, (Ψtilde r u).PosSemidef) ∧
      (∀ r, (noiseCov r).PosSemidef) ∧ (∀ u, 0 < p u) ∧ (∀ r, 0 < L r) ∧ 0 < Γq ∧
      (∀ r u, HasLaw (hHat r u) (properComplexGaussianMeasure 0 (Ψ r u)) P) ∧
      (∀ r ω, (distortionCov (distortionFactor Γq (L r) 2) (fun u' ↦ hHat r u' ω)
        (fun u' ↦ Ψtilde r u') (noiseCov r) p).PosSemidef) ∧
      (∀ u ω,
        let quantCov := fun r' ↦ distortionCov (distortionFactor Γq (L r') 2)
          (fun u' ↦ hHat r' u' ω) (fun u' ↦ Ψtilde r' u') (noiseCov r') p
        0 ≤ siqnr (C u) (fun r' ↦ hHat r' u ω) (fun r' u' ↦ hHat r' u' ω)
          noiseCov quantCov Ψtilde p u ∧
        0 ≤ achievableRate (siqnr (C u) (fun r' ↦ hHat r' u ω) (fun r' u' ↦ hHat r' u' ω)
          noiseCov quantCov Ψtilde p u)) ∧
      (∃ (g₀ : Fin 2 → Fin 2 → Fin 2 → ℂ),
        let h₀ := fun r u ↦ estimatedChannel (Ψ r u) (g₀ r u)
        let quantCov₀ := fun r' ↦ distortionCov (distortionFactor Γq (L r') 2) (fun u' ↦ h₀ r' u')
          (fun u' ↦ Ψtilde r' u') (noiseCov r') p
        ∀ u, 0 < siqnr (C u) (fun r' ↦ h₀ r' u) h₀ noiseCov quantCov₀ Ψtilde p u ∧
          0 < achievableRate (siqnr (C u) (fun r' ↦ h₀ r' u) h₀
            noiseCov quantCov₀ Ψtilde p u)) := by
  let Ψ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r u ↦
    Matrix.diagonal ![(((r.1 + 1 : ℕ) : ℝ) : ℂ), (((u.1 + 2 : ℕ) : ℝ) : ℂ)]
  let Ψtilde : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ (1 / 4 : ℂ) • 1
  let noiseCov : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (1 / 2 : ℂ) • 1
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let L : Fin 2 → ℝ := fun _ ↦ 4
  let Γq : ℝ := 1
  let C : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let Ω := Fin 2 × Fin 2 → (Fin 2 → ℂ)
  let μ₀ : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1
  let P : Measure Ω := Measure.pi (fun _ : Fin 2 × Fin 2 ↦ μ₀)
  let g : Fin 2 → Fin 2 → Ω → Fin 2 → ℂ := fun r u ω ↦ ω (r, u)
  let hHat : Fin 2 → Fin 2 → Ω → Fin 2 → ℂ := fun r u ω ↦ estimatedChannel (Ψ r u) (g r u ω)
  have hΨ : ∀ r u, (Ψ r u).PosSemidef := fun r u ↦ by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> rw [RCLike.nonneg_iff] <;> simp [add_nonneg]
  have hΨt : ∀ r u, (Ψtilde r u).PosSemidef := fun _ _ ↦
    Matrix.PosSemidef.one.smul (by rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
  have hNoise : ∀ r, (noiseCov r).PosSemidef := fun _ ↦
    Matrix.PosSemidef.one.smul (by rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
  have hlaw : ∀ r u, HasLaw (hHat r u) (properComplexGaussianMeasure 0 (Ψ r u)) P := fun r u ↦
    hasLaw_estimatedChannel
      ⟨(measurable_pi_apply (r, u)).aemeasurable, (measurePreserving_eval _ (r, u)).map_eq⟩
      (hΨ r u)
  have hκ : 0 ≤ distortionFactor Γq 4 2 := distortionFactor_nonneg (by norm_num) (by norm_num)
    (by norm_num)
  have hQuant_psd : ∀ r ω, (distortionCov (distortionFactor Γq (L r) 2) (fun u' ↦ hHat r u' ω)
      (fun u' ↦ Ψtilde r u') (noiseCov r) p).PosSemidef := fun r ω ↦
    distortionCov_posSemidef hκ (fun u' ↦ hHat r u' ω) (fun u' ↦ hΨt r u') (hNoise r)
      (fun _ ↦ by norm_num)
  refine ⟨Ψ, Ψtilde, noiseCov, p, L, Γq, C, Ω, inferInstance, P, inferInstance, hHat,
    hΨ, hΨt, hNoise, (fun _ ↦ by norm_num), (fun _ ↦ by norm_num), (by norm_num), hlaw,
    hQuant_psd, ?_, ?_⟩
  · intro u ω
    let quantCov := fun r' ↦ distortionCov (distortionFactor Γq (L r') 2) (fun u' ↦ hHat r' u' ω)
      (fun u' ↦ Ψtilde r' u') (noiseCov r') p
    have hsiq : 0 ≤ siqnr (C u) (fun r' ↦ hHat r' u ω) (fun r' u' ↦ hHat r' u' ω)
        noiseCov quantCov Ψtilde p u :=
      siqnr_nonneg (C u) (fun r' ↦ hHat r' u ω) (fun r' u' ↦ hHat r' u' ω)
        (fun r' _ ↦ hNoise r') (fun r' _ ↦ hQuant_psd r' ω) (fun r' _ u' ↦ hΨt r' u')
        (fun _ ↦ by norm_num) u
    exact ⟨hsiq, achievableRate_nonneg hsiq⟩
  · refine ⟨fun _ _ _ ↦ (1 : ℂ), fun u ↦ ?_⟩
    dsimp only
    let h₀ : Fin 2 → Fin 2 → Fin 2 → ℂ := fun r u' ↦ estimatedChannel (Ψ r u') (fun _ ↦ 1)
    let quantCov₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r' ↦
      distortionCov (distortionFactor Γq (L r') 2) (fun u' ↦ h₀ r' u')
        (fun u' ↦ Ψtilde r' u') (noiseCov r') p
    have hQuant₀_psd : ∀ r', (quantCov₀ r').PosSemidef := fun r' ↦
      distortionCov_posSemidef hκ (fun u' ↦ h₀ r' u') (fun u' ↦ hΨt r' u') (hNoise r')
        (fun _ ↦ by norm_num)
    have hsqrt_pos : ∀ r' m : Fin 2, 0 < ((CFC.sqrt (Ψ r' u) *ᵥ (fun _ ↦ (1 : ℂ))) m).re := by
      intro r' m
      have hdiag : (CFC.sqrt (Ψ r' u) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![((Real.sqrt (r'.1 + 1 : ℕ) : ℝ) : ℂ),
            ((Real.sqrt (u.1 + 2 : ℕ) : ℝ) : ℂ)] := by
        refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr ?_)
        · rw [Matrix.diagonal_mul_diagonal]
          ext i j
          fin_cases i <;> fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq,
              Matrix.cons_val_zero, Ψ, ← Complex.ofReal_mul]
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
          · simp [Ψ]
          · simp [Ψ]
          · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Ψ, ← Complex.ofReal_mul]
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · rw [Matrix.posSemidef_diagonal_iff]
          intro i; fin_cases i <;> rw [RCLike.nonneg_iff] <;>
            exact ⟨by dsimp; exact Real.sqrt_nonneg _, by simp⟩
      rw [hdiag, Matrix.mulVec_diagonal]
      fin_cases m
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_one, Complex.ofReal_re,
          Real.sqrt_pos, Nat.cast_pos]
        exact Nat.succ_pos _
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
          Complex.ofReal_re, Real.sqrt_pos, Nat.cast_pos]
        exact Nat.succ_pos _
    have hnum_pos : 0 < p u *
        ‖star (clusterVec (C u) (fun r' ↦ h₀ r' u)) ⬝ᵥ
          clusterVec (C u) (fun r' ↦ h₀ r' u)‖ ^ 2 := by
      have hre_pos : 0 < (star (clusterVec (C u) (fun r' ↦ h₀ r' u)) ⬝ᵥ
          clusterVec (C u) (fun r' ↦ h₀ r' u)).re := by
        rw [star_clusterVec_dotProduct_clusterVec, Complex.re_sum]
        refine Finset.sum_pos (fun r' _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
        refine Finset.sum_pos (fun m _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_pos_of_ne_zero fun h0 ↦
          (hsqrt_pos r' m).ne' (by
            have hm0 : (CFC.sqrt (Ψ r' u) *ᵥ (fun _ ↦ (1 : ℂ))) m = 0 := norm_eq_zero.mp h0
            simp [hm0])
      have hne : star (clusterVec (C u) (fun r' ↦ h₀ r' u)) ⬝ᵥ
          clusterVec (C u) (fun r' ↦ h₀ r' u) ≠ 0 := fun h0 ↦
        hre_pos.ne' (by simp [h0])
      exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hden_pos : 0 < effectiveNoise (C u) (fun r' ↦ h₀ r' u) noiseCov quantCov₀ Ψtilde p +
        interference (C u) (fun r' ↦ h₀ r' u) h₀ p u := by
      have hen_pos : 0 < effectiveNoise (C u) (fun r' ↦ h₀ r' u) noiseCov quantCov₀ Ψtilde p := by
        rw [effectiveNoise_eq_sum]
        refine Finset.sum_pos (fun r' _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
        have hpsd_rem : (quantCov₀ r' + ∑ u' : Fin 2, (p u' : ℂ) • Ψtilde r' u').PosSemidef := by
          refine (hQuant₀_psd r').add (Matrix.posSemidef_sum Finset.univ fun u' _ ↦ ?_)
          exact (hΨt r' u').smul (by rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
        have hsplit : (star (h₀ r' u) ⬝ᵥ
            ((noiseCov r' + quantCov₀ r' +
              ∑ u' : Fin 2, (p u' : ℂ) • Ψtilde r' u') *ᵥ h₀ r' u)).re =
            (star (h₀ r' u) ⬝ᵥ (noiseCov r' *ᵥ h₀ r' u)).re +
            (star (h₀ r' u) ⬝ᵥ
              ((quantCov₀ r' + ∑ u' : Fin 2, (p u' : ℂ) • Ψtilde r' u') *ᵥ h₀ r' u)).re := by
          rw [add_assoc, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
        rw [hsplit]
        have hrem_nn : 0 ≤ (star (h₀ r' u) ⬝ᵥ
            ((quantCov₀ r' + ∑ u' : Fin 2, (p u' : ℂ) • Ψtilde r' u') *ᵥ h₀ r' u)).re :=
          RCLike.nonneg_iff.mp (hpsd_rem.dotProduct_mulVec_nonneg (h₀ r' u)) |>.1
        have hn_pos : 0 < (star (h₀ r' u) ⬝ᵥ (noiseCov r' *ᵥ h₀ r' u)).re := by
          have heq : (star (h₀ r' u) ⬝ᵥ (noiseCov r' *ᵥ h₀ r' u)).re =
              2⁻¹ * ∑ m : Fin 2, ‖h₀ r' u m‖ ^ 2 := by
            simp only [noiseCov, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
              smul_eq_mul, Pi.star_apply, Complex.star_def, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, mul_left_comm, Complex.conj_mul',
              ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
          rw [heq]
          refine mul_pos (by norm_num) (Finset.sum_pos (fun m _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩)
          exact sq_pos_of_ne_zero fun h0 ↦
            (hsqrt_pos r' m).ne' (by
              have hm0 : (CFC.sqrt (Ψ r' u) *ᵥ (fun _ ↦ (1 : ℂ))) m = 0 := norm_eq_zero.mp h0
              simp [hm0])
        linarith
      linarith [interference_nonneg (C u) (fun r' ↦ h₀ r' u) h₀ (p := p)
        (fun _ ↦ by norm_num) u]
    have hsiq_pos : 0 < siqnr (C u) (fun r' ↦ h₀ r' u) h₀ noiseCov quantCov₀ Ψtilde p u := by
      rw [siqnr_def]; exact div_pos hnum_pos hden_pos
    exact ⟨hsiq_pos, Real.logb_pos (by norm_num) (by linarith)⟩

end GaussianLaws

end Papers.arxiv_2610_04776
