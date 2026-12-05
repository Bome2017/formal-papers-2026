module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DegeneratePerturbation
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2602_02224.SpectralBridge

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kato Perturbation Theory and Spectral Transport Along the Gram Flow

Formalizes the Kato analytic matrix perturbation expansion, reduced resolvent, first-order drift
of isolated eigenspace projectors and weighted-mean eigenvalues, and projector, eigenvalue, and
per-feature spectral mass transport along $\dot{M} = -\{M, \Phi\}$ from `arXiv:2602.02224v1`
(`paper_components/7_appendix.tex`, lines 295–360, 1162–1174, and 1301–1416).

## Main declarations

* `hasDerivAt_matrix_iff`, `hasDerivAt_matrix_mul`, `hasDerivAt_matrix_trace`, `katoCoeff`,
  `katoPowerSeries`, `hasFPowerSeriesAt_katoPowerSeries`, `eventually_hasSum_katoCoeff`: matrix
  calculus and Taylor expansion $M(x) = \sum x^k M^{(k)}$.
* `reducedResolvent`, `isReducedResolvent_neg_reducedResolvent`, `eq_reducedResolvent_of_spec`:
  Kato reduced resolvent $S_\lambda$.
* `groupSpectralProj`, `groupMeanEigenvalue`, `hasDerivAt_groupSpectralProj`,
  `hasDerivAt_groupMeanEigenvalue`: first-order eigenprojection and eigenvalue drift.
* `hasDerivAt_groupSpectralProj_gramFlow`, `hasDerivAt_groupMeanEigenvalue_gramFlow`,
  `spectralMass`, `groupSpectralMass`, `spectralMass_eq_inv_mul_spectralWeight_mul_diag`,
  `hasDerivAt_spectralMass_gramFlow`, `corollary9_denominator_sign_counterexample`: Corollaries
  7–9 (repaired denominator $\lambda_f - \lambda_e$ vs. Corollary 9's $\lambda_e - \lambda_f$).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2602_02224

open Filter Topology
open scoped Matrix MatrixOrder

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

private lemma sum_mul_matrix {ι a b c : Type*} [Fintype b] (s : Finset ι) (f : ι → Matrix a b ℝ)
    (B : Matrix b c ℝ) : (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  ext x y; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

/-! ### Entrywise Matrix Derivatives and Analytic Expansion (Lemma B.5) -/

section MatrixDeriv
variable {l m n : Type*}
/-- Entrywise characterization of `HasDerivAt` for real matrix curves. -/
theorem hasDerivAt_matrix_iff {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t₀ : ℝ} :
    HasDerivAt M M' t₀ ↔ ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  erw [Asymptotics.isLittleOTVS_pi]; exact forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi
/-- Product rule for real matrix curves: $(A B)' = A' B + A B'$. -/
theorem hasDerivAt_matrix_mul [Fintype m] {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ}
    {A' : Matrix l m ℝ} {B' : Matrix m n ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
/-- Trace differentiation $\frac{d}{dt}\mathrm{tr}(M(t)) = \mathrm{tr}(M'(t))$. -/
theorem hasDerivAt_matrix_trace [Fintype n] {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) : HasDerivAt (fun t ↦ (M t).trace) M'.trace t₀ :=
  HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_matrix_iff.mp hM i i
/-- Differentiation of the Gram curve $t \mapsto W(t)^\top W(t)$. -/
theorem hasDerivAt_gramMatrix [Fintype m] {W : ℝ → Matrix m n ℝ} {W' : Matrix m n ℝ} {t₀ : ℝ}
    (hW : HasDerivAt W W' t₀) :
    HasDerivAt (fun t ↦ gramMatrix (W t)) (W'ᵀ * W t₀ + (W t₀)ᵀ * W') t₀ :=
  hasDerivAt_matrix_mul (hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_matrix_iff.mp hW j i) hW
/-- The negative anticommutator $-\{M, \Phi\} = -(M \Phi + \Phi M)$ governing the Gram flow. -/
def gramFlowRHS [Fintype n] (M Φ : Matrix n n ℝ) : Matrix n n ℝ := -(M * Φ + Φ * M)
lemma gramFlowRHS_def [Fintype n] (M Φ : Matrix n n ℝ) : gramFlowRHS M Φ = -(M * Φ + Φ * M) := rfl
/-- Along $\dot{W}(t_0) = -W(t_0) \Phi$ with symmetric $\Phi$, $\dot{M} = -\{M, \Phi\}$. -/
theorem hasDerivAt_gramMatrix_of_mul_symm [Fintype m] [Fintype n] {W : ℝ → Matrix m n ℝ}
    {Φ : Matrix n n ℝ} {t₀ : ℝ} (hΦ : Φ.IsSymm) (hW : HasDerivAt W (-(W t₀ * Φ)) t₀) :
    HasDerivAt (fun t ↦ gramMatrix (W t)) (gramFlowRHS (gramMatrix (W t₀)) Φ) t₀ := by
  have hΦt : Φᵀ = Φ := hΦ
  have heq : (-(W t₀ * Φ))ᵀ * W t₀ + (W t₀)ᵀ * -(W t₀ * Φ) = gramFlowRHS (gramMatrix (W t₀)) Φ := by
    simp only [gramFlowRHS, gramMatrix_def, Matrix.transpose_neg, Matrix.transpose_mul, hΦt,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
  exact heq ▸ hasDerivAt_gramMatrix hW
end MatrixDeriv

section AnalyticExpansion
variable {m n : Type*}
/-- The $k$-th Taylor matrix coefficient $M^{(k)} = \frac{1}{k!} M^{(k)}(0)$. -/
def katoCoeff (M : ℝ → Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  (Nat.factorial k : ℝ)⁻¹ • Matrix.of fun i j ↦ iteratedDeriv k (fun x ↦ M x i j) 0
lemma katoCoeff_def (M : ℝ → Matrix n n ℝ) (k : ℕ) : katoCoeff M k =
    (Nat.factorial k : ℝ)⁻¹ • Matrix.of fun i j ↦ iteratedDeriv k (fun x ↦ M x i j) 0 := rfl
@[simp, grind =] lemma katoCoeff_apply (M : ℝ → Matrix n n ℝ) (k : ℕ) (i j : n) :
    katoCoeff M k i j = (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (fun x ↦ M x i j) 0 := rfl
@[simp] theorem katoCoeff_zero (M : ℝ → Matrix n n ℝ) : katoCoeff M 0 = M 0 := by
  ext i j; simp [katoCoeff]
theorem katoCoeff_one (M : ℝ → Matrix n n ℝ) :
    katoCoeff M 1 = Matrix.of fun i j ↦ deriv (fun x ↦ M x i j) 0 := by ext i j; simp [katoCoeff]
theorem katoCoeff_one_of_hasDerivAt {M : ℝ → Matrix n n ℝ} {M₁ : Matrix n n ℝ}
    (hM : HasDerivAt M M₁ 0) : katoCoeff M 1 = M₁ := by
  ext i j; rw [katoCoeff_one, Matrix.of_apply, (hasDerivAt_matrix_iff.mp hM i j).deriv]
/-- Lemma B.5 (`lemma:kato-analytic-expansion`): $M^{(1)} = -(M(0)\Phi + \Phi M(0))$ at `0`. -/
theorem katoCoeff_one_of_gramFlow [Fintype n] {M : ℝ → Matrix n n ℝ} {Φ : Matrix n n ℝ}
    (hM : HasDerivAt M (-(M 0 * Φ + Φ * M 0)) 0) : katoCoeff M 1 = -(M 0 * Φ + Φ * M 0) :=
  katoCoeff_one_of_hasDerivAt hM
theorem analyticAt_gramMatrix_entry [Fintype m] {W : ℝ → Matrix m n ℝ} {x₀ : ℝ}
    (hW : ∀ a i, AnalyticAt ℝ (fun x ↦ W x a i) x₀) (i j : n) :
    AnalyticAt ℝ (fun x ↦ gramMatrix (W x) i j) x₀ :=
  Finset.analyticAt_fun_sum Finset.univ fun a _ ↦ (hW a i).mul (hW a j)
theorem analyticAt_frameMatrix_entry [Fintype n] {W : ℝ → Matrix m n ℝ} {x₀ : ℝ}
    (hW : ∀ a i, AnalyticAt ℝ (fun x ↦ W x a i) x₀) (a b : m) :
    AnalyticAt ℝ (fun x ↦ frameMatrix (W x) a b) x₀ :=
  Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hW a i).mul (hW b i)
private lemma hasSum_matrix_iff {g : ℕ → Matrix m n ℝ} {A : Matrix m n ℝ} :
    HasSum g A ↔ ∀ i j, HasSum (fun k ↦ g k i j) (A i j) := by
  rw [HasSum]; erw [tendsto_pi_nhds]; refine forall_congr' fun i ↦ ?_
  erw [tendsto_pi_nhds]; exact forall_congr' fun j ↦ by simp only [HasSum, Matrix.sum_apply]
/-- Lemma B.5 (`lemma:kato-analytic-expansion`), convergent Taylor series around `0`. -/
theorem eventually_hasSum_katoCoeff [Finite n] {M : ℝ → Matrix n n ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), HasSum (fun k ↦ x ^ k • katoCoeff M k) (M x) := by
  cases nonempty_fintype n
  have hentry : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ p : n × n,
      HasSum (fun k ↦ (x ^ k • katoCoeff M k) p.1 p.2) (M x p.1 p.2) :=
    Filter.eventually_all.mpr fun ⟨i, j⟩ ↦ by
      filter_upwards [(hM i j).hasFPowerSeriesAt.eventually_hasSum] with x hx
      rw [zero_add] at hx; refine hx.congr_fun fun k ↦ ?_
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, Matrix.smul_apply, katoCoeff_apply,
        smul_eq_mul, div_eq_inv_mul]; ring
  filter_upwards [hentry] with x hx using hasSum_matrix_iff.mpr fun i j ↦ hx (i, j)

section FrobeniusPowerSeries
variable [Fintype n]
open scoped Matrix.Norms.Frobenius
/-- The formal multilinear Taylor series $\sum_{k \ge 0} x^k M^{(k)}$ of `M` at `0`. -/
def katoPowerSeries (M : ℝ → Matrix n n ℝ) : FormalMultilinearSeries ℝ ℝ (Matrix n n ℝ) :=
  fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (katoCoeff M k)
omit [Fintype n] in
@[simp] lemma katoPowerSeries_apply (M : ℝ → Matrix n n ℝ) (k : ℕ) (x : ℝ) :
    katoPowerSeries M k (fun _ ↦ x) = x ^ k • katoCoeff M k := by
  simp [katoPowerSeries, ContinuousMultilinearMap.mkPiRing_apply]
@[simp] lemma katoPowerSeries_coeff (M : ℝ → Matrix n n ℝ) (k : ℕ) :
    (katoPowerSeries M).coeff k = katoCoeff M k := by
  change (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (katoCoeff M k)) (fun _ ↦ 1) = _
  simp [ContinuousMultilinearMap.mkPiRing_apply]
private def matrixEntryCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ where
  toFun A := A i j; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := continuous_apply_apply i j
private def matrixSingleCLM [DecidableEq n] (i j : n) : ℝ →L[ℝ] Matrix n n ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Matrix.single i j 1)
private lemma matrix_eq_sum_singleCLM [DecidableEq n] (A : Matrix n n ℝ) :
    A = ∑ p : n × n, matrixSingleCLM p.1 p.2 (A p.1 p.2) := by
  ext a b; simp only [Matrix.sum_apply, matrixSingleCLM, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp [Matrix.single]
  · rintro ⟨i, j⟩ _ hne
    simp [Matrix.single, show ¬(i = a ∧ j = b) from fun h ↦ hne (Prod.ext h.1 h.2)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- Equivalence between `AnalyticAt ℝ M x₀` (Frobenius norm) and entrywise analyticity. -/
theorem analyticAt_matrix_iff {M : ℝ → Matrix n n ℝ} {x₀ : ℝ} :
    AnalyticAt ℝ M x₀ ↔ ∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀ := by
  classical
  refine ⟨fun ⟨p, r, hp⟩ i j ↦ ⟨_, r, (matrixEntryCLM i j).comp_hasFPowerSeriesOnBall hp⟩,
    fun hM ↦ ?_⟩
  rw [show M = fun x ↦ ∑ p : n × n, matrixSingleCLM p.1 p.2 (M x p.1 p.2) from
    funext fun x ↦ matrix_eq_sum_singleCLM (M x)]
  exact Finset.analyticAt_fun_sum Finset.univ fun p _ ↦
    let ⟨_, r, hq⟩ := hM p.1 p.2; ⟨_, r, (matrixSingleCLM p.1 p.2).comp_hasFPowerSeriesOnBall hq⟩
/-- Lemma B.5 (`lemma:kato-analytic-expansion`), `HasFPowerSeriesAt` form at `0`. -/
theorem hasFPowerSeriesAt_katoPowerSeries {M : ℝ → Matrix n n ℝ} (hM : AnalyticAt ℝ M 0) :
    HasFPowerSeriesAt M (katoPowerSeries M) 0 := by
  obtain ⟨p, hp⟩ := hM; suffices h : p = katoPowerSeries M by rwa [← h]
  obtain ⟨r, hpr⟩ := hp; funext k; rw [← p.mkPiRing_coeff_eq k, katoPowerSeries]; congr 1; ext i j
  have h1 : HasFPowerSeriesAt (fun x ↦ M x i j)
      ((matrixEntryCLM i j).compFormalMultilinearSeries p) 0 :=
    ⟨r, (matrixEntryCLM i j).comp_hasFPowerSeriesOnBall hpr⟩
  have h2 := (analyticAt_matrix_iff.mp ⟨p, r, hpr⟩ i j).hasFPowerSeriesAt
  have heq := congrArg (fun q ↦ q.coeff k) (h1.eq_formalMultilinearSeries h2)
  change p.coeff k i j = _ at heq; simpa [katoCoeff_apply, div_eq_inv_mul, mul_comm] using heq
theorem eventually_hasSum_katoCoeff_of_analyticAt {M : ℝ → Matrix n n ℝ}
    (hM : AnalyticAt ℝ M 0) : ∀ᶠ x in 𝓝 (0 : ℝ), HasSum (fun k ↦ x ^ k • katoCoeff M k) (M x) :=
  eventually_hasSum_katoCoeff (analyticAt_matrix_iff.mp hM)
end FrobeniusPowerSeries
end AnalyticExpansion

/-! ### Kato Reduced Resolvent (Lemma B.6) -/

section ReducedResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The Kato reduced resolvent $S_\lambda = \sum_{\mu \neq \lambda} (\mu - \lambda)^{-1} E_\mu$. -/
def reducedResolvent (M : Matrix n n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  cfc (fun μ ↦ if μ = lam then 0 else (μ - lam)⁻¹) M
lemma reducedResolvent_def (M : Matrix n n ℝ) (lam : ℝ) :
    reducedResolvent M lam = cfc (fun μ ↦ if μ = lam then 0 else (μ - lam)⁻¹) M := rfl
theorem isHermitian_reducedResolvent (M : Matrix n n ℝ) (lam : ℝ) :
    (reducedResolvent M lam).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
theorem isSymm_reducedResolvent (M : Matrix n n ℝ) (lam : ℝ) : (reducedResolvent M lam).IsSymm :=
  isHermitian_reducedResolvent M lam
@[simp] lemma transpose_reducedResolvent (M : Matrix n n ℝ) (lam : ℝ) :
    (reducedResolvent M lam)ᵀ = reducedResolvent M lam := isSymm_reducedResolvent M lam
private lemma one_sub_spectralProj_eq_sum_erase {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    1 - spectralProj M lam = ∑ μ ∈ (eigenvalueFinset M).erase lam, spectralProj M μ := by
  rw [← sum_spectralProj hM]; by_cases hlam : lam ∈ eigenvalueFinset M
  · rw [← Finset.add_sum_erase _ _ hlam, add_sub_cancel_left]
  · rw [spectralProj_eq_zero_of_notMem hlam, sub_zero, Finset.erase_eq_of_notMem hlam]
/-- Spectral expansion $S_\lambda = \sum_{\mu \neq \lambda} (\mu - \lambda)^{-1} E_\mu$. -/
theorem reducedResolvent_eq_sum {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    reducedResolvent M lam =
      ∑ μ ∈ (eigenvalueFinset M).erase lam, (μ - lam)⁻¹ • spectralProj M μ := by
  rw [reducedResolvent, cfc_eq_sum_eigenvalueFinset_smul_spectralProj hM]
  by_cases hlam : lam ∈ eigenvalueFinset M
  · rw [← Finset.add_sum_erase _ _ hlam]; simp only [↓reduceIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun μ hμ ↦ by simp [(Finset.mem_erase.mp hμ).1]
  · rw [Finset.erase_eq_of_notMem hlam]
    exact Finset.sum_congr rfl fun μ hμ ↦ by simp [show μ ≠ lam from fun h ↦ hlam (h ▸ hμ)]
/-- Lemma B.6 (`lemma:kato-reduced-resolvent`): $(M - \lambda I) S_\lambda = I - E_\lambda$. -/
theorem sub_smul_one_mul_reducedResolvent {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    (M - lam • 1) * reducedResolvent M lam = 1 - spectralProj M lam := by
  rw [reducedResolvent_eq_sum hM, Matrix.mul_sum, one_sub_spectralProj_eq_sum_erase hM]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Matrix.mul_smul, Matrix.sub_mul, mul_spectralProj hM μ, Matrix.smul_mul, Matrix.one_mul,
    ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hμ).1), one_smul]
/-- Lemma B.6 (`lemma:kato-reduced-resolvent`): $S_\lambda (M - \lambda I) = I - E_\lambda$. -/
theorem reducedResolvent_mul_sub_smul_one {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    reducedResolvent M lam * (M - lam • 1) = 1 - spectralProj M lam := by
  have hMt : Mᵀ = M := hM
  simpa [Matrix.transpose_mul, Matrix.transpose_sub, hMt] using
    congrArg Matrix.transpose (sub_smul_one_mul_reducedResolvent hM lam)
/-- Lemma B.6 (`lemma:kato-reduced-resolvent`): $S_\lambda E_\lambda = 0$. -/
theorem reducedResolvent_mul_spectralProj {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    reducedResolvent M lam * spectralProj M lam = 0 := by
  rw [reducedResolvent_eq_sum hM, sum_mul_matrix]; exact Finset.sum_eq_zero fun μ hμ ↦ by
    rw [Matrix.smul_mul, spectralProj_mul_of_ne M (Finset.mem_erase.mp hμ).1, smul_zero]
/-- Lemma B.6 (`lemma:kato-reduced-resolvent`): $E_\lambda S_\lambda = 0$. -/
theorem spectralProj_mul_reducedResolvent {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    spectralProj M lam * reducedResolvent M lam = 0 := by
  rw [reducedResolvent_eq_sum hM, Matrix.mul_sum]; exact Finset.sum_eq_zero fun μ hμ ↦ by
    rw [Matrix.mul_smul, spectralProj_mul_of_ne M (Finset.mem_erase.mp hμ).1.symm, smul_zero]
/-- `-reducedResolvent M lam` satisfies `Matrix.IsReducedResolvent (spectralProj M lam) M lam`. -/
theorem isReducedResolvent_neg_reducedResolvent {M : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ) :
    Matrix.IsReducedResolvent (spectralProj M lam) M lam (-reducedResolvent M lam) := by
  rw [Matrix.isReducedResolvent_iff]
  exact ⟨by rw [Matrix.neg_mul, reducedResolvent_mul_spectralProj hM, neg_zero],
    by rw [Matrix.mul_neg, spectralProj_mul_reducedResolvent hM, neg_zero],
    by rw [Matrix.neg_mul, ← Matrix.mul_neg, neg_sub, reducedResolvent_mul_sub_smul_one hM],
    by rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, sub_smul_one_mul_reducedResolvent hM]⟩
/-- Uniqueness of Kato's reduced resolvent $S_\lambda$ via `Matrix.IsReducedResolvent.unique`. -/
theorem eq_reducedResolvent_of_spec {M S : Matrix n n ℝ} (hM : M.IsHermitian) (lam : ℝ)
    (hSE : S * spectralProj M lam = 0) (hES : spectralProj M lam * S = 0)
    (hL : (M - lam • 1) * S = 1 - spectralProj M lam)
    (hR : S * (M - lam • 1) = 1 - spectralProj M lam) : S = reducedResolvent M lam := by
  have hneg : Matrix.IsReducedResolvent (spectralProj M lam) M lam (-S) := by
    rw [Matrix.isReducedResolvent_iff]
    exact ⟨by rw [Matrix.neg_mul, hSE, neg_zero], by rw [Matrix.mul_neg, hES, neg_zero],
      by rw [Matrix.neg_mul, ← Matrix.mul_neg, neg_sub, hR],
      by rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, hL]⟩
  exact neg_injective (hneg.unique (isReducedResolvent_neg_reducedResolvent hM lam))
end ReducedResolvent

/-! ### First-Order Drift of Gram Eigenprojections (Lemma B.7) -/

section EigenprojectionDrift
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The $\lambda$-group spectral projector $E(t) = \mathbf{1}_{B(\lambda, \delta)}(M(t))$. -/
def groupSpectralProj (M : Matrix n n ℝ) (lam δ : ℝ) : Matrix n n ℝ :=
  cfc ((Metric.ball lam δ).indicator 1) M
lemma groupSpectralProj_def (M : Matrix n n ℝ) (lam δ : ℝ) :
    groupSpectralProj M lam δ = cfc ((Metric.ball lam δ).indicator 1) M := rfl
theorem isHermitian_groupSpectralProj (M : Matrix n n ℝ) (lam δ : ℝ) :
    (groupSpectralProj M lam δ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
theorem isSymm_groupSpectralProj (M : Matrix n n ℝ) (lam δ : ℝ) :
    (groupSpectralProj M lam δ).IsSymm := isHermitian_groupSpectralProj M lam δ
@[simp] lemma transpose_groupSpectralProj (M : Matrix n n ℝ) (lam δ : ℝ) :
    (groupSpectralProj M lam δ)ᵀ = groupSpectralProj M lam δ := isSymm_groupSpectralProj M lam δ
@[simp] theorem groupSpectralProj_mul_self (M : Matrix n n ℝ) (lam δ : ℝ) :
    groupSpectralProj M lam δ * groupSpectralProj M lam δ = groupSpectralProj M lam δ := by
  by_cases hM : IsSelfAdjoint M
  · rw [groupSpectralProj, ← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_; by_cases hx : x ∈ Metric.ball lam δ <;> simp [hx]
  · simp [groupSpectralProj, cfc_apply_of_not_predicate M hM]
/-- When `δ > 0` isolates `lam` in `eigenvalueFinset M`, `groupSpectralProj M lam δ = E_lam`. -/
theorem groupSpectralProj_eq_spectralProj {M : Matrix n n ℝ} (hM : M.IsHermitian) {lam δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ μ ∈ eigenvalueFinset M, μ ≠ lam → δ ≤ |μ - lam|) :
    groupSpectralProj M lam δ = spectralProj M lam := by
  have : IsSelfAdjoint M := Matrix.isHermitian_iff_isSelfAdjoint.mp hM
  rw [groupSpectralProj, spectralProj_def]; refine cfc_congr fun x hx ↦ ?_
  by_cases hxl : x = lam
  · subst hxl; simp [Metric.mem_ball_self hδ]
  · simp [Metric.mem_ball, Real.dist_eq, not_lt.mpr (hgap x (mem_eigenvalueFinset_iff.mpr hx) hxl),
      hxl]
private def spectralBump (lam δ x : ℝ) : ℝ :=
  Real.smoothTransition ((2 / δ) * (δ - (x - lam))) *
    Real.smoothTransition ((2 / δ) * (δ + (x - lam)))
private lemma contDiff_spectralBump (lam δ : ℝ) : ContDiff ℝ 1 (spectralBump lam δ) := by
  unfold spectralBump; fun_prop
private lemma spectralBump_eq_one {lam δ x : ℝ} (hδ : 0 < δ) (hx : |x - lam| ≤ δ / 2) :
    spectralBump lam δ x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have ha : 1 ≤ (2 / δ) * (δ - (x - lam)) := by rw [div_mul_eq_mul_div, one_le_div hδ]; linarith
  have hb : 1 ≤ (2 / δ) * (δ + (x - lam)) := by rw [div_mul_eq_mul_div, one_le_div hδ]; linarith
  simp [spectralBump, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb]
private lemma spectralBump_eq_zero {lam δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x - lam|) :
    spectralBump lam δ x = 0 := by
  unfold spectralBump; rcases le_abs.mp hx with h1 | h2
  · simp [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (by linarith) : (2 / δ) * (δ - (x - lam)) ≤ 0)]
  · simp [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (by linarith) : (2 / δ) * (δ + (x - lam)) ≤ 0)]
private lemma deriv_spectralBump_self {lam δ : ℝ} (hδ : 0 < δ) :
    deriv (spectralBump lam δ) lam = 0 := by
  have hev : spectralBump lam δ =ᶠ[𝓝 lam] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds lam (half_pos hδ)] with x hx
    exact spectralBump_eq_one hδ (Metric.mem_ball.mp hx).le
  rw [hev.deriv_eq, deriv_const]
private lemma deriv_spectralBump_of_gt {lam δ μ : ℝ} (hδ : 0 < δ) (hμ : 2 * δ < |μ - lam|) :
    deriv (spectralBump lam δ) μ = 0 := by
  have hev : spectralBump lam δ =ᶠ[𝓝 μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds μ hδ] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have htri := (abs_sub_le μ x lam).trans_eq (by rw [abs_sub_comm μ x])
    exact spectralBump_eq_zero hδ (by linarith)
  rw [hev.deriv_eq, deriv_const]
private lemma cfc_spectralBump_eventuallyEq {M : ℝ → Matrix n n ℝ} {M₁ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (hM_herm : ∀ t, (M t).IsHermitian) (hM_deriv : HasDerivAt M M₁ t₀)
    (hδ : 0 < δ) (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    (fun t ↦ cfc (spectralBump lam δ) (M t)) =ᶠ[𝓝 t₀]
      (fun t ↦ groupSpectralProj (M t) lam δ) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ ↦ Matrix.ext fun i ↦ hn.elim i
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℝ := δ / (2 * Fintype.card n)
  have hcont : ∀ᶠ t in 𝓝 t₀, ∀ p : n × n, ‖M t p.1 p.2 - M t₀ p.1 p.2‖ ≤ ε :=
    Filter.eventually_all.mpr fun ⟨i, j⟩ ↦ by
      filter_upwards [Metric.tendsto_nhds.mp
        (hasDerivAt_matrix_iff.mp hM_deriv i j).continuousAt ε (by positivity)] with t ht
      exact (Real.dist_eq _ _ ▸ ht).le
  filter_upwards [hcont] with t ht
  have : IsSelfAdjoint (M t) := Matrix.isHermitian_iff_isSelfAdjoint.mp (hM_herm t)
  rw [groupSpectralProj]; refine cfc_congr fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := (hM_herm t).spectrum_real_eq_range_eigenvalues ▸ hx
  let k : Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i
  have heig_t : (hM_herm t).eigenvalues i = (hM_herm t).eigenvalues₀ k := by
    simpa [k] using (hM_herm t).eigenvalues_apply_equivOfCardEq k
  have heig_0 : (hM_herm t₀).eigenvalues i = (hM_herm t₀).eigenvalues₀ k := by
    simpa [k] using (hM_herm t₀).eigenvalues_apply_equivOfCardEq k
  have hweyl : |(hM_herm t).eigenvalues i - (hM_herm t₀).eigenvalues i| ≤ δ / 2 := by
    rw [heig_t, heig_0]; exact ((hM_herm t).abs_eigenvalues₀_sub_le_of_entry_le (hM_herm t₀)
      (fun a b ↦ ht (a, b)) k).trans_eq (by dsimp [ε]; field_simp)
  set μ := (hM_herm t₀).eigenvalues i
  have hμ_mem : μ ∈ eigenvalueFinset (M t₀) :=
    mem_eigenvalueFinset_iff.mpr ((hM_herm t₀).eigenvalues_mem_spectrum_real i)
  by_cases hμl : μ = lam
  · subst hμl; simp [spectralBump_eq_one hδ hweyl, Metric.mem_ball, Real.dist_eq,
      show |(hM_herm t).eigenvalues i - μ| < δ by linarith]
  · have htri := (abs_sub_le μ ((hM_herm t).eigenvalues i) lam).trans_eq (by rw [abs_sub_comm μ])
    have hfar : δ < |(hM_herm t).eigenvalues i - lam| := by linarith [hgap μ hμ_mem hμl]
    simp [spectralBump_eq_zero hδ hfar.le, Metric.mem_ball, Real.dist_eq, not_lt.mpr hfar.le]
private lemma daleckiiKrein_spectralBump_eq {M₀ M₁ : Matrix n n ℝ} (h₀ : M₀.IsHermitian)
    (h₁ : M₁.IsHermitian) {lam δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset M₀, μ ≠ lam → 2 * δ < |μ - lam|) :
    Matrix.daleckiiKreinCLM (spectralBump lam δ)
      ⟨M₀, Matrix.isHermitian_iff_isSelfAdjoint.mp h₀⟩
      ⟨M₁, Matrix.isHermitian_iff_isSelfAdjoint.mp h₁⟩ =
    -spectralProj M₀ lam * M₁ * reducedResolvent M₀ lam -
      reducedResolvent M₀ lam * M₁ * spectralProj M₀ lam := by
  let U : Matrix n n ℝ := h₀.eigenvectorUnitary
  let dE : n → ℝ := fun i ↦ if h₀.eigenvalues i = lam then 1 else 0
  let dS : n → ℝ := fun i ↦ if h₀.eigenvalues i = lam then 0 else (h₀.eigenvalues i - lam)⁻¹
  have hE : spectralProj M₀ lam = U * Matrix.diagonal dE * Uᴴ := by
    rw [spectralProj_def, h₀.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    refine congrArg₂ _ (congrArg₂ _ rfl (congrArg Matrix.diagonal (funext fun i ↦ ?_))) rfl
    by_cases hi : h₀.eigenvalues i = lam <;> simp [dE, hi]
  have hS : reducedResolvent M₀ lam = U * Matrix.diagonal dS * Uᴴ := by
    rw [reducedResolvent, h₀.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    exact congrArg₂ _ (congrArg₂ _ rfl (congrArg Matrix.diagonal rfl)) rfl
  set B : Matrix n n ℝ := Uᴴ * M₁ * U
  have hRHS : -spectralProj M₀ lam * M₁ * reducedResolvent M₀ lam -
      reducedResolvent M₀ lam * M₁ * spectralProj M₀ lam =
      U * (-(Matrix.diagonal dE * B * Matrix.diagonal dS) -
        Matrix.diagonal dS * B * Matrix.diagonal dE) * Uᴴ := by
    rw [hE, hS]
    simp only [B, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hRHS, Matrix.daleckiiKreinCLM_apply]
  change U * ((Matrix.dividedDiffMatrix (spectralBump lam δ) M₀ h₀).map (algebraMap ℝ ℝ) ⊙ B) *
      Uᴴ = U * (-(Matrix.diagonal dE * B * Matrix.diagonal dS) -
        Matrix.diagonal dS * B * Matrix.diagonal dE) * Uᴴ
  congr 2; ext i j
  simp only [Matrix.hadamard_apply, Matrix.map_apply, Matrix.dividedDiffMatrix_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hmem (k : n) : h₀.eigenvalues k ∈ eigenvalueFinset M₀ :=
    mem_eigenvalueFinset_iff.mpr (h₀.eigenvalues_mem_spectrum_real k)
  have hf_lam : spectralBump lam δ lam = 1 :=
    spectralBump_eq_one hδ (by simp only [sub_self, abs_zero]; positivity)
  by_cases hi : h₀.eigenvalues i = lam <;> by_cases hj : h₀.eigenvalues j = lam
  · rw [hi, hj, dslope_same, deriv_spectralBump_self hδ]; simp [dE, dS, hi, hj]
  · rw [hi, dslope_of_ne _ hj, slope_def_field,
      spectralBump_eq_zero hδ (by linarith [hgap _ (hmem j) hj]), hf_lam]
    simp only [dE, dS, hi, hj, ↓reduceIte, zero_sub, neg_div, one_div, one_mul, zero_mul, sub_zero]
    ring
  · rw [hj, dslope_of_ne _ (Ne.symm hi), slope_def_field, hf_lam,
      spectralBump_eq_zero hδ (by linarith [hgap _ (hmem i) hi]), sub_zero, one_div,
      ← neg_sub (h₀.eigenvalues i) lam, inv_neg]
    simp only [dE, dS, hi, hj, ↓reduceIte, zero_mul, mul_one, neg_zero, zero_sub]; ring
  · rcases eq_or_ne (h₀.eigenvalues j) (h₀.eigenvalues i) with heq | hne
    · rw [heq, dslope_same, deriv_spectralBump_of_gt hδ (hgap _ (hmem i) hi)]; simp [dE, dS, hi, hj]
    · rw [dslope_of_ne _ hne, slope_def_field,
        spectralBump_eq_zero hδ (by linarith [hgap _ (hmem j) hj]),
        spectralBump_eq_zero hδ (by linarith [hgap _ (hmem i) hi])]; simp [dE, dS, hi, hj]
/-- Lemma B.7 (`lemma:kato-eigenprojection-coeff`): **Kato First-Order Eigenprojection Drift**
$\dot{E}(t_0) = -E_\lambda M_1 S_\lambda - S_\lambda M_1 E_\lambda$. -/
theorem hasDerivAt_groupSpectralProj {M : ℝ → Matrix n n ℝ} {M₁ : Matrix n n ℝ} {t₀ lam δ : ℝ}
    (hM_herm : ∀ t, (M t).IsHermitian) (hM_deriv : HasDerivAt M M₁ t₀) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    HasDerivAt (fun t ↦ groupSpectralProj (M t) lam δ)
      (-spectralProj (M t₀) lam * M₁ * reducedResolvent (M t₀) lam -
        reducedResolvent (M t₀) lam * M₁ * spectralProj (M t₀) lam) t₀ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hM₁_herm : M₁.IsHermitian := by
    change M₁ᵀ = M₁; ext i j
    have heq : (fun t ↦ M t j i) = (fun t ↦ M t i j) := funext fun t ↦ by
      have ht : (M t)ᵀ = M t := hM_herm t; exact congrFun (congrFun ht i) j
    exact (hasDerivAt_matrix_iff.mp hM_deriv j i).unique
      (heq ▸ hasDerivAt_matrix_iff.mp hM_deriv i j)
  let M_sa : ℝ → selfAdjoint (Matrix n n ℝ) :=
    fun t ↦ ⟨M t, Matrix.isHermitian_iff_isSelfAdjoint.mp (hM_herm t)⟩
  let M₁_sa : selfAdjoint (Matrix n n ℝ) := ⟨M₁, Matrix.isHermitian_iff_isSelfAdjoint.mp hM₁_herm⟩
  have hM_sa_deriv : HasDerivAt M_sa M₁_sa t₀ := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]
    exact hasDerivAt_iff_tendsto_slope.mp hM_deriv
  have hchain := (Matrix.hasFDerivAt_spectralFun (contDiff_spectralBump lam δ)
    (M_sa t₀)).comp_hasDerivAt t₀ hM_sa_deriv
  rw [daleckiiKrein_spectralBump_eq (hM_herm t₀) hM₁_herm hδ hgap] at hchain
  exact hchain.congr_of_eventuallyEq ((cfc_spectralBump_eventuallyEq hM_herm hM_deriv hδ hgap).mono
    fun t ht ↦ ht.symm.trans (Matrix.spectralFun_def (spectralBump lam δ) (M_sa t)).symm)
end EigenprojectionDrift

/-! ### First-Order Drift of Gram Eigenvalues (Lemma B.8) -/

section EigenvalueDrift
open scoped InnerProductSpace
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Trace of `spectralProj A lam` equals $\dim \mathrm{range}(E_\lambda)$. -/
theorem trace_spectralProj_eq_finrank (A : Matrix n n ℝ) (lam : ℝ) :
    (spectralProj A lam).trace =
      (Module.finrank ℝ (LinearMap.range (spectralProj A lam).toEuclideanLin) : ℝ) := by
  have hidem : IsIdempotentElem (spectralProj A lam).toEuclideanLin := LinearMap.ext fun x ↦ by
    change (spectralProj A lam).toEuclideanLin ((spectralProj A lam).toEuclideanLin x) = _
    rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ n) (spectralProj A lam).toEuclideanLin =
      (spectralProj A lam).trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [← htr]; exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace
/-- Positivity $\dim \mathrm{range}(E_\lambda) > 0$ for $\lambda \in \mathcal{E}(A)$. -/
theorem finrank_range_spectralProj_pos {A : Matrix n n ℝ} (hA : A.IsHermitian) {lam : ℝ}
    (hlam : lam ∈ eigenvalueFinset A) :
    0 < Module.finrank ℝ (LinearMap.range (spectralProj A lam).toEuclideanLin) := by
  refine Nat.pos_of_ne_zero fun hzero ↦ (spectralProj_ne_zero_iff hA).mpr hlam ?_
  have hbot := Submodule.finrank_eq_zero.mp hzero
  exact Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ by
    have hx : (spectralProj A lam).toEuclideanLin x ∈
        LinearMap.range (spectralProj A lam).toEuclideanLin := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx; simpa using hx)
/-- Positivity $\mathrm{tr}(E_\lambda) > 0$ for $\lambda \in \mathrm{eigenvalueFinset}(A)$. -/
theorem trace_spectralProj_pos {A : Matrix n n ℝ} (hA : A.IsHermitian) {lam : ℝ}
    (hlam : lam ∈ eigenvalueFinset A) : 0 < (spectralProj A lam).trace :=
  trace_spectralProj_eq_finrank A lam ▸ Nat.cast_pos.mpr (finrank_range_spectralProj_pos hA hlam)
/-- The bifurcating weighted-mean eigenvalue $\bar{\lambda}(t) = d^{-1} \mathrm{tr}(M(t) E(t))$. -/
def groupMeanEigenvalue (M : ℝ → Matrix n n ℝ) (t₀ lam δ t : ℝ) : ℝ :=
  ((spectralProj (M t₀) lam).trace)⁻¹ * (M t * groupSpectralProj (M t) lam δ).trace
lemma groupMeanEigenvalue_def (M : ℝ → Matrix n n ℝ) (t₀ lam δ t : ℝ) :
    groupMeanEigenvalue M t₀ lam δ t =
      ((spectralProj (M t₀) lam).trace)⁻¹ * (M t * groupSpectralProj (M t) lam δ).trace := rfl
/-- At snapshot `t₀`, `groupMeanEigenvalue M t₀ lam δ t₀ = lam`. -/
theorem groupMeanEigenvalue_self {M : ℝ → Matrix n n ℝ} {t₀ lam δ : ℝ}
    (hM₀ : (M t₀).IsHermitian) (hlam : lam ∈ eigenvalueFinset (M t₀)) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → δ ≤ |μ - lam|) :
    groupMeanEigenvalue M t₀ lam δ t₀ = lam := by
  have hd : (spectralProj (M t₀) lam).trace ≠ 0 := (trace_spectralProj_pos hM₀ hlam).ne'
  rw [groupMeanEigenvalue, groupSpectralProj_eq_spectralProj hM₀ hδ hgap,
    mul_spectralProj hM₀ lam, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_comm _ lam,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]
/-- Lemma B.8 (`lemma:kato-eigenvalue-coeff`): **Kato First-Order Eigenvalue Drift**
$\dot{\bar{\lambda}}(t_0) = d^{-1} \mathrm{tr}(M_1 E_\lambda)$. -/
theorem hasDerivAt_groupMeanEigenvalue {M : ℝ → Matrix n n ℝ} {M₁ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (hM_herm : ∀ t, (M t).IsHermitian) (hM_deriv : HasDerivAt M M₁ t₀)
    (hδ : 0 < δ) (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    HasDerivAt (groupMeanEigenvalue M t₀ lam δ)
      (((spectralProj (M t₀) lam).trace)⁻¹ * (M₁ * spectralProj (M t₀) lam).trace) t₀ := by
  have htr := (hasDerivAt_matrix_trace (hasDerivAt_matrix_mul hM_deriv
    (hasDerivAt_groupSpectralProj hM_herm hM_deriv hδ hgap))).const_mul
      ((spectralProj (M t₀) lam).trace)⁻¹
  refine htr.congr_deriv ?_
  rw [groupSpectralProj_eq_spectralProj (hM_herm t₀) hδ fun μ hμ hne ↦ by linarith [hgap μ hμ hne]]
  set E₀ := spectralProj (M t₀) lam; set S₀ := reducedResolvent (M t₀) lam
  have hkill1 : (M t₀ * (E₀ * M₁ * S₀)).trace = 0 := by
    calc (M t₀ * (E₀ * M₁ * S₀)).trace = ((M t₀ * E₀) * M₁ * S₀).trace := by simp [Matrix.mul_assoc]
      _ = (S₀ * ((lam • E₀) * M₁)).trace := by
            dsimp only [E₀]; rw [mul_spectralProj (hM_herm t₀) lam, Matrix.trace_mul_comm _ S₀]
      _ = (lam • ((S₀ * E₀) * M₁)).trace := by
            rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
      _ = 0 := by rw [reducedResolvent_mul_spectralProj (hM_herm t₀), Matrix.zero_mul, smul_zero,
          Matrix.trace_zero]
  have hkill2 : (M t₀ * (S₀ * M₁ * E₀)).trace = 0 := by
    calc (M t₀ * (S₀ * M₁ * E₀)).trace = ((E₀ * M t₀) * S₀ * M₁).trace := by
            rw [← Matrix.mul_assoc (M t₀), Matrix.trace_mul_comm _ E₀]; simp [Matrix.mul_assoc]
      _ = (lam • (E₀ * S₀) * M₁).trace := by
            dsimp only [E₀]; rw [spectralProj_mul (hM_herm t₀) lam, Matrix.smul_mul]
      _ = 0 := by rw [spectralProj_mul_reducedResolvent (hM_herm t₀), smul_zero, Matrix.zero_mul,
          Matrix.trace_zero]
  congr 1; simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_neg, hkill1, hkill2]; ring
/-- Simple-eigenvalue Lemma B.8: $d^{-1}\mathrm{tr}(M_1 E_\lambda) = \langle u, M_1 u\rangle$. -/
theorem inv_trace_mul_trace_mul_spectralProj_eq_inner {A M₁ : Matrix n n ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {u : EuclideanSpace ℝ n} (hu_norm : ‖u‖ = 1) (hu_eig : A.toEuclideanLin u = lam • u)
    (hdim : Module.finrank ℝ (LinearMap.range (spectralProj A lam).toEuclideanLin) = 1) :
    ((spectralProj A lam).trace)⁻¹ * (M₁ * spectralProj A lam).trace =
      ⟪u, M₁.toEuclideanLin u⟫_ℝ := by
  set E := spectralProj A lam; set U := LinearMap.range E.toEuclideanLin
  have hu_mem : u ∈ U := (mem_range_spectralProj_iff hA lam u).mpr hu_eig
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hEu : E.toEuclideanLin u = u := by
    rcases hu_mem with ⟨v, rfl⟩; rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]
  have hspan : Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ n)) = U :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton hu_ne, hdim])
  have hE_sym : E.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj A lam)
  have hE_apply : ∀ x : EuclideanSpace ℝ n, E.toEuclideanLin x = ⟪u, x⟫_ℝ • u := fun x ↦ by
    have hxU : E.toEuclideanLin x ∈ Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ n)) := by
      rw [hspan]; exact ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxU
    have hc_eq : c = ⟪u, x⟫_ℝ := by
      calc c = c * ‖u‖ ^ 2 := by rw [hu_norm, one_pow, mul_one]
        _ = ⟪u, c • u⟫_ℝ := by rw [inner_smul_right, real_inner_self_eq_norm_sq]
        _ = ⟪u, x⟫_ℝ := by rw [hc, ← hE_sym u x, hEu]
    rw [← hc_eq, hc]
  have hE_entry : ∀ j i : n, E j i = u.ofLp j * u.ofLp i := fun j i ↦ by
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.inner_apply, Pi.single_apply,
      mul_comm] using congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp j)
        (hE_apply (EuclideanSpace.single i 1))
  rw [trace_spectralProj_eq_finrank, hdim, Nat.cast_one, inv_one, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hE_entry, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
theorem hasDerivAt_groupMeanEigenvalue_of_finrank_eq_one {M : ℝ → Matrix n n ℝ}
    {M₁ : Matrix n n ℝ} {t₀ lam δ : ℝ} {u : EuclideanSpace ℝ n}
    (hM_herm : ∀ t, (M t).IsHermitian) (hM_deriv : HasDerivAt M M₁ t₀)
    (hδ : 0 < δ) (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|)
    (hu_norm : ‖u‖ = 1) (hu_eig : (M t₀).toEuclideanLin u = lam • u)
    (hdim : Module.finrank ℝ (LinearMap.range (spectralProj (M t₀) lam).toEuclideanLin) = 1) :
    HasDerivAt (groupMeanEigenvalue M t₀ lam δ) ⟪u, M₁.toEuclideanLin u⟫_ℝ t₀ := by
  rw [← inv_trace_mul_trace_mul_spectralProj_eq_inner (hM_herm t₀) hu_norm hu_eig hdim]
  exact hasDerivAt_groupMeanEigenvalue hM_herm hM_deriv hδ hgap
end EigenvalueDrift

/-! ### Spectral Transport Along the Gram Flow (Corollaries 7, 8, and 9) -/

section GramFlowTransport
open scoped InnerProductSpace
variable {m n : Type*} [Fintype n] [DecidableEq n]
private lemma spectralProj_anticommutator_mul {M₀ Φ : Matrix n n ℝ} (h₀ : M₀.IsHermitian)
    (a b : ℝ) : spectralProj M₀ a * (M₀ * Φ + Φ * M₀) * spectralProj M₀ b =
      (a + b) • (spectralProj M₀ a * Φ * spectralProj M₀ b) := by
  calc spectralProj M₀ a * (M₀ * Φ + Φ * M₀) * spectralProj M₀ b
      = (spectralProj M₀ a * M₀) * Φ * spectralProj M₀ b +
          spectralProj M₀ a * Φ * (M₀ * spectralProj M₀ b) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (a + b) • (spectralProj M₀ a * Φ * spectralProj M₀ b) := by
        rw [spectralProj_mul h₀ a, mul_spectralProj h₀ b]
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← add_smul]
/-- **Corollary 7 (Projector Dynamics)**: along $\dot{M}(t_0) = -(M(t_0)\Phi + \Phi M(t_0))$,
$\dot{E}_\lambda = \sum_{\mu \neq \lambda} \frac{\lambda + \mu}{\mu - \lambda}
(E_\lambda \Phi E_\mu + E_\mu \Phi E_\lambda)$. -/
theorem hasDerivAt_groupSpectralProj_gramFlow {M : ℝ → Matrix n n ℝ} {Φ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (hM_herm : ∀ t, (M t).IsHermitian)
    (hM_deriv : HasDerivAt M (-(M t₀ * Φ + Φ * M t₀)) t₀) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    HasDerivAt (fun t ↦ groupSpectralProj (M t) lam δ)
      (∑ μ ∈ (eigenvalueFinset (M t₀)).erase lam, ((lam + μ) / (μ - lam)) •
        (spectralProj (M t₀) lam * Φ * spectralProj (M t₀) μ +
          spectralProj (M t₀) μ * Φ * spectralProj (M t₀) lam)) t₀ := by
  have h₀ := hM_herm t₀; set M₀ := M t₀
  have h1 : -spectralProj M₀ lam * -(M₀ * Φ + Φ * M₀) * reducedResolvent M₀ lam =
      ∑ μ ∈ (eigenvalueFinset M₀).erase lam,
        ((lam + μ) / (μ - lam)) • (spectralProj M₀ lam * Φ * spectralProj M₀ μ) := by
    rw [reducedResolvent_eq_sum h₀ lam, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.mul_smul, spectralProj_anticommutator_mul h₀, smul_smul, div_eq_inv_mul]
  have h2 : reducedResolvent M₀ lam * -(M₀ * Φ + Φ * M₀) * spectralProj M₀ lam =
      -(∑ μ ∈ (eigenvalueFinset M₀).erase lam,
        ((lam + μ) / (μ - lam)) • (spectralProj M₀ μ * Φ * spectralProj M₀ lam)) := by
    rw [reducedResolvent_eq_sum h₀ lam, Matrix.mul_neg, Matrix.neg_mul, sum_mul_matrix,
      sum_mul_matrix]; congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, spectralProj_anticommutator_mul h₀, add_comm μ lam,
      smul_smul, div_eq_inv_mul]
  have heq : -spectralProj M₀ lam * -(M₀ * Φ + Φ * M₀) * reducedResolvent M₀ lam -
      reducedResolvent M₀ lam * -(M₀ * Φ + Φ * M₀) * spectralProj M₀ lam =
      ∑ μ ∈ (eigenvalueFinset M₀).erase lam, ((lam + μ) / (μ - lam)) •
        (spectralProj M₀ lam * Φ * spectralProj M₀ μ +
          spectralProj M₀ μ * Φ * spectralProj M₀ lam) := by
    rw [h1, h2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_add _ _ _).symm
  exact heq ▸ hasDerivAt_groupSpectralProj hM_herm hM_deriv hδ hgap
/-- **Corollary 8 (Eigenvalue Drift)**: along $\dot{M}(t_0) = -(M(t_0)\Phi + \Phi M(t_0))$,
$\dot{\bar{\lambda}} = -2\lambda\,\mathrm{tr}(E_\lambda \Phi E_\lambda) / \dim(E_\lambda)$. -/
theorem hasDerivAt_groupMeanEigenvalue_gramFlow {M : ℝ → Matrix n n ℝ} {Φ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (hM_herm : ∀ t, (M t).IsHermitian)
    (hM_deriv : HasDerivAt M (-(M t₀ * Φ + Φ * M t₀)) t₀) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    HasDerivAt (groupMeanEigenvalue M t₀ lam δ)
      (-2 * lam * (spectralProj (M t₀) lam * Φ * spectralProj (M t₀) lam).trace /
        (Module.finrank ℝ (LinearMap.range (spectralProj (M t₀) lam).toEuclideanLin) : ℝ)) t₀ := by
  refine (hasDerivAt_groupMeanEigenvalue hM_herm hM_deriv hδ hgap).congr_deriv ?_
  have h₀ := hM_herm t₀; set M₀ := M t₀; set E := spectralProj M₀ lam
  have htr : ((M₀ * Φ + Φ * M₀) * E).trace = 2 * lam * (E * Φ * E).trace := by
    calc ((M₀ * Φ + Φ * M₀) * E).trace = ((M₀ * Φ + Φ * M₀) * (E * E)).trace := by
            dsimp only [E]; rw [spectralProj_mul_self]
      _ = (E * (M₀ * Φ + Φ * M₀) * E).trace := by
            rw [← Matrix.mul_assoc _ E E, Matrix.trace_mul_comm _ E, Matrix.mul_assoc]
      _ = 2 * lam * (E * Φ * E).trace := by
            dsimp only [E]; rw [spectralProj_anticommutator_mul h₀, Matrix.trace_smul, smul_eq_mul]
            ring
  rw [trace_spectralProj_eq_finrank, Matrix.neg_mul, Matrix.trace_neg, htr]; ring
/-- Static per-coordinate spectral mass $q_{i, \lambda} = (E_\lambda)_{ii}$. -/
def spectralMass (M : Matrix n n ℝ) (i : n) (lam : ℝ) : ℝ := spectralProj M lam i i
lemma spectralMass_def (M : Matrix n n ℝ) (i : n) (lam : ℝ) :
    spectralMass M i lam = spectralProj M lam i i := rfl
/-- Trajectory per-coordinate spectral mass $q_{i, \lambda}(t) = (E_{\lambda, \delta}(t))_{ii}$. -/
def groupSpectralMass (M : ℝ → Matrix n n ℝ) (lam δ : ℝ) (i : n) (t : ℝ) : ℝ :=
  groupSpectralProj (M t) lam δ i i
lemma groupSpectralMass_def (M : ℝ → Matrix n n ℝ) (lam δ : ℝ) (i : n) (t : ℝ) :
    groupSpectralMass M lam δ i t = groupSpectralProj (M t) lam δ i i := rfl
theorem groupSpectralMass_eq_spectralMass {M : ℝ → Matrix n n ℝ} {t₀ lam δ : ℝ} (i : n)
    (hM₀ : (M t₀).IsHermitian) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → δ ≤ |μ - lam|) :
    groupSpectralMass M lam δ i t₀ = spectralMass (M t₀) i lam := by
  rw [groupSpectralMass, groupSpectralProj_eq_spectralProj hM₀ hδ hgap, spectralMass]
/-- **Corollary 9**: static identity $q_{i,\lambda} = \lambda^{-1} p_{i,\lambda} M_{ii}$. -/
theorem spectralMass_eq_inv_mul_spectralWeight_mul_diag [Fintype m] [DecidableEq m]
    (W : Matrix m n ℝ) (i : n) {lam : ℝ} (hlam : 0 < lam) (hW : Matrix.frameCol W i ≠ 0) :
    spectralMass (gramMatrix W) i lam = lam⁻¹ * spectralWeight W i lam * gramMatrix W i i := by
  have hnorm_ne : ‖Matrix.frameCol W i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
  rw [spectralWeight_def, gramMatrix_diag_eq_norm_sq, mul_assoc, div_mul_cancel₀ _ hnorm_ne]
  let ei : EuclideanSpace ℝ n := EuclideanSpace.single i 1
  have hcol : Matrix.frameCol W i = W.toEuclideanLin ei := by
    ext a; simp [ei, Matrix.frameCol_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  have hinter : (inducedFrameProj W lam).toEuclideanLin (Matrix.frameCol W i) =
      W.toEuclideanLin ((spectralProj (gramMatrix W) lam).toEuclideanLin ei) := by
    rw [hcol, ← toEuclideanLin_mul_apply, inducedFrameProj_mul_eq W hlam.ne',
      toEuclideanLin_mul_apply]
  have hadj : ∀ x : EuclideanSpace ℝ n,
      ‖W.toEuclideanLin x‖ ^ 2 = ⟪x, (gramMatrix W).toEuclideanLin x⟫_ℝ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply, ← gramMatrix_def]
  have hE_sym : (spectralProj (gramMatrix W) lam).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj (gramMatrix W) lam)
  have hsq : ‖(inducedFrameProj W lam).toEuclideanLin (Matrix.frameCol W i)‖ ^ 2 =
      lam * spectralMass (gramMatrix W) i lam := by
    rw [hinter, hadj, ← toEuclideanLin_mul_apply, mul_spectralProj (isHermitian_gramMatrix W) lam,
      map_smul, LinearMap.smul_apply, inner_smul_right, hE_sym, ← toEuclideanLin_mul_apply,
      spectralProj_mul_self]
    simp [ei, spectralMass, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.inner_apply,
      Pi.single_apply]
  rw [hsq, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
/-- **Corollary 9 (Repaired Spectral Mass Transport ODE)**: along $\dot{M} = -\{M, \Phi\}$,
$\dot{q}_{i, \lambda} = \sum_{\mu \neq \lambda} 2 \frac{\lambda + \mu}{\mu - \lambda}
(E_\lambda \Phi E_\mu)_{ii}$. -/
theorem hasDerivAt_spectralMass_gramFlow {M : ℝ → Matrix n n ℝ} {Φ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (i : n) (hM_herm : ∀ t, (M t).IsHermitian) (hΦ : Φ.IsSymm)
    (hM_deriv : HasDerivAt M (-(M t₀ * Φ + Φ * M t₀)) t₀) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|) :
    HasDerivAt (groupSpectralMass M lam δ i)
      (∑ μ ∈ (eigenvalueFinset (M t₀)).erase lam, 2 * ((lam + μ) / (μ - lam)) *
        (spectralProj (M t₀) lam * Φ * spectralProj (M t₀) μ) i i) t₀ := by
  refine (hasDerivAt_matrix_iff.mp
    (hasDerivAt_groupSpectralProj_gramFlow hM_herm hM_deriv hδ hgap) i i).congr_deriv ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hΦt : Φᵀ = Φ := hΦ
  have ht : (spectralProj (M t₀) μ * Φ * spectralProj (M t₀) lam)ᵀ =
      spectralProj (M t₀) lam * Φ * spectralProj (M t₀) μ := by
    simp only [Matrix.transpose_mul, transpose_spectralProj, hΦt, Matrix.mul_assoc]
  have hsym_diag : (spectralProj (M t₀) μ * Φ * spectralProj (M t₀) lam) i i =
      (spectralProj (M t₀) lam * Φ * spectralProj (M t₀) μ) i i := by rw [← ht]; rfl
  rw [hsym_diag]; ring
end GramFlowTransport

/-! ### Counterexample to the Denominator Sign in Corollary 9 -/

section ErratumCounterexample
private def erratumW0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt 3 + 1) / 2, (Real.sqrt 3 - 1) / 2; (Real.sqrt 3 - 1) / 2, (Real.sqrt 3 + 1) / 2]
private def erratumM0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private def erratumPhi : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 0]
private lemma hasDerivAt_sub_smul {m n : Type*} (A B : Matrix m n ℝ) :
    HasDerivAt (fun t : ℝ ↦ A - t • B) (-B) 0 := by
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  have h0 : (fun p : ℝ × ℝ ↦ (A - p.1 • B) - (A - p.2 • B) -
      ContinuousLinearMap.toSpanSingleton ℝ (-B) (p.1 - p.2)) = 0 := by
    ext p i j; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
  rw [h0]; exact Asymptotics.IsLittleOTVS.zero _ _
private lemma gramMatrix_erratumW0 : gramMatrix erratumW0 = erratumM0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [gramMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [erratumW0, erratumM0, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hsq / 2
private lemma spectralProj_erratumM0 : eigenvalueFinset erratumM0 = {3, 1} ∧
    spectralProj erratumM0 3 = !![(1 : ℝ) / 2, 1 / 2; 1 / 2, 1 / 2] ∧
    spectralProj erratumM0 1 = !![(1 : ℝ) / 2, -(1 / 2); -(1 / 2), 1 / 2] := by
  set E₃ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ) / 2, 1 / 2; 1 / 2, 1 / 2]
  set E₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ) / 2, -(1 / 2); -(1 / 2), 1 / 2]
  have hM₀ : erratumM0.IsHermitian := by
    change erratumM0ᵀ = erratumM0; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsum_id : E₃ + E₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₃, E₁]
  have hME₃ : erratumM0 * E₃ = (3 : ℝ) • E₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [erratumM0, E₃, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hME₁ : erratumM0 * E₁ = (1 : ℝ) • E₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [erratumM0, E₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hkill (E : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (hME : erratumM0 * E = c • E) (μ : ℝ)
      (hμ : μ ≠ c) : spectralProj erratumM0 μ * E = 0 := by
    have hsub : (μ - c) • (spectralProj erratumM0 μ * E) = 0 := by
      rw [sub_smul, ← Matrix.smul_mul, ← spectralProj_mul hM₀ μ, Matrix.mul_assoc, hME,
        Matrix.mul_smul, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ)
  have hsub_fin : eigenvalueFinset erratumM0 ⊆ ({3, 1} : Finset ℝ) := fun μ hμ ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact (spectralProj_ne_zero_iff hM₀).mpr hμ (by
      rw [← Matrix.mul_one (spectralProj erratumM0 μ), ← hsum_id, Matrix.mul_add,
        hkill E₃ 3 hME₃ μ hnot.1, hkill E₁ 1 hME₁ μ hnot.2, add_zero])
  have hsum31 : spectralProj erratumM0 3 + spectralProj erratumM0 1 = 1 := by
    have hs := Finset.sum_subset hsub_fin
      (fun μ _ hnot ↦ spectralProj_eq_zero_of_notMem (A := erratumM0) hnot)
    rw [sum_spectralProj hM₀, Finset.sum_pair (by norm_num : (3 : ℝ) ≠ 1)] at hs; exact hs.symm
  have hP₃ : spectralProj erratumM0 3 = E₃ := by
    calc spectralProj erratumM0 3 = spectralProj erratumM0 3 * (E₃ + E₁) := by
            rw [hsum_id, Matrix.mul_one]
      _ = (spectralProj erratumM0 3 + spectralProj erratumM0 1) * E₃ := by
            rw [Matrix.mul_add, hkill E₁ 1 hME₁ 3 (by norm_num), Matrix.add_mul,
              hkill E₃ 3 hME₃ 1 (by norm_num)]
      _ = E₃ := by rw [hsum31, Matrix.one_mul]
  have hP₁ : spectralProj erratumM0 1 = E₁ := add_left_cancel ((hP₃ ▸ hsum31).trans hsum_id.symm)
  have hE₃_ne : E₃ ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [E₃] at h0
  have hE₁_ne : E₁ ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [E₁] at h0
  refine ⟨Finset.Subset.antisymm hsub_fin fun μ hμ ↦ ?_, hP₃, hP₁⟩
  rcases Finset.mem_insert.mp hμ with rfl | h1
  · exact (spectralProj_ne_zero_iff hM₀).mp (hP₃ ▸ hE₃_ne)
  · rw [Finset.mem_singleton.mp h1]; exact (spectralProj_ne_zero_iff hM₀).mp (hP₁ ▸ hE₁_ne)
/-- **Erratum 2 Counterexample (`arXiv:2602.02224v1`, Corollary 9)**: on the full-rank $2 \times 2$
weight matrix $W_0$ with $M_0 = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$ and ReLU autoencoder
gradient kernel $\Phi = \begin{bmatrix} 2 & 1 \\ 1 & 0 \end{bmatrix}$ at $x = (1, 0)$, $I = (1, 1)$,
$b = (0, 0)$, $\dot{q}_{0, 3}(0) = -2$, whereas denominator $\lambda_e - \lambda_f$ gives $+2$. -/
theorem corollary9_denominator_sign_counterexample :
    ∃ (W₀ Φ : Matrix (Fin 2) (Fin 2) ℝ) (x imp b : Fin 2 → ℝ),
      W₀ = !![(Real.sqrt 3 + 1) / 2, (Real.sqrt 3 - 1) / 2;
              (Real.sqrt 3 - 1) / 2, (Real.sqrt 3 + 1) / 2] ∧ gramMatrix W₀ = !![2, 1; 1, 2] ∧
      W₀.det ≠ 0 ∧ (∀ i, Matrix.frameCol W₀ i ≠ 0) ∧ x = ![1, 0] ∧ imp = ![1, 1] ∧ b = ![0, 0] ∧
      0 < (gramMatrix W₀ *ᵥ x + b) 0 ∧ 0 < (gramMatrix W₀ *ᵥ x + b) 1 ∧
      (let u := gramMatrix W₀ *ᵥ x + b
       let δ_err := fun i ↦ imp i * (x i - max (u i) 0) * if 0 < u i then 1 else 0
       Φ = !![2, 1; 1, 0] ∧ Φ = -Matrix.vecMulVec δ_err x - Matrix.vecMulVec x δ_err) ∧
      HasDerivAt (groupSpectralMass (fun t ↦ gramMatrix (W₀ - t • (W₀ * Φ))) 3 (1 / 2) 0) (-2) 0 ∧
      (∑ μ ∈ (eigenvalueFinset (gramMatrix W₀)).erase 3, 2 * ((3 + μ) / (3 - μ)) *
        (spectralProj (gramMatrix W₀) 3 * Φ * spectralProj (gramMatrix W₀) μ) 0 0) = 2 ∧
      ¬ HasDerivAt (groupSpectralMass (fun t ↦ gramMatrix (W₀ - t • (W₀ * Φ))) 3 (1 / 2) 0)
        (∑ μ ∈ (eigenvalueFinset (gramMatrix W₀)).erase 3, 2 * ((3 + μ) / (3 - μ)) *
          (spectralProj (gramMatrix W₀) 3 * Φ * spectralProj (gramMatrix W₀) μ) 0 0) 0 := by
  refine ⟨erratumW0, erratumPhi, ![1, 0], ![1, 1], ![0, 0], rfl, gramMatrix_erratumW0, ?_⟩
  obtain ⟨heig, hE₃, hE₁⟩ := spectralProj_erratumM0
  have hdet : erratumW0.det ≠ 0 := by
    have hd : erratumW0.det = Real.sqrt 3 := by rw [Matrix.det_fin_two]; dsimp [erratumW0]; ring
    rw [hd]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcol : ∀ i, Matrix.frameCol erratumW0 i ≠ 0 := fun i h0 ↦ by
    have hdiag := gramMatrix_diag_eq_norm_sq erratumW0 i
    rw [gramMatrix_erratumW0, h0, norm_zero, sq] at hdiag
    fin_cases i <;> norm_num [erratumM0] at hdiag
  have hu : gramMatrix erratumW0 *ᵥ ![1, 0] + ![0, 0] = ![2, 1] := by
    rw [gramMatrix_erratumW0]; ext i; fin_cases i <;> simp [erratumM0]
  have hΦ_ker : (let u := gramMatrix erratumW0 *ᵥ ![1, 0] + ![0, 0]
      let δ_err := fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℝ) i * ((![1, 0] : Fin 2 → ℝ) i -
        max (u i) 0) * if 0 < u i then 1 else 0
      erratumPhi = !![2, 1; 1, 0] ∧
        erratumPhi = -Matrix.vecMulVec δ_err ![1, 0] - Matrix.vecMulVec ![1, 0] δ_err) := by
    refine ⟨rfl, ?_⟩; ext i j; change erratumPhi i j = -(_ * _) - _ * _
    rw [hu]; fin_cases i <;> fin_cases j <;> norm_num [erratumPhi]
  have hΦ_sym : erratumPhi.IsSymm := by
    change erratumPhiᵀ = erratumPhi; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcurve_0 : erratumW0 - (0 : ℝ) • (erratumW0 * erratumPhi) = erratumW0 := by simp
  have hW : HasDerivAt (fun t : ℝ ↦ erratumW0 - t • (erratumW0 * erratumPhi))
      (-((erratumW0 - (0 : ℝ) • (erratumW0 * erratumPhi)) * erratumPhi)) 0 := by
    rw [hcurve_0]; exact hasDerivAt_sub_smul erratumW0 (erratumW0 * erratumPhi)
  have hM_deriv := hasDerivAt_gramMatrix_of_mul_symm hΦ_sym hW
  have herase : (eigenvalueFinset erratumM0).erase 3 = {1} := by
    rw [heig]; exact Finset.erase_insert (by norm_num : (3 : ℝ) ∉ ({1} : Finset ℝ))
  have hentry00 : (spectralProj erratumM0 3 * erratumPhi * spectralProj erratumM0 1) 0 0 =
      1 / 2 := by
    rw [hE₃, hE₁]; simp [erratumPhi, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hgap : ∀ μ ∈ eigenvalueFinset (gramMatrix (erratumW0 - (0 : ℝ) • (erratumW0 * erratumPhi))),
      μ ≠ 3 → 2 * (1 / 2 : ℝ) < |μ - 3| := by
    rw [hcurve_0, gramMatrix_erratumW0, heig]; intro μ hμ hne
    rcases Finset.mem_insert.mp hμ with rfl | h1
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp h1]; norm_num
  have htrue : HasDerivAt (groupSpectralMass
      (fun t ↦ gramMatrix (erratumW0 - t • (erratumW0 * erratumPhi))) 3 (1 / 2) 0) (-2) 0 := by
    refine (hasDerivAt_spectralMass_gramFlow 0 (fun _ ↦ isHermitian_gramMatrix _) hΦ_sym
      hM_deriv (by norm_num) hgap).congr_deriv ?_
    rw [hcurve_0, gramMatrix_erratumW0, herase, Finset.sum_singleton, hentry00]; norm_num
  have hwrong : (∑ μ ∈ (eigenvalueFinset (gramMatrix erratumW0)).erase 3, 2 * ((3 + μ) / (3 - μ)) *
      (spectralProj (gramMatrix erratumW0) 3 * erratumPhi * spectralProj (gramMatrix erratumW0) μ)
        0 0) = 2 := by
    rw [gramMatrix_erratumW0, herase, Finset.sum_singleton, hentry00]; norm_num
  refine ⟨hdet, hcol, rfl, rfl, rfl, by rw [hu]; norm_num, by rw [hu]; norm_num, hΦ_ker,
    htrue, hwrong, ?_⟩
  rw [hwrong]; exact fun hfalse ↦ by linarith [htrue.unique hfalse]
end ErratumCounterexample

end Papers.arxiv_2602_02224
