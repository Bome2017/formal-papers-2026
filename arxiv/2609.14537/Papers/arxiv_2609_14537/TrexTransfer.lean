module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2609_14537.ConditionNumber
public import Papers.arxiv_2609_14537.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Duhamel Bound and High-Fidelity Pendant Transfer (`thm:trex`)

Formalizes Theorem 5 (`thm:trex`, Kay and Tamon Theorem 4.1) from Addison Ballif, Christino Tamon,
and Gabriel Tucker, *Controlling quantum state transfer in rooted products* (`arXiv:2609.14537v1`):
- Purely algebraic spectral Duhamel inequality `duhamel_quantumWalk_le` for continuous-time quantum
  walks of Hermitian matrices.
- Explicit quantitative high-fidelity state transfer bound `trex_high_fidelity_state_transfer` (and
  its unnormalized form `trex_high_fidelity_state_transfer_of_det_ne_zero`) via second-order trial
  eigenvectors for `pendantExtensionMatrix A₀ y_a y_b δ`.
- Fixed-graph asymptotic `1 - O(δ)` form `trex_high_fidelity_state_transfer_asymptotic`.
- Concrete non-vacuity witness `trex_hypotheses_inhabited` on `SimpleGraph.pathGraph 2`.

All proofs use standard Lean axioms only inside `namespace Papers.arxiv_2609_14537`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_14537

/-! ### 1. Euclidean Vector Norm and Spectral Duhamel Bound -/

section SpectralDuhamel

variable {ι : Type*} [Fintype ι]

/-- Euclidean `ℓ²` norm of a complex vector `v : ι → ℂ`. -/
noncomputable def vecNorm (v : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)

theorem vecNorm_def (v : ι → ℂ) : vecNorm v = Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) := by rfl

theorem vecNorm_eq_euclidean (v : ι → ℂ) : vecNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [vecNorm_def, EuclideanSpace.norm_eq]

theorem vecNorm_nonneg (v : ι → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

theorem vecNorm_sq (v : ι → ℂ) : vecNorm v ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem vecNorm_zero : vecNorm (0 : ι → ℂ) = 0 := by simp [vecNorm_def]

theorem vecNorm_smul (c : ℂ) (v : ι → ℂ) : vecNorm (c • v) = ‖c‖ * vecNorm v := by
  rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean, ← norm_smul]; rfl

theorem vecNorm_add_le (u v : ι → ℂ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean, vecNorm_eq_euclidean, WithLp.toLp_add]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem vecNorm_sub_le (u v : ι → ℂ) : vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean, vecNorm_eq_euclidean, WithLp.toLp_sub]
  exact norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem norm_apply_le_vecNorm (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ vecNorm v := by
  have hsq : ‖v i‖ ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq]
    exact Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), vecNorm_nonneg v]

private lemma vecNorm_single_one [DecidableEq ι] (y : ι) :
    vecNorm (Pi.single y (1 : ℂ)) = 1 := by
  rw [vecNorm_def, Finset.sum_eq_single y (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
    (fun h ↦ absurd (Finset.mem_univ y) h)]
  simp

private lemma vecNorm_sum_le (f : ι ⊕ Bool → ℂ) :
    vecNorm f ≤ vecNorm (f ∘ Sum.inl) + ‖f (Sum.inr false)‖ + ‖f (Sum.inr true)‖ := by
  have hsq : vecNorm f ^ 2 =
      vecNorm (f ∘ Sum.inl) ^ 2 + ‖f (Sum.inr false)‖ ^ 2 + ‖f (Sum.inr true)‖ ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Function.comp_apply]; ring
  nlinarith [vecNorm_nonneg f, vecNorm_nonneg (f ∘ Sum.inl),
    norm_nonneg (f (Sum.inr false)), norm_nonneg (f (Sum.inr true))]

private lemma star_dotProduct_self_eq_vecNorm_sq (v : ι → ℂ) :
    star v ⬝ᵥ v = ((vecNorm v ^ 2 : ℝ) : ℂ) := by
  rw [vecNorm_sq, dotProduct, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; norm_cast

private lemma norm_exp_neg_I_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma vecNorm_sq_sum_smul_spectralProj [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (f : ℝ → ℂ) (v : ι → ℂ) :
    vecNorm ((∑ μ ∈ spectrumFinset hH, f μ • spectralProj hH μ) *ᵥ v) ^ 2 =
      ∑ μ ∈ spectrumFinset hH, ‖f μ‖ ^ 2 * vecNorm (spectralProj hH μ *ᵥ v) ^ 2 := by
  set M : Matrix ι ι ℂ := ∑ μ ∈ spectrumFinset hH, f μ • spectralProj hH μ
  have hMmul :
      Mᴴ * M = ∑ μ ∈ spectrumFinset hH, ((‖f μ‖ ^ 2 : ℝ) : ℂ) • spectralProj hH μ := by
    have hMconj : Mᴴ = ∑ μ ∈ spectrumFinset hH, star (f μ) • spectralProj hH μ := by
      simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [(spectralProj_isHermitian hH μ).eq]
    rw [hMconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single μ (fun ν _ hne ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, spectralProj_mul_of_ne hH hne.symm, smul_zero,
        smul_zero]) (fun hnot ↦ absurd hμ hnot), Matrix.smul_mul, Matrix.mul_smul,
      spectralProj_mul_self, smul_smul, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hE (μ : ℝ) :
      star v ⬝ᵥ (spectralProj hH μ *ᵥ v) = ((vecNorm (spectralProj hH μ *ᵥ v) ^ 2 : ℝ) : ℂ) := by
    rw [← star_dotProduct_self_eq_vecNorm_sq, Matrix.star_mulVec,
      (spectralProj_isHermitian hH μ).eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      spectralProj_mul_self]
  apply Complex.ofReal_injective
  rw [← star_dotProduct_self_eq_vecNorm_sq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hMmul, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hE μ, Complex.ofReal_mul]

private lemma vecNorm_sum_smul_spectralProj_le [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ μ ∈ spectrumFinset hH, ‖f μ‖ ≤ M) (v : ι → ℂ) :
    vecNorm ((∑ μ ∈ spectrumFinset hH, f μ • spectralProj hH μ) *ᵥ v) ≤ M * vecNorm v := by
  have h1 : vecNorm v ^ 2 = ∑ μ ∈ spectrumFinset hH, vecNorm (spectralProj hH μ *ᵥ v) ^ 2 := by
    simpa [sum_spectralProj_eq_one] using vecNorm_sq_sum_smul_spectralProj hH (fun _ ↦ 1) v
  have hsq : vecNorm ((∑ μ ∈ spectrumFinset hH, f μ • spectralProj hH μ) *ᵥ v) ^ 2 ≤
      (M * vecNorm v) ^ 2 := by
    rw [vecNorm_sq_sum_smul_spectralProj hH, mul_pow, h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hf μ hμ, norm_nonneg (f μ)]
  nlinarith [vecNorm_nonneg ((∑ μ ∈ spectrumFinset hH, f μ • spectralProj hH μ) *ᵥ v),
    mul_nonneg hM (vecNorm_nonneg v)]

/-- Unitarity of `quantumWalk H τ` in Euclidean vector norm. -/
theorem vecNorm_quantumWalk_mulVec [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (τ : ℝ) (v : ι → ℂ) :
    vecNorm (quantumWalk H τ *ᵥ v) = vecNorm v := by
  have hle (t : ℝ) (w : ι → ℂ) : vecNorm (quantumWalk H t *ᵥ w) ≤ vecNorm w := by
    rw [quantumWalk_eq_sum_spectralProj hH t]
    have h := vecNorm_sum_smul_spectralProj_le hH zero_le_one
      (fun μ _ ↦ (norm_exp_neg_I_mul t μ).le) w
    rwa [one_mul] at h
  have hinv : quantumWalk H (-τ) *ᵥ (quantumWalk H τ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← quantumWalk_add, neg_add_cancel, quantumWalk_zero,
      Matrix.one_mulVec]
  exact le_antisymm (hle τ v) (by simpa [hinv] using hle (-τ) (quantumWalk H τ *ᵥ v))

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hre : (Complex.exp (Complex.I * (x : ℂ)) - 1).re = Real.cos x - 1 := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.exp (Complex.I * (x : ℂ)) - 1).im = Real.sin x := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hcos2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.cos_sq_add_sin_sq (x / 2)]
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq_abs]
    have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
        4 * Real.sin (x / 2) ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq x, hcos2]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    nlinarith [htrig, sq_abs (Real.sin (x / 2)), sq_abs (x / 2),
      abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x]

/-- Purely algebraic spectral Duhamel inequality for a Hermitian continuous-time quantum walk:
`‖exp(-i τ H) v - exp(-i τ λ) v‖₂ ≤ |τ| ‖H v - λ v‖₂`. -/
theorem duhamel_quantumWalk_le [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (v : ι → ℂ) (lam τ : ℝ) :
    vecNorm (quantumWalk H τ *ᵥ v - Complex.exp (-Complex.I * (τ : ℂ) * (lam : ℂ)) • v) ≤
      |τ| * vecNorm (H *ᵥ v - (lam : ℂ) • v) := by
  set e : ℝ → ℂ := fun μ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))
  have hlhs : quantumWalk H τ *ᵥ v - e lam • v =
      (∑ μ ∈ spectrumFinset hH, (e μ - e lam) • spectralProj hH μ) *ᵥ v := by
    simp only [sub_smul, Finset.sum_sub_distrib, Matrix.sub_mulVec, ← Finset.smul_sum,
      sum_spectralProj_eq_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      quantumWalk_eq_sum_spectralProj hH τ, e]
  have hrhs : H *ᵥ v - (lam : ℂ) • v =
      (∑ μ ∈ spectrumFinset hH, ((μ : ℂ) - (lam : ℂ)) • spectralProj hH μ) *ᵥ v := by
    simp only [sub_smul, Finset.sum_sub_distrib, Matrix.sub_mulVec, ← Finset.smul_sum,
      sum_spectralProj_eq_one, sum_smul_spectralProj_eq hH, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsq : vecNorm (quantumWalk H τ *ᵥ v - e lam • v) ^ 2 ≤
      (|τ| * vecNorm (H *ᵥ v - (lam : ℂ) • v)) ^ 2 := by
    rw [hlhs, hrhs, vecNorm_sq_sum_smul_spectralProj hH, mul_pow,
      vecNorm_sq_sum_smul_spectralProj hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hfac :
        e μ - e lam = e lam * (Complex.exp (Complex.I * ((τ * (lam - μ) : ℝ) : ℂ)) - 1) := by
      simp only [e]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hdiff : ‖e μ - e lam‖ ≤ |τ| * ‖(μ : ℂ) - (lam : ℂ)‖ := by
      rw [hfac, norm_mul, norm_exp_neg_I_mul, one_mul]
      calc ‖Complex.exp (Complex.I * ((τ * (lam - μ) : ℝ) : ℂ)) - 1‖
          ≤ |τ * (lam - μ)| := norm_exp_I_mul_sub_one_le (τ * (lam - μ))
        _ = |τ| * ‖(μ : ℂ) - (lam : ℂ)‖ := by
              rw [abs_mul, abs_sub_comm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle_sq : ‖e μ - e lam‖ ^ 2 ≤ (|τ| * ‖(μ : ℂ) - (lam : ℂ)‖) ^ 2 := by
      nlinarith [norm_nonneg (e μ - e lam),
        mul_nonneg (abs_nonneg τ) (norm_nonneg ((μ : ℂ) - (lam : ℂ)))]
    simpa [mul_pow] using hle_sq
  nlinarith [vecNorm_nonneg (quantumWalk H τ *ᵥ v - e lam • v),
    mul_nonneg (abs_nonneg τ) (vecNorm_nonneg (H *ᵥ v - (lam : ℂ) • v))]

end SpectralDuhamel

/-! ### 2. Second-Order Trial Vectors and Theorem 5 (`thm:trex`) -/

section TrexTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma vecNorm_inv_mulVec_le [Nonempty V] {A₀ : Matrix V V ℂ} (hA₀ : A₀.IsHermitian)
    (hdet : A₀.det ≠ 0) (w : V → ℂ) :
    vecNorm (A₀⁻¹ *ᵥ w) ≤ (lambdaMin hA₀)⁻¹ * vecNorm w := by
  have hpos : 0 < lambdaMin hA₀ := lambdaMin_pos_of_det_ne_zero hA₀ hdet
  rw [inv_eq_sum_spectralProj hA₀ hdet]
  refine vecNorm_sum_smul_spectralProj_le hA₀ (inv_nonneg.mpr hpos.le) (fun μ hμ ↦ ?_) w
  obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA₀).mp hμ
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact inv_anti₀ hpos (lambdaMin_le_abs_eigenvalue hA₀ i)

private lemma isHermitian_inv {A₀ : Matrix V V ℂ} (hA₀ : A₀.IsHermitian) (hdet : A₀.det ≠ 0) :
    (A₀⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, inv_eq_sum_spectralProj hA₀ hdet, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Matrix.conjTranspose_smul, (spectralProj_isHermitian hA₀ μ).eq]; simp

private lemma inv_diag_eq_of_areCospectral {A₀ : Matrix V V ℂ} (hA₀ : A₀.IsHermitian)
    (hdet : A₀.det ≠ 0) {y_a y_b : V} (hcos : AreCospectral hA₀ y_a y_b) :
    A₀⁻¹ y_a y_a = A₀⁻¹ y_b y_b ∧ (A₀⁻¹ y_a y_a).im = 0 := by
  rw [inv_eq_sum_spectralProj hA₀ hdet]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [(areCospectral_def hA₀ y_a y_b).mp hcos μ]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [show (μ : ℂ)⁻¹ = ((μ⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, spectralProj_diag_im_eq_zero hA₀ μ y_a]; ring

private lemma pendant_mulVec_inl (A₀ : Matrix V V ℂ) (y_a y_b : V) (δ : ℝ)
    (v : V ⊕ Bool → ℂ) (x : V) :
    (pendantExtensionMatrix A₀ y_a y_b δ *ᵥ v) (Sum.inl x) =
      (A₀ *ᵥ (v ∘ Sum.inl)) x +
        (δ : ℂ) * (v (Sum.inr false) • (Pi.single y_a (1 : ℂ) : V → ℂ) +
          v (Sum.inr true) • (Pi.single y_b (1 : ℂ) : V → ℂ)) x := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [pendantExtensionMatrix_def, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

private lemma pendant_mulVec_inr (A₀ : Matrix V V ℂ) (y_a y_b : V) (δ : ℝ)
    (v : V ⊕ Bool → ℂ) :
    (pendantExtensionMatrix A₀ y_a y_b δ *ᵥ v) (Sum.inr false) = (δ : ℂ) * v (Sum.inl y_a) ∧
      (pendantExtensionMatrix A₀ y_a y_b δ *ᵥ v) (Sum.inr true) = (δ : ℂ) * v (Sum.inl y_b) := by
  constructor <;>
    (rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool];
      simp [pendantExtensionMatrix_def, Matrix.of_apply])

private noncomputable def trexLam (A₀ : Matrix V V ℂ) (y_a y_b : V) (δ s : ℝ) : ℝ :=
  -δ ^ 2 * ((A₀⁻¹ y_a y_a).re + s * ‖A₀⁻¹ y_b y_a‖)

private noncomputable def trexTrialW (y_a y_b : V) (c : ℂ) : V → ℂ :=
  (Pi.single y_a (1 : ℂ) : V → ℂ) + c • (Pi.single y_b (1 : ℂ) : V → ℂ)

private lemma vecNorm_trexTrialW_le (y_a y_b : V) {c : ℂ} (hc : ‖c‖ = 1) :
    vecNorm (trexTrialW y_a y_b c) ≤ 2 := by
  have h := vecNorm_add_le (Pi.single y_a (1 : ℂ)) (c • (Pi.single y_b (1 : ℂ) : V → ℂ))
  rw [vecNorm_smul, vecNorm_single_one, vecNorm_single_one, hc] at h
  rw [trexTrialW]; linarith [h]

private noncomputable def trexTrialV (A₀ : Matrix V V ℂ) (y_a y_b : V) (δ s : ℝ) :
    V ⊕ Bool → ℂ := fun p ↦
  let c : ℂ := (s : ℂ) * (A₀⁻¹ y_b y_a / (‖A₀⁻¹ y_b y_a‖ : ℂ))
  let w : V → ℂ := trexTrialW y_a y_b c
  match p with
  | Sum.inl x =>
      -((δ : ℂ) * (A₀⁻¹ *ᵥ w) x) -
        ((δ : ℂ) * (trexLam A₀ y_a y_b δ s : ℂ)) * (A₀⁻¹ *ᵥ (A₀⁻¹ *ᵥ w)) x
  | Sum.inr false => 1
  | Sum.inr true => c

private lemma trex_trial_estimates [Nonempty V] {A₀ : Matrix V V ℂ} (hA₀ : A₀.IsHermitian)
    (hdet : A₀.det ≠ 0) {y_a y_b : V} (hcos : AreCospectral hA₀ y_a y_b)
    (hΔ : 0 < ‖A₀⁻¹ y_b y_a‖) {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    vecNorm (pendantExtensionMatrix A₀ y_a y_b δ *ᵥ trexTrialV A₀ y_a y_b δ s -
        (trexLam A₀ y_a y_b δ s : ℂ) • trexTrialV A₀ y_a y_b δ s) ≤
        8 * δ ^ 4 * (lambdaMin hA₀)⁻¹ ^ 3 * (1 + δ * (lambdaMin hA₀)⁻¹) ∧
      vecNorm (trexTrialV A₀ y_a y_b δ s ∘ Sum.inl) ≤
        2 * (δ * (lambdaMin hA₀)⁻¹) * (1 + 2 * (δ * (lambdaMin hA₀)⁻¹) ^ 2) := by
  set d₀ : ℝ := (A₀⁻¹ y_a y_a).re; set Δ : ℝ := ‖A₀⁻¹ y_b y_a‖
  set κ_inv : ℝ := (lambdaMin hA₀)⁻¹; set u : ℂ := A₀⁻¹ y_b y_a / (Δ : ℂ)
  set c : ℂ := (s : ℂ) * u; set lam_s : ℝ := trexLam A₀ y_a y_b δ s
  set w_s : V → ℂ := trexTrialW y_a y_b c; set v_s : V ⊕ Bool → ℂ := trexTrialV A₀ y_a y_b δ s
  have hκ_pos : 0 < κ_inv := inv_pos.mpr (lambdaMin_pos_of_det_ne_zero hA₀ hdet)
  have hdiag := inv_diag_eq_of_areCospectral hA₀ hdet hcos
  have hda : A₀⁻¹ y_a y_a = (d₀ : ℂ) := Complex.ext rfl (by simpa using hdiag.2)
  have hdb : A₀⁻¹ y_b y_b = (d₀ : ℂ) := by rw [← hdiag.1, hda]
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = A₀⁻¹ y_b y_a / (Δ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hΔ, div_self hΔ.ne']
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hba : A₀⁻¹ y_b y_a = (Δ : ℂ) * u := by
    simp only [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hΔ.ne')]
  have hab : A₀⁻¹ y_a y_b = (Δ : ℂ) * star u := by
    have hh := congr_fun (congr_fun (isHermitian_inv hA₀ hdet).eq y_a) y_b
    simp only [Matrix.conjTranspose_apply] at hh
    rw [← hh, hba, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hs_sq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc_norm : ‖c‖ = 1 := by
    rw [show c = (s : ℂ) * u from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs,
      hu_norm, one_mul]
  have hAw_norm : vecNorm (A₀⁻¹ *ᵥ w_s) ≤ 2 * κ_inv :=
    (vecNorm_inv_mulVec_le hA₀ hdet w_s).trans
      (by nlinarith [vecNorm_trexTrialW_le y_a y_b hc_norm])
  set z_s : V → ℂ := A₀⁻¹ *ᵥ (A₀⁻¹ *ᵥ w_s)
  have hz_norm : vecNorm z_s ≤ 2 * κ_inv ^ 2 :=
    (vecNorm_inv_mulVec_le hA₀ hdet _).trans (by nlinarith)
  have hlam_abs : |lam_s| ≤ 2 * δ ^ 2 * κ_inv := by
    have hd0_le : |d₀| ≤ κ_inv :=
      (Complex.abs_re_le_norm _).trans (norm_inv_apply_le_inv_lambdaMin hA₀ hdet y_a y_a)
    have hΔ_le : Δ ≤ κ_inv := norm_inv_apply_le_inv_lambdaMin hA₀ hdet y_b y_a
    have hsum : |d₀ + s * Δ| ≤ 2 * κ_inv :=
      (abs_add_le _ _).trans (by rw [abs_mul, hs_abs, one_mul, abs_of_pos hΔ]; linarith)
    simp only [lam_s, trexLam, abs_mul, abs_neg, abs_pow, abs_of_pos hδ]; nlinarith [sq_nonneg δ]
  have hAw_ya : (A₀⁻¹ *ᵥ w_s) y_a = ((d₀ + s * Δ : ℝ) : ℂ) := by
    simp only [w_s, trexTrialW, c, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hda, hab]
    push_cast; linear_combination (s : ℂ) * (Δ : ℂ) * hu_mul
  have hAw_yb : (A₀⁻¹ *ᵥ w_s) y_b = c * ((d₀ + s * Δ : ℝ) : ℂ) := by
    simp only [w_s, trexTrialW, c, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hba, hdb]
    push_cast; linear_combination -(Δ : ℂ) * u * hs_sq
  have hAinv : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ (isUnit_iff_ne_zero.mpr hdet)
  have hvinl_pt (x : V) :
      v_s (Sum.inl x) = -((δ : ℂ) * (A₀⁻¹ *ᵥ w_s) x) - ((δ : ℂ) * (lam_s : ℂ)) * z_s x := rfl
  have hvinl_eq :
      v_s ∘ Sum.inl = -(δ : ℂ) • (A₀⁻¹ *ᵥ w_s) - ((δ : ℂ) * (lam_s : ℂ)) • z_s := by
    ext x; simp only [Function.comp_apply, hvinl_pt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hAz : A₀ *ᵥ z_s = A₀⁻¹ *ᵥ w_s := by
    rw [show z_s = A₀⁻¹ *ᵥ (A₀⁻¹ *ᵥ w_s) from rfl, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
  have hA_vinl :
      A₀ *ᵥ (v_s ∘ Sum.inl) = -(δ : ℂ) • w_s - ((δ : ℂ) * (lam_s : ℂ)) • (A₀⁻¹ *ᵥ w_s) := by
    rw [hvinl_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec, hAz]
  set r : V ⊕ Bool → ℂ := pendantExtensionMatrix A₀ y_a y_b δ *ᵥ v_s - (lam_s : ℂ) • v_s
  have hvf : v_s (Sum.inr false) = 1 := rfl
  have hvt : v_s (Sum.inr true) = c := rfl
  have hr_inl : r ∘ Sum.inl = ((δ : ℂ) * (lam_s : ℂ) ^ 2) • z_s := by
    ext x
    have hws : (1 : ℂ) • (Pi.single y_a (1 : ℂ) : V → ℂ) +
        c • (Pi.single y_b (1 : ℂ) : V → ℂ) = w_s := by simp [w_s, trexTrialW]
    simp only [r, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      pendant_mulVec_inl, hvf, hvt, hws, hA_vinl, hvinl_pt]; ring
  have hr_false : r (Sum.inr false) = -((δ : ℂ) ^ 2 * (lam_s : ℂ)) * z_s y_a := by
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (pendant_mulVec_inr A₀ y_a y_b δ v_s).1,
      hvinl_pt, hvf, hAw_ya, lam_s, trexLam]; push_cast; ring
  have hr_true : r (Sum.inr true) = -((δ : ℂ) ^ 2 * (lam_s : ℂ)) * z_s y_b := by
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (pendant_mulVec_inr A₀ y_a y_b δ v_s).2,
      hvinl_pt, hvt, hAw_yb, lam_s, trexLam]; push_cast; ring
  constructor
  · have h1 : vecNorm (r ∘ Sum.inl) ≤ 8 * δ ^ 5 * κ_inv ^ 4 := by
      rw [hr_inl, vecNorm_smul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
      have hlam_sq : |lam_s| ^ 2 ≤ (2 * δ ^ 2 * κ_inv) ^ 2 := by nlinarith [abs_nonneg lam_s]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hlam_sq hδ.le) hz_norm (vecNorm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hinr (y : V) : ‖-((δ : ℂ) ^ 2 * (lam_s : ℂ)) * z_s y‖ ≤ 4 * δ ^ 4 * κ_inv ^ 3 := by
      rw [norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hlam_abs (sq_nonneg δ))
        ((norm_apply_le_vecNorm z_s y).trans hz_norm) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    linarith [vecNorm_sum_le r, hr_false ▸ hinr y_a, hr_true ▸ hinr y_b]
  · have hstep := hvinl_eq ▸ vecNorm_sub_le (-(δ : ℂ) • (A₀⁻¹ *ᵥ w_s))
      (((δ : ℂ) * (lam_s : ℂ)) • z_s)
    rw [vecNorm_smul, vecNorm_smul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ] at hstep
    have hZ := mul_le_mul (mul_le_mul_of_nonneg_left hlam_abs hδ.le) hz_norm (vecNorm_nonneg _)
      (by positivity)
    linarith [hstep, mul_le_mul_of_nonneg_left hAw_norm hδ.le, hZ]

/-- Unnormalized quantitative Theorem 5 (`thm:trex`, Kay and Tamon Theorem 4.1):
for any nonsingular Hermitian matrix `A₀`, cospectral vertices `y_a, y_b` with
`Δ = ‖A₀⁻¹ y_b y_a‖ > 0`, and pendant coupling `δ > 0`, the continuous-time quantum walk on
`pendantExtensionMatrix A₀ y_a y_b δ` achieves explicit high-fidelity transfer between `z_a` and
`z_b` at time `τ = π / (2 δ² Δ)`. -/
theorem trex_high_fidelity_state_transfer_of_det_ne_zero [Nonempty V] {A₀ : Matrix V V ℂ}
    (hA₀ : A₀.IsHermitian) (hdet : A₀.det ≠ 0) {y_a y_b : V} (hcos : AreCospectral hA₀ y_a y_b)
    (hΔ : 0 < ‖A₀⁻¹ y_b y_a‖) {δ : ℝ} (hδ : 0 < δ) :
    1 - (4 * (δ * (lambdaMin hA₀)⁻¹) * (1 + 2 * (δ * (lambdaMin hA₀)⁻¹) ^ 2) +
          4 * Real.pi * (δ ^ 2 * (lambdaMin hA₀)⁻¹ ^ 3 / ‖A₀⁻¹ y_b y_a‖) *
            (1 + δ * (lambdaMin hA₀)⁻¹)) ≤
      ‖quantumWalk (pendantExtensionMatrix A₀ y_a y_b δ)
        (Real.pi / (2 * δ ^ 2 * ‖A₀⁻¹ y_b y_a‖)) (Sum.inr true) (Sum.inr false)‖ := by
  set Δ : ℝ := ‖A₀⁻¹ y_b y_a‖
  set κ_inv : ℝ := (lambdaMin hA₀)⁻¹
  set u : ℂ := A₀⁻¹ y_b y_a / (Δ : ℂ)
  set H : Matrix (V ⊕ Bool) (V ⊕ Bool) ℂ := pendantExtensionMatrix A₀ y_a y_b δ
  have hH : H.IsHermitian := pendantExtensionMatrix_isHermitian hA₀ y_a y_b δ
  set τ : ℝ := Real.pi / (2 * δ ^ 2 * Δ)
  have hτ_pos : 0 < τ := by positivity
  set lam_pos : ℝ := trexLam A₀ y_a y_b δ 1
  set lam_neg : ℝ := trexLam A₀ y_a y_b δ (-1)
  set v_pos : V ⊕ Bool → ℂ := trexTrialV A₀ y_a y_b δ 1
  set v_neg : V ⊕ Bool → ℂ := trexTrialV A₀ y_a y_b δ (-1)
  have hpos_est := trex_trial_estimates hA₀ hdet hcos hΔ hδ (s := 1) (Or.inl rfl)
  have hneg_est := trex_trial_estimates hA₀ hdet hcos hΔ hδ (s := -1) (Or.inr rfl)
  set U : Matrix (V ⊕ Bool) (V ⊕ Bool) ℂ := quantumWalk H τ
  set φ : ℂ := Complex.exp (-Complex.I * (τ : ℂ) * (lam_pos : ℂ))
  have hφ_neg : Complex.exp (-Complex.I * (τ : ℂ) * (lam_neg : ℂ)) = -φ := by
    have hmul : τ * (lam_neg - lam_pos) = Real.pi := by
      simp only [τ, lam_neg, lam_pos, trexLam]
      have hden : (2 * δ ^ 2 * Δ) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hmulC : (τ : ℂ) * ((lam_neg : ℂ) - (lam_pos : ℂ)) = (Real.pi : ℂ) := by exact_mod_cast hmul
    rw [show -Complex.I * (τ : ℂ) * (lam_neg : ℂ) =
        -Complex.I * (τ : ℂ) * (lam_pos : ℂ) + -(Real.pi * Complex.I) by
      linear_combination -Complex.I * hmulC, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [φ]
  have hφ_norm : ‖φ‖ = 1 := norm_exp_neg_I_mul τ lam_pos
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = A₀⁻¹ y_b y_a / (Δ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hΔ, div_self hΔ.ne']
  set e_a : V ⊕ Bool → ℂ := Pi.single (Sum.inr false) (1 : ℂ)
  set e_b : V ⊕ Bool → ℂ := Pi.single (Sum.inr true) (1 : ℂ)
  set r_a : V ⊕ Bool → ℂ := (1 / 2 : ℂ) • (v_pos + v_neg) - e_a
  set r_b : V ⊕ Bool → ℂ := (1 / 2 : ℂ) • (v_pos - v_neg) - u • e_b
  have hrem_le {r : V ⊕ Bool → ℂ} (hf : r (Sum.inr false) = 0) (ht : r (Sum.inr true) = 0)
      (hi : vecNorm (r ∘ Sum.inl) ≤ 2 * (δ * κ_inv) * (1 + 2 * (δ * κ_inv) ^ 2)) :
      vecNorm r ≤ 2 * (δ * κ_inv) * (1 + 2 * (δ * κ_inv) ^ 2) := by
    have h := vecNorm_sum_le r; rw [hf, ht, norm_zero, add_zero, add_zero] at h; exact h.trans hi
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hra_bound : vecNorm r_a ≤ 2 * (δ * κ_inv) * (1 + 2 * (δ * κ_inv) ^ 2) := by
    refine hrem_le ?_ ?_ ?_
    · simp only [r_a, e_a, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_same, v_pos, v_neg, trexTrialV]; norm_num
    · simp only [r_a, e_a, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by simp : (Sum.inr true : V ⊕ Bool) ≠ Sum.inr false),
        v_pos, v_neg, trexTrialV]; push_cast; ring
    · have hi : r_a ∘ Sum.inl = (1 / 2 : ℂ) • (v_pos ∘ Sum.inl + v_neg ∘ Sum.inl) := by
        ext x; simp only [r_a, e_a, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, Pi.single_eq_of_ne (by simp : (Sum.inl x : V ⊕ Bool) ≠ Sum.inr false),
          sub_zero]
      rw [hi, vecNorm_smul, hhalf]
      linarith [vecNorm_add_le (v_pos ∘ Sum.inl) (v_neg ∘ Sum.inl), hpos_est.2, hneg_est.2]
  have hrb_bound : vecNorm r_b ≤ 2 * (δ * κ_inv) * (1 + 2 * (δ * κ_inv) ^ 2) := by
    refine hrem_le ?_ ?_ ?_
    · simp only [r_b, e_b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by simp : (Sum.inr false : V ⊕ Bool) ≠ Sum.inr true),
        v_pos, v_neg, trexTrialV]; norm_num
    · simp only [r_b, e_b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        v_pos, v_neg, trexTrialV, u]; push_cast; ring
    · have hi : r_b ∘ Sum.inl = (1 / 2 : ℂ) • (v_pos ∘ Sum.inl - v_neg ∘ Sum.inl) := by
        ext x; simp only [r_b, e_b, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (by simp : (Sum.inl x : V ⊕ Bool) ≠ Sum.inr true), mul_zero, sub_zero]
      rw [hi, vecNorm_smul, hhalf]
      linarith [vecNorm_sub_le (v_pos ∘ Sum.inl) (v_neg ∘ Sum.inl), hpos_est.2, hneg_est.2]
  have hdecomp : U *ᵥ e_a - (φ * u) • e_b =
      ((1 / 2 : ℂ) • (U *ᵥ v_pos - φ • v_pos) +
        (1 / 2 : ℂ) • (U *ᵥ v_neg - (-φ) • v_neg)) + ((-U *ᵥ r_a) + φ • r_b) := by
    rw [show e_a = (1 / 2 : ℂ) • (v_pos + v_neg) - r_a by simp [r_a], mul_smul,
      show u • e_b = (1 / 2 : ℂ) • (v_pos - v_neg) - r_b by simp [r_b],
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add]
    ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.neg_mulVec,
      smul_eq_mul]; ring
  have hduh {v : V ⊕ Bool → ℂ} {lam : ℝ}
      (hv : vecNorm (H *ᵥ v - (lam : ℂ) • v) ≤ 8 * δ ^ 4 * κ_inv ^ 3 * (1 + δ * κ_inv)) :
      vecNorm (U *ᵥ v - Complex.exp (-Complex.I * (τ : ℂ) * (lam : ℂ)) • v) ≤
        4 * Real.pi * (δ ^ 2 * κ_inv ^ 3 / Δ) * (1 + δ * κ_inv) := by
    have h1 := duhamel_quantumWalk_le hH v lam τ; rw [abs_of_pos hτ_pos] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left hv hτ_pos.le)).trans_eq ?_
    simp only [τ]
    have hden : (2 * δ ^ 2 * Δ) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hUa : vecNorm (-U *ᵥ r_a) = vecNorm r_a := by
    rw [Matrix.neg_mulVec, ← neg_one_smul ℂ (U *ᵥ r_a), vecNorm_smul, norm_neg, norm_one, one_mul,
      vecNorm_quantumWalk_mulVec hH τ r_a]
  have htri : vecNorm (U *ᵥ e_a - (φ * u) • e_b) ≤
      (1 / 2 : ℝ) * vecNorm (U *ᵥ v_pos - φ • v_pos) +
        (1 / 2 : ℝ) * vecNorm (U *ᵥ v_neg - (-φ) • v_neg) + (vecNorm r_a + vecNorm r_b) := by
    rw [hdecomp]
    refine ((vecNorm_add_le _ _).trans
      (add_le_add (vecNorm_add_le _ _) (vecNorm_add_le _ _))).trans_eq ?_
    simp only [vecNorm_smul, hhalf, hUa, hφ_norm, one_mul]
  have hcoord :
      ‖U (Sum.inr true) (Sum.inr false) - φ * u‖ ≤ vecNorm (U *ᵥ e_a - (φ * u) • e_b) := by
    have h := norm_apply_le_vecNorm (U *ᵥ e_a - (φ * u) • e_b) (Sum.inr true)
    have heq : (U *ᵥ e_a - (φ * u) • e_b) (Sum.inr true) =
        U (Sum.inr true) (Sum.inr false) - φ * u := by simp [e_a, e_b]
    rwa [heq] at h
  have hrev : 1 - ‖U (Sum.inr true) (Sum.inr false)‖ ≤
      ‖U (Sum.inr true) (Sum.inr false) - φ * u‖ := by
    have h2 := norm_sub_norm_le (φ * u) (U (Sum.inr true) (Sum.inr false))
    rw [norm_sub_rev, norm_mul, hφ_norm, hu_norm, mul_one] at h2; exact h2
  linarith [htri, hduh hpos_est.1, hφ_neg ▸ hduh hneg_est.1, hra_bound, hrb_bound, hcoord, hrev]

/-- Quantitative Theorem 5 (`thm:trex`, Kay and Tamon Theorem 4.1) for normalized Hermitian `A₀`
(`lambdaMax hA₀ = 1`), expressed explicitly in terms of `conditionNumber hA₀`. -/
theorem trex_high_fidelity_state_transfer [Nonempty V] {A₀ : Matrix V V ℂ}
    (hA₀ : A₀.IsHermitian) (hnorm : lambdaMax hA₀ = 1) (hdet : A₀.det ≠ 0)
    {y_a y_b : V} (hcos : AreCospectral hA₀ y_a y_b) (hΔ : 0 < ‖A₀⁻¹ y_b y_a‖)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - (4 * (δ * conditionNumber hA₀) * (1 + 2 * (δ * conditionNumber hA₀) ^ 2) +
          4 * Real.pi * (δ ^ 2 * conditionNumber hA₀ ^ 3 / ‖A₀⁻¹ y_b y_a‖) *
            (1 + δ * conditionNumber hA₀)) ≤
      ‖quantumWalk (pendantExtensionMatrix A₀ y_a y_b δ)
        (Real.pi / (2 * δ ^ 2 * ‖A₀⁻¹ y_b y_a‖)) (Sum.inr true) (Sum.inr false)‖ := by
  rw [show conditionNumber hA₀ = (lambdaMin hA₀)⁻¹ by rw [conditionNumber_def, hnorm, one_div]]
  exact trex_high_fidelity_state_transfer_of_det_ne_zero hA₀ hdet hcos hΔ hδ

/-- Fixed-graph asymptotic `1 - O(δ)` form of Theorem 5 (`thm:trex`, `main.tex:1069`):
for any nonsingular Hermitian `A₀` and cospectral vertices `y_a, y_b` with `‖A₀⁻¹ y_b y_a‖ > 0`,
there exist `C > 0` and `δ₀ > 0` such that for all `δ ∈ (0, δ₀)`, the pendant extension achieves
transfer fidelity at least `1 - C * δ` at time `τ = π / (2 δ² ‖A₀⁻¹ y_b y_a‖)`. -/
theorem trex_high_fidelity_state_transfer_asymptotic [Nonempty V] {A₀ : Matrix V V ℂ}
    (hA₀ : A₀.IsHermitian) (hdet : A₀.det ≠ 0) {y_a y_b : V} (hcos : AreCospectral hA₀ y_a y_b)
    (hΔ : 0 < ‖A₀⁻¹ y_b y_a‖) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      1 - C * δ ≤
        ‖quantumWalk (pendantExtensionMatrix A₀ y_a y_b δ)
          (Real.pi / (2 * δ ^ 2 * ‖A₀⁻¹ y_b y_a‖)) (Sum.inr true) (Sum.inr false)‖ := by
  set κ_inv : ℝ := (lambdaMin hA₀)⁻¹
  set Δ : ℝ := ‖A₀⁻¹ y_b y_a‖
  have hlam_pos : 0 < lambdaMin hA₀ := lambdaMin_pos_of_det_ne_zero hA₀ hdet
  have hκ_pos : 0 < κ_inv := inv_pos.mpr hlam_pos
  refine ⟨12 * κ_inv + 8 * Real.pi * κ_inv ^ 2 / Δ, by positivity, lambdaMin hA₀, hlam_pos, ?_⟩
  intro δ ⟨hδ_pos, hδ_lt⟩
  have hδκ_lt : δ * κ_inv < 1 := by
    have hmul := mul_lt_mul_of_pos_right hδ_lt hκ_pos
    rwa [mul_inv_cancel₀ hlam_pos.ne'] at hmul
  have hδκ_pos : 0 < δ * κ_inv := mul_pos hδ_pos hκ_pos
  have hterm1 : 4 * (δ * κ_inv) * (1 + 2 * (δ * κ_inv) ^ 2) ≤ 12 * κ_inv * δ := by
    nlinarith [show (δ * κ_inv) ^ 2 ≤ 1 by nlinarith]
  have hterm2 : 4 * Real.pi * (δ ^ 2 * κ_inv ^ 3 / Δ) * (1 + δ * κ_inv) ≤
      8 * Real.pi * κ_inv ^ 2 / Δ * δ := by
    have h1 : 4 * Real.pi * (δ ^ 2 * κ_inv ^ 3 / Δ) * (1 + δ * κ_inv) =
        (4 * Real.pi * κ_inv ^ 2 / Δ * δ) * ((δ * κ_inv) * (1 + δ * κ_inv)) := by ring
    have hmul := mul_le_mul_of_nonneg_left (show (δ * κ_inv) * (1 + δ * κ_inv) ≤ 2 by nlinarith)
      (by positivity : 0 ≤ 4 * Real.pi * κ_inv ^ 2 / Δ * δ)
    linarith [h1, hmul, show 4 * Real.pi * κ_inv ^ 2 / Δ * δ * 2 =
      8 * Real.pi * κ_inv ^ 2 / Δ * δ by ring]
  linarith [trex_high_fidelity_state_transfer_of_det_ne_zero hA₀ hdet hcos hΔ hδ_pos]

end TrexTheorem

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for the hypotheses of Theorem 5 (`thm:trex`): on the connected
graph `SimpleGraph.pathGraph 2`, its complex adjacency matrix `A₀` satisfies `lambdaMax hA₀ = 1`,
`A₀.det ≠ 0`, `AreCospectral hA₀ 0 1`, and `0 < ‖A₀⁻¹ 1 0‖`. -/
theorem trex_hypotheses_inhabited :
    (SimpleGraph.pathGraph 2).Connected ∧
      lambdaMax (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) = 1 ∧
      ((SimpleGraph.pathGraph 2).adjMatrix ℂ).det ≠ 0 ∧
      AreCospectral (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 2)) 0 1 ∧
      0 < ‖((SimpleGraph.pathGraph 2).adjMatrix ℂ)⁻¹ 1 0‖ := by
  set G : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := G.adjMatrix ℂ
  set hA₀ : A₀.IsHermitian := isHermitian_simpleGraph_adjMatrix G
  have hA00 : A₀ 0 0 = 0 := by simp [A₀, G, SimpleGraph.adjMatrix_apply]
  have hA01 : A₀ 0 1 = 1 := by simp [A₀, G, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  have hA10 : A₀ 1 0 = 1 := by simp [A₀, G, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  have hA11 : A₀ 1 1 = 0 := by simp [A₀, G, SimpleGraph.adjMatrix_apply]
  have hAsq : A₀ * A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
  have hAinv : A₀⁻¹ = A₀ := Matrix.inv_eq_right_inv hAsq
  have hdet : A₀.det ≠ 0 := by rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; norm_num
  have heig_abs : ∀ i : Fin 2, |hA₀.eigenvalues i| = 1 := fun i ↦ by
    have hv : A₀ *ᵥ ⇑(hA₀.eigenvectorBasis i) =
        (hA₀.eigenvalues i : ℂ) • ⇑(hA₀.eigenvectorBasis i) := by
      simpa [RCLike.real_smul_eq_coe_smul] using hA₀.mulVec_eigenvectorBasis i
    have h2 : ⇑(hA₀.eigenvectorBasis i) =
        ((hA₀.eigenvalues i : ℂ) ^ 2) • ⇑(hA₀.eigenvectorBasis i) := by
      calc ⇑(hA₀.eigenvectorBasis i)
          = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ⇑(hA₀.eigenvectorBasis i) :=
              (Matrix.one_mulVec _).symm
        _ = (A₀ * A₀) *ᵥ ⇑(hA₀.eigenvectorBasis i) := by rw [hAsq]
        _ = ((hA₀.eigenvalues i : ℂ) ^ 2) • ⇑(hA₀.eigenvectorBasis i) := by
              rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
    have hne : (⇑(hA₀.eigenvectorBasis i) : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
      have hnorm := hA₀.eigenvectorBasis.orthonormal.1 i
      rw [show hA₀.eigenvectorBasis i = 0 from by ext j; exact congr_fun h0 j, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hsq1 : (hA₀.eigenvalues i : ℂ) ^ 2 = 1 := sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h2, sub_self])).resolve_right hne
    have hsqR : hA₀.eigenvalues i ^ 2 = 1 := by exact_mod_cast hsq1
    rw [← sq_abs] at hsqR; nlinarith [abs_nonneg (hA₀.eigenvalues i)]
  have hlambdaMax : lambdaMax hA₀ = 1 := by
    rw [lambdaMax_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (heig_abs i).le)
      ((heig_abs 0).ge.trans (Finset.le_sup' (fun i ↦ |hA₀.eigenvalues i|) (Finset.mem_univ 0)))
  have hcos : AreCospectral hA₀ 0 1 := by
    rw [areCospectral_def]; intro μ
    have hconj : A₀ * spectralProj hA₀ μ * A₀ = spectralProj hA₀ μ := by
      by_cases hμ : μ ∈ spectrumFinset hA₀
      · obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA₀).mp hμ
        have hsqC : (hA₀.eigenvalues i : ℂ) ^ 2 = 1 := by
          exact_mod_cast (show hA₀.eigenvalues i ^ 2 = 1 by rw [← sq_abs, heig_abs i, one_pow])
        rw [mul_spectralProj, Matrix.smul_mul, spectralProj_mul, smul_smul, ← sq, hsqC, one_smul]
      · rw [spectralProj_eq_zero_of_notMem hA₀ hμ, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congr_fun (congr_fun hconj 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hA10, zero_mul, mul_zero,
      one_mul, mul_one, zero_add] at h00
    exact h00.symm
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by omega), hlambdaMax, hdet, hcos, ?_⟩
  rw [hAinv, hA10]; norm_num

end NonVacuity

end Papers.arxiv_2609_14537
