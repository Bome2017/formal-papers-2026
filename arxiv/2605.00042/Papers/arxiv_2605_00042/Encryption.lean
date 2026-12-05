module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamian Li, Bing-Zhao Li, "Manifold
   Fractional Harmonic Transform for 3D Point Clouds", arXiv:2605.00042 (v1),
   https://arxiv.org/abs/2605.00042v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00042.Transform

/-!
# Multi-Order PMFHT and Chaotic 3D Point Cloud Encryption

This module formalizes Section 4.1 (`Optimal-Design-layout.tex:1694-1761` and `L2020-2025`,
`arXiv:2605.00042v1`) under standard Lean axioms: the two-dimensional Hénon chaotic map and its
exact algebraic invertibility, unit-modulus chaotic spectral phase masks, channel-wise multi-order
forward PMFHT and chaotic spectral diffusion, spectral and manifold `B`-weighted energy
preservation under double-lock multi-order encryption, exact algebraic decryption under matching
keys, the closed-form sensitivity formula under mismatched secondary fractional orders, and a
concrete non-degenerate 3D point cloud witness demonstrating non-recovery under the single-order
perturbation from the simulation key setup.

## Main declarations

- Hénon chaotic map & phase masks (`Papers.arxiv_2605_00042`): `henonStep`, `henonIter`,
  `henonIter_zero`, `henonIter_succ`, `henonInvStep`, `henonInvStep_henonStep`,
  `henonStep_henonInvStep`, `henonEquiv`, `henonStep_bijective`, `henonStep_simParams_bijective`,
  `chaoticPhaseMask`, `henonPhaseMask`, `norm_chaoticPhaseMask`, `mul_star_chaoticPhaseMask`,
  `star_mul_chaoticPhaseMask`.
- Multi-order PMFHT & spectral diffusion (`Papers.arxiv_2605_00042`): `pointCloudChannel`,
  `encryptForwardChannel`, `encryptForwardChannel_eq_spectral`, `diffuseSpectrum`,
  `norm_diffuseSpectrum`, `norm_sq_diffuseSpectrum_encryptForwardChannel`, `encryptChannel`,
  `encryptChannel_eq_spectral`, `manifoldInner_encryptChannel_self`, `encryptMatrix`,
  `algEncryptionCompact`.
- Decryption & wrong-key sensitivity (`Papers.arxiv_2605_00042`): `decryptChannel`,
  `pmfhtForward_pmfhtInverse_sub`, `decryptChannel_wrongOrder`,
  `decryptChannel_algEncryptionCompact_wrongOrder`, `decryptChannel_encryptMatrix`,
  `decryptChannel_algEncryptionCompact`.
- Concrete 3D wrong-key witness (`Papers.arxiv_2605_00042`): `encWitnessCloud`,
  `encWitnessWeights`, `encWitnessBasis`, `encWitnessAlphaFwd`, `encWitnessAlphaInv`,
  `encWitnessAlphaInvWrong`, `encWitnessPhase`, `encWitness_exact_decryption`,
  `encWitness_wrongKey_nonrecovery`.

## Source correspondence

From `Optimal-Design-layout.tex` (`\label{sec:4}`,
`arXiv:2605.00042v1`, L1694-1761 & L2020-2025):
- Multi-order forward PMFHT (L1703-1710, tag 77): `pointCloudChannel`, `encryptForwardChannel`,
  `encryptForwardChannel_eq_spectral`.
- Hénon map & chaotic spectral diffusion (L1713-1726, tags 78–79): `henonStep`, `henonIter`,
  `henonInvStep`, `henonEquiv`, `chaoticPhaseMask`, `henonPhaseMask`, `diffuseSpectrum`,
  `norm_diffuseSpectrum`, `norm_sq_diffuseSpectrum_encryptForwardChannel`.
- Multi-order secondary inverse PMFHT (L1729-1735, tag 80): `encryptChannel`,
  `encryptChannel_eq_spectral`, `manifoldInner_encryptChannel_self`, `encryptMatrix`.
- Encryption procedure (`\label{alg:encryption_compact}`, L1739-1761): `algEncryptionCompact`.
- Exact decryption & wrong-key sensitivity (`\label{sec:exp_encryption}`, L2020-2025):
  `decryptChannel`, `decryptChannel_encryptMatrix`, `decryptChannel_algEncryptionCompact`,
  `decryptChannel_wrongOrder`, `decryptChannel_algEncryptionCompact_wrongOrder`,
  `encWitness_exact_decryption`, `encWitness_wrongKey_nonrecovery`.

## Formalization Notes

None for Section 4.1.
-/

public section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2605_00042

/-! ### 1. Hénon Chaotic Map and Unit-Modulus Phase Masks -/

section HenonAndPhaseMasks

/-- Single iteration step `(u, v) ↦ (1 - a u² + v, b u)` of the two-dimensional Hénon map. -/
def henonStep (a bParam : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * st.1 ^ 2 + st.2, bParam * st.1)

theorem henonStep_def (a bParam : ℝ) (st : ℝ × ℝ) :
    henonStep a bParam st = (1 - a * st.1 ^ 2 + st.2, bParam * st.1) :=
  henonStep.eq_1 a bParam st

@[simp]
theorem henonStep_fst (a bParam : ℝ) (st : ℝ × ℝ) :
    (henonStep a bParam st).1 = 1 - a * st.1 ^ 2 + st.2 := by
  rw [henonStep_def]

@[simp]
theorem henonStep_snd (a bParam : ℝ) (st : ℝ × ℝ) :
    (henonStep a bParam st).2 = bParam * st.1 := by
  rw [henonStep_def]

/-- `n`-th iterate `(u_n, v_n)` of the Hénon chaotic system starting from `(u₀, v₀)`. -/
def henonIter (a bParam u₀ v₀ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (henonStep a bParam)^[n] (u₀, v₀)

theorem henonIter_def (a bParam u₀ v₀ : ℝ) (n : ℕ) :
    henonIter a bParam u₀ v₀ n = (henonStep a bParam)^[n] (u₀, v₀) :=
  henonIter.eq_1 a bParam u₀ v₀ n

@[simp]
theorem henonIter_zero (a bParam u₀ v₀ : ℝ) :
    henonIter a bParam u₀ v₀ 0 = (u₀, v₀) := by
  rw [henonIter_def, Function.iterate_zero_apply]

@[simp]
theorem henonIter_succ (a bParam u₀ v₀ : ℝ) (n : ℕ) :
    henonIter a bParam u₀ v₀ (n + 1) =
      henonStep a bParam (henonIter a bParam u₀ v₀ n) := by
  rw [henonIter_def, henonIter_def, Function.iterate_succ_apply']

/-- Algebraic inverse step `(u', v') ↦ (v' / b, u' - 1 + a (v' / b)²)` of the Hénon map for
nonzero parameter `b`. -/
def henonInvStep (a bParam : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (st.2 / bParam, st.1 - 1 + a * (st.2 / bParam) ^ 2)

theorem henonInvStep_def (a bParam : ℝ) (st : ℝ × ℝ) :
    henonInvStep a bParam st = (st.2 / bParam, st.1 - 1 + a * (st.2 / bParam) ^ 2) :=
  henonInvStep.eq_1 a bParam st

/-- Left inverse identity for the Hénon map whenever `bParam ≠ 0`. -/
theorem henonInvStep_henonStep (a : ℝ) {bParam : ℝ} (hb : bParam ≠ 0) (st : ℝ × ℝ) :
    henonInvStep a bParam (henonStep a bParam st) = st := by
  rw [henonInvStep_def, henonStep_fst, henonStep_snd, mul_div_cancel_left₀ st.1 hb]
  ext <;> ring

/-- Right inverse identity for the Hénon map whenever `bParam ≠ 0`. -/
theorem henonStep_henonInvStep (a : ℝ) {bParam : ℝ} (hb : bParam ≠ 0) (st : ℝ × ℝ) :
    henonStep a bParam (henonInvStep a bParam st) = st := by
  rw [henonStep_def, henonInvStep_def]
  ext
  · dsimp
    ring
  · dsimp
    exact mul_div_cancel₀ st.2 hb

/-- Bijection equivalence of `ℝ × ℝ` induced by the Hénon map for `bParam ≠ 0`. -/
def henonEquiv (a : ℝ) {bParam : ℝ} (hb : bParam ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonStep a bParam
  invFun := henonInvStep a bParam
  left_inv := henonInvStep_henonStep a hb
  right_inv := henonStep_henonInvStep a hb

/-- Bijectivity of `henonStep a bParam` on `ℝ × ℝ` for every nonzero `bParam`. -/
theorem henonStep_bijective (a : ℝ) {bParam : ℝ} (hb : bParam ≠ 0) :
    Function.Bijective (henonStep a bParam) :=
  (henonEquiv a hb).bijective

/-- Bijectivity of the Hénon map at the canonical chaotic parameters `(a = 1.4, b = 0.3)`. -/
theorem henonStep_simParams_bijective :
    Function.Bijective (henonStep (1.4 : ℝ) (0.3 : ℝ)) :=
  henonStep_bijective 1.4 (by norm_num)

/-- Complex unit-modulus phase mask `Φ_n = exp(i 2π ψ_n)` associated with a phase vector `ψ`. -/
def chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * 2 * Real.pi * (ψ n : ℂ))

theorem chaoticPhaseMask_def {N : ℕ} (ψ : Fin N → ℝ) :
    chaoticPhaseMask ψ = fun n ↦ Complex.exp (Complex.I * 2 * Real.pi * (ψ n : ℂ)) := by
  ext n
  exact chaoticPhaseMask.eq_1 ψ n

theorem chaoticPhaseMask_apply {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    chaoticPhaseMask ψ n = Complex.exp (Complex.I * 2 * Real.pi * (ψ n : ℂ)) :=
  chaoticPhaseMask.eq_1 ψ n

/-- Chaotic phase mask generated from `N` iterations of the Hénon map via a normalization rule. -/
def henonPhaseMask {N : ℕ} (a bParam u₀ v₀ : ℝ) (normalize : ℝ × ℝ → ℝ) : Fin N → ℂ :=
  chaoticPhaseMask (fun n : Fin N ↦ normalize (henonIter a bParam u₀ v₀ (n : ℕ)))

theorem henonPhaseMask_def {N : ℕ} (a bParam u₀ v₀ : ℝ) (normalize : ℝ × ℝ → ℝ) :
    henonPhaseMask a bParam u₀ v₀ normalize =
      chaoticPhaseMask (fun n : Fin N ↦ normalize (henonIter a bParam u₀ v₀ (n : ℕ))) :=
  henonPhaseMask.eq_1 a bParam u₀ v₀ normalize

/-- Every entry of `chaoticPhaseMask ψ` lies on the complex unit circle. -/
@[simp]
theorem norm_chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    ‖chaoticPhaseMask ψ n‖ = 1 := by
  rw [chaoticPhaseMask_apply, Complex.norm_exp]
  have harg : Complex.I * 2 * (Real.pi : ℂ) * (ψ n : ℂ) =
      ((2 * Real.pi * ψ n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

/-- Pointwise right conjugate-inverse identity `Φ_n * conj(Φ_n) = 1` in `simp` normal form. -/
@[simp]
theorem mul_conj_chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    chaoticPhaseMask ψ n * conj (chaoticPhaseMask ψ n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chaoticPhaseMask]
  simp

/-- Pointwise left conjugate-inverse identity `conj(Φ_n) * Φ_n = 1` in `simp` normal form. -/
@[simp]
theorem conj_mul_chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    conj (chaoticPhaseMask ψ n) * chaoticPhaseMask ψ n = 1 := by
  rw [mul_comm, mul_conj_chaoticPhaseMask]

/-- Pointwise right `star`-inverse identity `Φ_n * star(Φ_n) = 1` for a chaotic phase mask. -/
theorem mul_star_chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    chaoticPhaseMask ψ n * star (chaoticPhaseMask ψ n) = 1 := by
  simp

/-- Pointwise left `star`-inverse identity `star(Φ_n) * Φ_n = 1` for a chaotic phase mask. -/
theorem star_mul_chaoticPhaseMask {N : ℕ} (ψ : Fin N → ℝ) (n : Fin N) :
    star (chaoticPhaseMask ψ n) * chaoticPhaseMask ψ n = 1 := by
  simp

end HenonAndPhaseMasks

/-! ### 2. Multi-Order Forward PMFHT, Spectral Diffusion, and Double-Lock Encryption -/

section MultiOrderEncryption

/-- Coordinate channel `f_d(i) = P_i(d)` of a 3D point cloud `P : Fin N → ℝ³` along axis
`d ∈ {0, 1, 2}`. -/
def pointCloudChannel {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    Fin N → ℝ :=
  fun i ↦ P i d

theorem pointCloudChannel_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    pointCloudChannel P d = fun i ↦ P i d := by
  ext i
  exact pointCloudChannel.eq_1 P d i

@[simp]
theorem pointCloudChannel_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3)
    (i : Fin N) :
    pointCloudChannel P d i = P i d :=
  pointCloudChannel.eq_1 P d i

/-- Multi-order forward fractional harmonic spectrum `\hat{S}_d` of coordinate channel `d` at
channel-specific fractional order `αFwd d`. -/
def encryptForwardChannel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd : Fin 3 → ℝ)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) : Fin N → ℂ :=
  pmfhtForward H b hb hH (αFwd d) (ofRealVec (pointCloudChannel P d))

theorem encryptForwardChannel_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd : Fin 3 → ℝ)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    encryptForwardChannel H b hb hH αFwd P d =
      pmfhtForward H b hb hH (αFwd d) (ofRealVec (pointCloudChannel P d)) :=
  encryptForwardChannel.eq_1 H b hb hH αFwd P d

/-- Unitary spectral decomposition representation `\hat{S}_d = V Ω^{p_{d,1}} V^* (B^{1/2} f_d)`
of the multi-order forward channel spectrum. -/
theorem encryptForwardChannel_eq_spectral {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd : Fin 3 → ℝ)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    encryptForwardChannel H b hb hH αFwd P d =
      (pmhtSpectralV H b hb hH *
          Matrix.diagonal (fun i ↦ pmhtSpectralOmega H b hb hH i ^ (αFwd d : ℂ)) *
          star (pmhtSpectralV H b hb hH)) *ᵥ
        (massMatrixSqrtC b *ᵥ ofRealVec (pointCloudChannel P d)) := by
  rw [encryptForwardChannel_def, pmfhtForward_def, pmfhtMatrix_def]

/-- Chaotic spectral diffusion `\hat{S}'_d = \hat{S}_d ⊙ Φ_d` modulating a spectrum by a unit
phase mask. -/
def diffuseSpectrum {N : ℕ} (hatS : Fin N → ℂ) (ψ : Fin N → ℝ) : Fin N → ℂ :=
  hatS * chaoticPhaseMask ψ

theorem diffuseSpectrum_def {N : ℕ} (hatS : Fin N → ℂ) (ψ : Fin N → ℝ) :
    diffuseSpectrum hatS ψ = hatS * chaoticPhaseMask ψ :=
  diffuseSpectrum.eq_1 hatS ψ

@[simp]
theorem diffuseSpectrum_apply {N : ℕ} (hatS : Fin N → ℂ) (ψ : Fin N → ℝ) (n : Fin N) :
    diffuseSpectrum hatS ψ n = hatS n * chaoticPhaseMask ψ n := by
  rw [diffuseSpectrum_def, Pi.mul_apply]

/-- Chaotic spectral diffusion preserves the `ℓ²` spectral norm identically. -/
theorem norm_diffuseSpectrum {N : ℕ} (hatS : Fin N → ℂ) (ψ : Fin N → ℝ) :
    ‖WithLp.toLp 2 (diffuseSpectrum hatS ψ)‖ = ‖WithLp.toLp 2 hatS‖ := by
  have hsq : ‖WithLp.toLp 2 (diffuseSpectrum hatS ψ)‖ ^ 2 = ‖WithLp.toLp 2 hatS‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (diffuseSpectrum hatS ψ)),
    norm_nonneg (WithLp.toLp 2 hatS)]

/-- Spectral energy of the chaotically diffused forward spectrum equals the `B`-weighted spatial
manifold energy of coordinate channel `d`. -/
theorem norm_sq_diffuseSpectrum_encryptForwardChannel {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd : Fin 3 → ℝ)
    (ψ : Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    ‖WithLp.toLp 2 (diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) ψ)‖ ^ 2 =
      manifoldInnerReal b (pointCloudChannel P d) (pointCloudChannel P d) := by
  rw [norm_diffuseSpectrum, encryptForwardChannel_def, energy_conservation_pmfht hb hH]

/-- Encrypted coordinate channel `f'_d = B^{-1/2} F_M^{(-αInv d)} \hat{S}'_d` obtained by
secondary-order inverse fractional synthesis. -/
def encryptChannel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) : Fin N → ℂ :=
  pmfhtInverse H b hb hH (αInv d)
    (diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) (ψ d))

theorem encryptChannel_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    encryptChannel H b hb hH αFwd αInv ψ P d =
      pmfhtInverse H b hb hH (αInv d)
        (diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) (ψ d)) :=
  encryptChannel.eq_1 H b hb hH αFwd αInv ψ P d

/-- Unitary spectral decomposition representation
`f'_d = B^{-1/2} (V Ω^{-p_{d,2}} V^* \hat{S}'_d)` of the encrypted coordinate channel. -/
theorem encryptChannel_eq_spectral {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    encryptChannel H b hb hH αFwd αInv ψ P d =
      massMatrixInvSqrtC b *ᵥ
        ((pmhtSpectralV H b hb hH *
            Matrix.diagonal (fun i ↦ pmhtSpectralOmega H b hb hH i ^ ((-αInv d : ℝ) : ℂ)) *
            star (pmhtSpectralV H b hb hH)) *ᵥ
          diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) (ψ d)) := by
  rw [encryptChannel_def, pmfhtInverse_def, pmfhtMatrix_def]

/-- Manifold `B`-weighted energy invariance of double-lock encryption: for arbitrary independent
forward and inverse orders `(αFwd, αInv)`, the encrypted channel preserves `⟨f_d, f_d⟩_B`. -/
theorem manifoldInner_encryptChannel_self {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1)
    (αFwd αInv : Fin 3 → ℝ) (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (d : Fin 3) :
    (manifoldInner b (encryptChannel H b hb hH αFwd αInv ψ P d)
        (encryptChannel H b hb hH αFwd αInv ψ P d)).re =
      manifoldInnerReal b (pointCloudChannel P d) (pointCloudChannel P d) := by
  rw [← energy_conservation_pmfht_complex hb hH (αInv d), encryptChannel_def,
    pmfhtForward_pmfhtInverse, norm_sq_diffuseSpectrum_encryptForwardChannel hb hH]

/-- Combined `N × 3` encrypted complex coordinate matrix `[f'_x, f'_y, f'_z]` with respect to a
`B`-orthonormal harmonic basis `H`. -/
def encryptMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin N) (Fin 3) ℂ :=
  Matrix.of fun i d ↦ encryptChannel H b hb hH αFwd αInv ψ P d i

theorem encryptMatrix_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    encryptMatrix H b hb hH αFwd αInv ψ P =
      Matrix.of fun i d ↦ encryptChannel H b hb hH αFwd αInv ψ P d i :=
  encryptMatrix.eq_1 H b hb hH αFwd αInv ψ P

@[simp]
theorem encryptMatrix_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (d : Fin 3) :
    encryptMatrix H b hb hH αFwd αInv ψ P i d =
      encryptChannel H b hb hH αFwd αInv ψ P d i := by
  rw [encryptMatrix_def, Matrix.of_apply]

/-- End-to-end multi-order PMFHT and chaotic encryption pipeline constructing the discrete LBO
basis `H = pmhbMatrix P b t` and assembling `P' ∈ ℂ^{N × 3}`. -/
def algEncryptionCompact {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (t : ℝ) (αFwd αInv : Fin 3 → ℝ) (ψ : Fin 3 → Fin N → ℝ) :
    Matrix (Fin N) (Fin 3) ℂ :=
  Matrix.of fun i d ↦
    encryptChannel (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) αFwd αInv ψ P d i

theorem algEncryptionCompact_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (t : ℝ) (αFwd αInv : Fin 3 → ℝ) (ψ : Fin 3 → Fin N → ℝ) :
    algEncryptionCompact P b hb t αFwd αInv ψ =
      encryptMatrix (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) αFwd αInv ψ P := by
  rw [encryptMatrix_def]
  exact algEncryptionCompact.eq_1 P b hb t αFwd αInv ψ

@[simp]
theorem algEncryptionCompact_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t : ℝ) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (i : Fin N) (d : Fin 3) :
    algEncryptionCompact P b hb t αFwd αInv ψ i d =
      encryptChannel (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t)
        αFwd αInv ψ P d i := by
  rw [algEncryptionCompact_def, encryptMatrix_apply]

end MultiOrderEncryption

/-! ### 3. Exact Decryption and Wrong-Key Sensitivity Analysis -/

section DecryptionAndSensitivity

/-- Channel decryption operator applying forward PMFHT of order `αInv d`, conjugate phase-mask
demodulation, and inverse PMFHT of order `αFwd d`. -/
def decryptChannel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (enc : Matrix (Fin N) (Fin 3) ℂ) (d : Fin 3) : Fin N → ℂ :=
  pmfhtInverse H b hb hH (αFwd d)
    (pmfhtForward H b hb hH (αInv d) (fun i ↦ enc i d) * star (chaoticPhaseMask (ψ d)))

theorem decryptChannel_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (enc : Matrix (Fin N) (Fin 3) ℂ) (d : Fin 3) :
    decryptChannel H b hb hH αFwd αInv ψ enc d =
      pmfhtInverse H b hb hH (αFwd d)
        (pmfhtForward H b hb hH (αInv d) (fun i ↦ enc i d) * star (chaoticPhaseMask (ψ d))) :=
  decryptChannel.eq_1 H b hb hH αFwd αInv ψ enc d

/-- Applying forward PMFHT of order `α'` to the inverse PMFHT of order `α` shifts the spectrum by
the residual fractional harmonic matrix `F_M^{(α' - α)}`. -/
theorem pmfhtForward_pmfhtInverse_sub {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α' α : ℝ) (hatS : Fin N → ℂ) :
    pmfhtForward H b hb hH α' (pmfhtInverse H b hb hH α hatS) =
      pmfhtMatrix H b hb hH (α' - α) *ᵥ hatS := by
  rw [pmfhtForward_def, pmfhtInverse_def,
    Matrix.mulVec_mulVec (pmfhtMatrix H b hb hH (-α) *ᵥ hatS),
    massMatrixSqrtC_mul_massMatrixInvSqrtC hb, Matrix.one_mulVec, Matrix.mulVec_mulVec hatS,
    pmfhtMatrix_add hb hH α' (-α), ← sub_eq_add_neg]

/-- Closed-form wrong-key decryption identity when decrypting with a perturbed secondary order
vector `αInv'`: the residual fractional transform `F_M^{(αInv' d - αInv d)}` mixes the diffused
spectrum prior to phase demodulation. -/
theorem decryptChannel_wrongOrder {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv αInv' : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    decryptChannel H b hb hH αFwd αInv' ψ (encryptMatrix H b hb hH αFwd αInv ψ P) d =
      pmfhtInverse H b hb hH (αFwd d)
        ((pmfhtMatrix H b hb hH (αInv' d - αInv d) *ᵥ
            diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) (ψ d)) *
          star (chaoticPhaseMask (ψ d))) := by
  have hcol : (fun i ↦ encryptMatrix H b hb hH αFwd αInv ψ P i d) =
      encryptChannel H b hb hH αFwd αInv ψ P d := by
    ext i
    simp
  rw [decryptChannel_def, hcol, encryptChannel_def, pmfhtForward_pmfhtInverse_sub]

/-- Wrong-key decryption identity specialized to the end-to-end encryption output
`algEncryptionCompact`. -/
theorem decryptChannel_algEncryptionCompact_wrongOrder {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t : ℝ)
    (αFwd αInv αInv' : Fin 3 → ℝ) (ψ : Fin 3 → Fin N → ℝ) (d : Fin 3) :
    decryptChannel (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) αFwd αInv' ψ
        (algEncryptionCompact P b hb t αFwd αInv ψ) d =
      pmfhtInverse (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) (αFwd d)
        ((pmfhtMatrix (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t)
              (αInv' d - αInv d) *ᵥ
            diffuseSpectrum (encryptForwardChannel (pmhbMatrix P b t) b hb
              (pmhbMatrix_orthogonality P hb t) αFwd P d) (ψ d)) *
          star (chaoticPhaseMask (ψ d))) := by
  rw [algEncryptionCompact_def, decryptChannel_wrongOrder]

/-- Exact algebraic decryption: when `αInv' d = αInv d`, `decryptChannel` recovers the original
3D coordinate channel `ofRealVec (pointCloudChannel P d)` with zero error. -/
theorem decryptChannel_encryptMatrix_of_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1)
    (αFwd αInv αInv' : Fin 3 → ℝ) (ψ : Fin 3 → Fin N → ℝ)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {d : Fin 3} (hd : αInv' d = αInv d) :
    decryptChannel H b hb hH αFwd αInv' ψ (encryptMatrix H b hb hH αFwd αInv ψ P) d =
      ofRealVec (pointCloudChannel P d) := by
  rw [decryptChannel_wrongOrder, hd, sub_self, pmfhtMatrix_zero hb hH, Matrix.one_mulVec]
  have hdemod :
      diffuseSpectrum (encryptForwardChannel H b hb hH αFwd P d) (ψ d) *
        star (chaoticPhaseMask (ψ d)) =
      encryptForwardChannel H b hb hH αFwd P d := by
    ext n
    rw [Pi.mul_apply, diffuseSpectrum_apply, Pi.star_apply, mul_assoc, mul_star_chaoticPhaseMask,
      mul_one]
  rw [hdemod, encryptForwardChannel_def, pmfhtInverse_pmfhtForward]

/-- Exact decryption under the matching secret key `(αFwd, αInv, ψ)` for every channel `d`. -/
@[simp]
theorem decryptChannel_encryptMatrix {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    decryptChannel H b hb hH αFwd αInv ψ (encryptMatrix H b hb hH αFwd αInv ψ P) d =
      ofRealVec (pointCloudChannel P d) :=
  decryptChannel_encryptMatrix_of_eq hb hH αFwd αInv αInv ψ P rfl

/-- Exact decryption of `algEncryptionCompact` under the matching secret key `(αFwd, αInv, ψ)`
for every 3D point cloud `P` and coordinate channel `d ∈ {0, 1, 2}`. -/
@[simp]
theorem decryptChannel_algEncryptionCompact {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t : ℝ) (αFwd αInv : Fin 3 → ℝ)
    (ψ : Fin 3 → Fin N → ℝ) (d : Fin 3) :
    decryptChannel (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) αFwd αInv ψ
        (algEncryptionCompact P b hb t αFwd αInv ψ) d =
      ofRealVec (pointCloudChannel P d) := by
  rw [algEncryptionCompact_def, decryptChannel_encryptMatrix]

end DecryptionAndSensitivity

/-! ### 4. Concrete 3D Point Cloud Wrong-Key Non-Recovery Witness -/

section WrongKeyWitness

/-- Concrete 3-point cloud in `ℝ³` with pairwise distinct, non-collinear points `(1, 0, 2)`,
`(2, 1, 0)`, and `(0, 3, 1)`. -/
def encWitnessCloud : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 2], WithLp.toLp 2 ![2, 1, 0], WithLp.toLp 2 ![0, 3, 1]]

/-- Pairwise distinctness of the three 3D points in `encWitnessCloud`. -/
theorem encWitnessCloud_injective : Function.Injective encWitnessCloud := by
  intro i j hij
  have h0 := congrFun (congrArg WithLp.ofLp hij) 0
  fin_cases i <;> fin_cases j <;> solve | rfl | (exfalso; norm_num [encWitnessCloud] at h0)

/-- Positive non-uniform Voronoi mass weights `(1, 4, 9)` on `encWitnessCloud`. -/
def encWitnessWeights : Fin 3 → ℝ :=
  ![1, 4, 9]

theorem encWitnessWeights_pos : ∀ i : Fin 3, 0 < encWitnessWeights i := by
  intro i
  fin_cases i <;> norm_num [encWitnessWeights]

/-- `B`-orthonormal manifold harmonic basis matrix `diag(1, -1/2, 1/3)` on `encWitnessCloud`. -/
def encWitnessBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1 / 2, 1 / 3]

theorem encWitnessBasis_orth :
    encWitnessBasisᵀ * massMatrix encWitnessWeights * encWitnessBasis = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, massMatrix_apply, encWitnessBasis,
    Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        fin_cases i <;> norm_num [encWitnessWeights]
      · simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Forward fractional order key `[0.35, 0.72, 0.15]`. -/
def encWitnessAlphaFwd : Fin 3 → ℝ :=
  ![0.35, 0.72, 0.15]

/-- Secondary inverse fractional order key `[0.60, 0.20, 0.90]`. -/
def encWitnessAlphaInv : Fin 3 → ℝ :=
  ![0.60, 0.20, 0.90]

/-- Perturbed secondary inverse order key `[0.10, 0.20, 0.90]` modifying only the `x`-channel
order while keeping the `y`- and `z`-channel orders unchanged. -/
def encWitnessAlphaInvWrong : Fin 3 → ℝ :=
  ![0.10, 0.20, 0.90]

/-- Chaotic phase sequences generated from the Hénon map `(a = 1.4, b = 0.3)` initialized at
`(u₀ = 0.12, v₀ = 0.1)`. -/
def encWitnessPhase : Fin 3 → Fin 3 → ℝ :=
  fun _ n ↦ (henonIter 1.4 0.3 0.12 0.1 (n : ℕ)).1

private lemma massMatrixSqrtC_mulVec_apply {N : ℕ} (b : Fin N → ℝ) (u : Fin N → ℂ) (i : Fin N) :
    (massMatrixSqrtC b *ᵥ u) i = (Real.sqrt (b i) : ℂ) * u i := by
  simp only [Matrix.mulVec, dotProduct, massMatrixSqrtC_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma massMatrixInvSqrtC_mulVec_apply {N : ℕ} (b : Fin N → ℝ) (u : Fin N → ℂ)
    (i : Fin N) :
    (massMatrixInvSqrtC b *ᵥ u) i = ((Real.sqrt (b i))⁻¹ : ℂ) * u i := by
  simp only [Matrix.mulVec, dotProduct, massMatrixInvSqrtC_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem encWitness_pmfhtMatrix_eq (β : ℝ) :
    pmfhtMatrix encWitnessBasis encWitnessWeights encWitnessWeights_pos encWitnessBasis_orth β =
      Matrix.diagonal (fun i : Fin 3 ↦ (![(1 : ℂ), -1, 1] i) ^ (β : ℂ)) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDecomp :
      pmhtMatrixC encWitnessBasis encWitnessWeights =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal ![(1 : ℂ), -1, 1] *
          star (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [pmhtMatrixC_def, pmhtMatrix_def, star_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, encWitnessBasis,
      Matrix.diagonal_apply, massMatrixSqrt_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp [encWitnessWeights, hsqrt4, hsqrt9]
      · simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simpa only [star_one, Matrix.one_mul, Matrix.mul_one] using
    pmfhtMatrix_eq_of_unitary_decomp encWitnessWeights_pos encWitnessBasis_orth
      (Submonoid.one_mem _) hDecomp β

/-- Exact recovery of all three 3D coordinate channels on `encWitnessCloud` under the matching
key `(encWitnessAlphaFwd, encWitnessAlphaInv, encWitnessPhase)`. -/
theorem encWitness_exact_decryption (d : Fin 3) :
    decryptChannel encWitnessBasis encWitnessWeights encWitnessWeights_pos encWitnessBasis_orth
        encWitnessAlphaFwd encWitnessAlphaInv encWitnessPhase
        (encryptMatrix encWitnessBasis encWitnessWeights encWitnessWeights_pos
          encWitnessBasis_orth encWitnessAlphaFwd encWitnessAlphaInv encWitnessPhase
          encWitnessCloud) d =
      ofRealVec (pointCloudChannel encWitnessCloud d) :=
  decryptChannel_encryptMatrix encWitnessWeights_pos encWitnessBasis_orth
    encWitnessAlphaFwd encWitnessAlphaInv encWitnessPhase encWitnessCloud d

/-- Perturbing only the first secondary inverse order from `0.60` to `0.10` leaves channels `1`
and `2` intact while strictly preventing recovery of channel `0`. -/
theorem encWitness_wrongKey_nonrecovery :
    encWitnessAlphaInvWrong 0 ≠ encWitnessAlphaInv 0 ∧
    encWitnessAlphaInvWrong 1 = encWitnessAlphaInv 1 ∧
    encWitnessAlphaInvWrong 2 = encWitnessAlphaInv 2 ∧
    decryptChannel encWitnessBasis encWitnessWeights encWitnessWeights_pos encWitnessBasis_orth
        encWitnessAlphaFwd encWitnessAlphaInvWrong encWitnessPhase
        (encryptMatrix encWitnessBasis encWitnessWeights encWitnessWeights_pos
          encWitnessBasis_orth encWitnessAlphaFwd encWitnessAlphaInv encWitnessPhase
          encWitnessCloud) 0 ≠
      ofRealVec (pointCloudChannel encWitnessCloud 0) := by
  refine ⟨by norm_num [encWitnessAlphaInvWrong, encWitnessAlphaInv],
    by norm_num [encWitnessAlphaInvWrong, encWitnessAlphaInv],
    by norm_num [encWitnessAlphaInvWrong, encWitnessAlphaInv], ?_⟩
  intro hEq
  have h1 := congrFun hEq 1
  rw [decryptChannel_wrongOrder, pmfhtInverse_def, encryptForwardChannel_def, pmfhtForward_def,
    encWitness_pmfhtMatrix_eq (-encWitnessAlphaFwd 0),
    encWitness_pmfhtMatrix_eq (encWitnessAlphaInvWrong 0 - encWitnessAlphaInv 0),
    encWitness_pmfhtMatrix_eq (encWitnessAlphaFwd 0)] at h1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval1 :
      (massMatrixInvSqrtC encWitnessWeights *ᵥ
        (Matrix.diagonal
            (fun i : Fin 3 ↦ (![(1 : ℂ), -1, 1] i) ^ ((-encWitnessAlphaFwd 0 : ℝ) : ℂ)) *ᵥ
          ((Matrix.diagonal (fun i : Fin 3 ↦
              (![(1 : ℂ), -1, 1] i) ^
                ((encWitnessAlphaInvWrong 0 - encWitnessAlphaInv 0 : ℝ) : ℂ)) *ᵥ
            diffuseSpectrum
              (Matrix.diagonal (fun i : Fin 3 ↦
                  (![(1 : ℂ), -1, 1] i) ^ (encWitnessAlphaFwd 0 : ℂ)) *ᵥ
                (massMatrixSqrtC encWitnessWeights *ᵥ
                  ofRealVec (pointCloudChannel encWitnessCloud 0)))
              (encWitnessPhase 0)) *
            star (chaoticPhaseMask (encWitnessPhase 0))))) 1 =
      (2 : ℂ) * (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by
    rw [massMatrixInvSqrtC_mulVec_apply]
    simp only [Matrix.mulVec_diagonal, Pi.mul_apply, Pi.star_apply, diffuseSpectrum_apply,
      massMatrixSqrtC_mulVec_apply, ofRealVec_apply, pointCloudChannel_apply, encWitnessWeights,
      encWitnessCloud, encWitnessAlphaInvWrong, encWitnessAlphaInv, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_toLp, hsqrt4]
    have hmask : chaoticPhaseMask (encWitnessPhase 0) 1 *
        star (chaoticPhaseMask (encWitnessPhase 0) 1) = 1 :=
      mul_star_chaoticPhaseMask (encWitnessPhase 0) 1
    have hsub : ((0.10 - 0.60 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    have hcancel :
        (-1 : ℂ) ^ ((-encWitnessAlphaFwd 0 : ℝ) : ℂ) *
          (-1 : ℂ) ^ (encWitnessAlphaFwd 0 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hne, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero,
        Complex.cpow_zero]
    rw [hsub]
    calc ((2 : ℂ)⁻¹) *
          ((-1 : ℂ) ^ ((-encWitnessAlphaFwd 0 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) *
              ((-1 : ℂ) ^ (encWitnessAlphaFwd 0 : ℂ) * ((2 : ℝ) * (2 : ℝ)) *
                chaoticPhaseMask (encWitnessPhase 0) 1) *
              star (chaoticPhaseMask (encWitnessPhase 0) 1)))
        = ((2 : ℂ)⁻¹) * ((2 : ℝ) * (2 : ℝ)) *
            ((-1 : ℂ) ^ ((-encWitnessAlphaFwd 0 : ℝ) : ℂ) *
              (-1 : ℂ) ^ (encWitnessAlphaFwd 0 : ℂ)) *
            (chaoticPhaseMask (encWitnessPhase 0) 1 *
              star (chaoticPhaseMask (encWitnessPhase 0) 1)) *
            (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (2 : ℂ) * (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by
          rw [hcancel, hmask]
          push_cast
          norm_num
  rw [hval1] at h1
  simp only [ofRealVec_apply, pointCloudChannel_apply, encWitnessCloud, Matrix.cons_val_one,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Complex.ofReal_ofNat] at h1
  have hpow1 : (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) = 1 :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h1.trans (mul_one 2).symm)
  have hsq : (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) = -1 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hexp : ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) = -1 := by push_cast; norm_num
    rw [hexp, Complex.cpow_neg_one]
    norm_num
  rw [hpow1, mul_one] at hsq
  norm_num at hsq

end WrongKeyWitness

end Papers.arxiv_2605_00042
