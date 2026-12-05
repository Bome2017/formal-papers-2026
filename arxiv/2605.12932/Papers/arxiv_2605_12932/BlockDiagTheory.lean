module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12932.Defs

/-!
# Principal Tensor Block-Diagonalization Model, Gauge Invariance, Specializations, and NPDo Theory

Formalization of the principal tensor block-diagonalization (PTBD) optimization model, unitary
block-diagonal gauge invariance, classical tensor decomposition specializations, and alternating
NPDo theory from *An NPDo Approach for Tensor Block-Diagonalization* (`arXiv:2605.12932`), proved
under standard Lean axioms inside `namespace Papers.arxiv_2605_12932`:

1. **Reconstruction and least-squares equivalence**: sequential contractions via
   `Matrix.seqModeProd`, rank-block sum expansion, Pythagorean identity
   `ptbdApproxErrSq = ‖B‖_F^2 - ptbdObj`, and least-squares equivalence over `stiefelTupleSet`.
2. **Block-diagonal unitary gauge invariance and non-uniqueness**: `blockDiagMatrix`,
   `blockDiagUnitary`, invariance of `ptbdObj`, and maximizer non-uniqueness when `1 < b ℓ₀ s₀`.
3. **Tucker, PTSVD, and rank-1 specializations**: reductions to `Matrix.TuckerDecomp` (`t = 1`),
   principal tensor SVD (`b ℓ s = 1`), and rank-1 approximation (`t = 1`, `k ℓ = 1`).
4. **Gradient structure, ascent bounds, constructive sweep, KKT necessity, and residuals**:
   associative product `C_{ℓ s} (C_{ℓ s}ᴴ P_{ℓ s})`, partial Fréchet derivative, repaired NPDo
   ascent bounds with complex Stiefel counterexamples, constructive alternating trajectories
   (`altNPDoStep`, `altNPDoSeq`), polar-KKT necessity at global maximizers, and stopping residuals.

## Main declarations

* `Papers.arxiv_2605_12932.coreTensor_eq_seqModeProd`,
  `Papers.arxiv_2605_12932.multilinearContract_blockDiag_eq_sum`,
  `Papers.arxiv_2605_12932.ptbdApproxErrSq_eq_sub_ptbdObj`,
  `Papers.arxiv_2605_12932.isMaxOn_ptbdObj_iff_isMinOn_ptbdApproxErrSq`.
* `Papers.arxiv_2605_12932.blockDiagMatrix`, `Papers.arxiv_2605_12932.blockDiagUnitary`,
  `Papers.arxiv_2605_12932.ptbdObj_mul_blockDiagMatrix`,
  `Papers.arxiv_2605_12932.exists_ne_isMaxOn_ptbdObj_of_one_lt_block`.
* `Papers.arxiv_2605_12932.tuckerDecompOfPTBD`, `Papers.arxiv_2605_12932.ptbdObj_tucker`,
  `Papers.arxiv_2605_12932.ptbdObj_ptsvd`, `Papers.arxiv_2605_12932.ptbdObj_rankOne`.
* `Papers.arxiv_2605_12932.hasFDerivAt_ptbdObj_update`,
  `Papers.arxiv_2605_12932.ptbdObj_update_ge_add_two_mul`,
  `Papers.arxiv_2605_12932.ptbdObj_ansatz_counterexample_neg_eta`,
  `Papers.arxiv_2605_12932.ptbdScaledGrad_trace_not_real_complex`.
* `Papers.arxiv_2605_12932.altNPDoStep`, `Papers.arxiv_2605_12932.altNPDoSeq`,
  `Papers.arxiv_2605_12932.exists_isAltNPDoSeq`, `Papers.arxiv_2605_12932.kktStopResidual`,
  `Papers.arxiv_2605_12932.exists_isMaxOn_ptbdObj`, `Papers.arxiv_2605_12932.gsStopResidual`,
  `Papers.arxiv_2605_12932.isPTBDPolarKKT_of_isMaxOn`,
  `Papers.arxiv_2605_12932.kktStopResidual_eq_zero_iff`.

## Source correspondence

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`): Section 1
  (`\label{sec:intro}`, lines 385--440, `\eqref{eq:j-times}`--`\eqref{eq:opt-TD}`); Section 3.1
  (`\label{ssec:NPDo-alt:PBTD}`, lines 611--852, `\eqref{eq:f(P+E)}`, `\eqref{eq:scrH-NPDo}`,
  Theorem `\label{thm:f(UVW)-Ansatz}`, Theorem `\label{thm:maximizer-BTSVD}`,
  Algorithm `\label{alg:NPDo:PBTD}`, Remark `\label{rk:polar-nonuniqueness}`,
  `\eqref{eq:stop-BTSVD}`--`\eqref{eq:stop-BTSVD'}`); Section 4.1 discussion (lines 1402--1469).

## Formalization Notes

- Theorem `\label{thm:f(UVW)-Ansatz}` (`\eqref{eq:f(P1toPm)-Ansatz-1}`, lines 709--719) omits
  `RCLike.re` over `ℂ` (`ptbdScaledGrad_trace_not_real_complex`) and uses `ℋ_ℓ` without the
  Euclidean gradient factor `2`, yielding `f(P) + 2 * η_ℓ` (`ptbdObj_update_ge_add_two_mul`) and
  failing for `η_ℓ < 0` (`ptbdObj_ansatz_counterexample_neg_eta`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Sequential Contractions, Rank-Block Decomposition, and Least-Squares Equivalence -/

section ReconstructionAndLeastSquares

/-- Sequential mode-contraction representation of `coreTensor` via `Matrix.seqModeProd`. -/
theorem coreTensor_eq_seqModeProd {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (P : FactorTuple 𝕜 n k) :
    coreTensor B P = Matrix.castDimTensor (Matrix.seqModeProdDim_self n k)
      (Matrix.seqModeProd (fun ℓ ↦ (P ℓ)ᴴ) B m le_rfl) := by
  rw [coreTensor_def, ← Matrix.seqModeProd_eq_multilinearContract]

/-- Sequential mode-contraction representation of `multilinearContract P (blockDiag b hk T)`. -/
theorem multilinearContract_blockDiag_eq_seqModeProd {𝕜 : Type*} [CommSemiring 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    Matrix.multilinearContract P (blockDiag b hk T) = Matrix.castDimTensor
      (Matrix.seqModeProdDim_self k n) (Matrix.seqModeProd P (blockDiag b hk T) m le_rfl) :=
  (Matrix.seqModeProd_eq_multilinearContract P (blockDiag b hk T)).symm

/-- Decomposition of `blockDiag b hk T` (`1 ≤ m`) into its `t` embedded diagonal core blocks. -/
theorem blockDiag_eq_sum_multilinearContract {𝕜 : Type*} [CommSemiring 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    blockDiag b hk T = ∑ s : Fin t,
      Matrix.multilinearContract (fun ℓ ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s)
        (diagCoreBlock b hk T s) := by
  classical
  have happly : ∀ (s : Fin t) (idx : (ℓ : Fin m) → Fin (k ℓ)),
      Matrix.multilinearContract (fun ℓ ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s)
          (diagCoreBlock b hk T s) idx =
        if IsInDiagBlock b hk s idx then T idx else 0 := fun s idx ↦ by
    rw [Matrix.multilinearContract_apply]
    split_ifs with hs
    · rw [isInDiagBlock_iff] at hs; choose α hα using hs
      rw [Finset.sum_eq_single α]
      · have hp : (∏ ℓ : Fin m, blockColSelector 𝕜 (b ℓ) (hk ℓ) s (idx ℓ) (α ℓ)) = 1 :=
          Finset.prod_eq_one fun ℓ _ ↦ by simp [hα ℓ]
        rw [hp, one_mul, diagCoreBlock_apply]; exact congrArg T (funext hα)
      · intro α' _ hne
        have ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin m, α' ℓ ≠ α ℓ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hz : blockColSelector 𝕜 (b ℓ) (hk ℓ) s (idx ℓ) (α' ℓ) = 0 := by
          rw [blockColSelector_apply, ← hα ℓ]
          exact ite_eq_right_iff.mpr fun heq ↦
            (hℓ ((blockEmbed (b ℓ) (hk ℓ) s).injective heq.symm)).elim
        rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hz, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ α)).elim
    · rw [isInDiagBlock_iff] at hs; push Not at hs; obtain ⟨ℓ, hℓ⟩ := hs
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hz : blockColSelector 𝕜 (b ℓ) (hk ℓ) s (idx ℓ) (α ℓ) = 0 := by
        rw [blockColSelector_apply]
        exact ite_eq_right_iff.mpr fun heq ↦ (hℓ (α ℓ) heq.symm).elim
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hz, zero_mul]
  ext idx; simp only [Finset.sum_apply, happly]
  by_cases hex : ∃ s : Fin t, IsInDiagBlock b hk s idx
  · obtain ⟨s₀, hs₀⟩ := hex
    rw [blockDiag_apply_of_mem b hk T ⟨s₀, hs₀⟩, Finset.sum_eq_single s₀]
    · exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hs₀).elim).symm
    · intro s _ hne
      exact ite_eq_right_iff.mpr fun hs ↦ (hne (isInDiagBlock_unique hm b hk hs hs₀)).elim
    · intro hmem; exact (hmem (Finset.mem_univ s₀)).elim
  · rw [blockDiag_apply_of_not_mem b hk T hex]
    exact (Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hs ↦ (hex ⟨s, hs⟩).elim).symm

/-- Rank-block reconstruction identity (`1 ≤ m`): contracting `blockDiag b hk T` along `P` equals
the sum over `s : Fin t` of contracting `diagCoreBlock b hk T s` along `colBlock (b ℓ) (hk ℓ)
(P ℓ) s`. -/
theorem multilinearContract_blockDiag_eq_sum {𝕜 : Type*} [CommSemiring 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {n k : Fin m → ℕ} (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    Matrix.multilinearContract P (blockDiag b hk T) =
      ∑ s : Fin t, Matrix.multilinearContract
        (fun ℓ ↦ colBlock (b ℓ) (hk ℓ) (P ℓ) s) (diagCoreBlock b hk T s) := by
  rw [blockDiag_eq_sum_multilinearContract hm b hk T, Matrix.multilinearContract_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.multilinearContract_multilinearContract]; simp only [colBlock_def]

section LeastSquares

variable {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}

/-- Orthogonal Pythagorean identity: for `P ∈ stiefelTupleSet 𝕜 n k`,
`ptbdApproxErrSq B b hk P = tensorFrobNorm B ^ 2 - ptbdObj B b hk P`. -/
theorem ptbdApproxErrSq_eq_sub_ptbdObj (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    ptbdApproxErrSq B b hk P = tensorFrobNorm B ^ 2 - ptbdObj B b hk P := by
  classical
  let D := blockDiag b hk (coreTensor B P)
  let B_hat := Matrix.multilinearContract P D
  have hU : ∀ ℓ, (P ℓ).IsUnitaryCols := mem_stiefelTupleSet_iff.mp hP
  have hinner : ⟪WithLp.toLp 2 D, WithLp.toLp 2 (coreTensor B P)⟫_𝕜 =
      ⟪WithLp.toLp 2 D, WithLp.toLp 2 D⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [D]
    by_cases h : ∃ s : Fin t, IsInDiagBlock b hk s idx
    · rw [blockDiag_apply_of_mem b hk _ h]
    · rw [blockDiag_apply_of_not_mem b hk _ h]; simp
  have horth : ⟪WithLp.toLp 2 B_hat, WithLp.toLp 2 (B - B_hat)⟫_𝕜 = 0 := by
    rw [WithLp.toLp_sub, inner_sub_right, inner_multilinearContract_eq, ← coreTensor_def,
      hinner, inner_multilinearContract_of_isUnitaryCols hU, sub_self]
  have hB_decomp : WithLp.toLp 2 B = WithLp.toLp 2 B_hat + WithLp.toLp 2 (B - B_hat) := by
    rw [← WithLp.toLp_add, add_sub_cancel]
  have hpyth : tensorFrobNorm B ^ 2 = tensorFrobNorm B_hat ^ 2 + ptbdApproxErrSq B b hk P := by
    rw [tensorFrobNorm_def, tensorFrobNorm_def, ptbdApproxErrSq_def, tensorFrobNorm_def,
      hB_decomp, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
  have hnorm_hat : tensorFrobNorm B_hat ^ 2 = ptbdObj B b hk P := by
    rw [ptbdObj_def, tensorFrobNorm_multilinearContract_of_isUnitaryCols hU]
  linarith

/-- Upper bound `ptbdObj B b hk P ≤ tensorFrobNorm B ^ 2` for `P ∈ stiefelTupleSet 𝕜 n k`. -/
theorem ptbdObj_le_tensorFrobNorm_sq (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k} (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    ptbdObj B b hk P ≤ tensorFrobNorm B ^ 2 := by
  have herr : 0 ≤ ptbdApproxErrSq B b hk P := by rw [ptbdApproxErrSq_def]; exact sq_nonneg _
  linarith [ptbdApproxErrSq_eq_sub_ptbdObj B b hk hP]

/-- Equivalence between maximizing `ptbdObj` and minimizing `ptbdApproxErrSq` over
`stiefelTupleSet 𝕜 n k`. -/
theorem isMaxOn_ptbdObj_iff_isMinOn_ptbdApproxErrSq (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P ↔
      IsMinOn (ptbdApproxErrSq B b hk) (stiefelTupleSet 𝕜 n k) P := by
  refine ⟨fun hmax Q hQ ↦ ?_, fun hmin Q hQ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ptbdApproxErrSq_eq_sub_ptbdObj B b hk hP,
      ptbdApproxErrSq_eq_sub_ptbdObj B b hk hQ]
    linarith [Set.mem_ofPred_eq.mp (hmax hQ)]
  · have hle := Set.mem_ofPred_eq.mp (hmin hQ)
    rw [ptbdApproxErrSq_eq_sub_ptbdObj B b hk hP, ptbdApproxErrSq_eq_sub_ptbdObj B b hk hQ] at hle
    rw [Set.mem_ofPred_eq]; linarith

end LeastSquares

end ReconstructionAndLeastSquares

/-! ### 2. Block-Diagonal Unitary Gauge Invariance and Non-Uniqueness of Maximizers -/

section UnitaryGaugeInvariance

section BlockDiagMatrix

variable {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]

/-- Per-mode block-diagonal matrix `∑_s J_s Q_s J_sᴴ` assembled from diagonal blocks `Q_s`. -/
def blockDiagMatrix {t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k)
    (Q : (s : Fin t) → Matrix (Fin (b s)) (Fin (b s)) 𝕜) : Matrix (Fin k) (Fin k) 𝕜 :=
  ∑ s : Fin t, blockColSelector 𝕜 b hk s * Q s * (blockColSelector 𝕜 b hk s)ᴴ

theorem blockDiagMatrix_def {t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k)
    (Q : (s : Fin t) → Matrix (Fin (b s)) (Fin (b s)) 𝕜) :
    blockDiagMatrix b hk Q =
      ∑ s : Fin t, blockColSelector 𝕜 b hk s * Q s * (blockColSelector 𝕜 b hk s)ᴴ := Eq.refl _

/-- Tuple of mode-wise block-diagonal gauge matrices `fun ℓ ↦ blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)`.
-/
def blockDiagUnitary {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜) :
    FactorTuple 𝕜 k k :=
  fun ℓ ↦ blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)

theorem blockDiagUnitary_def {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜) :
    blockDiagUnitary b hk Q = fun ℓ ↦ blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ) := Eq.refl _

@[simp, grind =] theorem blockDiagUnitary_apply {m t : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜) (ℓ : Fin m) :
    blockDiagUnitary b hk Q ℓ = blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ) := Eq.refl _

@[simp] theorem blockDiagMatrix_one {t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k) :
    blockDiagMatrix b hk (fun s ↦ (1 : Matrix (Fin (b s)) (Fin (b s)) 𝕜)) = 1 := by
  simp_rw [blockDiagMatrix_def, Matrix.mul_one, sum_blockColSelector_mul_conjTranspose]

@[simp] theorem blockDiagMatrix_mul_blockColSelector {t k : ℕ} (b : Fin t → ℕ)
    (hk : ∑ s : Fin t, b s = k) (Q : (s : Fin t) → Matrix (Fin (b s)) (Fin (b s)) 𝕜) (s : Fin t) :
    blockDiagMatrix b hk Q * blockColSelector 𝕜 b hk s = blockColSelector 𝕜 b hk s * Q s := by
  rw [blockDiagMatrix_def, Matrix.sum_mul]
  refine (Finset.sum_eq_single s (fun s' _ hs' ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ s)).elim)).trans ?_
  · rw [Matrix.mul_assoc, conjTranspose_blockColSelector_mul_of_ne 𝕜 b hk hs', Matrix.mul_zero]
  · rw [Matrix.mul_assoc, isUnitaryCols_iff.mp (isUnitaryCols_blockColSelector 𝕜 b hk s),
      Matrix.mul_one]

@[simp]
theorem colBlock_mul_blockDiagMatrix {n t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k)
    (P : Matrix (Fin n) (Fin k) 𝕜) (Q : (s : Fin t) → Matrix (Fin (b s)) (Fin (b s)) 𝕜)
    (s : Fin t) :
    colBlock b hk (P * blockDiagMatrix b hk Q) s = colBlock b hk P s * Q s := by
  rw [colBlock_def, Matrix.mul_assoc, blockDiagMatrix_mul_blockColSelector, ← Matrix.mul_assoc,
    ← colBlock_def]

/-- If every diagonal block `Q s` has unitary columns, so does `blockDiagMatrix b hk Q`. -/
theorem isUnitaryCols_blockDiagMatrix {t k : ℕ} (b : Fin t → ℕ) (hk : ∑ s : Fin t, b s = k)
    {Q : (s : Fin t) → Matrix (Fin (b s)) (Fin (b s)) 𝕜} (hQ : ∀ s, (Q s).IsUnitaryCols) :
    (blockDiagMatrix b hk Q).IsUnitaryCols := by
  rw [isUnitaryCols_iff, blockDiagMatrix_def, conjTranspose_sum, Matrix.sum_mul]
  have hterm : ∀ s₁ : Fin t,
      ((blockColSelector 𝕜 b hk s₁ * Q s₁ * (blockColSelector 𝕜 b hk s₁)ᴴ)ᴴ *
        ∑ s₂ : Fin t, blockColSelector 𝕜 b hk s₂ * Q s₂ * (blockColSelector 𝕜 b hk s₂)ᴴ) =
        blockColSelector 𝕜 b hk s₁ * (blockColSelector 𝕜 b hk s₁)ᴴ := fun s₁ ↦ by
    rw [Matrix.mul_sum, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    refine (Finset.sum_eq_single s₁ (fun s₂ _ hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ s₁)).elim)).trans ?_
    · have hzero := conjTranspose_blockColSelector_mul_of_ne 𝕜 b hk hne.symm
      calc (blockColSelector 𝕜 b hk s₁ * ((Q s₁)ᴴ * (blockColSelector 𝕜 b hk s₁)ᴴ)) *
            (blockColSelector 𝕜 b hk s₂ * Q s₂ * (blockColSelector 𝕜 b hk s₂)ᴴ)
          = blockColSelector 𝕜 b hk s₁ * (Q s₁)ᴴ *
              ((blockColSelector 𝕜 b hk s₁)ᴴ * blockColSelector 𝕜 b hk s₂) * Q s₂ *
              (blockColSelector 𝕜 b hk s₂)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero]; simp
    · calc (blockColSelector 𝕜 b hk s₁ * ((Q s₁)ᴴ * (blockColSelector 𝕜 b hk s₁)ᴴ)) *
            (blockColSelector 𝕜 b hk s₁ * Q s₁ * (blockColSelector 𝕜 b hk s₁)ᴴ)
          = blockColSelector 𝕜 b hk s₁ * (Q s₁)ᴴ *
              ((blockColSelector 𝕜 b hk s₁)ᴴ * blockColSelector 𝕜 b hk s₁) * Q s₁ *
              (blockColSelector 𝕜 b hk s₁)ᴴ := by simp only [Matrix.mul_assoc]
        _ = blockColSelector 𝕜 b hk s₁ * ((Q s₁)ᴴ * Q s₁) *
              (blockColSelector 𝕜 b hk s₁)ᴴ := by
            rw [isUnitaryCols_iff.mp (isUnitaryCols_blockColSelector 𝕜 b hk s₁), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = blockColSelector 𝕜 b hk s₁ * (blockColSelector 𝕜 b hk s₁)ᴴ := by
            rw [isUnitaryCols_iff.mp (hQ s₁), Matrix.mul_one]
  simp_rw [hterm, sum_blockColSelector_mul_conjTranspose]

end BlockDiagMatrix

/-- Right-multiplying `P ∈ stiefelTupleSet 𝕜 n k` by block-diagonal unitary factors preserves
membership in `stiefelTupleSet 𝕜 n k`. -/
theorem mul_blockDiagMatrix_mem_stiefelTupleSet {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {m t : ℕ} {n k : Fin m → ℕ} (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    {P : FactorTuple 𝕜 n k} (hP : P ∈ stiefelTupleSet 𝕜 n k)
    {Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜}
    (hQ : ∀ ℓ s, (Q ℓ s).IsUnitaryCols) :
    (fun ℓ ↦ P ℓ * blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)) ∈ stiefelTupleSet 𝕜 n k :=
  mem_stiefelTupleSet_iff.mpr fun ℓ ↦
    (mem_stiefelTupleSet_iff.mp hP ℓ).mul (isUnitaryCols_blockDiagMatrix (b ℓ) (hk ℓ) (hQ ℓ))

private theorem isUnitaryCols_conjTranspose_of_square {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {d : ℕ} {M : Matrix (Fin d) (Fin d) 𝕜} (hM : M.IsUnitaryCols) : Mᴴ.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp (isUnitaryCols_iff.mp hM)

/-- Block-diagonal unitary gauge invariance of `ptbdObj` (`1 ≤ m`). -/
theorem ptbdObj_mul_blockDiagMatrix {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k)
    {Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜}
    (hQ : ∀ ℓ s, (Q ℓ s).IsUnitaryCols) :
    ptbdObj B b hk (fun ℓ ↦ P ℓ * blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)) = ptbdObj B b hk P := by
  rw [ptbdObj_eq_sum_block_contraction hm, ptbdObj_eq_sum_block_contraction hm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcol : (fun ℓ ↦ (colBlock (b ℓ) (hk ℓ) (P ℓ * blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)) s)ᴴ) =
      fun ℓ ↦ (Q ℓ s)ᴴ * (colBlock (b ℓ) (hk ℓ) (P ℓ) s)ᴴ :=
    funext fun ℓ ↦ by rw [colBlock_mul_blockDiagMatrix, conjTranspose_mul]
  rw [hcol, ← Matrix.multilinearContract_multilinearContract,
    tensorFrobNorm_multilinearContract_of_isUnitaryCols
      (fun ℓ ↦ isUnitaryCols_conjTranspose_of_square (hQ ℓ s))]

/-- Block-diagonal unitary gauge transformations preserve global maximizers of `ptbdObj` on
`stiefelTupleSet 𝕜 n k` (`1 ≤ m`). -/
theorem isMaxOn_ptbdObj_mul_blockDiagMatrix {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} (hm : 1 ≤ m)
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k}
    (hmax : IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P)
    {Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜}
    (hQ : ∀ ℓ s, (Q ℓ s).IsUnitaryCols) :
    IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k)
      (fun ℓ ↦ P ℓ * blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ)) := fun _ hP' ↦ by
  rw [Set.mem_ofPred_eq, ptbdObj_mul_blockDiagMatrix hm B b hk P hQ]
  exact Set.mem_ofPred_eq.mp (hmax hP')

/-- Inherent non-uniqueness of PTBD global maximizers: whenever some partition block satisfies
`1 < b ℓ₀ s₀`, every global maximizer `P_star ∈ stiefelTupleSet 𝕜 n k` admits a distinct global
maximizer `P_star' ≠ P_star` in `stiefelTupleSet 𝕜 n k`. -/
theorem exists_ne_isMaxOn_ptbdObj_of_one_lt_block {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {ℓ₀ : Fin m} {s₀ : Fin t} (hb : 1 < b ℓ₀ s₀)
    {P_star : FactorTuple 𝕜 n k} (hP : P_star ∈ stiefelTupleSet 𝕜 n k)
    (hmax : IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P_star) :
    ∃ P_star' ∈ stiefelTupleSet 𝕜 n k,
      P_star' ≠ P_star ∧ IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P_star' := by
  have hm : 1 ≤ m := by have := ℓ₀.2; omega
  let r₀ : Fin (b ℓ₀ s₀) := ⟨0, by omega⟩
  let r₁ : Fin (b ℓ₀ s₀) := ⟨1, hb⟩
  let swapMat : Matrix (Fin (b ℓ₀ s₀)) (Fin (b ℓ₀ s₀)) 𝕜 := Matrix.colSelection (Equiv.swap r₀ r₁)
  let Q : (ℓ : Fin m) → (s : Fin t) → Matrix (Fin (b ℓ s)) (Fin (b ℓ s)) 𝕜 :=
    fun ℓ s ↦ if hℓ : ℓ = ℓ₀ then if hs : s = s₀ then (hℓ ▸ hs ▸ swapMat) else 1 else 1
  have hQ : ∀ ℓ s, (Q ℓ s).IsUnitaryCols := fun ℓ s ↦ by
    dsimp only [Q]; split_ifs with hℓ hs
    · subst hℓ; subst hs
      exact Matrix.isUnitaryCols_colSelection_of_injective (Equiv.swap r₀ r₁).injective
    · exact Matrix.isUnitaryCols_one
    · exact Matrix.isUnitaryCols_one
  refine ⟨fun ℓ ↦ P_star ℓ * blockDiagMatrix (b ℓ) (hk ℓ) (Q ℓ),
    mul_blockDiagMatrix_mem_stiefelTupleSet b hk hP hQ, fun heq ↦ ?_,
    isMaxOn_ptbdObj_mul_blockDiagMatrix hm B b hk hmax hQ⟩
  have hmode := congrFun heq ℓ₀
  have hU₀ := isUnitaryCols_iff.mp (mem_stiefelTupleSet_iff.mp hP ℓ₀)
  have hdiag : blockDiagMatrix (b ℓ₀) (hk ℓ₀) (Q ℓ₀) = 1 := by
    calc blockDiagMatrix (b ℓ₀) (hk ℓ₀) (Q ℓ₀)
        = (P_star ℓ₀)ᴴ * (P_star ℓ₀ * blockDiagMatrix (b ℓ₀) (hk ℓ₀) (Q ℓ₀)) := by
            rw [← Matrix.mul_assoc, hU₀, Matrix.one_mul]
      _ = 1 := by rw [hmode, hU₀]
  have hblk : Q ℓ₀ s₀ = 1 := by
    have hmul := congrArg (fun M ↦ (blockColSelector 𝕜 (b ℓ₀) (hk ℓ₀) s₀)ᴴ *
      (M * blockColSelector 𝕜 (b ℓ₀) (hk ℓ₀) s₀)) hdiag
    rw [blockDiagMatrix_mul_blockColSelector, ← Matrix.mul_assoc,
      isUnitaryCols_iff.mp (isUnitaryCols_blockColSelector 𝕜 (b ℓ₀) (hk ℓ₀) s₀),
      Matrix.one_mul, Matrix.one_mul,
      isUnitaryCols_iff.mp (isUnitaryCols_blockColSelector 𝕜 (b ℓ₀) (hk ℓ₀) s₀)] at hmul
    exact hmul
  have hQ00 : Q ℓ₀ s₀ r₀ r₀ = swapMat r₀ r₀ := by simp [Q]
  have hr01 : r₀ ≠ r₁ := by simp [r₀, r₁]
  rw [hblk] at hQ00; simp [swapMat, Matrix.colSelection_apply, Equiv.swap_apply_left, hr01] at hQ00

end UnitaryGaugeInvariance

/-! ### 3. Special Cases: Tucker Decomposition, PTSVD, and Rank-1 Approximation -/

section SpecialCases

/-- For a single block (`t = 1`), every multi-index lies in diagonal block `0`. -/
theorem isInDiagBlock_tucker {m : ℕ} {k : Fin m → ℕ} (b : Fin m → Fin 1 → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (idx : (ℓ : Fin m) → Fin (k ℓ)) : IsInDiagBlock b hk 0 idx := by
  rw [isInDiagBlock_iff]; intro ℓ; have hb0 : b ℓ 0 = k ℓ := by simpa using hk ℓ
  exact ⟨⟨(idx ℓ).1, by have := (idx ℓ).2; omega⟩,
    Fin.ext (by rw [blockEmbed_val, blockOffset_zero, zero_add])⟩

/-- Single-block Tucker specialization (`t = 1`): `blockDiag b hk` is the identity map. -/
@[simp] theorem blockDiag_tucker {𝕜 : Type*} [Zero 𝕜] {m : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin 1 → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    blockDiag b hk T = T :=
  funext fun idx ↦ blockDiag_apply_of_mem b hk T ⟨0, isInDiagBlock_tucker b hk idx⟩

/-- Single-block Tucker specialization (`t = 1`): every core tensor is block-diagonal. -/
theorem isBlockDiagTensor_tucker {𝕜 : Type*} [Zero 𝕜] {m : ℕ} {k : Fin m → ℕ}
    (b : Fin m → Fin 1 → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (T : ((ℓ : Fin m) → Fin (k ℓ)) → 𝕜) :
    IsBlockDiagTensor b hk T :=
  (isBlockDiagTensor_iff_blockDiag_eq b hk T).mpr (blockDiag_tucker b hk T)

/-- Single-block Tucker specialization (`t = 1`): `ptbdObj B b hk P = ‖coreTensor B P‖_F^2`. -/
theorem ptbdObj_tucker {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin 1 → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    ptbdObj B b hk P = tensorFrobNorm (coreTensor B P) ^ 2 := by rw [ptbdObj_def, blockDiag_tucker]

section TuckerCarrier

variable {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
  (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (P : FactorTuple 𝕜 n k)

/-- Canonical `Matrix.TuckerDecomp` associated with `B` and factor tuple `P`. -/
def tuckerDecompOfPTBD : Matrix.TuckerDecomp m n k 𝕜 := ⟨coreTensor B P, P⟩

@[simp] theorem tuckerDecompOfPTBD_core : (tuckerDecompOfPTBD B P).core = coreTensor B P :=
  Eq.refl _

@[simp] theorem tuckerDecompOfPTBD_factors : (tuckerDecompOfPTBD B P).factors = P := Eq.refl _

end TuckerCarrier

/-- Over `ℝ`, `P ∈ stiefelTupleSet ℝ n k` gives `(tuckerDecompOfPTBD B P).IsOrthogonal`. -/
theorem isOrthogonal_tuckerDecompOfPTBD {m : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℝ) {P : FactorTuple ℝ n k} (hP : P ∈ stiefelTupleSet ℝ n k) :
    (tuckerDecompOfPTBD B P).IsOrthogonal :=
  Matrix.TuckerDecomp.isOrthogonal_iff.mpr fun ℓ ↦
    (Matrix.isUnitaryCols_real_iff_isOrthonormalCols (P ℓ)).mp (mem_stiefelTupleSet_iff.mp hP ℓ)

/-- Over `[RCLike 𝕜]` (`t = 1`), the squared Frobenius approximation error of
`tuckerDecompOfPTBD B P` equals `ptbdApproxErrSq B b hk P`. -/
theorem tensorFrobNorm_sub_tuckerDecompOfPTBD_eval_sq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin 1 → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    tensorFrobNorm (B - (tuckerDecompOfPTBD B P).eval) ^ 2 = ptbdApproxErrSq B b hk P := by
  rw [ptbdApproxErrSq_def, blockDiag_tucker, Matrix.TuckerDecomp.eval_def,
    tuckerDecompOfPTBD_core, tuckerDecompOfPTBD_factors]

private theorem blockOffset_eq_val_of_all_one {t : ℕ} {b : Fin t → ℕ} (hb : ∀ s, b s = 1)
    (s : Fin t) : blockOffset b s = s.1 := by
  rw [blockOffset_def, Finset.sum_congr rfl fun j _ ↦ hb j, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hIio : Finset.univ.filter (· < s) = Finset.Iio s := by ext j; simp
  rw [hIio, Fin.card_Iio]

/-- Unit-block (PTSVD) diagonal-block characterization: when `b ℓ s = 1` for all `ℓ, s`,
`IsInDiagBlock b hk s idx` holds iff every mode coordinate equals `s.1`. -/
theorem isInDiagBlock_ptsvd_iff {m t : ℕ} {k : Fin m → ℕ} {b : Fin m → Fin t → ℕ}
    (hb : ∀ ℓ s, b ℓ s = 1) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (s : Fin t)
    (idx : (ℓ : Fin m) → Fin (k ℓ)) :
    IsInDiagBlock b hk s idx ↔ ∀ ℓ : Fin m, (idx ℓ).1 = s.1 := by
  rw [isInDiagBlock_iff]; refine ⟨fun h ℓ ↦ ?_, fun h ℓ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h ℓ
    have h1 := hb ℓ s; have h2 := r.2; have hr0 : r.1 = 0 := by omega
    rw [← hr, blockEmbed_val, blockOffset_eq_val_of_all_one (hb ℓ), hr0, add_zero]
  · refine ⟨⟨0, by rw [hb ℓ s]; exact Nat.zero_lt_one⟩, Fin.ext ?_⟩
    rw [blockEmbed_val, blockOffset_eq_val_of_all_one (hb ℓ), add_zero, h ℓ]

/-- Unit-block (PTSVD) objective specialization (`1 ≤ m`, `b ℓ s = 1`): sum of squared moduli of
the `t` superdiagonal core entries. -/
theorem ptbdObj_ptsvd {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} (hm : 1 ≤ m) {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) {b : Fin m → Fin t → ℕ}
    (hb : ∀ ℓ s, b ℓ s = 1) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) :
    ptbdObj B b hk P = ∑ s : Fin t, ‖coreTensor B P
      (fun ℓ ↦ ⟨s.1, by have h := hk ℓ; simp [hb ℓ] at h; omega⟩)‖ ^ 2 := by
  rw [ptbdObj_eq_sum_block_contraction hm B b hk P]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiag : Matrix.multilinearContract (fun ℓ ↦ (colBlock (b ℓ) (hk ℓ) (P ℓ) s)ᴴ) B =
      diagCoreBlock b hk (coreTensor B P) s := by
    ext α; simp only [diagCoreBlock_apply, coreTensor_apply, Matrix.multilinearContract_apply,
      conjTranspose_apply, colBlock_apply]
  rw [hdiag, tensorFrobNorm_sq]
  let α₀ : (ℓ : Fin m) → Fin (b ℓ s) := fun ℓ ↦ ⟨0, by rw [hb ℓ s]; exact Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single α₀]
  · rw [diagCoreBlock_apply]
    refine congrArg (fun x ↦ ‖coreTensor B P x‖ ^ 2) (funext fun ℓ ↦ Fin.ext ?_)
    rw [blockEmbed_val, blockOffset_eq_val_of_all_one (hb ℓ), add_zero]
  · intro α _ hne
    refine (hne (funext fun ℓ ↦ Fin.ext ?_)).elim
    have h1 := hb ℓ s; have h2 := (α ℓ).2; dsimp [α₀]; omega
  · intro hmem; exact (hmem (Finset.mem_univ α₀)).elim

/-- Rank-1 approximation specialization (`t = 1`, `k ℓ = 1`): `ptbdObj` equals the squared modulus
of the single scalar contraction `coreTensor B P (fun _ ↦ 0)`. -/
theorem ptbdObj_rankOne {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin 1 → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = (fun _ : Fin m ↦ 1) ℓ) (P : FactorTuple 𝕜 n (fun _ ↦ 1)) :
    ptbdObj B b hk P = ‖coreTensor B P (fun _ ↦ 0)‖ ^ 2 := by
  rw [ptbdObj_tucker B b hk P, tensorFrobNorm_sq, Finset.sum_eq_single (fun _ ↦ 0)]
  · intro idx _ hne; exact (hne (funext fun ℓ ↦ Fin.fin_one_eq_zero (idx ℓ))).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end SpecialCases

/-! ### 4. Partial Fréchet Derivative, NPDo Ascent Bounds, and Counterexamples -/

section NPDoTheory

/-- Associative evaluation of `colBlock (b ℓ) (hk ℓ) (ptbdScaledGrad B b hk P ℓ) s` as
`C_{ℓ s} * (C_{ℓ s}ᴴ * P_{ℓ s})`. -/
theorem colBlock_ptbdScaledGrad_assoc {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (s : Fin t) :
    colBlock (b ℓ) (hk ℓ) (ptbdScaledGrad B b hk P ℓ) s =
      complModeUnfold B b hk P ℓ s *
        ((complModeUnfold B b hk P ℓ s)ᴴ * colBlock (b ℓ) (hk ℓ) (P ℓ) s) := by
  rw [colBlock_ptbdScaledGrad, modeGram_def, Matrix.mul_assoc]

variable {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}

/-- Real inner-product action of the mode-`ℓ` partial Fréchet derivative via `(2 : 𝕜) • ℋ_ℓ(P)`. -/
theorem ptbdObj_fderiv_apply (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m)
    (E : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) :
    Matrix.coupledTraceFDerivCLM (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ) E =
      RCLike.re (Eᴴ * ((2 : 𝕜) • ptbdScaledGrad B b hk P ℓ)).trace := by
  rw [Matrix.coupledTraceFDerivCLM_apply, two_smul_ptbdScaledGrad_eq_coupledTraceGrad]

private theorem one_le_of_mode (ℓ : Fin m) : 1 ≤ m := by have := ℓ.2; omega

section ModeAscent

variable (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
  (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : FactorTuple 𝕜 n k) (ℓ : Fin m)

/-- Updating mode `ℓ` of `P` evaluates `Matrix.coupledTraceObj` with fixed `modeGram`. -/
theorem ptbdObj_update_eq_coupledTraceObj (X : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) :
    ptbdObj B b hk (Function.update P ℓ X) =
      Matrix.coupledTraceObj (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) X := by
  rw [ptbdObj_eq_coupledTraceObj (one_le_of_mode ℓ) B b hk (Function.update P ℓ X) ℓ,
    Function.update_self]
  have hgram : modeGram B b hk (Function.update P ℓ X) ℓ = modeGram B b hk P ℓ :=
    funext fun s ↦ modeGram_congr_off B b hk (fun j hj ↦ Function.update_of_ne hj X P) s
  rw [hgram]

/-- Mode-`ℓ` partial Fréchet derivative of `ptbdObj`. -/
theorem hasFDerivAt_ptbdObj_update :
    HasFDerivAt (fun X ↦ ptbdObj B b hk (Function.update P ℓ X))
      (Matrix.coupledTraceFDerivCLM (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ)) (P ℓ) := by
  have hfun : (fun X ↦ ptbdObj B b hk (Function.update P ℓ X)) =
      Matrix.coupledTraceObj (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) :=
    funext (ptbdObj_update_eq_coupledTraceObj B b hk P ℓ)
  rw [hfun]
  exact Matrix.hasFDerivAt_coupledTraceObj
    (fun s ↦ (posSemidef_modeGram B b hk P ℓ s).isHermitian) _ (P ℓ)

/-- Exact trace identity `((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace = ptbdObj B b hk P`. -/
theorem trace_conjTranspose_mul_ptbdScaledGrad :
    ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace = (ptbdObj B b hk P : 𝕜) := by
  have h2 := Matrix.trace_conjTranspose_mul_coupledTraceGrad
    (fun s ↦ (posSemidef_modeGram B b hk P ℓ s).isHermitian)
    (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ)
  rw [← two_smul_ptbdScaledGrad_eq_coupledTraceGrad, Matrix.mul_smul, Matrix.trace_smul,
    ← ptbdObj_eq_coupledTraceObj (one_le_of_mode ℓ) B b hk P ℓ, RCLike.ofReal_mul,
    RCLike.ofReal_ofNat, smul_eq_mul] at h2
  exact mul_left_cancel₀ (two_ne_zero' 𝕜) h2

/-- Mode-update lower bound for the unhalved Euclidean gradient `(2 : 𝕜) • ptbdScaledGrad`
(valid for all `η : ℝ` including `η < 0`). -/
theorem ptbdObj_update_ge_add_of_two_smul (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) {η : ℝ}
    (hlin : RCLike.re ((P ℓ)ᴴ * ((2 : 𝕜) • ptbdScaledGrad B b hk P ℓ)).trace + η ≤
      RCLike.re (P_hatᴴ * ((2 : 𝕜) • ptbdScaledGrad B b hk P ℓ)).trace) :
    ptbdObj B b hk P + η ≤ ptbdObj B b hk (Function.update P ℓ P_hat) := by
  rw [two_smul_ptbdScaledGrad_eq_coupledTraceGrad] at hlin
  rw [ptbdObj_eq_coupledTraceObj (one_le_of_mode ℓ) B b hk P ℓ,
    ptbdObj_update_eq_coupledTraceObj B b hk P ℓ P_hat]
  exact Matrix.coupledTraceObj_ge_of_re_trace_ge (posSemidef_modeGram B b hk P ℓ)
    (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) hlin

/-- Exact factor-`2` mode-update lower bound: for any `P` and `P_hat`,
`RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace + η ≤
RCLike.re (P_hatᴴ * ptbdScaledGrad B b hk P ℓ).trace` implies
`ptbdObj B b hk P + 2 * η ≤ ptbdObj B b hk (Function.update P ℓ P_hat)`. -/
theorem ptbdObj_update_ge_add_two_mul (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) {η : ℝ}
    (hlin : RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace + η ≤
      RCLike.re (P_hatᴴ * ptbdScaledGrad B b hk P ℓ).trace) :
    ptbdObj B b hk P + 2 * η ≤ ptbdObj B b hk (Function.update P ℓ P_hat) := by
  refine ptbdObj_update_ge_add_of_two_smul B b hk P ℓ P_hat ?_
  have hre : ∀ X : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜,
      RCLike.re (Xᴴ * ((2 : 𝕜) • ptbdScaledGrad B b hk P ℓ)).trace =
        2 * RCLike.re (Xᴴ * ptbdScaledGrad B b hk P ℓ).trace := fun X ↦ by
    rw [two_smul, Matrix.mul_add, Matrix.trace_add, map_add, two_mul]
  rw [hre, hre]; linarith

/-- Nonnegative-step mode-update ascent bound (`0 ≤ η`):
`RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace + η ≤
RCLike.re (P_hatᴴ * ptbdScaledGrad B b hk P ℓ).trace` implies
`ptbdObj B b hk P + η ≤ ptbdObj B b hk (Function.update P ℓ P_hat)`. -/
theorem ptbdObj_update_ge_add_of_nonneg (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) {η : ℝ}
    (hη : 0 ≤ η) (hlin : RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace + η ≤
      RCLike.re (P_hatᴴ * ptbdScaledGrad B b hk P ℓ).trace) :
    ptbdObj B b hk P + η ≤ ptbdObj B b hk (Function.update P ℓ P_hat) := by
  linarith [ptbdObj_update_ge_add_two_mul B b hk P ℓ P_hat hlin]

end ModeAscent

private def errataTensorB : ((_ : Fin 3) → Fin 2) → ℂ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1 else 0
private abbrev errataPartition : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 1
private theorem errataPartition_sum : ∀ ℓ : Fin 3, ∑ s : Fin 1, errataPartition ℓ s = 1 :=
  fun _ ↦ rfl
private def errataFactorP : FactorTuple ℂ (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 1) :=
  fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private theorem errataFactorP_mem_stiefel :
    errataFactorP ∈ stiefelTupleSet ℂ (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 1) := by
  rw [mem_stiefelTupleSet_iff]; intro _; rw [isUnitaryCols_iff]
  ext a b; fin_cases a; fin_cases b
  rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [errataFactorP]

private theorem errata_ptbdScaledGrad_zero :
    ptbdScaledGrad errataTensorB errataPartition errataPartition_sum errataFactorP 0 =
      Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
  have hC : ∀ (a : Fin 2) (rest : (j : {j : Fin 3 // j ≠ 0}) → Fin 1),
      complModeUnfold errataTensorB errataPartition errataPartition_sum errataFactorP 0 0 a rest =
        if a = 0 then 1 else 0 := fun a rest ↦ by
    rw [complModeUnfold_apply]
    let θ₀ : (j : {j : Fin 3 // j ≠ 0}) → Fin 2 := fun _ ↦ 0
    rw [Finset.sum_eq_single θ₀]
    · have hprod : (∏ j : {j : Fin 3 // j ≠ 0},
          star (colBlock (errataPartition j.1) (errataPartition_sum j.1)
            (errataFactorP j.1) 0 (θ₀ j) (rest j))) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          simp [θ₀, colBlock_apply, errataFactorP,
            Fin.fin_one_eq_zero (blockEmbed (errataPartition j.1) (errataPartition_sum j.1) 0 _)]
      rw [hprod, one_mul]; simp [errataTensorB, θ₀]
    · intro θ _ hne
      have hex : ∃ j : {j : Fin 3 // j ≠ 0},
          star (colBlock (errataPartition j.1) (errataPartition_sum j.1)
            (errataFactorP j.1) 0 (θ j) (rest j)) = 0 := by
        by_contra hall; push Not at hall; apply hne; ext j
        have hj := hall j
        have hemb : blockEmbed (errataPartition j.1) (errataPartition_sum j.1) 0 (rest j) = 0 :=
          Fin.fin_one_eq_zero _
        simp only [colBlock_apply, hemb, errataFactorP, of_apply] at hj
        by_cases h0 : θ j = 0
        · exact congrArg Fin.val h0
        · simp [h0] at hj
      obtain ⟨j, hj0⟩ := hex; rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ θ₀)).elim
  have hH : modeGram errataTensorB errataPartition errataPartition_sum errataFactorP 0 0 =
      Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0 := by
    ext a b; rw [modeGram_def, Matrix.mul_apply]
    let rest₀ : (d : {d : Fin 3 // d ≠ 0}) → Fin 1 := fun _ ↦ 0
    rw [Finset.sum_eq_single rest₀]
    · rw [conjTranspose_apply, hC a rest₀, hC b rest₀]; fin_cases a <;> fin_cases b <;> simp
    · intro rest _ hne; exact (hne (funext fun d ↦ Fin.fin_one_eq_zero (rest d))).elim
    · intro hmem; exact (hmem (Finset.mem_univ rest₀)).elim
  ext i r; rw [Fin.fin_one_eq_zero r]
  have hcol := congrFun (congrFun (colBlock_ptbdScaledGrad errataTensorB errataPartition
    errataPartition_sum errataFactorP 0 0) i) 0
  have hemb : blockEmbed (errataPartition 0) (errataPartition_sum 0) 0 0 = 0 :=
    Fin.fin_one_eq_zero _
  rw [colBlock_apply, hemb, hH] at hcol
  rw [hcol, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [colBlock_apply, hemb, errataFactorP]

/-- Complex 3-mode Stiefel counterexample for `η < 0`: there exist
`P ∈ stiefelTupleSet ℂ ![2, 2, 2] ![1, 1, 1]`, `P_hat` with unitary columns, real traces
`tr((P 0)ᴴ ℋ₀(P)) = 1` and `tr(P_hatᴴ ℋ₀(P)) = 3 / 5`, and `η = -2 / 5` satisfying
`Re tr((P 0)ᴴ ℋ₀(P)) + η ≤ Re tr(P_hatᴴ ℋ₀(P))`, while
`ptbdObj B b hk (Function.update P 0 P_hat) < ptbdObj B b hk P + η`. -/
theorem ptbdObj_ansatz_counterexample_neg_eta :
    ∃ (B : ((ℓ : Fin 3) → Fin (![2, 2, 2] ℓ)) → ℂ) (b : Fin 3 → Fin 1 → ℕ)
      (hk : ∀ ℓ, ∑ s, b ℓ s = ![1, 1, 1] ℓ) (P : FactorTuple ℂ ![2, 2, 2] ![1, 1, 1])
      (P_hat : Matrix (Fin (![2, 2, 2] 0)) (Fin (![1, 1, 1] 0)) ℂ) (η : ℝ),
      P ∈ stiefelTupleSet ℂ ![2, 2, 2] ![1, 1, 1] ∧ P_hat.IsUnitaryCols ∧
      ((P 0)ᴴ * ptbdScaledGrad B b hk P 0).trace = (1 : ℂ) ∧
      (P_hatᴴ * ptbdScaledGrad B b hk P 0).trace = (3 / 5 : ℂ) ∧
      RCLike.re ((P 0)ᴴ * ptbdScaledGrad B b hk P 0).trace + η ≤
        RCLike.re (P_hatᴴ * ptbdScaledGrad B b hk P 0).trace ∧
      ptbdObj B b hk (Function.update P 0 P_hat) < ptbdObj B b hk P + η := by
  have hn : (![2, 2, 2] : Fin 3 → ℕ) = fun _ ↦ 2 := funext fun ℓ ↦ by fin_cases ℓ <;> rfl
  have hk1 : (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 := funext fun ℓ ↦ by fin_cases ℓ <;> rfl
  rw [hn, hk1]
  let P_hat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
  have htrP : ((errataFactorP 0)ᴴ * ptbdScaledGrad errataTensorB errataPartition
      errataPartition_sum errataFactorP 0).trace = (1 : ℂ) := by
    rw [errata_ptbdScaledGrad_zero, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two]; simp [errataFactorP]
  have htrPhat : (P_hatᴴ * ptbdScaledGrad errataTensorB errataPartition
      errataPartition_sum errataFactorP 0).trace = (3 / 5 : ℂ) := by
    rw [errata_ptbdScaledGrad_zero, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two]; simp [P_hat]
  refine ⟨errataTensorB, errataPartition, errataPartition_sum, errataFactorP, P_hat, -2 / 5,
    errataFactorP_mem_stiefel, ?_, htrP, htrPhat, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [P_hat]; norm_num
  · rw [htrP, htrPhat]; norm_num
  · have hP_obj :
        ptbdObj errataTensorB errataPartition errataPartition_sum errataFactorP = 1 := by
      have h := trace_conjTranspose_mul_ptbdScaledGrad errataTensorB
        errataPartition errataPartition_sum errataFactorP 0
      rw [htrP] at h; simpa using h.symm
    have hPhat_obj : ptbdObj errataTensorB errataPartition errataPartition_sum
        (Function.update errataFactorP 0 P_hat) = 9 / 25 := by
      rw [ptbdObj_rankOne, coreTensor_apply]
      let θ₀ : (ℓ : Fin 3) → Fin 2 := fun _ ↦ 0
      rw [Finset.sum_eq_single θ₀]
      · simp [θ₀, errataTensorB, P_hat, Fin.prod_univ_three, errataFactorP]; norm_num
      · intro θ _ hne
        have hex : ¬ (θ 0 = 0 ∧ θ 1 = 0 ∧ θ 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
          hne (funext fun ℓ ↦ by fin_cases ℓ <;> assumption)
        have hB0 : errataTensorB θ = 0 := by simp [errataTensorB, hex]
        rw [hB0, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ θ₀)).elim
    rw [hP_obj, hPhat_obj]; norm_num

/-- Complex 3-mode Stiefel witness showing `((P_hat'ᴴ * ptbdScaledGrad B b hk P 0).trace).im ≠ 0`
for unitary-column factors `P` and `P_hat'`, so `RCLike.re` cannot be omitted over `ℂ`. -/
theorem ptbdScaledGrad_trace_not_real_complex :
    ∃ (B : ((ℓ : Fin 3) → Fin (![2, 2, 2] ℓ)) → ℂ) (b : Fin 3 → Fin 1 → ℕ)
      (hk : ∀ ℓ, ∑ s, b ℓ s = ![1, 1, 1] ℓ) (P : FactorTuple ℂ ![2, 2, 2] ![1, 1, 1])
      (P_hat' : Matrix (Fin (![2, 2, 2] 0)) (Fin (![1, 1, 1] 0)) ℂ),
      P ∈ stiefelTupleSet ℂ ![2, 2, 2] ![1, 1, 1] ∧ P_hat'.IsUnitaryCols ∧
      ((P_hat'ᴴ * ptbdScaledGrad B b hk P 0).trace).im ≠ 0 := by
  have hn : (![2, 2, 2] : Fin 3 → ℕ) = fun _ ↦ 2 := funext fun ℓ ↦ by fin_cases ℓ <;> rfl
  have hk1 : (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 := funext fun ℓ ↦ by fin_cases ℓ <;> rfl
  rw [hn, hk1]
  let P_hat' : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then Complex.I else 0
  refine ⟨errataTensorB, errataPartition, errataPartition_sum, errataFactorP, P_hat',
    errataFactorP_mem_stiefel, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [P_hat']
  · rw [errata_ptbdScaledGrad_zero, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two]; simp [P_hat']

/-! ### 5. Alternating NPDo Sweep, Polar Uniqueness, KKT Necessity, and Stopping Residuals -/

section AltNPDoSweep

variable (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)

private noncomputable def altNPDoPartialSweep (hk_le : ∀ ℓ, k ℓ ≤ n ℓ)
    (P_curr : FactorTuple 𝕜 n k) : (r : ℕ) → r ≤ m → FactorTuple 𝕜 n k
  | 0, _ => P_curr
  | r + 1, hr =>
    let P_prev := altNPDoPartialSweep hk_le P_curr r (Nat.le_of_succ_le hr)
    let ℓ : Fin m := ⟨r, hr⟩
    Function.update P_prev ℓ
      (Matrix.exists_isUnitaryPolarFactor (by simpa using hk_le ℓ)
        (ptbdScaledGrad B b hk P_prev ℓ)).choose

private theorem altNPDoPartialSweep_apply_ge (hk_le : ∀ ℓ, k ℓ ≤ n ℓ)
    (P_curr : FactorTuple 𝕜 n k) :
    ∀ (r : ℕ) (hr : r ≤ m) (d : Fin m), r ≤ d.1 →
      altNPDoPartialSweep B b hk hk_le P_curr r hr d = P_curr d
  | 0, _, _, _ => rfl
  | r + 1, hr, d, hd => by
    have hne : d ≠ ⟨r, hr⟩ := fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
    simp only [altNPDoPartialSweep, Function.update_of_ne hne]
    exact altNPDoPartialSweep_apply_ge hk_le P_curr r (Nat.le_of_succ_le hr) d (by omega)

private theorem altNPDoPartialSweep_apply_lt (hk_le : ∀ ℓ, k ℓ ≤ n ℓ)
    (P_curr : FactorTuple 𝕜 n k) {r₁ : ℕ} (hr₁ : r₁ ≤ m) :
    ∀ (r₂ : ℕ) (hr₂ : r₂ ≤ m), r₁ ≤ r₂ → ∀ (d : Fin m), d.1 < r₁ →
      altNPDoPartialSweep B b hk hk_le P_curr r₂ hr₂ d =
        altNPDoPartialSweep B b hk hk_le P_curr r₁ hr₁ d
  | 0, _, _, _, hd => by omega
  | r₂ + 1, hr₂, h12, d, hd => by
    rcases eq_or_lt_of_le h12 with heq | hlt
    · subst heq; rfl
    · have hne : d ≠ ⟨r₂, hr₂⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp only [altNPDoPartialSweep, Function.update_of_ne hne]
      exact altNPDoPartialSweep_apply_lt hk_le P_curr hr₁ r₂ (Nat.le_of_succ_le hr₂)
        (Nat.le_of_lt_succ hlt) d hd

/-- One full Gauss–Seidel sweep sequentially updating modes `0, 1, …, m - 1` via unitary polar
factors of `ptbdScaledGrad`. -/
noncomputable def altNPDoStep (hk_le : ∀ ℓ, k ℓ ≤ n ℓ) (P_curr : FactorTuple 𝕜 n k) :
    FactorTuple 𝕜 n k :=
  altNPDoPartialSweep B b hk hk_le P_curr m le_rfl

/-- Mode `ℓ` of `altNPDoStep` is a unitary polar factor of `ptbdScaledGrad` at `gsIntermTuple`. -/
theorem isUnitaryPolarFactor_altNPDoStep (hk_le : ∀ ℓ, k ℓ ≤ n ℓ) (P_curr : FactorTuple 𝕜 n k)
    (ℓ : Fin m) :
    (ptbdScaledGrad B b hk
      (gsIntermTuple P_curr (altNPDoStep B b hk hk_le P_curr) ℓ) ℓ).IsUnitaryPolarFactor
      (altNPDoStep B b hk hk_le P_curr ℓ) := by
  have hgs : gsIntermTuple P_curr (altNPDoStep B b hk hk_le P_curr) ℓ =
      altNPDoPartialSweep B b hk hk_le P_curr ℓ.1 (Nat.le_of_lt ℓ.2) := by
    ext d i r; rw [gsIntermTuple_apply]; split_ifs with hd
    · have h1 := altNPDoPartialSweep_apply_lt B b hk hk_le P_curr ℓ.2 m le_rfl ℓ.2 d
        (Nat.lt_succ_of_lt hd)
      have hne : d ≠ ⟨ℓ.1, ℓ.2⟩ := fun h ↦ absurd (congrArg Fin.val h) (ne_of_lt hd)
      rw [altNPDoStep, h1]; simp [altNPDoPartialSweep, Function.update_of_ne hne]
    · symm; exact congrFun (congrFun (altNPDoPartialSweep_apply_ge B b hk hk_le P_curr ℓ.1
        (Nat.le_of_lt ℓ.2) d (Nat.le_of_not_lt hd)) i) r
  have hstep : altNPDoStep B b hk hk_le P_curr ℓ =
      altNPDoPartialSweep B b hk hk_le P_curr (ℓ.1 + 1) ℓ.2 ℓ :=
    altNPDoPartialSweep_apply_lt B b hk hk_le P_curr ℓ.2 m le_rfl ℓ.2 ℓ (Nat.lt_succ_self ℓ.1)
  have hchoose : altNPDoPartialSweep B b hk hk_le P_curr (ℓ.1 + 1) ℓ.2 ℓ =
      (Matrix.exists_isUnitaryPolarFactor (by simpa using hk_le ℓ)
        (ptbdScaledGrad B b hk
          (altNPDoPartialSweep B b hk hk_le P_curr ℓ.1 (Nat.le_of_lt ℓ.2)) ℓ)).choose := by
    simp [altNPDoPartialSweep]
  rw [hgs, hstep, hchoose]
  exact (Matrix.exists_isUnitaryPolarFactor (by simpa using hk_le ℓ)
    (ptbdScaledGrad B b hk
      (altNPDoPartialSweep B b hk hk_le P_curr ℓ.1 (Nat.le_of_lt ℓ.2)) ℓ)).choose_spec

/-- Canonical alternating NPDo iterate sequence initialized at `P₀ ∈ stiefelTupleSet 𝕜 n k`. -/
noncomputable def altNPDoSeq (P₀ : FactorTuple 𝕜 n k) (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    ℕ → FactorTuple 𝕜 n k
  | 0 => P₀
  | j + 1 =>
    altNPDoStep B b hk ((stiefelTupleSet_nonempty_iff 𝕜 n k).mp ⟨P₀, hP₀⟩)
      (altNPDoSeq P₀ hP₀ j)

@[simp] theorem altNPDoSeq_zero (P₀ : FactorTuple 𝕜 n k) (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    altNPDoSeq B b hk P₀ hP₀ 0 = P₀ := Eq.refl _

@[simp] theorem altNPDoSeq_succ (P₀ : FactorTuple 𝕜 n k) (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k)
    (j : ℕ) : altNPDoSeq B b hk P₀ hP₀ (j + 1) =
      altNPDoStep B b hk ((stiefelTupleSet_nonempty_iff 𝕜 n k).mp ⟨P₀, hP₀⟩)
        (altNPDoSeq B b hk P₀ hP₀ j) := Eq.refl _

/-- `altNPDoSeq` satisfies `IsAltNPDoSeq`. -/
theorem isAltNPDoSeq_altNPDoSeq (P₀ : FactorTuple 𝕜 n k) (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    IsAltNPDoSeq B b hk (altNPDoSeq B b hk P₀ hP₀) := by
  rw [isAltNPDoSeq_iff]
  exact ⟨hP₀, fun j ℓ ↦ isUnitaryPolarFactor_altNPDoStep B b hk
    ((stiefelTupleSet_nonempty_iff 𝕜 n k).mp ⟨P₀, hP₀⟩) (altNPDoSeq B b hk P₀ hP₀ j) ℓ⟩

/-- Existence of an alternating NPDo trajectory starting from any `P₀ ∈ stiefelTupleSet 𝕜 n k`. -/
theorem exists_isAltNPDoSeq {P₀ : FactorTuple 𝕜 n k} (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    ∃ P : ℕ → FactorTuple 𝕜 n k, P 0 = P₀ ∧ IsAltNPDoSeq B b hk P :=
  ⟨altNPDoSeq B b hk P₀ hP₀, rfl, isAltNPDoSeq_altNPDoSeq B b hk P₀ hP₀⟩

/-- Characterization of unitary polar factor uniqueness for `ptbdScaledGrad B b hk P ℓ` (`k ℓ ≤
n ℓ`): the polar factor is unique iff `(ptbdScaledGrad B b hk P ℓ).rank = k ℓ`. -/
theorem subsingleton_ptbdScaledGrad_polarFactor_iff_rank_eq (P : FactorTuple 𝕜 n k) {ℓ : Fin m}
    (hle : k ℓ ≤ n ℓ) :
    Subsingleton {Q // (ptbdScaledGrad B b hk P ℓ).IsUnitaryPolarFactor Q} ↔
      (ptbdScaledGrad B b hk P ℓ).rank = k ℓ := by
  have hcard : Fintype.card (Fin (k ℓ)) ≤ Fintype.card (Fin (n ℓ)) := by simpa using hle
  exact (Set.subsingleton_coe {Q | (ptbdScaledGrad B b hk P ℓ).IsUnitaryPolarFactor Q}).trans
    ((Matrix.subsingleton_isUnitaryPolarFactor_iff_rank_eq hcard
      (ptbdScaledGrad B b hk P ℓ)).trans (by simp))

/-- Global maximizer attainment for `ptbdObj` on `stiefelTupleSet 𝕜 n k` when `∀ ℓ, k ℓ ≤ n ℓ`. -/
theorem exists_isMaxOn_ptbdObj (hk_le : ∀ ℓ : Fin m, k ℓ ≤ n ℓ) :
    ∃ P_star ∈ stiefelTupleSet 𝕜 n k,
      IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P_star :=
  (isCompact_stiefelTupleSet 𝕜 n k).exists_isMaxOn
    ((stiefelTupleSet_nonempty_iff 𝕜 n k).mpr hk_le) (continuous_ptbdObj B b hk).continuousOn

end AltNPDoSweep

/-- Every global maximizer `P_star ∈ stiefelTupleSet 𝕜 n k` of `ptbdObj` satisfies
`IsPTBDPolarKKT B b hk P_star`. -/
theorem isPTBDPolarKKT_of_isMaxOn {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜}
    {b : Fin m → Fin t → ℕ} {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P_star : FactorTuple 𝕜 n k}
    (hP : P_star ∈ stiefelTupleSet 𝕜 n k)
    (hmax : IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P_star) :
    IsPTBDPolarKKT B b hk P_star := by
  rw [isPTBDPolarKKT_iff]; intro ℓ
  have hPℓ : P_star ℓ ∈ Matrix.unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ)) :=
    Matrix.mem_unitaryColsSet_iff.mpr (mem_stiefelTupleSet_iff.mp hP ℓ)
  have hmaxℓ : IsMaxOn (Matrix.coupledTraceObj (modeGram B b hk P_star ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s))
      (Matrix.unitaryColsSet 𝕜 (Fin (n ℓ)) (Fin (k ℓ))) (P_star ℓ) := by
    intro X hX
    rw [Set.mem_ofPred_eq, ← ptbdObj_update_eq_coupledTraceObj B b hk P_star ℓ X,
      ← ptbdObj_update_eq_coupledTraceObj B b hk P_star ℓ (P_star ℓ), Function.update_eq_self]
    refine Set.mem_ofPred_eq.mp (hmax (mem_stiefelTupleSet_iff.mpr fun j ↦ ?_))
    by_cases hj : j = ℓ
    · subst hj; rw [Function.update_self]; exact Matrix.mem_unitaryColsSet_iff.mp hX
    · rw [Function.update_of_ne hj]; exact mem_stiefelTupleSet_iff.mp hP j
  have hpol2 := Matrix.isUnitaryPolarFactor_coupledTraceGrad_of_isMaxOn
    (posSemidef_modeGram B b hk P_star ℓ) hPℓ hmaxℓ
  rw [← two_smul_ptbdScaledGrad_eq_coupledTraceGrad, Matrix.isUnitaryPolarFactor_iff] at hpol2
  obtain ⟨hU, Λ, hΛ, heq⟩ := hpol2
  rw [Matrix.isUnitaryPolarFactor_iff]; refine ⟨hU, (2⁻¹ : ℝ) • Λ, hΛ.smul (by positivity), ?_⟩
  have hmul : P_star ℓ * ((2⁻¹ : ℝ) • Λ) = (2 : 𝕜)⁻¹ • (P_star ℓ * Λ) := by
    ext i j; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), Finset.mul_sum,
      mul_left_comm, map_ofNat]
  rw [hmul, ← heq, inv_smul_smul₀ (two_ne_zero' 𝕜)]

/-- At every global maximizer `P_star ∈ stiefelTupleSet 𝕜 n k`, `IsPTBDKKT` holds with
`ℋ_ℓ(P_*) = P_{*ℓ} (P_{*ℓ}ᴴ ℋ_ℓ(P_*))` and `P_{*ℓ}ᴴ ℋ_ℓ(P_*)` positive semidefinite. -/
theorem isPTBDKKT_and_posSemidef_of_isMaxOn {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜}
    {b : Fin m → Fin t → ℕ} {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P_star : FactorTuple 𝕜 n k}
    (hP : P_star ∈ stiefelTupleSet 𝕜 n k)
    (hmax : IsMaxOn (ptbdObj B b hk) (stiefelTupleSet 𝕜 n k) P_star) :
    IsPTBDKKT B b hk P_star ∧ ∀ ℓ : Fin m,
      ptbdScaledGrad B b hk P_star ℓ =
        P_star ℓ * ((P_star ℓ)ᴴ * ptbdScaledGrad B b hk P_star ℓ) ∧
      ((P_star ℓ)ᴴ * ptbdScaledGrad B b hk P_star ℓ).PosSemidef := by
  have hpol := isPTBDPolarKKT_of_isMaxOn hP hmax
  exact ⟨hpol.isPTBDKKT, fun ℓ ↦
    ⟨((isPTBDPolarKKT_iff B b hk P_star).mp hpol ℓ).eq_mul_conjTranspose_mul,
     ((isPTBDPolarKKT_iff B b hk P_star).mp hpol ℓ).posSemidef_conjTranspose_mul⟩⟩

section StopResiduals

open scoped Matrix.Norms.Frobenius

section StopResidualDefs

variable (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)

/-- Normalized KKT stopping residual summing Frobenius norms of `ptbdResidual` scaled by
`tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖`. -/
noncomputable def kktStopResidual (P : FactorTuple 𝕜 n k) : ℝ :=
  ∑ ℓ : Fin m, ‖ptbdResidual B b hk P ℓ‖ /
    (tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖)

theorem kktStopResidual_def (P : FactorTuple 𝕜 n k) :
    kktStopResidual B b hk P = ∑ ℓ : Fin m, ‖ptbdResidual B b hk P ℓ‖ /
      (tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖) :=
  Eq.refl _

/-- Gauss–Seidel compromise stopping residual evaluating mode `ℓ` at `gsIntermTuple P_curr P_next
ℓ`. -/
noncomputable def gsStopResidual (P_curr P_next : FactorTuple 𝕜 n k) : ℝ :=
  ∑ ℓ : Fin m, ‖ptbdResidual B b hk (gsIntermTuple P_curr P_next ℓ) ℓ‖ /
    (tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖)

theorem gsStopResidual_def (P_curr P_next : FactorTuple 𝕜 n k) :
    gsStopResidual B b hk P_curr P_next =
      ∑ ℓ : Fin m, ‖ptbdResidual B b hk (gsIntermTuple P_curr P_next ℓ) ℓ‖ /
        (tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖) :=
  Eq.refl _

/-- Mode-`ℓ` evaluation of `ptbdResidual` at `gsIntermTuple P_curr P_next ℓ` uses symmetric
multiplier `symMatrix ((P_curr ℓ)ᴴ * ptbdScaledGrad B b hk (gsIntermTuple P_curr P_next ℓ) ℓ)`. -/
theorem ptbdResidual_gsIntermTuple_eq (P_curr P_next : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    ptbdResidual B b hk (gsIntermTuple P_curr P_next ℓ) ℓ =
      ptbdScaledGrad B b hk (gsIntermTuple P_curr P_next ℓ) ℓ -
        P_curr ℓ * symMatrix
          ((P_curr ℓ)ᴴ * ptbdScaledGrad B b hk (gsIntermTuple P_curr P_next ℓ) ℓ) := by
  have hself : gsIntermTuple P_curr P_next ℓ ℓ = P_curr ℓ := by simp [gsIntermTuple_apply]
  rw [ptbdResidual_def, hself]

/-- Nonnegativity of `kktStopResidual`. -/
theorem kktStopResidual_nonneg (P : FactorTuple 𝕜 n k) : 0 ≤ kktStopResidual B b hk P := by
  rw [kktStopResidual_def]; exact Finset.sum_nonneg fun _ _ ↦
    div_nonneg (norm_nonneg _) (mul_nonneg (tensorFrobNorm_nonneg B) (norm_nonneg _))

/-- Nonnegativity of `gsStopResidual`. -/
theorem gsStopResidual_nonneg (P_curr P_next : FactorTuple 𝕜 n k) :
    0 ≤ gsStopResidual B b hk P_curr P_next := by
  rw [gsStopResidual_def]; exact Finset.sum_nonneg fun _ _ ↦
    div_nonneg (norm_nonneg _) (mul_nonneg (tensorFrobNorm_nonneg B) (norm_nonneg _))

end StopResidualDefs

/-- Every mode unfolding `Matrix.modeUnfold ℓ B` is nonzero when `B ≠ 0`, ensuring strict
positivity of the normalization denominator in `kktStopResidual` and `gsStopResidual`. -/
theorem stopResidual_denom_pos {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} (hB : B ≠ 0) (ℓ : Fin m) :
    0 < tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖ := by
  have hB_pos : 0 < tensorFrobNorm B :=
    lt_of_le_of_ne (tensorFrobNorm_nonneg B) (Ne.symm (tensorFrobNorm_eq_zero_iff.not.mpr hB))
  have hufd_ne : Matrix.modeUnfold ℓ B ≠ 0 := by
    intro h0; have hnorm := frobenius_norm_modeUnfold ℓ B
    rw [h0, norm_zero] at hnorm; exact ne_of_gt hB_pos hnorm.symm
  have hclm_ne : (Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦
    hufd_ne (Matrix.toEuclideanLin.map_eq_zero_iff.mp
      (LinearMap.ext fun x ↦ congrArg (fun f : _ →L[𝕜] _ ↦ f x) h0))
  exact mul_pos hB_pos (norm_pos_iff.mpr hclm_ne)

private theorem sum_norm_div_denom_eq_zero_iff {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} (hB : B ≠ 0)
    (R : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) :
    (∑ ℓ : Fin m, ‖R ℓ‖ /
      (tensorFrobNorm B * ‖(Matrix.modeUnfold ℓ B).toEuclideanLin.toContinuousLinearMap‖)) = 0 ↔
      ∀ ℓ : Fin m, R ℓ = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ div_nonneg (norm_nonneg _)
    (le_of_lt (stopResidual_denom_pos hB ℓ)))]
  refine ⟨fun h ℓ ↦ ?_, fun h ℓ _ ↦ by simp [h ℓ]⟩
  exact norm_eq_zero.mp ((div_eq_zero_iff.mp (h ℓ (Finset.mem_univ ℓ))).resolve_right
    (ne_of_gt (stopResidual_denom_pos hB ℓ)))

/-- Exactness of `kktStopResidual`: when `B ≠ 0` and `P ∈ stiefelTupleSet 𝕜 n k`,
`kktStopResidual B b hk P = 0 ↔ IsPTBDKKT B b hk P`. -/
theorem kktStopResidual_eq_zero_iff {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} (hB : B ≠ 0)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    kktStopResidual B b hk P = 0 ↔ IsPTBDKKT B b hk P :=
  (sum_norm_div_denom_eq_zero_iff hB _).trans (isPTBDKKT_iff_ptbdResidual_eq_zero B b hk hP).symm

/-- Exactness of `gsStopResidual` when `B ≠ 0`. -/
theorem gsStopResidual_eq_zero_iff {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} (hB : B ≠ 0)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P_curr P_next : FactorTuple 𝕜 n k) :
    gsStopResidual B b hk P_curr P_next = 0 ↔
      ∀ ℓ : Fin m, ptbdResidual B b hk (gsIntermTuple P_curr P_next ℓ) ℓ = 0 :=
  sum_norm_div_denom_eq_zero_iff hB _

end StopResiduals

end NPDoTheory

end Papers.arxiv_2605_12932
