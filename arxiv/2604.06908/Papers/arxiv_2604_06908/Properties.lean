module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06908.Defs
public import Papers.arxiv_2604_06908.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Structural Properties of Quantum Relative `α`-Entropy

This module formalizes the classical reduction, finiteness characterization, non-negativity and
equality characterization, tensor-product additivity, unitary invariance, parameter
non-monotonicity, and positive scaling invariance of `S_α(ρ ‖ σ)` from `arXiv:2604.06908v1`
(`Quantum_relative_alpha_enropy.tex`), verified under standard
Lean axioms.

## Main declarations

- `quantumRelAlphaEntropyReal_diagonal`, `quantumRelAlphaEntropy_diagonal`,
  `IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_classical`,
  `IsSpectralDecomp.quantumRelAlphaEntropy_eq_classical`,
  `PosSemidef.exists_joint_isSpectralDecomp_of_commute`,
  `PosSemidef.quantumRelAlphaEntropy_eq_classical_of_commute`,
  `PosDef.quantumRelAlphaEntropy_lt_top`.
- `IsDensityMatrix.re_trace_rpow_pos_and_finite`,
  `IsDensityMatrix.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le`,
  `IsDensityMatrix.re_trace_mul_rpow_pos_of_supportSubspace_le`,
  `IsDensityMatrix.quantumRelAlphaEntropy_eq_coe_of_supportSubspace_le`,
  `IsDensityMatrix.re_trace_mul_rpow_sub_one_pos_iff_not_isOrtho`,
  `exists_remark2_nontrivial_inter_infinite`, `exists_remark2_trivial_inter_pos_trace_gt_one`.
- `IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_self`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff`,
  `IsDensityMatrix.quantumRelAlphaEntropy_nonneg`,
  `IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff`,
  `exists_keyineq_counterexample_gt_one`, `exists_step2_doublyStochastic_counterexample_lt_one`.
- `PosSemidef.kronecker_rpow`, `IsDensityMatrix.kronecker`, `ker_mulVecLin_kronecker_le`,
  `ker_mulVecLin_kronecker_le_iff`, `IsDensityMatrix.quantumRelAlphaEntropyReal_kronecker`,
  `IsDensityMatrix.quantumRelAlphaEntropy_kronecker`,
  `PosSemidef.quantumRelAlphaEntropyReal_unitary_conj`,
  `PosSemidef.quantumRelAlphaEntropy_unitary_conj`.
- `quantumRelAlphaEntropyReal_table1_pair1`,
  `strictMonoOn_quantumRelAlphaEntropyReal_table1_pair1`,
  `quantumRelAlphaEntropyReal_table1_pair1_chain`, `quantumRelAlphaEntropyReal_table1_pair2`,
  `strictAntiOn_quantumRelAlphaEntropyReal_table1_pair2`,
  `quantumRelAlphaEntropyReal_table1_pair2_chain`,
  `quantumRelAlphaEntropyReal_table1_pair3_oscillates`,
  `exists_quantumRelAlphaEntropyReal_not_monotone`.
- `PosSemidef.quantumRelAlphaEntropyReal_smul`, `PosSemidef.quantumRelAlphaEntropy_smul`,
  `exists_petzRenyiDiv_not_smul_invariant`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`:
- Section III.A, Remark 1: `quantumRelAlphaEntropyReal_diagonal` through
  `PosDef.quantumRelAlphaEntropy_lt_top`.
- Section III.A, Remark 2:
  `IsDensityMatrix.re_trace_rpow_pos_and_finite` through
  `exists_remark2_trivial_inter_pos_trace_gt_one`.
- Section III.B, Lemma 4:
  `IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg` through
  `exists_step2_doublyStochastic_counterexample_lt_one`.
- Section III.B, Lemma 5: `PosSemidef.kronecker_rpow` through
  `PosSemidef.quantumRelAlphaEntropy_unitary_conj`.
- Section III.B, Remark 3 and Table I:
  `quantumRelAlphaEntropyReal_table1_pair1` through
  `exists_quantumRelAlphaEntropyReal_not_monotone`.
- Section III.B, Lemma 6 and Remark 4:
  `PosSemidef.quantumRelAlphaEntropyReal_smul` through `exists_petzRenyiDiv_not_smul_invariant`.

## Formalization Notes

1. Remark 2 claims `S_α(ρ ‖ σ) < ∞` for all `α > 0, α ≠ 1` iff
   `supp(ρ) ∩ supp(σ) ≠ ∅`. By Definition 1, finiteness holds iff
   `supp(ρ) ⊆ supp(σ)` (`exists_remark2_nontrivial_inter_infinite`), while positivity of the
   unguarded trace `re Tr(ρ σ^(α-1)) > 0` for `α > 1` holds iff `supp(ρ)` and `supp(σ)` are
   non-orthogonal (`exists_remark2_trivial_inter_pos_trace_gt_one`).
2. Equation `(keyineq)` in the proof of Lemma 4 states the lower
   bound for all `α > 0, α ≠ 1`; for `α > 1` the factor `α / (1 - α)` is negative so the
   inequality reverses (`exists_keyineq_counterexample_gt_one`).
3. Step 2 of the proof of Lemma 4 asserts `∑_{i,j} p_i q_j^(α-1) M_{ij} ≥ ∑_{i,j} p_i q_j^(α-1)`
   for `0 < α < 1`, which fails because the right-hand side lacks normalization
   (`exists_step2_doublyStochastic_counterexample_lt_one`).
4. Numerical values in Table I are reported in base-2 logarithms,
   whereas `quantumRelAlphaEntropyReal` uses the natural logarithm `Real.log` (equivalent up to
   the positive factor `1 / Real.log 2`).
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix
open scoped Matrix Kronecker InnerProductSpace MatrixOrder ComplexOrder

private lemma posSemidef_diagonal_ofReal {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (diagonal (fun i ↦ (f i : 𝕜))).PosSemidef :=
  PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩

/-! ### Commuting and Classical Reduction -/

section ClassicalReduction

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; simp [toLpLin_apply, mulVec_mulVec]

private lemma ker_diagonal_ofReal_le_iff (p q : n → ℝ) :
    LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin ≤
      LinearMap.ker (diagonal fun i ↦ (p i : 𝕜)).mulVecLin ↔ ∀ i, q i = 0 → p i = 0 := by
  classical
  refine ⟨fun h i hqi ↦ ?_, fun h v hv ↦ ?_⟩
  · have hmem : Pi.single i (1 : 𝕜) ∈ LinearMap.ker (diagonal fun j ↦ (q j : 𝕜)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext j
      by_cases hj : j = i <;> simp [mulVec_diagonal, hj, hqi]
    have hi := congrFun (LinearMap.mem_ker.mp (h hmem)) i
    simp only [mulVecLin_apply, mulVec_diagonal, Pi.single_eq_same, mul_one, Pi.zero_apply] at hi
    exact RCLike.ofReal_eq_zero.mp hi
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢; ext i
    have hqi : (q i : 𝕜) * v i = 0 := by
      simpa only [mulVec_diagonal, Pi.zero_apply] using congrFun hv i
    rcases mul_eq_zero.mp hqi with hq0 | hv0
    · simp [mulVec_diagonal, h i (RCLike.ofReal_eq_zero.mp hq0)]
    · simp [mulVec_diagonal, hv0]

/-- On diagonal nonnegative matrices, `quantumRelAlphaEntropyReal` reduces identically to
`classicalRelAlphaEntropyReal`. -/
theorem quantumRelAlphaEntropyReal_diagonal (α : ℝ) {p q : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    quantumRelAlphaEntropyReal α
        (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      classicalRelAlphaEntropyReal α p q := by
  rw [quantumRelAlphaEntropyReal_def, classicalRelAlphaEntropyReal_def,
    rpow_diagonal_ofReal hp α, rpow_diagonal_ofReal hq α,
    rpow_diagonal_ofReal hq (α - 1), diagonal_mul_diagonal]
  have htr : ∀ f : n → ℝ, RCLike.re (diagonal fun i ↦ (f i : 𝕜)).trace = ∑ i, f i :=
    fun f ↦ by rw [trace_diagonal, map_sum]; simp only [RCLike.ofReal_re]
  simp_rw [← RCLike.ofReal_mul]; rw [htr _, htr _, htr _]

/-- On diagonal nonnegative matrices, the extended-real `quantumRelAlphaEntropy` reduces to
`classicalRelAlphaEntropy`. -/
theorem quantumRelAlphaEntropy_diagonal (α : ℝ) {p q : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    quantumRelAlphaEntropy α
        (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      classicalRelAlphaEntropy α p q := by
  by_cases hsupp : ∀ i, q i = 0 → p i = 0
  · rw [quantumRelAlphaEntropy_of_ker_le ((ker_diagonal_ofReal_le_iff (𝕜 := 𝕜) p q).mpr hsupp),
      classicalRelAlphaEntropy_of_supp_le hsupp, quantumRelAlphaEntropyReal_diagonal α hp hq]
  · rw [quantumRelAlphaEntropy_of_not_ker_le
        ((ker_diagonal_ofReal_le_iff (𝕜 := 𝕜) p q).not.mpr hsupp),
      classicalRelAlphaEntropy_of_not_supp_le hsupp]

/-- When `ρ` and `σ` are diagonal in a common orthonormal eigenbasis `x`,
`quantumRelAlphaEntropyReal α ρ σ` reduces to `classicalRelAlphaEntropyReal α p q`. -/
theorem IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_classical
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q x) (α : ℝ) :
    quantumRelAlphaEntropyReal α ρ σ = classicalRelAlphaEntropyReal α p q := by
  rw [quantumRelAlphaEntropyReal_eq_spectral_sum hx hy α, classicalRelAlphaEntropyReal_def]
  have hsum : ∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, x j⟫_𝕜‖ ^ 2 = ∑ i, p i * q i ^ (α - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [x.inner_eq_zero hji.symm]; simp)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), x.inner_eq_one i, norm_one, one_pow, mul_one]
  rw [hsum]

/-- When `ρ` and `σ` are diagonal in a common orthonormal eigenbasis `x`, the extended-real
`quantumRelAlphaEntropy α ρ σ` reduces to `classicalRelAlphaEntropy α p q`. -/
theorem IsSpectralDecomp.quantumRelAlphaEntropy_eq_classical
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q x) (α : ℝ) :
    quantumRelAlphaEntropy α ρ σ = classicalRelAlphaEntropy α p q := by
  have hker_iff :
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔ ∀ i, q i = 0 → p i = 0 := by
    rw [← IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le hx.isHermitian hy.isHermitian,
      supportSubspace_le_iff_eigenval_inner_eq_zero hx hy]
    refine ⟨fun h i hqi ↦ by_contradiction fun hpi ↦ ?_, fun h i j hpi hqj ↦ ?_⟩
    · have h0 := h i i hpi hqi; rw [x.inner_eq_one i] at h0; exact one_ne_zero h0
    · by_cases hij : i = j
      · subst hij; exact absurd (h i hqj) hpi
      · exact x.inner_eq_zero hij
  by_cases hsupp : ∀ i, q i = 0 → p i = 0
  · rw [quantumRelAlphaEntropy_of_ker_le (hker_iff.mpr hsupp),
      classicalRelAlphaEntropy_of_supp_le hsupp, hx.quantumRelAlphaEntropyReal_eq_classical hy α]
  · rw [quantumRelAlphaEntropy_of_not_ker_le (mt hker_iff.mp hsupp),
      classicalRelAlphaEntropy_of_not_supp_le hsupp]

/-- Two commuting positive semidefinite matrices admit a joint orthonormal spectral
decomposition. -/
theorem PosSemidef.exists_joint_isSpectralDecomp_of_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q : n → ℝ),
      IsSpectralDecomp ρ p b ∧ IsSpectralDecomp σ q b := by
  classical
  have hρsym := isSymmetric_toEuclideanLin_iff.mpr hρ.1
  have hσsym := isSymmetric_toEuclideanLin_iff.mpr hσ.1
  have hAB : Commute ρ.toEuclideanLin σ.toEuclideanLin := LinearMap.ext fun v ↦ by
    change ρ.toEuclideanLin (σ.toEuclideanLin v) = σ.toEuclideanLin (ρ.toEuclideanLin v)
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hcomm.eq]
  let V : 𝕜 × 𝕜 → Submodule 𝕜 (EuclideanSpace 𝕜 n) := fun χ ↦
    Module.End.eigenspace ρ.toEuclideanLin χ.2 ⊓ Module.End.eigenspace σ.toEuclideanLin χ.1
  have hInt := hρsym.directSum_isInternal_of_commute hσsym hAB
  let _ : Fintype {χ : 𝕜 × 𝕜 // V χ ≠ ⊥} :=
    hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ := DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOJ := (hρsym.orthogonalFamily_eigenspace_inf_eigenspace hσsym).comp
    (Subtype.val_injective (p := fun χ : 𝕜 × 𝕜 ↦ V χ ≠ ⊥))
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let e := Fintype.equivFin n
  let b := (hVJ.subordinateOrthonormalBasis hn hOJ).reindex e.symm
  let idx : n → 𝕜 × 𝕜 := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hn (e i) hOJ).1
  have hmem : ∀ i : n,
      ρ.toEuclideanLin (b i) = (idx i).2 • b i ∧ σ.toEuclideanLin (b i) = (idx i).1 • b i := by
    intro i; have hsub := hVJ.subordinateOrthonormalBasis_subordinate hn (e i) hOJ
    rw [show b i = (hVJ.subordinateOrthonormalBasis hn hOJ) (e i) by simp [b]]
    exact ⟨Module.End.mem_eigenspace_iff.mp hsub.1, Module.End.mem_eigenspace_iff.mp hsub.2⟩
  have hreal : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) (u : EuclideanSpace 𝕜 n),
      ⟪u, u⟫_𝕜 = 1 → ∀ μ : 𝕜, M.toEuclideanLin u = μ • u →
      ((RCLike.re μ : ℝ) : 𝕜) = μ ∧ 0 ≤ RCLike.re μ := by
    intro M hM u hu μ hMu
    have hnn : (0 : 𝕜) ≤ μ := by
      rw [← show ⟪u, M.toEuclideanLin u⟫_𝕜 = μ by rw [hMu, inner_smul_right, hu, mul_one],
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa [toLpLin_apply] using (posSemidef_iff_dotProduct_mulVec.mp hM).2 u.ofLp
    obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hnn
    exact ⟨RCLike.ext (by simp) (by simp [him]), hre⟩
  have hρr := fun i ↦ hreal hρ (b i) (b.inner_eq_one i) (idx i).2 (hmem i).1
  have hσr := fun i ↦ hreal hσ (b i) (b.inner_eq_one i) (idx i).1 (hmem i).2
  exact ⟨b, fun i ↦ RCLike.re (idx i).2, fun i ↦ RCLike.re (idx i).1,
    ⟨fun i ↦ (hρr i).2, fun i ↦ by rw [(hρr i).1]; exact (hmem i).1⟩,
    ⟨fun i ↦ (hσr i).2, fun i ↦ by rw [(hσr i).1]; exact (hmem i).2⟩⟩

/-- For any two commuting positive semidefinite matrices `ρ` and `σ`, `quantumRelAlphaEntropy`
reduces to `classicalRelAlphaEntropy` on their joint eigenvalue weights. -/
theorem PosSemidef.quantumRelAlphaEntropy_eq_classical_of_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ)
    (α : ℝ) :
    ∃ p q : n → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
        ∑ i, p i = RCLike.re ρ.trace ∧ ∑ i, q i = RCLike.re σ.trace ∧
        quantumRelAlphaEntropy α ρ σ = classicalRelAlphaEntropy α p q := by
  obtain ⟨b, p, q, hx, hy⟩ := PosSemidef.exists_joint_isSpectralDecomp_of_commute hρ hσ hcomm
  exact ⟨p, q, hx.nonneg, hy.nonneg, hx.re_trace_eq_sum.symm, hy.re_trace_eq_sum.symm,
    hx.quantumRelAlphaEntropy_eq_classical hy α⟩

/-- If `σ` is positive definite, then `quantumRelAlphaEntropy α ρ σ` is finite for every `ρ` and
`α`. -/
theorem PosDef.quantumRelAlphaEntropy_lt_top
    {ρ σ : Matrix n n 𝕜} (hσ : σ.PosDef) (α : ℝ) :
    quantumRelAlphaEntropy α ρ σ < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, quantumRelAlphaEntropy_eq_top_iff, not_not]
  intro v hv
  have hv0 : v = 0 := hσ.mulVec_injective (by simpa [LinearMap.mem_ker, mulVecLin_apply] using hv)
  simp [hv0]

end ClassicalReduction

/-! ### Finiteness Characterization and Support Erratum -/

section FinitenessCharacterization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posSemidef_fin2_sum_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (r₁ r₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h00 : M 0 0 = r₁ + r₂) (h01 : M 0 1 = r₁)
    (h10 : M 1 0 = r₁) (h11 : M 1 1 = r₁) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11], fun v ↦ ?_⟩
  have hid : star v ⬝ᵥ M *ᵥ v = ((r₁ * ‖v 0 + v 1‖ ^ 2 + r₂ * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star v ⬝ᵥ M *ᵥ v =
        (r₁ : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) + (r₂ : ℂ) * (star (v 0) * v 0) := by
      simp only [dotProduct, Fin.sum_univ_two, mulVec, h00, h01, h10, h11, Pi.star_apply,
        star_add]; ring
    rw [h1, Complex.star_def, Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [hid, Complex.zero_le_real]; positivity

omit [DecidableEq n] in
private lemma isDensityMatrix_ne_zero {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ ≠ 0 := by
  rintro rfl; have htr := hρ.trace; simp at htr

private lemma isDensityMatrix_diagonal_of_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (p : m → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (diagonal fun i ↦ (p i : ℂ)).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_diagonal_ofReal p hp, ?_⟩
  rw [trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- For any density matrix `ρ` and any `α : ℝ`, `0 < RCLike.re (ρ ^ α).trace`. -/
theorem IsDensityMatrix.re_trace_rpow_pos_and_finite
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (α : ℝ) :
    0 < RCLike.re (ρ ^ α).trace :=
  re_trace_rpow_pos_of_posSemidef_ne_zero hρ.posSemidef (isDensityMatrix_ne_zero hρ) α

/-- For density matrices `ρ` and `σ` and any `α : ℝ`, `quantumRelAlphaEntropy α ρ σ < ⊤` if and
only if `supportSubspace ρ ≤ supportSubspace σ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (α : ℝ) :
    quantumRelAlphaEntropy α ρ σ < ⊤ ↔ supportSubspace ρ ≤ supportSubspace σ :=
  Papers.arxiv_2604_06908.quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le
    hρ.isHermitian hσ.isHermitian

/-- Under `supportSubspace ρ ≤ supportSubspace σ`, `RCLike.re (ρ * σ ^ (α - 1)).trace` is
strictly positive for every `α : ℝ`. -/
theorem IsDensityMatrix.re_trace_mul_rpow_pos_of_supportSubspace_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hsupp : supportSubspace ρ ≤ supportSubspace σ) (α : ℝ) :
    0 < RCLike.re (ρ * σ ^ (α - 1)).trace :=
  re_trace_mul_rpow_pos_of_ker_le hρ.posSemidef (isDensityMatrix_ne_zero hρ) hσ.posSemidef
    ((IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le hρ.isHermitian hσ.isHermitian).mp hsupp)
    α

/-- Under `supportSubspace ρ ≤ supportSubspace σ`, `quantumRelAlphaEntropy α ρ σ` agrees with
`(quantumRelAlphaEntropyReal α ρ σ : EReal)`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_eq_coe_of_supportSubspace_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hsupp : supportSubspace ρ ≤ supportSubspace σ) (α : ℝ) :
    quantumRelAlphaEntropy α ρ σ = (quantumRelAlphaEntropyReal α ρ σ : EReal) :=
  quantumRelAlphaEntropy_of_ker_le
    ((IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le hρ.isHermitian hσ.isHermitian).mp hsupp)

/-- For density matrices `ρ, σ` and `1 < α`, the trace `RCLike.re (ρ * σ ^ (α - 1)).trace` is
strictly positive iff `supportSubspace ρ` and `supportSubspace σ` are not orthogonal. -/
theorem IsDensityMatrix.re_trace_mul_rpow_sub_one_pos_iff_not_isOrtho
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {α : ℝ} (hα : 1 < α) :
    0 < RCLike.re (ρ * σ ^ (α - 1)).trace ↔
      ¬Submodule.IsOrtho (supportSubspace ρ) (supportSubspace σ) := by
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  set p := hρ.posSemidef.1.eigenvalues; set q := hσ.posSemidef.1.eigenvalues
  set x := hρ.posSemidef.1.eigenvectorBasis; set y := hσ.posSemidef.1.eigenvectorBasis
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α, Submodule.isOrtho_iff_inner_eq]
  push Not
  have hterm_nn : ∀ i j, 0 ≤ p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := fun i j ↦
    mul_nonneg (mul_nonneg (hx.nonneg i) (Real.rpow_nonneg (hy.nonneg j) _)) (sq_nonneg _)
  have hsum_pos_iff :
      (0 < ∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2) ↔
        ∃ i j, p i ≠ 0 ∧ q j ≠ 0 ∧ ⟪x i, y j⟫_𝕜 ≠ 0 := by
    rw [Finset.sum_pos_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)]
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, j, hpi, hqj, hij⟩ ↦ ⟨i, Finset.sum_pos'
      (fun k _ ↦ hterm_nn i k) ⟨j, Finset.mem_univ j, mul_pos (mul_pos
        (lt_of_le_of_ne (hx.nonneg i) (Ne.symm hpi))
        (Real.rpow_pos_of_pos (lt_of_le_of_ne (hy.nonneg j) (Ne.symm hqj)) (α - 1)))
        (pow_pos (norm_pos_iff.mpr hij) 2)⟩⟩⟩
    rw [Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hterm_nn i j)] at hi
    obtain ⟨j, -, hij⟩ := hi
    exact ⟨i, j, fun h0 ↦ by simp [h0] at hij,
      fun h0 ↦ by simp [h0, Real.zero_rpow hα1.ne'] at hij, fun h0 ↦ by simp [h0] at hij⟩
  rw [hsum_pos_iff]
  refine ⟨fun ⟨i, j, hpi, hqj, hij⟩ ↦ ⟨x i, (hx.mem_supportSubspace_basis_iff i).mpr hpi,
    y j, (hy.mem_supportSubspace_basis_iff j).mpr hqj, hij⟩, fun ⟨u, hu, v, hv, huv⟩ ↦ ?_⟩
  have hrepr : ⟪u, v⟫_𝕜 = ∑ i, ∑ j, starRingEnd 𝕜 ⟪x i, u⟫_𝕜 * ⟪y j, v⟫_𝕜 * ⟪x i, y j⟫_𝕜 := by
    conv_lhs => rw [← x.sum_repr' u, ← y.sum_repr' v]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, inner_smul_right]; ring
  have hex : ∃ i j, ⟪x i, u⟫_𝕜 ≠ 0 ∧ ⟪y j, v⟫_𝕜 ≠ 0 ∧ ⟪x i, y j⟫_𝕜 ≠ 0 := by
    by_contra! hall; apply huv; rw [hrepr]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases h1 : ⟪x i, u⟫_𝕜 = 0 <;> by_cases h2 : ⟪y j, v⟫_𝕜 = 0 <;> simp_all
  obtain ⟨i, j, hxu, hyv, hij⟩ := hex
  have hcoeff : ∀ (M : Matrix n n 𝕜) (d : n → ℝ) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)),
      IsSpectralDecomp M d b → ∀ z ∈ supportSubspace M, ∀ k, ⟪b k, z⟫_𝕜 ≠ 0 → d k ≠ 0 := by
    intro M d b hd z hz k hbk hd0; apply hbk
    obtain ⟨w, rfl⟩ := mem_supportSubspace_iff.mp hz
    rw [← isSymmetric_toEuclideanLin_iff.mpr hd.isHermitian (b k) w, hd.toEuclideanLin_apply k]
    simp [hd0]
  exact ⟨i, j, hcoeff ρ p x hx u hu i hxu, hcoeff σ q y hy v hv j hyv, hij⟩

/-- Counterexample showing nontrivial intersection `supportSubspace ρ ⊓ supportSubspace σ ≠ ⊥`
does not suffice for finiteness of `quantumRelAlphaEntropy α ρ σ`. -/
theorem exists_remark2_nontrivial_inter_infinite :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      supportSubspace ρ ⊓ supportSubspace σ ≠ ⊥ ∧
      ∀ α : ℝ, quantumRelAlphaEntropy α ρ σ = ⊤ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ ((![1, 0] i : ℝ) : ℂ)
  have hρ : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal_of_nonneg ![1, 0] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h0) 0
  have he₀_ρ : e₀ ∈ supportSubspace ρ := by
    refine mem_supportSubspace_iff.mpr ⟨(2 : ℂ) • e₀, WithLp.ofLp_injective 2 ?_⟩
    ext i; simp [ρ, toLpLin_apply, Matrix.smul_mulVec, Complex.real_smul]
  have he₀_σ : e₀ ∈ supportSubspace σ := by
    refine mem_supportSubspace_iff.mpr ⟨e₀, WithLp.ofLp_injective 2 ?_⟩
    ext i; fin_cases i <;> simp [σ, e₀, toLpLin_apply]
  have hinter : supportSubspace ρ ⊓ supportSubspace σ ≠ ⊥ := fun hbot ↦ he₀_ne <| by
    simpa using (hbot ▸ ⟨he₀_ρ, he₀_σ⟩ : e₀ ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))))
  have hnotker : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := fun hle ↦ by
    have hmem : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext i; fin_cases i <;> simp [σ, mulVec_diagonal]
    have h1 := congrFun (show ρ *ᵥ ![0, 1] = 0 by simpa [mulVecLin_apply] using hle hmem) 1
    simp [ρ, Matrix.smul_mulVec, Complex.real_smul] at h1
  exact ⟨ρ, σ, hρ, hσ, hinter, fun α ↦ quantumRelAlphaEntropy_of_not_ker_le hnotker⟩

/-- Counterexample showing trivial intersection `supportSubspace ρ ⊓ supportSubspace σ = ⊥` does
not force `RCLike.re (ρ * σ ^ (α - 1)).trace = 0` or divergence of `quantumRelAlphaEntropyReal`
when `α > 1`. -/
theorem exists_remark2_trivial_inter_pos_trace_gt_one :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      supportSubspace ρ ⊓ supportSubspace σ = ⊥ ∧
      0 < RCLike.re (ρ * σ ^ ((2 : ℝ) - 1)).trace ∧
      RCLike.re (ρ * σ ^ ((2 : ℝ) - 1)).trace = 2⁻¹ ∧
      quantumRelAlphaEntropyReal 2 ρ σ = 2 * Real.log 2 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ ((![1, 0] i : ℝ) : ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_of_nonneg ![1, 0] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  have hσ_psd : σ.PosSemidef := posSemidef_fin2_sum_sq 2⁻¹ 0 (by norm_num) le_rfl
    (by simp [σ]) (by simp [σ]) (by simp [σ]) (by simp [σ])
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ_psd, by
    simp only [σ, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply]; norm_num⟩
  have hinter : supportSubspace ρ ⊓ supportSubspace σ = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvρ, hvσ⟩
    obtain ⟨u₁, hu₁⟩ := mem_supportSubspace_iff.mp hvρ
    obtain ⟨u₂, hu₂⟩ := mem_supportSubspace_iff.mp hvσ
    have hv1 : v 1 = 0 := by
      simpa [ρ, toLpLin_apply, mulVec_diagonal] using (congrFun (congrArg WithLp.ofLp hu₁) 1).symm
    have hv01 : v 0 = v 1 := by
      have h0 := congrFun (congrArg WithLp.ofLp hu₂) 0
      have h1 := congrFun (congrArg WithLp.ofLp hu₂) 1
      simp only [σ, toLpLin_apply, mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two] at h0 h1
      exact h0.symm.trans h1
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hv01, hv1]
  have hsq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.PosSemidef → M * M = M → M ^ (2 : ℝ) = M :=
    fun M hM hi ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast M 2 hM.nonneg, pow_two, hi]
  have hρ2 : ρ ^ (2 : ℝ) = ρ :=
    hsq ρ hρ.posSemidef (by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, Matrix.mul_apply])
  have hσ2 : σ ^ (2 : ℝ) = σ :=
    hsq σ hσ.posSemidef (by ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.mul_apply])
  have htr : RCLike.re (ρ * σ ^ ((2 : ℝ) - 1)).trace = 2⁻¹ := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, CFC.rpow_one σ hσ.posSemidef.nonneg]
    simp only [ρ, σ, Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_two]; norm_num
  have hval : quantumRelAlphaEntropyReal 2 ρ σ = 2 * Real.log 2 := by
    rw [quantumRelAlphaEntropyReal_def, htr, hρ2, hσ2, hρ.re_trace, hσ.re_trace, Real.log_one,
      Real.log_inv]; ring
  exact ⟨ρ, σ, hρ, hσ, hinter, by rw [htr]; norm_num, htr, hval⟩

end FinitenessCharacterization

/-! ### Non-Negativity, Equality Characterization, and Proof Errata -/

section NonnegativityAndEquality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma eq_of_isSpectralDecomp_eigenval_eq_mul
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1)
    {c : ℝ} (hc : ∀ i j, ⟪x i, y j⟫_𝕜 ≠ 0 → p i = c * q j) :
    ρ = σ := by
  have hlin : ρ.toEuclideanLin = ((c : 𝕜) • σ).toEuclideanLin := by
    refine y.toBasis.ext fun j ↦ ?_; rw [OrthonormalBasis.coe_toBasis]
    have hρyj : ρ.toEuclideanLin (y j) = ((c * q j : ℝ) : 𝕜) • y j := by
      conv_lhs => rw [← x.sum_repr' (y j)]
      simp only [map_sum, LinearMap.map_smul, hx.toEuclideanLin_apply]
      have hterm : ∑ i, ⟪x i, y j⟫_𝕜 • ((p i : 𝕜) • x i) =
          ∑ i, ((c * q j : ℝ) : 𝕜) • (⟪x i, y j⟫_𝕜 • x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : ⟪x i, y j⟫_𝕜 = 0
        · simp [hij]
        · rw [hc i j hij, smul_comm]
      rw [hterm, ← Finset.smul_sum, x.sum_repr']
    have hσyj : ((c : 𝕜) • σ).toEuclideanLin (y j) = ((c * q j : ℝ) : 𝕜) • y j := by
      rw [map_smul, LinearMap.smul_apply, hy.toEuclideanLin_apply j, smul_smul,
        ← RCLike.ofReal_mul]
    exact hρyj.trans hσyj.symm
  have hρeq : ρ = (c : 𝕜) • σ := Matrix.toEuclideanLin.injective hlin
  have hc1 : (c : 𝕜) = 1 := by
    have htr := congrArg Matrix.trace hρeq
    rw [hρtr, trace_smul, hσtr, smul_eq_mul, mul_one] at htr; exact htr.symm
  simpa [hc1] using hρeq

omit [DecidableEq n] in
private lemma eq_of_sum_weighted_geom_eq_arith
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    {a b : n → n → ℝ} (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j)
    (hsum : ∑ i, ∑ j, a i j ^ w₁ * b i j ^ w₂ = ∑ i, ∑ j, (w₁ * a i j + w₂ * b i j)) :
    ∀ i j, a i j = b i j := by
  have hle : ∀ i j, a i j ^ w₁ * b i j ^ w₂ ≤ w₁ * a i j + w₂ * b i j := fun i j ↦
    Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le (ha i j) (hb i j) hw
  have hrow := (Finset.sum_eq_sum_iff_of_le
    (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j)).mp hsum
  intro i j
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle i k)).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ (ha i j) (hb i j) hw).mp hpt

private lemma quantumRelAlphaEntropyReal_nonneg_and_eq_gt_one
    {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ quantumRelAlphaEntropyReal α ρ σ ∧
      (quantumRelAlphaEntropyReal α ρ σ = 0 → ρ = σ) := by
  have hα0 : 0 < α := by linarith
  have hρ0 := isDensityMatrix_ne_zero hρ; have hσ0 := isDensityMatrix_ne_zero hσ
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  set p := hρ.posSemidef.1.eigenvalues; set q := hσ.posSemidef.1.eigenvalues
  set x := hρ.posSemidef.1.eigenvectorBasis; set y := hσ.posSemidef.1.eigenvectorBasis
  set A := RCLike.re (ρ ^ α).trace; set B := RCLike.re (σ ^ α).trace
  set T := RCLike.re (ρ * σ ^ (α - 1)).trace
  have hA : 0 < A := re_trace_rpow_pos_of_posSemidef_ne_zero hρ.posSemidef hρ0 α
  have hB : 0 < B := re_trace_rpow_pos_of_posSemidef_ne_zero hσ.posSemidef hσ0 α
  have hT : 0 < T := re_trace_mul_rpow_pos_of_ker_le hρ.posSemidef hρ0 hσ.posSemidef hker α
  have hA_eq : A = ∑ i, p i ^ α := hx.re_trace_rpow_eq_sum α
  have hB_eq : B = ∑ j, q j ^ α := hy.re_trace_rpow_eq_sum α
  have hT_eq : T = ∑ i, ∑ j, p i * q j ^ (α - 1) * overlapMatrix x y i j := by
    simpa [T, overlapMatrix_apply] using re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α
  let w₁ : ℝ := α⁻¹; let w₂ : ℝ := 1 - α⁻¹
  have hw₁ : 0 < w₁ := inv_pos.mpr hα0
  have hw₂ : 0 < w₂ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
  have hw : w₁ + w₂ = 1 := by ring
  let a : n → n → ℝ := fun i j ↦ (p i ^ α / A) * overlapMatrix x y i j
  let b : n → n → ℝ := fun i j ↦ (q j ^ α / B) * overlapMatrix x y i j
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦
    mul_nonneg (div_nonneg (Real.rpow_nonneg (hx.nonneg i) α) hA.le)
      (overlapMatrix_nonneg x y i j)
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦
    mul_nonneg (div_nonneg (Real.rpow_nonneg (hy.nonneg j) α) hB.le)
      (overlapMatrix_nonneg x y i j)
  have hgm (i j : n) : a i j ^ w₁ * b i j ^ w₂ =
      (p i * q j ^ (α - 1) * overlapMatrix x y i j) *
        (A ^ (-(1 / α)) * B ^ (-((α - 1) / α))) := by
    have hM := overlapMatrix_nonneg x y i j
    have hp_rpow : (p i ^ α) ^ w₁ = p i := by
      rw [← Real.rpow_mul (hx.nonneg i), mul_inv_cancel₀ hα0.ne', Real.rpow_one]
    have hq_rpow : (q j ^ α) ^ w₂ = q j ^ (α - 1) := by
      rw [← Real.rpow_mul (hy.nonneg j)]; congr 1; dsimp [w₂]; field_simp [hα0.ne']
    have hM_rpow : overlapMatrix x y i j ^ w₁ * overlapMatrix x y i j ^ w₂ =
        overlapMatrix x y i j := by
      rw [← Real.rpow_add' hM (by linarith [hw]), hw, Real.rpow_one]
    dsimp [a, b]
    rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg (hx.nonneg i) α) hA.le) hM,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg (hy.nonneg j) α) hB.le) hM,
      Real.div_rpow (Real.rpow_nonneg (hx.nonneg i) α) hA.le,
      Real.div_rpow (Real.rpow_nonneg (hy.nonneg j) α) hB.le, hp_rpow, hq_rpow,
      div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hA.le, ← Real.rpow_neg hB.le,
      show A ^ (-w₁) = A ^ (-(1 / α)) by simp [w₁, one_div],
      show B ^ (-w₂) = B ^ (-((α - 1) / α)) by congr 1; dsimp [w₂]; field_simp [hα0.ne']]
    rw [show (p i * A ^ (-(1 / α)) * overlapMatrix x y i j ^ w₁) *
        (q j ^ (α - 1) * B ^ (-((α - 1) / α)) * overlapMatrix x y i j ^ w₂) =
        (p i * q j ^ (α - 1) * (overlapMatrix x y i j ^ w₁ * overlapMatrix x y i j ^ w₂)) *
        (A ^ (-(1 / α)) * B ^ (-((α - 1) / α))) by ring, hM_rpow]
  have hsum_a : ∑ i, ∑ j, a i j = 1 := by
    simp only [a, ← Finset.mul_sum, sum_overlapMatrix_right, mul_one, ← Finset.sum_div, ← hA_eq,
      div_self hA.ne']
  have hsum_b : ∑ i, ∑ j, b i j = 1 := by
    rw [Finset.sum_comm]; simp only [b, ← Finset.mul_sum, sum_overlapMatrix_left, mul_one,
      ← Finset.sum_div, ← hB_eq, div_self hB.ne']
  have hsum_gm : ∑ i, ∑ j, a i j ^ w₁ * b i j ^ w₂ =
      T * A ^ (-(1 / α)) * B ^ (-((α - 1) / α)) := by
    simp_rw [hgm, ← Finset.sum_mul, ← hT_eq, mul_assoc]
  have hsum_am : ∑ i, ∑ j, (w₁ * a i j + w₂ * b i j) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_a, hsum_b, mul_one, mul_one, hw]
  have hratio_le : T * A ^ (-(1 / α)) * B ^ (-((α - 1) / α)) ≤ 1 := by
    rw [← hsum_gm, ← hsum_am]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le (ha_nn i j) (hb_nn i j) hw
  have hratio_pos : 0 < T * A ^ (-(1 / α)) * B ^ (-((α - 1) / α)) :=
    mul_pos (mul_pos hT (Real.rpow_pos_of_pos hA _)) (Real.rpow_pos_of_pos hB _)
  have hrew : quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (T * A ^ (-(1 / α)) * B ^ (-((α - 1) / α))) :=
    quantumRelAlphaEntropyReal_eq_trace_rpow hα0 hα.ne' hρ.posSemidef hρ0 hσ.posSemidef hker
  have hcoeff_neg : α / (1 - α) < 0 := div_neg_of_pos_of_neg hα0 (sub_neg.mpr hα)
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [hrew]
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff_neg.le (Real.log_nonpos hratio_pos.le hratio_le)
  rw [hrew, mul_eq_zero] at heq
  have hratio_eq : T * A ^ (-(1 / α)) * B ^ (-((α - 1) / α)) = 1 :=
    ((Real.log_eq_zero.mp (heq.resolve_left hcoeff_neg.ne)).resolve_left
      hratio_pos.ne').resolve_right (by linarith)
  have hab_eq := eq_of_sum_weighted_geom_eq_arith hw₁ hw₂ hw ha_nn hb_nn
    (by rw [hsum_gm, hsum_am, hratio_eq])
  refine eq_of_isSpectralDecomp_eigenval_eq_mul hx hy hρ.trace hσ.trace
    (c := (A / B) ^ (1 / α)) fun i j hij ↦ ?_
  have hMpos : 0 < overlapMatrix x y i j := by
    rw [overlapMatrix_apply]; exact pow_pos (norm_pos_iff.mpr hij) 2
  have hpq_rpow : p i ^ α / A = q j ^ α / B := mul_right_cancel₀ hMpos.ne' (hab_eq i j)
  have hroot : ∀ {t M : ℝ}, 0 ≤ t → 0 < M → t = (t ^ α / M) ^ (1 / α) * M ^ (1 / α) :=
    fun ht hM ↦ by rw [Real.div_rpow (Real.rpow_nonneg ht α) hM.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM (1 / α)).ne', ← Real.rpow_mul ht,
      mul_one_div_cancel hα0.ne', Real.rpow_one]
  calc p i = (p i ^ α / A) ^ (1 / α) * A ^ (1 / α) := hroot (hx.nonneg i) hA
    _ = (A / B) ^ (1 / α) * ((q j ^ α / B) ^ (1 / α) * B ^ (1 / α)) := by
        rw [hpq_rpow, Real.div_rpow hA.le hB.le]
        field_simp [(Real.rpow_pos_of_pos hB (1 / α)).ne']
    _ = (A / B) ^ (1 / α) * q j := by rw [← hroot (hy.nonneg j) hB]

private lemma quantumRelAlphaEntropyReal_nonneg_and_eq_lt_one
    {α : ℝ} (hα : 0 < α) (hαlt : α < 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ quantumRelAlphaEntropyReal α ρ σ ∧
      (quantumRelAlphaEntropyReal α ρ σ = 0 → ρ = σ) := by
  have hρ0 := isDensityMatrix_ne_zero hρ; have hσ0 := isDensityMatrix_ne_zero hσ
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  set p := hρ.posSemidef.1.eigenvalues; set q := hσ.posSemidef.1.eigenvalues
  set x := hρ.posSemidef.1.eigenvectorBasis; set y := hσ.posSemidef.1.eigenvectorBasis
  set A := RCLike.re (ρ ^ α).trace; set B := RCLike.re (σ ^ α).trace
  set T := RCLike.re (ρ * σ ^ (α - 1)).trace
  have hA : 0 < A := re_trace_rpow_pos_of_posSemidef_ne_zero hρ.posSemidef hρ0 α
  have hB : 0 < B := re_trace_rpow_pos_of_posSemidef_ne_zero hσ.posSemidef hσ0 α
  have hT : 0 < T := re_trace_mul_rpow_pos_of_ker_le hρ.posSemidef hρ0 hσ.posSemidef hker α
  have hA_eq : A = ∑ i, p i ^ α := hx.re_trace_rpow_eq_sum α
  have hB_eq : B = ∑ j, q j ^ α := hy.re_trace_rpow_eq_sum α
  have hT_eq : T = ∑ i, ∑ j, p i * q j ^ (α - 1) * overlapMatrix x y i j := by
    simpa [T, overlapMatrix_apply] using re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α
  let w₁ : ℝ := α; let w₂ : ℝ := 1 - α
  have hw₁ : 0 < w₁ := hα; have hw₂ : 0 < w₂ := sub_pos.mpr hαlt; have hw : w₁ + w₂ = 1 := by ring
  let a : n → n → ℝ := fun i j ↦ (p i * q j ^ (α - 1) * overlapMatrix x y i j) / T
  let b : n → n → ℝ := fun i j ↦ (q j ^ α * overlapMatrix x y i j) / B
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦ div_nonneg (mul_nonneg
    (mul_nonneg (hx.nonneg i) (Real.rpow_nonneg (hy.nonneg j) _)) (overlapMatrix_nonneg x y i j))
    hT.le
  have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg (hy.nonneg j) α) (overlapMatrix_nonneg x y i j)) hB.le
  have hTB_pos : 0 < T ^ α * B ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos hT α) (Real.rpow_pos_of_pos hB (1 - α))
  have hgm (i j : n) :
      a i j ^ w₁ * b i j ^ w₂ = (p i ^ α * overlapMatrix x y i j) / (T ^ α * B ^ (1 - α)) := by
    rcases (hy.nonneg j).eq_or_lt with hqj0 | hqj_pos
    · have ha0 : a i j = 0 := by simp [a, ← hqj0, Real.zero_rpow (sub_ne_zero.mpr hαlt.ne)]
      have hb0 : b i j = 0 := by simp [b, ← hqj0, Real.zero_rpow hα.ne']
      rw [ha0, hb0, Real.zero_rpow hw₁.ne', Real.zero_rpow hw₂.ne', mul_zero]
      by_cases hij : ⟪x i, y j⟫_𝕜 = 0
      · simp [overlapMatrix_apply, hij]
      · simp [eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj0.symm,
          Real.zero_rpow hα.ne']
    · have hM := overlapMatrix_nonneg x y i j
      have hM_rpow : overlapMatrix x y i j ^ w₁ * overlapMatrix x y i j ^ w₂ =
          overlapMatrix x y i j := by
        rw [← Real.rpow_add' hM (by linarith [hw]), hw, Real.rpow_one]
      have hq_cancel : (q j ^ (α - 1)) ^ w₁ * (q j ^ α) ^ w₂ = 1 := by
        rw [← Real.rpow_mul hqj_pos.le, ← Real.rpow_mul hqj_pos.le, ← Real.rpow_add hqj_pos,
          show (α - 1) * w₁ + α * w₂ = 0 by dsimp [w₁, w₂]; ring, Real.rpow_zero]
      dsimp [a, b]
      rw [Real.div_rpow (mul_nonneg (mul_nonneg (hx.nonneg i) (Real.rpow_nonneg hqj_pos.le _)) hM)
          hT.le, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hqj_pos.le α) hM) hB.le,
        Real.mul_rpow (mul_nonneg (hx.nonneg i) (Real.rpow_nonneg hqj_pos.le _)) hM,
        Real.mul_rpow (hx.nonneg i) (Real.rpow_nonneg hqj_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hqj_pos.le α) hM,
        show ((p i ^ w₁ * (q j ^ (α - 1)) ^ w₁ * overlapMatrix x y i j ^ w₁) / T ^ w₁) *
            (((q j ^ α) ^ w₂ * overlapMatrix x y i j ^ w₂) / B ^ w₂) =
            (p i ^ w₁ * ((q j ^ (α - 1)) ^ w₁ * (q j ^ α) ^ w₂) *
            (overlapMatrix x y i j ^ w₁ * overlapMatrix x y i j ^ w₂)) / (T ^ w₁ * B ^ w₂) by
          ring, hq_cancel, hM_rpow, mul_one]
  have hsum_a : ∑ i, ∑ j, a i j = 1 := by
    simp only [a, ← Finset.sum_div, ← hT_eq, div_self hT.ne']
  have hsum_b : ∑ i, ∑ j, b i j = 1 := by
    rw [Finset.sum_comm]; simp only [b, ← Finset.sum_div, ← Finset.mul_sum,
      sum_overlapMatrix_left, mul_one, ← hB_eq, div_self hB.ne']
  have hsum_gm : ∑ i, ∑ j, a i j ^ w₁ * b i j ^ w₂ = A / (T ^ α * B ^ (1 - α)) := by
    simp_rw [hgm, ← Finset.sum_div, ← Finset.mul_sum, sum_overlapMatrix_right, mul_one, ← hA_eq]
  have hsum_am : ∑ i, ∑ j, (w₁ * a i j + w₂ * b i j) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_a, hsum_b, mul_one, mul_one, hw]
  have hA_le : A ≤ T ^ α * B ^ (1 - α) := by
    rw [← div_le_one hTB_pos, ← hsum_gm, ← hsum_am]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le (ha_nn i j) (hb_nn i j) hw
  have hmul_eq : (1 - α) * quantumRelAlphaEntropyReal α ρ σ =
      (α * Real.log T + (1 - α) * Real.log B) - Real.log A := by
    rw [quantumRelAlphaEntropyReal_def]; field_simp [hw₂.ne']; ring
  have hlog_TB : Real.log (T ^ α * B ^ (1 - α)) = α * Real.log T + (1 - α) * Real.log B := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hT α).ne' (Real.rpow_pos_of_pos hB _).ne',
      Real.log_rpow hT, Real.log_rpow hB]
  have hlog_le : Real.log A ≤ α * Real.log T + (1 - α) * Real.log B :=
    hlog_TB ▸ Real.log_le_log hA hA_le
  refine ⟨nonneg_of_mul_nonneg_right (by linarith [hmul_eq, hlog_le]) hw₂, fun heq ↦ ?_⟩
  rw [heq, mul_zero] at hmul_eq
  have hlog_eq : Real.log A = Real.log (T ^ α * B ^ (1 - α)) := by linarith [hmul_eq, hlog_TB]
  have hab_eq := eq_of_sum_weighted_geom_eq_arith hw₁ hw₂ hw ha_nn hb_nn
    (by rw [hsum_gm, hsum_am, Real.log_injOn_pos hA hTB_pos hlog_eq, div_self hTB_pos.ne'])
  refine eq_of_isSpectralDecomp_eigenval_eq_mul hx hy hρ.trace hσ.trace (c := T / B)
    fun i j hij ↦ ?_
  rcases (hy.nonneg j).eq_or_lt with hqj0 | hqj_pos
  · rw [← hqj0, mul_zero]
    exact eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj0.symm
  · have hMpos : 0 < overlapMatrix x y i j := by
      rw [overlapMatrix_apply]; exact pow_pos (norm_pos_iff.mpr hij) 2
    have hmul : p i * q j ^ (α - 1) / T = q j ^ α / B :=
      mul_right_cancel₀ hMpos.ne' (by simpa [a, b, mul_div_right_comm] using hab_eq i j)
    have hq_inv : q j ^ (α - 1) * q j ^ (1 - α) = 1 := by rw [← Real.rpow_add hqj_pos]; simp
    calc p i = (p i * q j ^ (α - 1) / T) * T * q j ^ (1 - α) := by
          rw [div_mul_cancel₀ _ hT.ne', mul_assoc, hq_inv, mul_one]
      _ = (T / B) * (q j ^ α * q j ^ (1 - α)) := by rw [hmul]; ring
      _ = (T / B) * q j := by rw [← Real.rpow_add hqj_pos, add_sub_cancel, Real.rpow_one]

/-- Non-negativity of `quantumRelAlphaEntropyReal` for all `α > 0, α ≠ 1` and density matrices
`ρ, σ` with `ker σ ≤ ker ρ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ quantumRelAlphaEntropyReal α ρ σ := by
  rcases hα1.lt_or_gt with hlt | hgt
  · exact (quantumRelAlphaEntropyReal_nonneg_and_eq_lt_one hα hlt hρ hσ hker).1
  · exact (quantumRelAlphaEntropyReal_nonneg_and_eq_gt_one hgt hρ hσ hker).1

/-- For any density matrix `ρ` and any `α : ℝ`, `quantumRelAlphaEntropyReal α ρ ρ = 0`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_self
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (α : ℝ) :
    quantumRelAlphaEntropyReal α ρ ρ = 0 := by
  by_cases hα0 : α = 0
  · subst hα0; simp [quantumRelAlphaEntropyReal_def]
  · have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
    rw [hx.quantumRelAlphaEntropyReal_eq_classical hx α, classicalRelAlphaEntropyReal_def]
    have hsum : ∑ i, hρ.posSemidef.1.eigenvalues i * hρ.posSemidef.1.eigenvalues i ^ (α - 1) =
        ∑ i, hρ.posSemidef.1.eigenvalues i ^ α := Finset.sum_congr rfl fun i _ ↦ by
      rcases (hx.nonneg i).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hα0]
      · nth_rw 1 [← Real.rpow_one (hρ.posSemidef.1.eigenvalues i)]
        rw [← Real.rpow_add hpos, add_sub_cancel]
    rw [hsum]
    by_cases hα1 : α = 1
    · subst hα1
      simp [show ∑ i, hρ.posSemidef.1.eigenvalues i = 1 by rw [← hx.re_trace_eq_sum, hρ.re_trace]]
    · field_simp [sub_ne_zero.mpr (Ne.symm hα1)]; ring

/-- Equality characterization for `quantumRelAlphaEntropyReal` on the support-dominated branch:
for `α > 0, α ≠ 1`, `quantumRelAlphaEntropyReal α ρ σ = 0 ↔ ρ = σ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ IsDensityMatrix.quantumRelAlphaEntropyReal_self hρ α⟩
  rcases hα1.lt_or_gt with hlt | hgt
  · exact (quantumRelAlphaEntropyReal_nonneg_and_eq_lt_one hα hlt hρ hσ hker).2 heq
  · exact (quantumRelAlphaEntropyReal_nonneg_and_eq_gt_one hgt hρ hσ hker).2 heq

/-- Unconditional non-negativity of `quantumRelAlphaEntropy α ρ σ` for all density matrices
`ρ, σ` and `α > 0, α ≠ 1`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_nonneg
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ quantumRelAlphaEntropy α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg hα hα1 hρ hσ hker
  · rw [quantumRelAlphaEntropy_of_not_ker_le hker]; exact le_top

/-- Faithfulness of `quantumRelAlphaEntropy`: for all density matrices `ρ, σ` and `α > 0, α ≠ 1`,
`quantumRelAlphaEntropy α ρ σ = 0 ↔ ρ = σ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumRelAlphaEntropy α ρ σ = 0 ↔ ρ = σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff hα hα1 hρ hσ hker
  · rw [quantumRelAlphaEntropy_of_not_ker_le hker]
    exact ⟨fun h ↦ absurd h (EReal.top_ne_coe 0), fun h ↦ absurd (h ▸ le_rfl) hker⟩

/-- Counterexample showing the reverse trace Hölder inequality fails for `α > 1`:
for `α = 2`, `ρ = diagonal ![2⁻¹, 2⁻¹]`, and `σ = diagonal ![4⁻¹, 3/4]`, the inequality
reverses (`1/2 < √5 / 4`). -/
theorem exists_keyineq_counterexample_gt_one :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      RCLike.re (ρ * σ ^ ((2 : ℝ) - 1)).trace <
        RCLike.re (ρ ^ (2 : ℝ)).trace ^ (1 / (2 : ℝ)) *
          RCLike.re (σ ^ (2 : ℝ)).trace ^ (((2 : ℝ) - 1) / 2) := by
  let p : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]; let q : Fin 2 → ℝ := ![4⁻¹, 3 / 4]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (p i : ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (q i : ℂ)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hρ := isDensityMatrix_diagonal_of_nonneg p hp (by norm_num [p])
  have hσ := isDensityMatrix_diagonal_of_nonneg q hq (by norm_num [q])
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    (ker_diagonal_ofReal_le_iff (𝕜 := ℂ) p q).mpr fun i hqi ↦ by
      fin_cases i <;> norm_num [q] at hqi
  have hT : RCLike.re (ρ * σ ^ ((2 : ℝ) - 1)).trace = 2⁻¹ := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, CFC.rpow_one σ hσ.posSemidef.nonneg]
    simp [ρ, σ, p, q, Matrix.trace]; norm_num
  have hA : RCLike.re (ρ ^ (2 : ℝ)).trace = 2⁻¹ := by
    have hρ2 : ρ ^ (2 : ℝ) = diagonal fun i ↦ ((p i ^ (2 : ℝ) : ℝ) : ℂ) := by
      simpa [ρ] using rpow_diagonal_ofReal (𝕜 := ℂ) hp 2
    rw [hρ2, trace_diagonal, map_sum]; simp only [Fin.sum_univ_two]; norm_num [p]
  have hB : RCLike.re (σ ^ (2 : ℝ)).trace = 5 / 8 := by
    have hσ2 : σ ^ (2 : ℝ) = diagonal fun i ↦ ((q i ^ (2 : ℝ) : ℝ) : ℂ) := by
      simpa [σ] using rpow_diagonal_ofReal (𝕜 := ℂ) hq 2
    rw [hσ2, trace_diagonal, map_sum]; simp only [Fin.sum_univ_two]; norm_num [q]
  have hineq : (2⁻¹ : ℝ) < (2⁻¹ : ℝ) ^ (1 / (2 : ℝ)) * (5 / 8 : ℝ) ^ (((2 : ℝ) - 1) / 2) := by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨ρ, σ, hρ, hσ, hker, ?_⟩; simpa only [hT, hA, hB] using hineq

/-- Counterexample showing the unnormalized doubly stochastic transition inequality fails for
`0 < α < 1`: for `α = 1/2`, `p = ![1, 0]`, `q = ![1/4, 3/4]`, and the standard basis `x = y`,
`∑_{i,j} p_i q_j^(α-1)` strictly exceeds `∑_{i,j} p_i q_j^(α-1) M_{ij}`. -/
theorem exists_step2_doublyStochastic_counterexample_lt_one :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 → ℝ)
      (x y : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      IsSpectralDecomp ρ p x ∧ IsSpectralDecomp σ q y ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      (∀ j, 0 < q j) ∧
      ∑ i, ∑ j, p i * q j ^ ((2 : ℝ)⁻¹ - 1) * overlapMatrix x y i j <
        ∑ i, ∑ j, p i * q j ^ ((2 : ℝ)⁻¹ - 1) := by
  let p : Fin 2 → ℝ := ![1, 0]; let q : Fin 2 → ℝ := ![4⁻¹, 3 / 4]
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (p i : ℂ)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (q i : ℂ)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hdiag_spec (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
      IsSpectralDecomp (diagonal fun i ↦ (d i : ℂ)) d e := ⟨hd, fun i ↦ by
    apply WithLp.ofLp_injective 2; ext j
    simp only [toLpLin_apply, mulVec_diagonal, e, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hji : j = i <;> simp [hji]⟩
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    (ker_diagonal_ofReal_le_iff (𝕜 := ℂ) p q).mpr fun i hqi ↦ absurd hqi (hq i).ne'
  have h4inv : (4⁻¹ : ℝ) ^ ((2 : ℝ)⁻¹ - 1) = 2 := by
    rw [show (2 : ℝ)⁻¹ - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.inv_rpow (by norm_num), inv_inv, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlhs : ∑ i, ∑ j, p i * q j ^ ((2 : ℝ)⁻¹ - 1) * overlapMatrix e e i j = 2 := by
    have hM (i j : Fin 2) : overlapMatrix e e i j = if i = j then 1 else 0 := by
      rw [overlapMatrix_apply]; by_cases hij : i = j <;> simp [e.inner_eq_zero, hij]
    simp only [Fin.sum_univ_two, hM]; norm_num [p, q, h4inv]
  have hrhs : ∑ i, ∑ j, p i * q j ^ ((2 : ℝ)⁻¹ - 1) = 2 + (3 / 4 : ℝ) ^ ((2 : ℝ)⁻¹ - 1) := by
    simp only [Fin.sum_univ_two]; norm_num [p, q, h4inv]
  refine ⟨ρ, σ, p, q, e, e, isDensityMatrix_diagonal_of_nonneg p hp (by norm_num [p]),
    isDensityMatrix_diagonal_of_nonneg q (fun i ↦ (hq i).le) (by norm_num [q]),
    hdiag_spec p hp, hdiag_spec q fun i ↦ (hq i).le, hker, hq, ?_⟩
  rw [hlhs, hrhs]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) ((2 : ℝ)⁻¹ - 1)]

end NonnegativityAndEquality

/-! ### Tensor Product Additivity and Unitary Invariance -/

section TensorAndUnitary

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Real powers distribute over Kronecker products of positive semidefinite matrices:
`(A ⊗ₖ B) ^ r = (A ^ r) ⊗ₖ (B ^ r)` for every `r : ℝ`. -/
theorem PosSemidef.kronecker_rpow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℝ) :
    (A ⊗ₖ B) ^ r = (A ^ r) ⊗ₖ (B ^ r) := by
  set U_A : Matrix m m 𝕜 := (hA.1.eigenvectorUnitary : Matrix m m 𝕜)
  set U_B : Matrix n n 𝕜 := (hB.1.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : U_A ⊗ₖ U_B ∈ unitaryGroup (m × n) 𝕜 :=
    Matrix.kronecker_mem_unitary hA.1.eigenvectorUnitary.2 hB.1.eigenvectorUnitary.2
  have hspecA : A = U_A * diagonal (fun i ↦ (hA.1.eigenvalues i : 𝕜)) * U_Aᴴ := by
    have h0 := hA.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hspecB : B = U_B * diagonal (fun j ↦ (hB.1.eigenvalues j : 𝕜)) * U_Bᴴ := by
    have h0 := hB.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hD_A := posSemidef_diagonal_ofReal (𝕜 := 𝕜) hA.1.eigenvalues hA.eigenvalues_nonneg
  have hD_B := posSemidef_diagonal_ofReal (𝕜 := 𝕜) hB.1.eigenvalues hB.eigenvalues_nonneg
  have hAB_nn : ∀ ij : m × n, 0 ≤ hA.1.eigenvalues ij.1 * hB.1.eigenvalues ij.2 :=
    fun ij ↦ mul_nonneg (hA.eigenvalues_nonneg ij.1) (hB.eigenvalues_nonneg ij.2)
  have hD_AB := posSemidef_diagonal_ofReal (𝕜 := 𝕜) _ hAB_nn
  have hAB : A ⊗ₖ B = (U_A ⊗ₖ U_B) *
      diagonal (fun ij : m × n ↦ ((hA.1.eigenvalues ij.1 * hB.1.eigenvalues ij.2 : ℝ) : 𝕜)) *
      (U_A ⊗ₖ U_B)ᴴ := by
    conv_lhs => rw [hspecA, hspecB]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
      Matrix.diagonal_kronecker_diagonal]
    congr 2; ext ij; simp [RCLike.ofReal_mul]
  rw [hAB, hD_AB.rpow_unitary_conj hU r, rpow_diagonal_ofReal hAB_nn r]
  conv_rhs => rw [hspecA, hspecB]
  rw [hD_A.rpow_unitary_conj hA.1.eigenvectorUnitary.2 r,
    hD_B.rpow_unitary_conj hB.1.eigenvectorUnitary.2 r,
    rpow_diagonal_ofReal hA.eigenvalues_nonneg r, rpow_diagonal_ofReal hB.eigenvalues_nonneg r,
    Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
    Matrix.diagonal_kronecker_diagonal]
  congr 2; exact congrArg diagonal (funext fun ij ↦ by
    simp [Real.mul_rpow (hA.eigenvalues_nonneg ij.1) (hB.eigenvalues_nonneg ij.2),
      RCLike.ofReal_mul])

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem IsDensityMatrix.kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix m m 𝕜} {τ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    (ρ ⊗ₖ τ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨hρ.posSemidef.kronecker hτ.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, hρ.trace, hτ.trace, mul_one]

private lemma mulVec_kronecker_eq_mul_mul_transpose
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) (v : m × n → 𝕜) (i : m) (k : n) :
    ((A ⊗ₖ B) *ᵥ v) (i, k) = (A * (Matrix.of fun j l ↦ v (j, l)) * Bᵀ) i k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_kronecker_rankOne
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) (v : m → 𝕜) (w : n → 𝕜) (i : m) (k : n) :
    ((A ⊗ₖ B) *ᵥ (fun jl : m × n ↦ v jl.1 * w jl.2)) (i, k) = (A *ᵥ v) i * (B *ᵥ w) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma mul_eq_zero_of_ker_le {a b : Type*} [Fintype a]
    {A₁ A₂ : Matrix a a 𝕜} {W : Matrix a b 𝕜}
    (hle : LinearMap.ker A₁.mulVecLin ≤ LinearMap.ker A₂.mulVecLin) (h0 : A₁ * W = 0) :
    A₂ * W = 0 := by
  ext i j
  exact congrFun (LinearMap.mem_ker.mp (hle (by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext k; exact congrFun (congrFun h0 k) j))) i

/-- Kernel inclusion is preserved by Kronecker products: if `ker σ ≤ ker ρ` and `ker ω ≤ ker τ`,
then `ker (σ ⊗ₖ ω) ≤ ker (ρ ⊗ₖ τ)`. -/
theorem ker_mulVecLin_kronecker_le {m n : Type*} [Fintype m] [Fintype n]
    {ρ σ : Matrix m m 𝕜} {τ ω : Matrix n n 𝕜}
    (hσρ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hωτ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker τ.mulVecLin) :
    LinearMap.ker (σ ⊗ₖ ω).mulVecLin ≤ LinearMap.ker (ρ ⊗ₖ τ).mulVecLin := by
  intro v hv; rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  let V : Matrix m n 𝕜 := Matrix.of fun j l ↦ v (j, l)
  have hσωV : σ * (V * ωᵀ) = 0 := by
    rw [← Matrix.mul_assoc]; ext i k; rw [← mulVec_kronecker_eq_mul_mul_transpose]
    exact congrFun hv (i, k)
  have hρωV : ρ * V * ωᵀ = 0 := by rw [Matrix.mul_assoc]; exact mul_eq_zero_of_ker_le hσρ hσωV
  have hτVρ : τ * Vᵀ * ρᵀ = 0 := by
    rw [Matrix.mul_assoc]; refine mul_eq_zero_of_ker_le hωτ ?_; rw [← Matrix.mul_assoc]
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hρωV
  have hρτV : ρ * V * τᵀ = 0 := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hτVρ
  ext ⟨i, k⟩; rw [mulVec_kronecker_eq_mul_mul_transpose]; exact congrFun (congrFun hρτV i) k

/-- For nonzero matrices `ρ, τ`, `ker (σ ⊗ₖ ω) ≤ ker (ρ ⊗ₖ τ)` holds if and only if both
`ker σ ≤ ker ρ` and `ker ω ≤ ker τ`. -/
theorem ker_mulVecLin_kronecker_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {ρ σ : Matrix m m 𝕜} {τ ω : Matrix n n 𝕜} (hρ0 : ρ ≠ 0) (hτ0 : τ ≠ 0) :
    LinearMap.ker (σ ⊗ₖ ω).mulVecLin ≤ LinearMap.ker (ρ ⊗ₖ τ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
        LinearMap.ker ω.mulVecLin ≤ LinearMap.ker τ.mulVecLin := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ker_mulVecLin_kronecker_le h1 h2⟩
  · have hw_ex : ∃ w : n → 𝕜, τ *ᵥ w ≠ 0 := by
      by_contra! hw; apply hτ0; ext k l
      simpa [mulVec_single] using congrFun (hw (Pi.single l 1)) k
    obtain ⟨w, hw⟩ := hw_ex; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw; intro v hv
    have hv0 : ∀ i, (σ *ᵥ v) i = 0 := fun i ↦ by simpa [mulVecLin_apply] using congrFun hv i
    have hmem : (fun jl : m × n ↦ v jl.1 * w jl.2) ∈ LinearMap.ker (σ ⊗ₖ ω).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext ⟨i, k⟩; simp [mulVec_kronecker_rankOne, hv0 i]
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    have h0 := congrFun (LinearMap.mem_ker.mp (h hmem)) (i, k₀)
    simp only [mulVecLin_apply, mulVec_kronecker_rankOne, Pi.zero_apply, mul_eq_zero] at h0
    exact h0.resolve_right hk₀
  · have hv_ex : ∃ v : m → 𝕜, ρ *ᵥ v ≠ 0 := by
      by_contra! hv; apply hρ0; ext i j
      simpa [mulVec_single] using congrFun (hv (Pi.single j 1)) i
    obtain ⟨v, hv⟩ := hv_ex; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; intro w hw
    have hw0 : ∀ k, (ω *ᵥ w) k = 0 := fun k ↦ by simpa [mulVecLin_apply] using congrFun hw k
    have hmem : (fun jl : m × n ↦ v jl.1 * w jl.2) ∈ LinearMap.ker (σ ⊗ₖ ω).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext ⟨i, k⟩; simp [mulVec_kronecker_rankOne, hw0 k]
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext k
    have h0 := congrFun (LinearMap.mem_ker.mp (h hmem)) (i₀, k)
    simp only [mulVecLin_apply, mulVec_kronecker_rankOne, Pi.zero_apply, mul_eq_zero] at h0
    exact h0.resolve_left hi₀

private lemma trace_rpow_eq_ofReal_re {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    (A ^ r).trace = ((RCLike.re (A ^ r).trace : ℝ) : 𝕜) := by
  have hx := PosSemidef.isSpectralDecomp hA
  conv_lhs => rw [hx.trace_rpow_eq_sum r]
  conv_rhs => rw [hx.re_trace_rpow_eq_sum r, RCLike.ofReal_sum]

private lemma trace_mul_rpow_eq_ofReal_re {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℝ) :
    (A * B ^ (r - 1)).trace = ((RCLike.re (A * B ^ (r - 1)).trace : ℝ) : 𝕜) := by
  have hx := PosSemidef.isSpectralDecomp hA; have hy := PosSemidef.isSpectralDecomp hB
  conv_lhs => rw [trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy r]
  conv_rhs => rw [re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy r, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (RCLike.ofReal_sum _ _).symm

/-- Additivity of `quantumRelAlphaEntropyReal` under tensor products on the support-dominated
branch. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_kronecker
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix m m 𝕜} {τ ω : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hτ : τ.IsDensityMatrix) (hω : ω.IsDensityMatrix)
    (hσρ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hωτ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker τ.mulVecLin) (α : ℝ) :
    quantumRelAlphaEntropyReal α (ρ ⊗ₖ τ) (σ ⊗ₖ ω) =
      quantumRelAlphaEntropyReal α ρ σ + quantumRelAlphaEntropyReal α τ ω := by
  have hT1 := (re_trace_mul_rpow_pos_of_ker_le hρ.posSemidef (isDensityMatrix_ne_zero hρ)
    hσ.posSemidef hσρ α).ne'
  have hT2 := (re_trace_mul_rpow_pos_of_ker_le hτ.posSemidef (isDensityMatrix_ne_zero hτ)
    hω.posSemidef hωτ α).ne'
  have hre_mul_of : ∀ {x y : 𝕜}, x = ((RCLike.re x : ℝ) : 𝕜) → y = ((RCLike.re y : ℝ) : 𝕜) →
      RCLike.re (x * y) = RCLike.re x * RCLike.re y := fun {x y} hx hy ↦ by
    conv_lhs => rw [hx, hy, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [quantumRelAlphaEntropyReal_def, quantumRelAlphaEntropyReal_def,
    quantumRelAlphaEntropyReal_def, PosSemidef.kronecker_rpow hρ.posSemidef hτ.posSemidef α,
    PosSemidef.kronecker_rpow hσ.posSemidef hω.posSemidef α,
    PosSemidef.kronecker_rpow hσ.posSemidef hω.posSemidef (α - 1),
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_kronecker,
    hre_mul_of (trace_mul_rpow_eq_ofReal_re hρ.posSemidef hσ.posSemidef α)
      (trace_mul_rpow_eq_ofReal_re hτ.posSemidef hω.posSemidef α),
    hre_mul_of (trace_rpow_eq_ofReal_re hρ.posSemidef α)
      (trace_rpow_eq_ofReal_re hτ.posSemidef α),
    hre_mul_of (trace_rpow_eq_ofReal_re hσ.posSemidef α)
      (trace_rpow_eq_ofReal_re hω.posSemidef α),
    Real.log_mul hT1 hT2,
    Real.log_mul (IsDensityMatrix.re_trace_rpow_pos_and_finite hρ α).ne'
      (IsDensityMatrix.re_trace_rpow_pos_and_finite hτ α).ne',
    Real.log_mul (IsDensityMatrix.re_trace_rpow_pos_and_finite hσ α).ne'
      (IsDensityMatrix.re_trace_rpow_pos_and_finite hω α).ne']
  ring

/-- Unconditional extended-real additivity of `quantumRelAlphaEntropy` under tensor products of
density matrices for all `α : ℝ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_kronecker
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix m m 𝕜} {τ ω : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hτ : τ.IsDensityMatrix) (hω : ω.IsDensityMatrix) (α : ℝ) :
    quantumRelAlphaEntropy α (ρ ⊗ₖ τ) (σ ⊗ₖ ω) =
      quantumRelAlphaEntropy α ρ σ + quantumRelAlphaEntropy α τ ω := by
  have hker_iff := ker_mulVecLin_kronecker_le_iff (ρ := ρ) (σ := σ) (τ := τ) (ω := ω)
    (isDensityMatrix_ne_zero hρ) (isDensityMatrix_ne_zero hτ)
  by_cases hσρ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · by_cases hωτ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker τ.mulVecLin
    · rw [quantumRelAlphaEntropy_of_ker_le (hker_iff.mpr ⟨hσρ, hωτ⟩),
        quantumRelAlphaEntropy_of_ker_le hσρ, quantumRelAlphaEntropy_of_ker_le hωτ,
        ← EReal.coe_add,
        IsDensityMatrix.quantumRelAlphaEntropyReal_kronecker hρ hσ hτ hω hσρ hωτ α]
    · rw [quantumRelAlphaEntropy_of_not_ker_le (fun hle ↦ hωτ (hker_iff.mp hle).2),
        quantumRelAlphaEntropy_of_not_ker_le hωτ,
        EReal.add_top_of_ne_bot (quantumRelAlphaEntropy_ne_bot α ρ σ)]
  · rw [quantumRelAlphaEntropy_of_not_ker_le (fun hle ↦ hσρ (hker_iff.mp hle).1),
      quantumRelAlphaEntropy_of_not_ker_le hσρ,
      EReal.top_add_of_ne_bot (quantumRelAlphaEntropy_ne_bot α τ ω)]

private lemma ker_conj_unitary_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hmem (A : Matrix n n 𝕜) (v : n → 𝕜) :
      v ∈ LinearMap.ker (U * A * Uᴴ).mulVecLin ↔ Uᴴ *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hv ↦ by simpa only [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, hUU',
      Matrix.one_mul] using congrArg (Uᴴ *ᵥ ·) hv, fun hv ↦ ?_⟩
    calc (U * A * Uᴴ) *ᵥ v = U *ᵥ (A *ᵥ (Uᴴ *ᵥ v)) := by simp [Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by rw [hv, mulVec_zero]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ (hmem ρ v).mpr (h ((hmem σ v).mp hv))⟩
  have hρv := (hmem ρ (U *ᵥ v)).mp (h (by rwa [hmem, mulVec_mulVec, hUU', one_mulVec]))
  rwa [mulVec_mulVec, hUU', one_mulVec] at hρv

/-- Unitary conjugation invariance of `quantumRelAlphaEntropyReal` for positive semidefinite
matrices. -/
theorem PosSemidef.quantumRelAlphaEntropyReal_unitary_conj
    {n : Type*} [Fintype n] [DecidableEq n] {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    quantumRelAlphaEntropyReal α (U * ρ * Uᴴ) (U * σ * Uᴴ) =
      quantumRelAlphaEntropyReal α ρ σ := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hprod : (U * ρ * Uᴴ) * (U * σ * Uᴴ) ^ (α - 1) = U * (ρ * σ ^ (α - 1)) * Uᴴ := by
    rw [hσ.rpow_unitary_conj hU (α - 1), show (U * ρ * Uᴴ) * (U * σ ^ (α - 1) * Uᴴ) =
        U * ρ * (Uᴴ * U) * σ ^ (α - 1) * Uᴴ by simp only [Matrix.mul_assoc],
      hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [quantumRelAlphaEntropyReal_def, quantumRelAlphaEntropyReal_def, hprod,
    hρ.rpow_unitary_conj hU α, hσ.rpow_unitary_conj hU α,
    trace_conj_of_conjTranspose_mul_self hUU', trace_conj_of_conjTranspose_mul_self hUU',
    trace_conj_of_conjTranspose_mul_self hUU']

/-- Unitary conjugation invariance of the extended-real `quantumRelAlphaEntropy` for positive
semidefinite matrices. -/
theorem PosSemidef.quantumRelAlphaEntropy_unitary_conj
    {n : Type*} [Fintype n] [DecidableEq n] {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    quantumRelAlphaEntropy α (U * ρ * Uᴴ) (U * σ * Uᴴ) = quantumRelAlphaEntropy α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le ((ker_conj_unitary_le_iff hU).mpr hker),
      quantumRelAlphaEntropy_of_ker_le hker,
      PosSemidef.quantumRelAlphaEntropyReal_unitary_conj hρ hσ hU α]
  · rw [quantumRelAlphaEntropy_of_not_ker_le ((ker_conj_unitary_le_iff hU).not.mpr hker),
      quantumRelAlphaEntropy_of_not_ker_le hker]

end TensorAndUnitary

/-! ### Non-Monotonicity in `α` and Table I Witnesses -/

section NonMonotonicity

private lemma sum_rpow_three_fourths_one_fourth (α : ℝ) :
    ∑ i : Fin 2, (![3 / 4, 1 / 4] i : ℝ) ^ α = (3 ^ α + 1) / (4 : ℝ) ^ α := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow, add_div]

/-- Closed-form evaluation on the first benchmark pair: for `0 < α` and `α ≠ 1`,
`S_α(diag(0, 1) ‖ diag(3/4, 1/4)) = log (3 ^ α + 1)`. -/
theorem quantumRelAlphaEntropyReal_table1_pair1 {𝕜 : Type*} [RCLike 𝕜] {α : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumRelAlphaEntropyReal α
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) =
      Real.log (3 ^ α + 1) := by
  let p : Fin 2 → ℝ := ![0, 1]; let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hρ_eq : (diagonal ![(0 : 𝕜), 1]) = diagonal fun i ↦ (p i : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]
  have hσ_eq : (diagonal ![(3 / 4 : 𝕜), 1 / 4]) = diagonal fun i ↦ (q i : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, map_div₀, map_ofNat]
  rw [hρ_eq, hσ_eq, quantumRelAlphaEntropyReal_diagonal α
    (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [q]),
    classicalRelAlphaEntropyReal_def]
  have hT : ∑ i, p i * q i ^ (α - 1) = (4 : ℝ) ^ (1 - α) := by
    simp only [Fin.sum_univ_two, p, q, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      one_mul, zero_add]
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  have hA : ∑ i, p i ^ α = 1 := by simp [Fin.sum_univ_two, p, Real.zero_rpow hα.ne']
  have hpos3 : 0 < (3 : ℝ) ^ α + 1 := by positivity
  rw [hT, hA, sum_rpow_three_fourths_one_fourth α, Real.log_one, mul_zero, sub_zero,
    Real.log_rpow (by norm_num),
    Real.log_div hpos3.ne' (Real.rpow_pos_of_pos (by norm_num) α).ne',
    Real.log_rpow (by norm_num)]
  field_simp [sub_ne_zero.mpr hα1.symm]; ring

/-- On the first benchmark pair, `α ↦ S_α(ρ₁ ‖ σ₁)` is strictly increasing on `(0, ∞) \ {1}`. -/
theorem strictMonoOn_quantumRelAlphaEntropyReal_table1_pair1 {𝕜 : Type*} [RCLike 𝕜] :
    StrictMonoOn
      (fun α ↦ quantumRelAlphaEntropyReal α
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]))
      (Set.Ioi 0 \ {1}) := by
  intro α₁ h₁ α₂ h₂ hlt; dsimp only
  rw [quantumRelAlphaEntropyReal_table1_pair1 h₁.1 h₁.2,
    quantumRelAlphaEntropyReal_table1_pair1 h₂.1 h₂.2]
  refine Real.log_lt_log (by positivity) ?_
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt]

/-- Explicit increasing chain `S_{7/10} < S_{9/10} < S_{6/5}` on the first benchmark pair. -/
theorem quantumRelAlphaEntropyReal_table1_pair1_chain {𝕜 : Type*} [RCLike 𝕜] :
    quantumRelAlphaEntropyReal (7 / 10)
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) <
      quantumRelAlphaEntropyReal (9 / 10)
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) ∧
    quantumRelAlphaEntropyReal (9 / 10)
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) <
      quantumRelAlphaEntropyReal (6 / 5)
        (diagonal ![(0 : 𝕜), 1]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) :=
  ⟨strictMonoOn_quantumRelAlphaEntropyReal_table1_pair1 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num),
    strictMonoOn_quantumRelAlphaEntropyReal_table1_pair1 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Closed-form evaluation on the second benchmark pair: for `0 < α` and `α ≠ 1`,
`S_α(diag(1, 0) ‖ diag(3/4, 1/4)) = log (1 + 3 ^ (-α))`. -/
theorem quantumRelAlphaEntropyReal_table1_pair2 {𝕜 : Type*} [RCLike 𝕜] {α : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumRelAlphaEntropyReal α
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) =
      Real.log (1 + 3 ^ (-α)) := by
  let p : Fin 2 → ℝ := ![1, 0]; let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hρ_eq : (diagonal ![(1 : 𝕜), 0]) = diagonal fun i ↦ (p i : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]
  have hσ_eq : (diagonal ![(3 / 4 : 𝕜), 1 / 4]) = diagonal fun i ↦ (q i : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, map_div₀, map_ofNat]
  rw [hρ_eq, hσ_eq, quantumRelAlphaEntropyReal_diagonal α
    (fun i ↦ by fin_cases i <;> norm_num [p]) (fun i ↦ by fin_cases i <;> norm_num [q]),
    classicalRelAlphaEntropyReal_def]
  have hT : ∑ i, p i * q i ^ (α - 1) = (3 / 4 : ℝ) ^ (α - 1) := by
    simp only [Fin.sum_univ_two, p, q, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      zero_mul, add_zero]
  have hA : ∑ i, p i ^ α = 1 := by simp [Fin.sum_univ_two, p, Real.zero_rpow hα.ne']
  have hpos3 : 0 < (3 : ℝ) ^ α + 1 := by positivity
  have h13 : (1 + (3 : ℝ) ^ (-α)) = (3 ^ α + 1) / (3 : ℝ) ^ α := by
    rw [Real.rpow_neg (by norm_num), add_div, div_self (Real.rpow_pos_of_pos (by norm_num) α).ne',
      one_div]
  rw [hT, hA, sum_rpow_three_fourths_one_fourth α, h13, Real.log_one, mul_zero, sub_zero,
    Real.log_rpow (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_div hpos3.ne' (Real.rpow_pos_of_pos (by norm_num) α).ne',
    Real.log_div hpos3.ne' (Real.rpow_pos_of_pos (by norm_num) α).ne',
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  field_simp [sub_ne_zero.mpr hα1.symm]; ring

/-- On the second benchmark pair, `α ↦ S_α(ρ₂ ‖ σ₂)` is strictly decreasing on `(0, ∞) \ {1}`. -/
theorem strictAntiOn_quantumRelAlphaEntropyReal_table1_pair2 {𝕜 : Type*} [RCLike 𝕜] :
    StrictAntiOn
      (fun α ↦ quantumRelAlphaEntropyReal α
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]))
      (Set.Ioi 0 \ {1}) := by
  intro α₁ h₁ α₂ h₂ hlt; dsimp only
  rw [quantumRelAlphaEntropyReal_table1_pair2 h₁.1 h₁.2,
    quantumRelAlphaEntropyReal_table1_pair2 h₂.1 h₂.2]
  refine Real.log_lt_log (by positivity) ?_
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (neg_lt_neg hlt)]

/-- Explicit decreasing chain `S_{9/10} < S_{7/10} < S_{1/2}` on the second benchmark pair. -/
theorem quantumRelAlphaEntropyReal_table1_pair2_chain {𝕜 : Type*} [RCLike 𝕜] :
    quantumRelAlphaEntropyReal (9 / 10)
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) <
      quantumRelAlphaEntropyReal (7 / 10)
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) ∧
    quantumRelAlphaEntropyReal (7 / 10)
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) <
      quantumRelAlphaEntropyReal (1 / 2)
        (diagonal ![(1 : 𝕜), 0]) (diagonal ![(3 / 4 : 𝕜), 1 / 4]) :=
  ⟨strictAntiOn_quantumRelAlphaEntropyReal_table1_pair2 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num),
    strictAntiOn_quantumRelAlphaEntropyReal_table1_pair2 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Non-monotonic oscillation of the third benchmark pair:
`ρ₃ = ![![4/5, 1/5], ![1/5, 1/5]]` and `σ₃ = ![![3/5, 0], ![0, 2/5]]` are density matrices with
`σ₃` positive definite, satisfying `S_{3/2}(ρ₃ ‖ σ₃) < S_2(ρ₃ ‖ σ₃)` and
`S_3(ρ₃ ‖ σ₃) < S_2(ρ₃ ‖ σ₃)`. -/
theorem quantumRelAlphaEntropyReal_table1_pair3_oscillates :
    let ρ₃ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4 / 5, 1 / 5], ![1 / 5, 1 / 5]]
    let σ₃ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 / 5, 0], ![0, 2 / 5]]
    ρ₃.IsDensityMatrix ∧ σ₃.IsDensityMatrix ∧ σ₃.PosDef ∧
      quantumRelAlphaEntropyReal (3 / 2) ρ₃ σ₃ < quantumRelAlphaEntropyReal 2 ρ₃ σ₃ ∧
      quantumRelAlphaEntropyReal 3 ρ₃ σ₃ < quantumRelAlphaEntropyReal 2 ρ₃ σ₃ := by
  let ρ₃ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4 / 5, 1 / 5], ![1 / 5, 1 / 5]]
  let σ₃ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3 / 5, 0], ![0, 2 / 5]]
  let q₃ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  have hρ_psd : ρ₃.PosSemidef := posSemidef_fin2_sum_sq 5⁻¹ (3 / 5) (by norm_num) (by norm_num)
    (by simp [ρ₃]; norm_num) (by simp [ρ₃]) (by simp [ρ₃]) (by simp [ρ₃])
  have hρ : ρ₃.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_psd, by
    simp only [ρ₃, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
  have hσ_diag : σ₃ = diagonal fun i ↦ (q₃ i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ₃, q₃]
  have hq₃ : ∀ i, 0 ≤ q₃ i := fun i ↦ by fin_cases i <;> norm_num [q₃]
  have hσ_pd : σ₃.PosDef := by
    rw [hσ_diag]; exact PosDef.diagonal fun i ↦ by rw [RCLike.pos_iff]; fin_cases i <;> simp [q₃]
  have hσ : σ₃.IsDensityMatrix := by
    rw [hσ_diag]; exact isDensityMatrix_diagonal_of_nonneg q₃ hq₃ (by norm_num [q₃])
  have hpow2 (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) : M ^ (2 : ℝ) = M * M := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast M 2 hM.nonneg, pow_two]
  have hpow3 (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) : M ^ (3 : ℝ) = M * M * M := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast M 3 hM.nonneg, pow_succ,
      pow_two, mul_assoc]
  have hS2 : quantumRelAlphaEntropyReal 2 ρ₃ σ₃ = Real.log (247 / 196) := by
    have hT2 : RCLike.re (ρ₃ * σ₃ ^ ((2 : ℝ) - 1)).trace = 14 / 25 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, CFC.rpow_one σ₃ hσ.posSemidef.nonneg]
      simp [ρ₃, σ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hA2 : RCLike.re (ρ₃ ^ (2 : ℝ)).trace = 19 / 25 := by
      rw [hpow2 ρ₃ hρ.posSemidef]; simp [ρ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hB2 : RCLike.re (σ₃ ^ (2 : ℝ)).trace = 13 / 25 := by
      rw [hpow2 σ₃ hσ.posSemidef]; simp [σ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [quantumRelAlphaEntropyReal_def, hT2, hA2, hB2,
      show Real.log (247 / 196) = Real.log (19 / 25) + Real.log (13 / 25) - 2 * Real.log (14 / 25)
        by rw [show (247 / 196 : ℝ) = (19 / 25) * (13 / 25) / (14 / 25) ^ 2 by norm_num,
          Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; ring]; ring
  have hS3 : quantumRelAlphaEntropyReal 3 ρ₃ σ₃ = 2⁻¹ * Real.log (49 / 32) := by
    have hT3 : RCLike.re (ρ₃ * σ₃ ^ ((3 : ℝ) - 1)).trace = 8 / 25 := by
      rw [show (3 : ℝ) - 1 = 2 by norm_num, hpow2 σ₃ hσ.posSemidef]
      simp [ρ₃, σ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hA3 : RCLike.re (ρ₃ ^ (3 : ℝ)).trace = 16 / 25 := by
      rw [hpow3 ρ₃ hρ.posSemidef]; simp [ρ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hB3 : RCLike.re (σ₃ ^ (3 : ℝ)).trace = 7 / 25 := by
      rw [hpow3 σ₃ hσ.posSemidef]; simp [σ₃, Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [quantumRelAlphaEntropyReal_def, hT3, hA3, hB3,
      show Real.log (49 / 32) = Real.log (16 / 25) + 2 * Real.log (7 / 25) - 3 * Real.log (8 / 25)
        by rw [show (49 / 32 : ℝ) = (16 / 25) * (7 / 25) ^ 2 / (8 / 25) ^ 3 by norm_num,
          Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]; ring]; ring
  have hS3_lt : quantumRelAlphaEntropyReal 3 ρ₃ σ₃ < quantumRelAlphaEntropyReal 2 ρ₃ σ₃ := by
    rw [hS3, hS2]
    linarith [show Real.log (49 / 32) < 2 * Real.log (247 / 196) by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 247 / 196), Real.rpow_two]
      exact Real.log_lt_log (by norm_num) (by norm_num)]
  have hS15_lt :
      quantumRelAlphaEntropyReal (3 / 2) ρ₃ σ₃ < quantumRelAlphaEntropyReal 2 ρ₃ σ₃ := by
    have hσ_rpow : ∀ r : ℝ, σ₃ ^ r = diagonal fun i ↦ ((q₃ i ^ r : ℝ) : ℂ) := fun r ↦ by
      rw [hσ_diag]; exact rpow_diagonal_ofReal (𝕜 := ℂ) hq₃ r
    have hT15 : RCLike.re (ρ₃ * σ₃ ^ (((3 : ℝ) / 2) - 1)).trace =
        4 / 5 * √(3 / 5) + 1 / 5 * √(2 / 5) := by
      rw [hσ_rpow, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
      simp only [ρ₃, q₃, Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, Matrix.of_apply,
        diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero]
      rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num,
        show (1 / 5 : ℂ) = ((1 / 5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, add_zero, zero_add, ← Complex.ofReal_add, RCLike.re_to_complex,
        Complex.ofReal_re, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hB15 : RCLike.re (σ₃ ^ ((3 : ℝ) / 2)).trace = 3 / 5 * √(3 / 5) + 2 / 5 * √(2 / 5) := by
      have hr32 (t : ℝ) (ht : 0 ≤ t) : t ^ ((3 : ℝ) / 2) = t * √t := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ht (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hσ_rpow, trace_diagonal, map_sum]
      simp only [RCLike.re_to_complex, Complex.ofReal_re, Fin.sum_univ_two, q₃,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hr32 _ (by norm_num), hr32 _ (by norm_num)]
    set A₁₅ := RCLike.re (ρ₃ ^ ((3 : ℝ) / 2)).trace
    set B₁₅ := RCLike.re (σ₃ ^ ((3 : ℝ) / 2)).trace
    set T₁₅ := RCLike.re (ρ₃ * σ₃ ^ (((3 : ℝ) / 2) - 1)).trace
    have hA15_pos : 0 < A₁₅ := IsDensityMatrix.re_trace_rpow_pos_and_finite hρ (3 / 2)
    have hB15_pos : 0 < B₁₅ := IsDensityMatrix.re_trace_rpow_pos_and_finite hσ (3 / 2)
    have hT15_pos : 0 < T₁₅ := by rw [hT15]; positivity
    have hA15_sq : A₁₅ ^ 2 = (80 + 6 * √3) / 125 := by
      let p₀ := hρ.posSemidef.1.eigenvalues 0; let p₁ := hρ.posSemidef.1.eigenvalues 1
      have hp₀ := hρ.posSemidef.eigenvalues_nonneg 0
      have hp₁ := hρ.posSemidef.eigenvalues_nonneg 1
      have hsum : p₀ + p₁ = 1 := by
        have ht := hρ.posSemidef.1.trace_eq_sum_eigenvalues; rw [hρ.trace] at ht
        simpa [Fin.sum_univ_two, p₀, p₁] using (congrArg RCLike.re ht).symm
      have hprod : p₀ * p₁ = 3 / 25 := by
        have hd := hρ.posSemidef.1.det_eq_prod_eigenvalues
        rw [show ρ₃.det = 3 / 25 by simp [ρ₃, Matrix.det_fin_two]; norm_num] at hd
        simpa [Fin.prod_univ_two, p₀, p₁] using (congrArg RCLike.re hd).symm
      let u : ℝ := √p₀; let v : ℝ := √p₁
      have hu2 : u ^ 2 = p₀ := Real.sq_sqrt hp₀; have hv2 : v ^ 2 = p₁ := Real.sq_sqrt hp₁
      have huv : u * v = √3 / 5 := (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        rw [mul_pow, hu2, hv2, hprod, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hA15_uv : A₁₅ = u ^ 3 + v ^ 3 := by
        have hx := (PosSemidef.isSpectralDecomp hρ.posSemidef).re_trace_rpow_eq_sum (3 / 2)
        have h32 (t : ℝ) (ht : 0 ≤ t) : t ^ ((3 : ℝ) / 2) = (√t) ^ 3 := by
          rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul ht,
            ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        change RCLike.re (ρ₃ ^ ((3 : ℝ) / 2)).trace = _
        rw [hx, Fin.sum_univ_two, h32 _ hp₀, h32 _ hp₁]
      rw [hA15_uv, show (u ^ 3 + v ^ 3) ^ 2 = (u ^ 2 + v ^ 2) ^ 3 -
          3 * (u ^ 2 * v ^ 2) * (u ^ 2 + v ^ 2) + 2 * (u * v) ^ 3 by ring, hu2, hv2, hsum, hprod,
        huv, show (1 : ℝ) ^ 3 - 3 * (3 / 25) * 1 + 2 * (√3 / 5) ^ 3 =
          16 / 25 + 2 * ((√3) ^ 2 * √3) / 125 by ring, Real.sq_sqrt (by norm_num)]; ring
    have hsqrt3 : √3 < 174 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt35_lo : 774 / 1000 < √(3 / 5) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt35_hi : √(3 / 5) < 775 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt25_lo : 632 / 1000 < √(2 / 5) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt25_hi : √(2 / 5) < 633 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hnum_lt : A₁₅ ^ 2 * B₁₅ < (9044 / 12500) * (7182 / 10000) :=
      mul_lt_mul'' (by rw [hA15_sq]; linarith) (by rw [hB15]; linarith) (sq_nonneg A₁₅)
        hB15_pos.le
    have hden_lt : (7456 / 10000 : ℝ) ^ 3 < T₁₅ ^ 3 :=
      pow_lt_pow_left₀ (by rw [hT15]; linarith) (by norm_num) (by norm_num)
    have hratio_lt : A₁₅ ^ 2 * B₁₅ / T₁₅ ^ 3 < 247 / 196 :=
      lt_trans (div_lt_div₀ hnum_lt hden_lt.le (by positivity) (by positivity)) (by norm_num)
    have hS15_eq : quantumRelAlphaEntropyReal (3 / 2) ρ₃ σ₃ =
        Real.log (A₁₅ ^ 2 * B₁₅ / T₁₅ ^ 3) := by
      rw [quantumRelAlphaEntropyReal_def]
      change (3 / 2 : ℝ) / (1 - 3 / 2) * Real.log T₁₅ - 1 / (1 - 3 / 2) * Real.log A₁₅ +
          Real.log B₁₅ = Real.log (A₁₅ ^ 2 * B₁₅ / T₁₅ ^ 3)
      rw [Real.log_div (mul_pos (pow_pos hA15_pos 2) hB15_pos).ne' (pow_pos hT15_pos 3).ne',
        Real.log_mul (pow_pos hA15_pos 2).ne' hB15_pos.ne', Real.log_pow, Real.log_pow]; ring
    rw [hS15_eq, hS2]
    exact Real.log_lt_log (div_pos (mul_pos (pow_pos hA15_pos 2) hB15_pos) (pow_pos hT15_pos 3))
      hratio_lt
  exact ⟨hρ, hσ, hσ_pd, hS15_lt, hS3_lt⟩

/-- Witness showing `α ↦ quantumRelAlphaEntropyReal α ρ σ` is neither monotone nor antitone on
`(0, ∞) \ {1}` in general. -/
theorem exists_quantumRelAlphaEntropyReal_not_monotone :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
      ¬MonotoneOn (fun α ↦ quantumRelAlphaEntropyReal α ρ σ) (Set.Ioi 0 \ {1}) ∧
      ¬AntitoneOn (fun α ↦ quantumRelAlphaEntropyReal α ρ σ) (Set.Ioi 0 \ {1}) := by
  obtain ⟨hρ, hσ, hσ_pd, h15, h3⟩ := quantumRelAlphaEntropyReal_table1_pair3_oscillates
  refine ⟨_, _, hρ, hσ, hσ_pd, fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · linarith [hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (2 : ℝ) ≤ 3)]
  · linarith [hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (3 / 2 : ℝ) ≤ 2)]

end NonMonotonicity

/-! ### Positive Scaling Invariance and Petz–Rényi Contrast -/

section ScalingInvariance

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Positive scalar scaling invariance of `quantumRelAlphaEntropyReal` for nonzero positive
semidefinite matrices on the support-dominated branch when `α ≠ 1`. -/
theorem PosSemidef.quantumRelAlphaEntropyReal_smul
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {α k₁ k₂ : ℝ} (hα1 : α ≠ 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    quantumRelAlphaEntropyReal α (k₁ • ρ) (k₂ • σ) = quantumRelAlphaEntropyReal α ρ σ := by
  have hσ0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hT := re_trace_mul_rpow_pos_of_ker_le hρ hρ0 hσ hker α
  have hA := re_trace_rpow_pos_of_posSemidef_ne_zero hρ hρ0 α
  have hB := re_trace_rpow_pos_of_posSemidef_ne_zero hσ hσ0 α
  have hk₁a : 0 < k₁ ^ α := Real.rpow_pos_of_pos hk₁ α
  have hk₂a : 0 < k₂ ^ α := Real.rpow_pos_of_pos hk₂ α
  have hk₂b : 0 < k₂ ^ (α - 1) := Real.rpow_pos_of_pos hk₂ (α - 1)
  have hre : ∀ (c : ℝ) (M : Matrix n n 𝕜), RCLike.re (c • M).trace = c * RCLike.re M.trace :=
    fun c M ↦ by rw [trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  rw [quantumRelAlphaEntropyReal_def, quantumRelAlphaEntropyReal_def,
    hρ.smul_rpow hk₁.le α, hσ.smul_rpow hk₂.le α, hσ.smul_rpow hk₂.le (α - 1),
    smul_mul_smul_comm, hre _ (ρ * σ ^ (α - 1)), hre _ (ρ ^ α), hre _ (σ ^ α),
    Real.log_mul (mul_pos hk₁ hk₂b).ne' hT.ne', Real.log_mul hk₁.ne' hk₂b.ne',
    Real.log_mul hk₁a.ne' hA.ne', Real.log_mul hk₂a.ne' hB.ne',
    Real.log_rpow hk₁, Real.log_rpow hk₂, Real.log_rpow hk₂]
  field_simp [sub_ne_zero.mpr hα1.symm]; ring

/-- Positive scalar scaling invariance of the extended-real `quantumRelAlphaEntropy` for nonzero
positive semidefinite matrices when `α ≠ 1`. -/
theorem PosSemidef.quantumRelAlphaEntropy_smul
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    {α k₁ k₂ : ℝ} (hα1 : α ≠ 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    quantumRelAlphaEntropy α (k₁ • ρ) (k₂ • σ) = quantumRelAlphaEntropy α ρ σ := by
  have hker_smul : LinearMap.ker (k₂ • σ).mulVecLin ≤ LinearMap.ker (k₁ • ρ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    have hk (c : ℝ) (hc : 0 < c) (M : Matrix n n 𝕜) :
        LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin := by
      ext v; simp only [LinearMap.mem_ker, mulVecLin_apply, Matrix.smul_mulVec,
        smul_eq_zero, hc.ne', false_or]
    rw [hk k₂ hk₂ σ, hk k₁ hk₁ ρ]
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le (hker_smul.mpr hker),
      quantumRelAlphaEntropy_of_ker_le hker,
      PosSemidef.quantumRelAlphaEntropyReal_smul hρ hρ0 hσ hker hα1 hk₁ hk₂]
  · rw [quantumRelAlphaEntropy_of_not_ker_le (hker_smul.not.mpr hker),
      quantumRelAlphaEntropy_of_not_ker_le hker]

/-- Contrast witness showing `petzRenyiDiv` fails positive-scalar scaling invariance while
`quantumRelAlphaEntropy` is invariant. -/
theorem exists_petzRenyiDiv_not_smul_invariant :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
      Matrix.petzRenyiDiv 2 ((2 : ℝ) • ρ) σ ≠ Matrix.petzRenyiDiv 2 ρ σ ∧
      quantumRelAlphaEntropy 2 ((2 : ℝ) • ρ) σ = quantumRelAlphaEntropy 2 ρ σ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ : ρ.IsDensityMatrix := by
    simpa [ρ] using (isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hρ_pd : ρ.PosDef := by simpa [ρ] using posDef_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ)
  have hρ0 := isDensityMatrix_ne_zero hρ
  have hker_smul : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker ((2 : ℝ) • ρ).mulVecLin := by
    intro v hv; simp only [LinearMap.mem_ker, mulVecLin_apply, Matrix.smul_mulVec] at hv ⊢
    rw [hv, smul_zero]
  have hpetz_smul := hρ.posSemidef.petzRenyiDivReal_smul hρ0 hρ.posSemidef le_rfl
    (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) zero_lt_one
  rw [one_smul] at hpetz_smul
  have hpetz_ne : Matrix.petzRenyiDiv 2 ((2 : ℝ) • ρ) ρ ≠ Matrix.petzRenyiDiv 2 ρ ρ := by
    rw [Matrix.petzRenyiDiv_of_ker_le hker_smul, Matrix.petzRenyiDiv_of_ker_le le_rfl,
      ne_eq, EReal.coe_eq_coe_iff, hpetz_smul, Real.log_one, sub_zero]; norm_num
  have hqrae_eq : quantumRelAlphaEntropy 2 ((2 : ℝ) • ρ) ρ = quantumRelAlphaEntropy 2 ρ ρ := by
    simpa [one_smul] using PosSemidef.quantumRelAlphaEntropy_smul hρ.posSemidef hρ0
      hρ.posSemidef (α := 2) (k₁ := 2) (k₂ := 1) (by norm_num) (by norm_num) zero_lt_one
  exact ⟨ρ, ρ, hρ, hρ, hρ_pd, hpetz_ne, hqrae_eq⟩

end ScalingInvariance

end Papers.arxiv_2604_06908
