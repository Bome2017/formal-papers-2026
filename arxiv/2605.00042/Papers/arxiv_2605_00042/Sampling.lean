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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2605_00042.Transform

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sampling and Interpolation Theory for Point Cloud Manifold Fractional Harmonic Transform

This module formalizes Section 3.3 (`Optimal-Design-layout.tex:1598-1693`, `arXiv:2605.00042v1`)
under standard Lean axioms: point-selection sampling and linear interpolation on multi-channel
point cloud signals, `α`-bandlimited signals and `α`-bandwidth, the bandlimited manifold basis
matrix, the PMFHT sampling and reconstruction theorem, additive-noise error bounds, Moore–Penrose
spectral-norm optimality among left inverses, the exact reciprocal relation with the smallest
singular value, and existence of optimal point-selection sampling operators.

## Main declarations

- Operators (`Optimal-Design-layout.tex:1598-1621`, eqs. 63–65): `samplingMatrix`,
  `samplingMatrix_mul_apply`, `samplingMatrix_mulVec`, `sampleSignal`, `interpolateSignal`,
  `interpolateSignal_sampleSignal`.
- Bandlimited signals (`Optimal-Design-layout.tex:1625-1640`, eqs. 66–67): `pmfhtForwardMat`,
  `pmfhtInverseMat`, `pmfhtInverseMat_pmfhtForwardMat`, `IsBandlimited`, `IsBandlimitedVec`,
  `bandlimitedSubspace`, `alphaBandwidth`, `isBandlimited_alphaBandwidth`,
  `alphaBandwidth_le_of_isBandlimited`, `firstColsEmb`, `bandlimitedBasisMatrix`,
  `bandlimitedBasisMatrix_rank`, `mem_bandlimitedSubspace_iff_synthesis_eq`,
  `isBandlimited_iff_exists_mul`, `existsUnique_bandlimited_synthesis`.
- Sampling theorem & errata (`\label{thm:sampling}`, `Optimal-Design-layout.tex:1642-1671`,
  eqs. 68–72): `sampling_recovery_of_leftInverse`, `pinv_mul_eq_one_of_rank_eq`,
  `sampling_rank_iff_exists_leftInverse`, `sampling_theorem_pmfht`,
  `sampling_theorem_pmfht_pointCloud`, `sampling_pointwise_zero_counterexample`,
  `bandlimitedBasisMatrix_exists_im_ne_zero`.
- Noise-robust sampling (`Optimal-Design-layout.tex:1674-1693`, eqs. 73–76): `noisySample`,
  `noisySampleVec`, `interpolateSignal_noisySample`, `noisy_recovery_vec_eq`,
  `noisy_recovery_error_norm_eq`, `noisy_recovery_error_norm_bound`,
  `noisy_recovery_error_opNorm_bound`, `l2_opNorm_pinv_le_of_leftInverse`, `minSingularValue`,
  `minSingularValue_pos_iff_rank_eq`, `l2_opNorm_pinv_eq_inv_minSingularValue`,
  `l2_opNorm_pinv_le_iff_minSingularValue_le`, `exists_optimal_samplingMatrix`,
  `optimal_samplingMatrix_pinv_opNorm_le`.

## Formalization Notes

1. In `Optimal-Design-layout.tex:1642-1648`, reading `"For any
   α-bandlimited point cloud signal f ∈ \mathrm{BL}_{K_b}(F_M^{(α)})"` pointwise fails at `f = 0`
   on a 3-point cloud in `ℝ³` with repeated sample index `κ = ![0, 0]`, where `Φ = 0` recovers
   `f = 0` while `rank(Ψ V) ≤ 1 < 2` (`sampling_pointwise_zero_counterexample`). Following the
   proof (`Optimal-Design-layout.tex:1657-1671`), `sampling_theorem_pmfht` states uniform recovery
   by a signal-independent operator `Φ`.
2. In `Optimal-Design-layout.tex:1635,1654,1658`, `\mathcal{V}_{K_b}^{(α)}`, `U`, and
   `\hat{f}^{(α)}_{(K_b)}` are annotated over `ℝ`, whereas fractional powers of unit-circle
   eigenvalues take non-real values in `ℂ` (`bandlimitedBasisMatrix_exists_im_ne_zero`). All
   spectral and sampling operators are typed over `ℂ`; see `README.md#formalization-notes`.
-/

public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2605_00042

/-! ### 1. Sampling and Interpolation Operators -/

section SamplingOperators

/-- Point-selection sampling matrix `Ψ ∈ ℂ^{K × N}` with `1` at `j = κ i` and `0` elsewhere. -/
def samplingMatrix {K N : ℕ} (κ : Fin K → Fin N) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if j = κ i then 1 else 0
theorem samplingMatrix_def {K N : ℕ} (κ : Fin K → Fin N) :
    samplingMatrix κ = Matrix.of fun i j ↦ if j = κ i then 1 else 0 := samplingMatrix.eq_1 κ
@[simp] theorem samplingMatrix_apply {K N : ℕ} (κ : Fin K → Fin N) (i : Fin K) (j : Fin N) :
    samplingMatrix κ i j = if j = κ i then 1 else 0 := by rw [samplingMatrix_def, Matrix.of_apply]
/-- Left multiplication by `samplingMatrix κ` extracts row `κ i` in every channel `c`. -/
@[simp] theorem samplingMatrix_mul_apply {K N C : ℕ} (κ : Fin K → Fin N)
    (f : Matrix (Fin N) (Fin C) ℂ) (i : Fin K) (c : Fin C) :
    (samplingMatrix κ * f) i c = f (κ i) c := by simp [Matrix.mul_apply, samplingMatrix_apply]
theorem samplingMatrix_mul_eq_submatrix {K N C : ℕ} (κ : Fin K → Fin N)
    (f : Matrix (Fin N) (Fin C) ℂ) : samplingMatrix κ * f = f.submatrix κ id := by ext i c; simp
/-- Applying `samplingMatrix κ` to a vector signal `v : Fin N → ℂ` evaluates `v` at `κ i`. -/
@[simp] theorem samplingMatrix_mulVec {K N : ℕ} (κ : Fin K → Fin N) (v : Fin N → ℂ) (i : Fin K) :
    (samplingMatrix κ *ᵥ v) i = v (κ i) := by
  simp [Matrix.mulVec, dotProduct, samplingMatrix_apply]

/-- Linear sampling operator mapping a full `N × C` point cloud signal `f` to `Ψ * f`. -/
def sampleSignal {K N C : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin C) ℂ) : Matrix (Fin K) (Fin C) ℂ := Ψ * f
theorem sampleSignal_def {K N C : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin C) ℂ) : sampleSignal Ψ f = Ψ * f := sampleSignal.eq_1 Ψ f
/-- Linear interpolation operator mapping a sampled `K × C` signal `fK` back to `Φ * fK`. -/
def interpolateSignal {K N C : ℕ} (Φ : Matrix (Fin N) (Fin K) ℂ)
    (fK : Matrix (Fin K) (Fin C) ℂ) : Matrix (Fin N) (Fin C) ℂ := Φ * fK
theorem interpolateSignal_def {K N C : ℕ} (Φ : Matrix (Fin N) (Fin K) ℂ)
    (fK : Matrix (Fin K) (Fin C) ℂ) : interpolateSignal Φ fK = Φ * fK :=
  interpolateSignal.eq_1 Φ fK
/-- Composite sampling-followed-by-interpolation identity `Φ (Ψ f) = (Φ * Ψ) * f`. -/
theorem interpolateSignal_sampleSignal {K N C : ℕ} (Φ : Matrix (Fin N) (Fin K) ℂ)
    (Ψ : Matrix (Fin K) (Fin N) ℂ) (f : Matrix (Fin N) (Fin C) ℂ) :
    interpolateSignal Φ (sampleSignal Ψ f) = (Φ * Ψ) * f := by
  rw [interpolateSignal_def, sampleSignal_def, Matrix.mul_assoc]

end SamplingOperators

/-! ### 2. `α`-Bandlimited Signals, Bandwidth, and Bandlimited Basis Matrix -/

section BandlimitedDefs
variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
  (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)

/-- Multi-channel forward order-`α` PMFHT `F_M^{(α)} (B^{1/2} f)` acting across `C` channels. -/
def pmfhtForwardMat {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) : Matrix (Fin N) (Fin C) ℂ :=
  pmfhtMatrix H b hb hH α * (massMatrixSqrtC b * f)
theorem pmfhtForwardMat_def {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    pmfhtForwardMat H b hb hH α f = pmfhtMatrix H b hb hH α * (massMatrixSqrtC b * f) :=
  pmfhtForwardMat.eq_1 H b hb hH α f
/-- Multi-channel inverse order-`α` PMFHT `B^{-1/2} (F_M^{(-α)} \hat{f})` across `C` channels. -/
def pmfhtInverseMat {C : ℕ} (fhat : Matrix (Fin N) (Fin C) ℂ) : Matrix (Fin N) (Fin C) ℂ :=
  massMatrixInvSqrtC b * (pmfhtMatrix H b hb hH (-α) * fhat)
theorem pmfhtInverseMat_def {C : ℕ} (fhat : Matrix (Fin N) (Fin C) ℂ) :
    pmfhtInverseMat H b hb hH α fhat =
      massMatrixInvSqrtC b * (pmfhtMatrix H b hb hH (-α) * fhat) :=
  pmfhtInverseMat.eq_1 H b hb hH α fhat
/-- Column compatibility between `pmfhtForwardMat` and single-channel `pmfhtForward`. -/
theorem pmfhtForwardMat_transpose_apply {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) (c : Fin C) :
    (pmfhtForwardMat H b hb hH α f)ᵀ c = pmfhtForward H b hb hH α (fun n ↦ f n c) := by
  ext k; rw [pmfhtForwardMat_def, pmfhtForward_def]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- A multi-channel signal `f` is `α`-bandlimited at cutoff `Kb` if its order-`α` PMFHT spectrum
vanishes at all frequency indices `k ≥ Kb` across all channels. -/
def IsBandlimited {C : ℕ} (Kb : ℕ) (f : Matrix (Fin N) (Fin C) ℂ) : Prop :=
  ∀ k : Fin N, Kb ≤ (k : ℕ) → ∀ c : Fin C, pmfhtForwardMat H b hb hH α f k c = 0
theorem isBandlimited_def {C : ℕ} (Kb : ℕ) (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α Kb f =
      (∀ k : Fin N, Kb ≤ (k : ℕ) → ∀ c : Fin C, pmfhtForwardMat H b hb hH α f k c = 0) :=
  IsBandlimited.eq_1 H b hb hH α Kb f
/-- Single-channel vector `α`-bandlimitedness predicate at spectral cutoff `Kb`. -/
def IsBandlimitedVec (Kb : ℕ) (f : Fin N → ℂ) : Prop :=
  ∀ k : Fin N, Kb ≤ (k : ℕ) → pmfhtForward H b hb hH α f k = 0
theorem isBandlimitedVec_def (Kb : ℕ) (f : Fin N → ℂ) :
    IsBandlimitedVec H b hb hH α Kb f =
      (∀ k : Fin N, Kb ≤ (k : ℕ) → pmfhtForward H b hb hH α f k = 0) :=
  IsBandlimitedVec.eq_1 H b hb hH α Kb f

/-- Complex linear subspace `\mathrm{BL}_{K_b}(F_M^{(α)})` of `α`-bandlimited `N × C` signals. -/
def bandlimitedSubspace (Kb C : ℕ) : Submodule ℂ (Matrix (Fin N) (Fin C) ℂ) where
  carrier := {f | IsBandlimited H b hb hH α Kb f}
  zero_mem' := fun _ _ _ ↦ by simp [pmfhtForwardMat_def]
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ k hk c
    have h₁ := hf₁ k hk c; have h₂ := hf₂ k hk c; rw [pmfhtForwardMat_def] at h₁ h₂ ⊢
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, h₁, h₂, add_zero]
  smul_mem' := by
    intro r f hf k hk c
    have h := hf k hk c; rw [pmfhtForwardMat_def] at h ⊢
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, h, smul_zero]

/-- The `α`-bandwidth of `f`: the smallest cutoff `Kb : ℕ` at which `f` is `α`-bandlimited. -/
def alphaBandwidth {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) : ℕ :=
  sInf {Kb : ℕ | IsBandlimited H b hb hH α Kb f}
theorem alphaBandwidth_def {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    alphaBandwidth H b hb hH α f = sInf {Kb : ℕ | IsBandlimited H b hb hH α Kb f} :=
  alphaBandwidth.eq_1 H b hb hH α f
end BandlimitedDefs

/-- Order-preserving injection `Fin Kb ↪ Fin N` selecting the first `Kb` indices (`Kb ≤ N`). -/
def firstColsEmb {Kb N : ℕ} (hKb : Kb ≤ N) : Fin Kb ↪ Fin N :=
  ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hKb⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
@[simp] theorem firstColsEmb_apply {Kb N : ℕ} (hKb : Kb ≤ N) (j : Fin Kb) :
    firstColsEmb hKb j = ⟨j.1, lt_of_lt_of_le j.2 hKb⟩ := by rw [firstColsEmb]; rfl
theorem firstColsEmb_val {Kb N : ℕ} (hKb : Kb ≤ N) (j : Fin Kb) :
    ((firstColsEmb hKb j : Fin N) : ℕ) = j := by simp

/-- Bandlimited manifold basis matrix `\mathcal{V}_{K_b}^{(α)} = B^{-1/2} (F_M^{(-α)})_{(K_b)}`
retaining the first `Kb` columns of `F_M^{(-α)}`. -/
def bandlimitedBasisMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) {Kb : ℕ} (hKb : Kb ≤ N) :
    Matrix (Fin N) (Fin Kb) ℂ :=
  massMatrixInvSqrtC b * (pmfhtMatrix H b hb hH (-α)).submatrix id (firstColsEmb hKb)
theorem bandlimitedBasisMatrix_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) {Kb : ℕ} (hKb : Kb ≤ N) :
    bandlimitedBasisMatrix H b hb hH α hKb =
      massMatrixInvSqrtC b * (pmfhtMatrix H b hb hH (-α)).submatrix id (firstColsEmb hKb) :=
  bandlimitedBasisMatrix.eq_1 H b hb hH α hKb

section BandlimitedProperties
variable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
  (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)

/-- Exact multi-channel inversion: `pmfhtInverseMat` left-inverts `pmfhtForwardMat`. -/
@[simp] theorem pmfhtInverseMat_pmfhtForwardMat {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    pmfhtInverseMat H b hb hH α (pmfhtForwardMat H b hb hH α f) = f := by
  rw [pmfhtInverseMat_def, pmfhtForwardMat_def, ← Matrix.mul_assoc (pmfhtMatrix H b hb hH (-α)),
    pmfhtMatrix_add hb hH (-α) α, neg_add_cancel, pmfhtMatrix_zero hb hH, Matrix.one_mul,
    ← Matrix.mul_assoc, massMatrixInvSqrtC_mul_massMatrixSqrtC hb, Matrix.one_mul]
/-- Exact multi-channel spectral inversion: `pmfhtForwardMat` right-inverts `pmfhtInverseMat`. -/
@[simp] theorem pmfhtForwardMat_pmfhtInverseMat {C : ℕ} (fhat : Matrix (Fin N) (Fin C) ℂ) :
    pmfhtForwardMat H b hb hH α (pmfhtInverseMat H b hb hH α fhat) = fhat := by
  rw [pmfhtForwardMat_def, pmfhtInverseMat_def, ← Matrix.mul_assoc (massMatrixSqrtC b),
    massMatrixSqrtC_mul_massMatrixInvSqrtC hb, Matrix.one_mul, ← Matrix.mul_assoc,
    pmfhtMatrix_add hb hH α (-α), add_neg_cancel, pmfhtMatrix_zero hb hH, Matrix.one_mul]

@[simp] theorem isBandlimited_iff {C : ℕ} (Kb : ℕ) (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α Kb f ↔
      ∀ k : Fin N, Kb ≤ (k : ℕ) → ∀ c : Fin C, pmfhtForwardMat H b hb hH α f k c = 0 := by
  rw [isBandlimited_def]
@[simp] theorem isBandlimitedVec_iff (Kb : ℕ) (f : Fin N → ℂ) :
    IsBandlimitedVec H b hb hH α Kb f ↔
      ∀ k : Fin N, Kb ≤ (k : ℕ) → pmfhtForward H b hb hH α f k = 0 := by rw [isBandlimitedVec_def]
theorem isBandlimited_iff_forall_col {C : ℕ} (Kb : ℕ) (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α Kb f ↔
      ∀ c : Fin C, IsBandlimitedVec H b hb hH α Kb (fun n ↦ f n c) := by
  rw [isBandlimited_def]
  simp only [isBandlimitedVec_def, ← pmfhtForwardMat_transpose_apply, Matrix.transpose_apply]
  exact ⟨fun h c k hk ↦ h k hk c, fun h k hk c ↦ h c k hk⟩
@[simp] theorem mem_bandlimitedSubspace_iff {C : ℕ} (Kb : ℕ) (f : Matrix (Fin N) (Fin C) ℂ) :
    f ∈ bandlimitedSubspace H b hb hH α Kb C ↔ IsBandlimited H b hb hH α Kb f := Iff.rfl
theorem isBandlimited_self_dim {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α N f := fun k hk ↦ absurd hk (not_le_of_gt k.isLt)
/-- Every signal is `α`-bandlimited at its own `alphaBandwidth`. -/
theorem isBandlimited_alphaBandwidth {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α (alphaBandwidth H b hb hH α f) f := by
  rw [alphaBandwidth_def]
  exact Nat.sInf_mem (s := {Kb : ℕ | IsBandlimited H b hb hH α Kb f})
    ⟨N, isBandlimited_self_dim hb hH α f⟩
/-- Minimality of `alphaBandwidth` among all cutoffs `Kb` at which `f` is `α`-bandlimited. -/
theorem alphaBandwidth_le_of_isBandlimited {C Kb : ℕ} {f : Matrix (Fin N) (Fin C) ℂ}
    (hf : IsBandlimited H b hb hH α Kb f) : alphaBandwidth H b hb hH α f ≤ Kb := by
  rw [alphaBandwidth_def]; exact Nat.sInf_le hf
theorem alphaBandwidth_le_dim {C : ℕ} (f : Matrix (Fin N) (Fin C) ℂ) :
    alphaBandwidth H b hb hH α f ≤ N :=
  alphaBandwidth_le_of_isBandlimited hb hH α (isBandlimited_self_dim hb hH α f)

private def zeroPadMat {Kb C : ℕ} (coeff : Matrix (Fin Kb) (Fin C) ℂ) :
    Matrix (Fin N) (Fin C) ℂ :=
  Matrix.of fun k c ↦ if hk : (k : ℕ) < Kb then coeff ⟨k.1, hk⟩ c else 0
private lemma bandlimitedBasisMatrix_mul_eq_pmfhtInverseMat_zeroPad {Kb C : ℕ} (hKb : Kb ≤ N)
    (coeff : Matrix (Fin Kb) (Fin C) ℂ) :
    bandlimitedBasisMatrix H b hb hH α hKb * coeff =
      pmfhtInverseMat H b hb hH α (zeroPadMat coeff) := by
  rw [bandlimitedBasisMatrix_def, pmfhtInverseMat_def, Matrix.mul_assoc]; congr 1; ext i c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, zeroPadMat, Matrix.of_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (firstColsEmb hKb))),
    Finset.sum_map]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  · intro k _ hk; by_cases hlt : (k : ℕ) < Kb
    · exact absurd (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, by simp⟩) hk
    · simp [hlt]
private lemma pmfhtForwardMat_bandlimitedBasisMatrix_mul {Kb C : ℕ} (hKb : Kb ≤ N)
    (coeff : Matrix (Fin Kb) (Fin C) ℂ) :
    pmfhtForwardMat H b hb hH α (bandlimitedBasisMatrix H b hb hH α hKb * coeff) =
      zeroPadMat coeff := by
  rw [bandlimitedBasisMatrix_mul_eq_pmfhtInverseMat_zeroPad hb hH α hKb coeff,
    pmfhtForwardMat_pmfhtInverseMat hb hH α]

/-- The bandlimited manifold basis matrix `\mathcal{V}_{K_b}^{(α)}` has full column rank `Kb`. -/
theorem bandlimitedBasisMatrix_rank {Kb : ℕ} (hKb : Kb ≤ N) :
    (bandlimitedBasisMatrix H b hb hH α hKb).rank = Kb := by
  suffices hcard : (bandlimitedBasisMatrix H b hb hH α hKb).rank = Fintype.card (Fin Kb) by
    simpa using hcard
  rw [Matrix.rank_eq_card_iff_mulVec_injective]; intro x y hxy
  let colMat : (Fin Kb → ℂ) → Matrix (Fin Kb) (Fin 1) ℂ := fun v ↦ Matrix.of fun j _ ↦ v j
  have hmat : bandlimitedBasisMatrix H b hb hH α hKb * colMat x =
      bandlimitedBasisMatrix H b hb hH α hKb * colMat y := by
    ext i _; simpa [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hxy i
  have hpad := congrArg (pmfhtForwardMat H b hb hH α) hmat
  rw [pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb,
    pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb] at hpad
  ext j; simpa [zeroPadMat, colMat, j.isLt] using congrFun (congrFun hpad (firstColsEmb hKb j)) 0

/-- Exact synthesis of any `α`-bandlimited signal from its first `Kb` PMFHT spectral rows. -/
theorem bandlimited_synthesis_eq {Kb C : ℕ} (hKb : Kb ≤ N) {f : Matrix (Fin N) (Fin C) ℂ}
    (hf : IsBandlimited H b hb hH α Kb f) :
    f = bandlimitedBasisMatrix H b hb hH α hKb *
      (pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id := by
  have hpad : zeroPadMat ((pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id) =
      pmfhtForwardMat H b hb hH α f := by
    ext k c; simp only [zeroPadMat, Matrix.of_apply]
    split_ifs with hk
    · rfl
    · exact (hf k (not_lt.mp hk) c).symm
  rw [bandlimitedBasisMatrix_mul_eq_pmfhtInverseMat_zeroPad hb hH α hKb, hpad,
    pmfhtInverseMat_pmfhtForwardMat hb hH α]
/-- Characterization of `\mathrm{BL}_{K_b}(F_M^{(α)})` by exact synthesis from the first `Kb`
spectral rows. -/
theorem mem_bandlimitedSubspace_iff_synthesis_eq {Kb C : ℕ} (hKb : Kb ≤ N)
    (f : Matrix (Fin N) (Fin C) ℂ) :
    f ∈ bandlimitedSubspace H b hb hH α Kb C ↔
      f = bandlimitedBasisMatrix H b hb hH α hKb *
        (pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id := by
  rw [mem_bandlimitedSubspace_iff]
  refine ⟨bandlimited_synthesis_eq hb hH α hKb, fun hEq k hk c ↦ ?_⟩
  rw [hEq, pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb]
  simp [zeroPadMat, not_lt.mpr hk]
/-- A multi-channel signal `f` is `α`-bandlimited at `Kb` if and only if it lies in the column
span `f = \mathcal{V}_{K_b}^{(α)} * coeff` for some `coeff : Matrix (Fin Kb) (Fin C) ℂ`. -/
theorem isBandlimited_iff_exists_mul {Kb C : ℕ} (hKb : Kb ≤ N) (f : Matrix (Fin N) (Fin C) ℂ) :
    IsBandlimited H b hb hH α Kb f ↔
      ∃ coeff : Matrix (Fin Kb) (Fin C) ℂ,
        f = bandlimitedBasisMatrix H b hb hH α hKb * coeff := by
  refine ⟨fun hf ↦ ⟨(pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id,
    bandlimited_synthesis_eq hb hH α hKb hf⟩, ?_⟩
  rintro ⟨coeff, rfl⟩ k hk c
  rw [pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb]; simp [zeroPadMat, not_lt.mpr hk]
/-- Unique spectral coefficient synthesis for `α`-bandlimited multi-channel signals. -/
theorem existsUnique_bandlimited_synthesis {Kb C : ℕ} (hKb : Kb ≤ N)
    {f : Matrix (Fin N) (Fin C) ℂ} (hf : IsBandlimited H b hb hH α Kb f) :
    ∃! coeff : Matrix (Fin Kb) (Fin C) ℂ,
      f = bandlimitedBasisMatrix H b hb hH α hKb * coeff := by
  refine ⟨(pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id,
    bandlimited_synthesis_eq hb hH α hKb hf, fun coeff hcoeff ↦ ?_⟩
  have hpad := congrArg (pmfhtForwardMat H b hb hH α) hcoeff
  rw [pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb] at hpad
  ext j c; simpa [zeroPadMat, j.isLt] using (congrFun (congrFun hpad (firstColsEmb hKb j)) c).symm
/-- Single-channel vector synthesis identity for `IsBandlimitedVec`. -/
theorem bandlimitedVec_synthesis_eq {Kb : ℕ} (hKb : Kb ≤ N) {f : Fin N → ℂ}
    (hf : IsBandlimitedVec H b hb hH α Kb f) :
    f = bandlimitedBasisMatrix H b hb hH α hKb *ᵥ
      fun j ↦ pmfhtForward H b hb hH α f (firstColsEmb hKb j) := by
  let fMat : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun n _ ↦ f n
  have hfMat : IsBandlimited H b hb hH α Kb fMat := by
    rw [isBandlimited_iff_forall_col]; intro c; fin_cases c; exact hf
  have hsyn := bandlimited_synthesis_eq hb hH α hKb hfMat
  have hcol := pmfhtForwardMat_transpose_apply H b hb hH α fMat 0
  have hcol_apply : ∀ k : Fin N,
      pmfhtForwardMat H b hb hH α fMat k 0 = pmfhtForward H b hb hH α f k :=
    fun k ↦ by simpa [fMat] using congrFun hcol k
  ext n; simpa [fMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol_apply] using
    congrFun (congrFun hsyn n) 0
end BandlimitedProperties

/-! ### 3. Sampling Theorem for PMFHT and Errata Counterexamples -/

section SamplingTheorem

/-- When a `K × Kb` complex matrix `A` has full column rank `Kb`, its Moore–Penrose pseudoinverse
`A.pinv` is a left inverse (`A.pinv * A = 1`). -/
theorem pinv_mul_eq_one_of_rank_eq {K Kb : ℕ} {A : Matrix (Fin K) (Fin Kb) ℂ}
    (hRank : A.rank = Kb) : A.pinv * A = 1 := by
  have hcard : A.rank = Fintype.card (Fin Kb) := by simpa using hRank
  have hinj : Function.Injective A.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective A).mp hcard
  have hunit : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hcard)
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hunit]

section FixedManifold
variable {K N Kb C : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
  (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (hKb : Kb ≤ N)

theorem sampleSignal_eq_mul_bandlimitedBasisMatrix (Ψ : Matrix (Fin K) (Fin N) ℂ)
    {f : Matrix (Fin N) (Fin C) ℂ} (hf : IsBandlimited H b hb hH α Kb f) :
    sampleSignal Ψ f = (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) *
      (pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id := by
  rw [sampleSignal_def, Matrix.mul_assoc, ← bandlimited_synthesis_eq hb hH α hKb hf]
/-- Explicit left-inverse reconstruction: if `U * (Ψ * \mathcal{V}_{K_b}^{(α)}) = 1`, then `U`
recovers `\hat{f}^{(α)}_{(K_b)} = U * f_K` and `Φ = \mathcal{V}_{K_b}^{(α)} * U` achieves exact
recovery `Φ (Ψ f) = f` for all `f ∈ \mathrm{BL}_{K_b}`. -/
theorem sampling_recovery_of_leftInverse {Ψ : Matrix (Fin K) (Fin N) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Matrix (Fin N) (Fin C) ℂ} (hf : IsBandlimited H b hb hH α Kb f) :
    (pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id = U * sampleSignal Ψ f ∧
      interpolateSignal (bandlimitedBasisMatrix H b hb hH α hKb * U) (sampleSignal Ψ f) = f := by
  have hspec : U * sampleSignal Ψ f =
      (pmfhtForwardMat H b hb hH α f).submatrix (firstColsEmb hKb) id := by
    rw [sampleSignal_eq_mul_bandlimitedBasisMatrix hb hH α hKb Ψ hf, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]
  exact ⟨hspec.symm, by rw [interpolateSignal_def, Matrix.mul_assoc, hspec,
    ← bandlimited_synthesis_eq hb hH α hKb hf]⟩
/-- Full column rank `Kb` of `Ψ * \mathcal{V}_{K_b}^{(α)}` is equivalent to existence of a left
inverse `U : Matrix (Fin Kb) (Fin K) ℂ` satisfying `U * (Ψ * \mathcal{V}_{K_b}^{(α)}) = 1`. -/
theorem sampling_rank_iff_exists_leftInverse (Ψ : Matrix (Fin K) (Fin N) ℂ) :
    (Ψ * bandlimitedBasisMatrix H b hb hH α hKb).rank = Kb ↔
      ∃ U : Matrix (Fin Kb) (Fin K) ℂ,
        U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1 := by
  refine ⟨fun hRank ↦ ⟨(Ψ * bandlimitedBasisMatrix H b hb hH α hKb).pinv,
    pinv_mul_eq_one_of_rank_eq hRank⟩, ?_⟩
  rintro ⟨U, hU⟩; refine le_antisymm (Matrix.rank_le_width _) ?_
  calc Kb = (1 : Matrix (Fin Kb) (Fin Kb) ℂ).rank := by simp [Matrix.rank_one]
    _ = (U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb)).rank := by rw [hU]
    _ ≤ (Ψ * bandlimitedBasisMatrix H b hb hH α hKb).rank := Matrix.rank_mul_le_right _ _
theorem sampling_rank_implies_le {Ψ : Matrix (Fin K) (Fin N) ℂ}
    (hRank : (Ψ * bandlimitedBasisMatrix H b hb hH α hKb).rank = Kb) : Kb ≤ K :=
  hRank ▸ Matrix.rank_le_height (Ψ * bandlimitedBasisMatrix H b hb hH α hKb)

/-- Uniform exact reconstruction of all `C`-channel `α`-bandlimited signals (`0 < C`) from linear
samples `sampleSignal Ψ f` is achievable if and only if `Ψ * \mathcal{V}_{K_b}^{(α)}` has full
column rank `Kb`. -/
theorem sampling_theorem_pmfht (hC : 0 < C) (Ψ : Matrix (Fin K) (Fin N) ℂ) :
    (∃ Φ : Matrix (Fin N) (Fin K) ℂ, ∀ f : Matrix (Fin N) (Fin C) ℂ,
        IsBandlimited H b hb hH α Kb f → interpolateSignal Φ (sampleSignal Ψ f) = f) ↔
      (Ψ * bandlimitedBasisMatrix H b hb hH α hKb).rank = Kb := by
  let V := bandlimitedBasisMatrix H b hb hH α hKb
  constructor
  · rintro ⟨Φ, hrec⟩
    suffices hcard : (Ψ * V).rank = Fintype.card (Fin Kb) by simpa using hcard
    rw [Matrix.rank_eq_card_iff_mulVec_injective]; intro x y hxy
    let c₀ : Fin C := ⟨0, hC⟩
    let mkCoeff : (Fin Kb → ℂ) → Matrix (Fin Kb) (Fin C) ℂ :=
      fun w ↦ Matrix.of fun j c ↦ if c = c₀ then w j else 0
    have hblx : IsBandlimited H b hb hH α Kb (V * mkCoeff x) :=
      (isBandlimited_iff_exists_mul hb hH α hKb _).mpr ⟨mkCoeff x, rfl⟩
    have hbly : IsBandlimited H b hb hH α Kb (V * mkCoeff y) :=
      (isBandlimited_iff_exists_mul hb hH α hKb _).mpr ⟨mkCoeff y, rfl⟩
    have hsample : sampleSignal Ψ (V * mkCoeff x) = sampleSignal Ψ (V * mkCoeff y) := by
      rw [sampleSignal_def, sampleSignal_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; ext i c
      by_cases hc : c = c₀
      · subst hc
        simpa [mkCoeff, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hxy i
      · simp [mkCoeff, Matrix.mul_apply, hc]
    have hfeq : V * mkCoeff x = V * mkCoeff y := by
      rw [← hrec (V * mkCoeff x) hblx, hsample, hrec (V * mkCoeff y) hbly]
    have hpad := congrArg (pmfhtForwardMat H b hb hH α) hfeq
    rw [pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb,
      pmfhtForwardMat_bandlimitedBasisMatrix_mul hb hH α hKb] at hpad
    ext j; simpa [zeroPadMat, mkCoeff, j.isLt] using
      congrFun (congrFun hpad (firstColsEmb hKb j)) c₀
  · intro hRank
    exact ⟨V * (Ψ * V).pinv, fun f hf ↦
      (sampling_recovery_of_leftInverse hb hH α hKb (pinv_mul_eq_one_of_rank_eq hRank) hf).2⟩
/-- Specialization of `sampling_theorem_pmfht` to 3-channel 3D point cloud signals (`C = 3`). -/
theorem sampling_theorem_pmfht_pointCloud (Ψ : Matrix (Fin K) (Fin N) ℂ) :
    (∃ Φ : Matrix (Fin N) (Fin K) ℂ, ∀ f : Matrix (Fin N) (Fin 3) ℂ,
        IsBandlimited H b hb hH α Kb f → interpolateSignal Φ (sampleSignal Ψ f) = f) ↔
      (Ψ * bandlimitedBasisMatrix H b hb hH α hKb).rank = Kb :=
  sampling_theorem_pmfht hb hH α hKb (by decide) Ψ
end FixedManifold

/-- Pointwise-quantifier counterexample on a 3D point cloud of `N = 3` distinct points in `ℝ³`
with positive weights `b = ![1, 2, 3]`, LBO eigenbasis `H = pmhbMatrix P b 1`, `Kb = 2`, `K = 2`,
and repeated sample index `κ = ![0, 0]`: at `f = 0 ∈ \mathrm{BL}_2`, `∃ Φ, Φ (Ψ 0) = 0` holds
even though `rank(Ψ \mathcal{V}_2^{(α)}) ≤ 1 < 2`. -/
theorem sampling_pointwise_zero_counterexample (α : ℝ) :
    let P : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    let b : Fin 3 → ℝ := ![1, 2, 3]
    have hb : ∀ i : Fin 3, 0 < b i := by intro i; fin_cases i <;> norm_num [b]
    let H := pmhbMatrix P b 1
    have hH : Hᵀ * massMatrix b * H = 1 := pmhbMatrix_orthogonality P hb 1
    let κ : Fin 2 → Fin 3 := ![0, 0]
    Function.Injective P ∧ IsBandlimited H b hb hH α 2 (0 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (∃ Φ : Matrix (Fin 3) (Fin 2) ℂ,
        interpolateSignal Φ (sampleSignal (samplingMatrix κ) (0 : Matrix (Fin 3) (Fin 3) ℂ)) =
          0) ∧
      (samplingMatrix κ * bandlimitedBasisMatrix H b hb hH α (by decide : 2 ≤ 3)).rank ≠ 2 := by
  intro P b hb H hH κ
  refine ⟨?_, (bandlimitedSubspace H b hb hH α 2 3).zero_mem, ⟨0, ?_⟩, ?_⟩
  · intro i j hij
    have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    have h1 := congrFun (congrArg WithLp.ofLp hij) 1
    fin_cases i <;> fin_cases j <;> simp [P] at h0 h1 ⊢
  · simp [interpolateSignal_def, sampleSignal_def]
  · let ones : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    have hfac : samplingMatrix κ = ones * samplingMatrix (![0] : Fin 1 → Fin 3) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [κ, ones, Matrix.mul_apply]
    have hle :
        (samplingMatrix κ * bandlimitedBasisMatrix H b hb hH α (by decide : 2 ≤ 3)).rank ≤ 1 := by
      rw [hfac, Matrix.mul_assoc]
      exact le_trans (Matrix.rank_mul_le_left ones _) (Matrix.rank_le_width ones)
    omega

/-- Real-carrier counterexample: for the `3 × 3` orthogonal harmonic basis `H = diag(-1, 1, 1)`
with unit weights `b = ![1, 1, 1]`, bandwidth `Kb = 2`, and fractional order `α = 1 / 2`, the
bandlimited basis matrix `\mathcal{V}_2^{(1/2)}` has a nonzero imaginary part at `(0, 0)`. -/
theorem bandlimitedBasisMatrix_exists_im_ne_zero :
    let b : Fin 3 → ℝ := ![1, 1, 1]
    have hb : ∀ i : Fin 3, 0 < b i := by intro i; fin_cases i <;> norm_num [b]
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    have hH : Hᵀ * massMatrix b * H = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, b, Matrix.mul_apply, Fin.sum_univ_three, massMatrix_apply]
    ∃ (i : Fin 3) (j : Fin 2),
      (bandlimitedBasisMatrix H b hb hH (1 / 2) (by decide : 2 ≤ 3) i j).im ≠ 0 := by
  intro b hb H hH
  let Ω : Fin 3 → ℂ := ![-1, 1, 1]
  have hDecomp : pmhtMatrixC H b = 1 * Matrix.diagonal Ω * star 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, b, Ω, pmhtMatrixC_def, pmhtMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_three, massMatrixSqrt_apply]
  have hHalf : pmfhtMatrix H b hb hH (-(1 / 2 : ℝ)) =
      Matrix.diagonal (fun i ↦ Ω i ^ ((-(1 / 2 : ℝ)) : ℂ)) := by
    simpa using pmfhtMatrix_eq_of_unitary_decomp hb hH (one_mem _) hDecomp (-(1 / 2 : ℝ))
  have hInvSqrt : massMatrixInvSqrtC b = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [b]
  refine ⟨0, 0, ?_⟩
  have hf0 : firstColsEmb (by decide : 2 ≤ 3) 0 = 0 := by simp
  have h00 : bandlimitedBasisMatrix H b hb hH (1 / 2) (by decide : 2 ≤ 3) 0 0 =
      (-1 : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ) := by
    rw [bandlimitedBasisMatrix_def, hInvSqrt, Matrix.one_mul, Matrix.submatrix_apply, id_eq,
      hf0, hHalf]; simp [Ω]
  rw [h00]; intro him
  let z : ℂ := (-1 : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)
  have hsq : z * z = -1 := by
    have hadd := pmfhtMatrix_add hb hH (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))
    rw [hHalf, show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num,
      Matrix.diagonal_mul_diagonal] at hadd
    have hneg1 : pmfhtMatrix H b hb hH (-1) 0 0 = -1 := by
      have hn := pmfhtMatrix_neg_eq_conjTranspose hb hH 1
      simp only [pmfhtMatrix_one] at hn; rw [hn, hDecomp]; simp [Ω]
    simpa [z, Ω, hneg1] using congrFun (congrFun hadd 0) 0
  have hre := congrArg Complex.re hsq
  rw [Complex.mul_re, him, mul_zero, sub_zero, show ((-1 : ℂ)).re = -1 by simp] at hre
  nlinarith

end SamplingTheorem

/-! ### 4. Optimal Noise-Robust Sampling Strategy -/

section OptimalSampling

/-- Additive-noise multi-channel sampling model `f_K = Ψ * f + e`. -/
def noisySample {K N C : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin C) ℂ) (e : Matrix (Fin K) (Fin C) ℂ) : Matrix (Fin K) (Fin C) ℂ :=
  Ψ * f + e
theorem noisySample_def {K N C : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Matrix (Fin N) (Fin C) ℂ) (e : Matrix (Fin K) (Fin C) ℂ) :
    noisySample Ψ f e = Ψ * f + e := noisySample.eq_1 Ψ f e
/-- Additive-noise single-channel vector sampling model `f_K = Ψ *ᵥ f + e`. -/
def noisySampleVec {K N : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Fin N → ℂ) (e : Fin K → ℂ) : Fin K → ℂ := Ψ *ᵥ f + e
theorem noisySampleVec_def {K N : ℕ} (Ψ : Matrix (Fin K) (Fin N) ℂ)
    (f : Fin N → ℂ) (e : Fin K → ℂ) : noisySampleVec Ψ f e = Ψ *ᵥ f + e :=
  noisySampleVec.eq_1 Ψ f e

section NoisyRecovery
variable {K N Kb C : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
  (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (hKb : Kb ≤ N)

/-- Multi-channel noisy recovery identity: interpolating `Ψ * f + e` by `Φ = V * U` yields
`f + Φ * e`. -/
theorem interpolateSignal_noisySample {Ψ : Matrix (Fin K) (Fin N) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Matrix (Fin N) (Fin C) ℂ} (hf : IsBandlimited H b hb hH α Kb f)
    (e : Matrix (Fin K) (Fin C) ℂ) :
    interpolateSignal (bandlimitedBasisMatrix H b hb hH α hKb * U) (noisySample Ψ f e) =
      f + (bandlimitedBasisMatrix H b hb hH α hKb * U) * e := by
  have hrec := (sampling_recovery_of_leftInverse hb hH α hKb hU hf).2
  rw [interpolateSignal_def, sampleSignal_def] at hrec
  rw [interpolateSignal_def, noisySample_def, Matrix.mul_add, hrec]
/-- Single-channel vector noisy recovery identity `Φ *ᵥ (Ψ *ᵥ f + e) = f + Φ *ᵥ e`. -/
theorem noisy_recovery_vec_eq {Ψ : Matrix (Fin K) (Fin N) ℂ} {U : Matrix (Fin Kb) (Fin K) ℂ}
    (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Fin N → ℂ} (hf : IsBandlimitedVec H b hb hH α Kb f) (e : Fin K → ℂ) :
    (bandlimitedBasisMatrix H b hb hH α hKb * U) *ᵥ (Ψ *ᵥ f + e) =
      f + (bandlimitedBasisMatrix H b hb hH α hKb * U) *ᵥ e := by
  let V := bandlimitedBasisMatrix H b hb hH α hKb
  let c : Fin Kb → ℂ := fun j ↦ pmfhtForward H b hb hH α f (firstColsEmb hKb j)
  have hsyn : f = V *ᵥ c := bandlimitedVec_synthesis_eq hb hH α hKb hf
  rw [Matrix.mulVec_add]; congr 1
  calc (V * U) *ᵥ (Ψ *ᵥ f) = (V * U) *ᵥ (Ψ *ᵥ (V *ᵥ c)) := by rw [hsyn]
    _ = (V * U) *ᵥ ((Ψ * V) *ᵥ c) := by rw [Matrix.mulVec_mulVec c]
    _ = ((V * U) * (Ψ * V)) *ᵥ c := by rw [Matrix.mulVec_mulVec c]
    _ = (V * (U * (Ψ * V))) *ᵥ c := by rw [Matrix.mul_assoc V U (Ψ * V)]
    _ = f := by rw [hU, Matrix.mul_one, ← hsyn]
/-- Euclidean `ℓ²` reconstruction-error norm identity
`‖Φ *ᵥ (Ψ *ᵥ f + e) - f‖₂ = ‖V *ᵥ (U *ᵥ e)‖₂`. -/
theorem noisy_recovery_error_norm_eq {Ψ : Matrix (Fin K) (Fin N) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Fin N → ℂ} (hf : IsBandlimitedVec H b hb hH α Kb f) (e : Fin K → ℂ) :
    ‖WithLp.toLp 2 ((bandlimitedBasisMatrix H b hb hH α hKb * U) *ᵥ (Ψ *ᵥ f + e) - f)‖ =
      ‖WithLp.toLp 2 (bandlimitedBasisMatrix H b hb hH α hKb *ᵥ (U *ᵥ e))‖ := by
  rw [noisy_recovery_vec_eq hb hH α hKb hU hf e, add_sub_cancel_left, Matrix.mulVec_mulVec]
/-- Spectral-norm bound on the Euclidean `ℓ²` noisy reconstruction error:
`‖Φ *ᵥ (Ψ *ᵥ f + e) - f‖₂ ≤ ‖V‖₂ * ‖U‖₂ * ‖e‖₂`. -/
theorem noisy_recovery_error_norm_bound {Ψ : Matrix (Fin K) (Fin N) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Fin N → ℂ} (hf : IsBandlimitedVec H b hb hH α Kb f) (e : Fin K → ℂ) :
    ‖WithLp.toLp 2 ((bandlimitedBasisMatrix H b hb hH α hKb * U) *ᵥ (Ψ *ᵥ f + e) - f)‖ ≤
      ‖bandlimitedBasisMatrix H b hb hH α hKb‖ * ‖U‖ * ‖WithLp.toLp 2 e‖ := by
  let V := bandlimitedBasisMatrix H b hb hH α hKb
  rw [noisy_recovery_error_norm_eq hb hH α hKb hU hf e]
  calc ‖WithLp.toLp 2 (V *ᵥ (U *ᵥ e))‖
      ≤ ‖V‖ * ‖WithLp.toLp 2 (U *ᵥ e)‖ := V.l2_opNorm_mulVec (WithLp.toLp 2 (U *ᵥ e))
    _ ≤ ‖V‖ * (‖U‖ * ‖WithLp.toLp 2 e‖) :=
        mul_le_mul_of_nonneg_left (U.l2_opNorm_mulVec (WithLp.toLp 2 e)) (norm_nonneg V)
    _ = ‖V‖ * ‖U‖ * ‖WithLp.toLp 2 e‖ := (mul_assoc _ _ _).symm
/-- Multi-channel spectral-norm error bound for `C`-channel noisy sampling. -/
theorem noisy_recovery_error_opNorm_bound {Ψ : Matrix (Fin K) (Fin N) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * (Ψ * bandlimitedBasisMatrix H b hb hH α hKb) = 1)
    {f : Matrix (Fin N) (Fin C) ℂ} (hf : IsBandlimited H b hb hH α Kb f)
    (e : Matrix (Fin K) (Fin C) ℂ) :
    let V := bandlimitedBasisMatrix H b hb hH α hKb
    ‖interpolateSignal (V * U) (noisySample Ψ f e) - f‖ = ‖V * U * e‖ ∧
      ‖interpolateSignal (V * U) (noisySample Ψ f e) - f‖ ≤ ‖V‖ * ‖U‖ * ‖e‖ := by
  intro V
  have hdiff : interpolateSignal (V * U) (noisySample Ψ f e) - f = V * U * e := by
    rw [interpolateSignal_noisySample hb hH α hKb hU hf e, add_sub_cancel_left]
  refine ⟨congrArg norm hdiff, ?_⟩; rw [hdiff]
  exact le_trans (Matrix.l2_opNorm_mul (V * U) e)
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul V U) (norm_nonneg e))
end NoisyRecovery

/-- Among all left inverses `U` (`U * A = 1`) of `A : Matrix (Fin K) (Fin Kb) ℂ`, `A.pinv` is a
left inverse and achieves the minimum spectral norm `‖A.pinv‖₂ ≤ ‖U‖₂`. -/
theorem l2_opNorm_pinv_le_of_leftInverse {K Kb : ℕ} {A : Matrix (Fin K) (Fin Kb) ℂ}
    {U : Matrix (Fin Kb) (Fin K) ℂ} (hU : U * A = 1) : A.pinv * A = 1 ∧ ‖A.pinv‖ ≤ ‖U‖ := by
  have hRank : A.rank = Kb := le_antisymm (Matrix.rank_le_width A) <| by
    calc Kb = (1 : Matrix (Fin Kb) (Fin Kb) ℂ).rank := by simp [Matrix.rank_one]
      _ = (U * A).rank := by rw [hU]
      _ ≤ A.rank := Matrix.rank_mul_le_right U A
  refine ⟨pinv_mul_eq_one_of_rank_eq hRank, ?_⟩
  let P : Matrix (Fin K) (Fin K) ℂ := A * A.pinv
  have hApinv : A.pinv = U * P := by rw [← Matrix.one_mul A.pinv, ← hU, Matrix.mul_assoc]
  have hPHerm : Pᴴ = P := Matrix.isHermitian_mul_pinv A
  have hPIdem : P * P = P := by
    change (A * A.pinv) * (A * A.pinv) = A * A.pinv
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hPsq : ‖P‖ = ‖P‖ * ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self P, hPHerm, hPIdem]
  have hPle : ‖P‖ ≤ 1 := by by_contra hgt; push Not at hgt; nlinarith
  calc ‖A.pinv‖ = ‖U * P‖ := by rw [hApinv]
    _ ≤ ‖U‖ * ‖P‖ := Matrix.l2_opNorm_mul U P
    _ ≤ ‖U‖ * 1 := mul_le_mul_of_nonneg_left hPle (norm_nonneg U)
    _ = ‖U‖ := mul_one ‖U‖

/-- Smallest column singular value `σ_{min}(A) = σ_{Kb - 1}(A)` of
`A : Matrix (Fin K) (Fin Kb) ℂ`. -/
def minSingularValue {K Kb : ℕ} (A : Matrix (Fin K) (Fin Kb) ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (Kb - 1)
theorem minSingularValue_def {K Kb : ℕ} (A : Matrix (Fin K) (Fin Kb) ℂ) :
    minSingularValue A = (Matrix.toEuclideanLin A).singularValues (Kb - 1) :=
  minSingularValue.eq_1 A
theorem minSingularValue_nonneg {K Kb : ℕ} (A : Matrix (Fin K) (Fin Kb) ℂ) :
    0 ≤ minSingularValue A := LinearMap.singularValues_nonneg _ _
/-- For `0 < Kb`, `minSingularValue A` is positive if and only if `A` has full rank `Kb`. -/
theorem minSingularValue_pos_iff_rank_eq {K Kb : ℕ} (hKb : 0 < Kb)
    (A : Matrix (Fin K) (Fin Kb) ℂ) : 0 < minSingularValue A ↔ A.rank = Kb := by
  rw [minSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have := Matrix.rank_le_width A; omega
theorem minSingularValue_pos_of_rank_eq {K Kb : ℕ} (hKb : 0 < Kb)
    {A : Matrix (Fin K) (Fin Kb) ℂ} (hRank : A.rank = Kb) : 0 < minSingularValue A :=
  (minSingularValue_pos_iff_rank_eq hKb A).mpr hRank
private lemma toEuclideanLin_conjTranspose_mul_self {K Kb : ℕ} (A : Matrix (Fin K) (Fin Kb) ℂ) :
    Matrix.toEuclideanLin (Aᴴ * A) =
      LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin Kb) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin K) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin Kb) ℂ).toBasis Aᴴ A, Matrix.toLin_conjTranspose]

/-- For any full-column-rank `A : Matrix (Fin K) (Fin Kb) ℂ` (`0 < Kb`, `A.rank = Kb`), the
spectral norm of its Moore–Penrose pseudoinverse equals `(minSingularValue A)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue {K Kb : ℕ} (hKb : 0 < Kb)
    {A : Matrix (Fin K) (Fin Kb) ℂ} (hRank : A.rank = Kb) :
    ‖A.pinv‖ = (minSingularValue A)⁻¹ := by
  have hcard : A.rank = Fintype.card (Fin Kb) := by simpa using hRank
  have hinj : Function.Injective A.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective A).mp hcard
  have hunit : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hcard)
  let B : Matrix (Fin Kb) (Fin Kb) ℂ := (Aᴴ * A)⁻¹
  have hBHerm : B.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).inv
  have hpinv_gram : A.pinv * (A.pinv)ᴴ = B := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hBHerm.eq]
    calc B * Aᴴ * (A * B) = B * (Aᴴ * A) * B := by simp only [Matrix.mul_assoc]
      _ = B := by rw [(Aᴴ * A).nonsing_inv_mul hunit, Matrix.one_mul]
  have hnorm_sq_eq : ‖A.pinv‖ ^ 2 = ‖B‖ := by
    have hc := Matrix.l2_opNorm_conjTranspose_mul_self (A.pinv)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, hpinv_gram, Matrix.l2_opNorm_conjTranspose] at hc
    rw [sq, ← hc]
  let T := Matrix.toEuclideanLin A
  let bKb := (EuclideanSpace.basisFun (Fin Kb) ℂ).toBasis
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin Kb)) = Kb := finrank_euclideanSpace_fin
  let e := T.rightSingularBasis
  have hBA : B.toEuclideanLin ∘ₗ (Aᴴ * A).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul bKb bKb bKb,
      (Aᴴ * A).nonsing_inv_mul hunit, Matrix.toLin_one]
  have hBeig : ∀ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin Kb))),
      B.toEuclideanLin (e i) = (((T.singularValues i ^ 2)⁻¹ : ℝ) : ℂ) • e i := fun i ↦ by
    have hi_pos : 0 < T.singularValues i := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hRank]
      exact lt_of_lt_of_eq i.isLt hfin
    have hsq_ne : ((T.singularValues i ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hi_pos 2).ne'
    have hAe : (Aᴴ * A).toEuclideanLin (e i) = ((T.singularValues i ^ 2 : ℝ) : ℂ) • e i := by
      rw [toEuclideanLin_conjTranspose_mul_self]; exact T.adjoint_comp_self_rightSingularBasis i
    have h1 : B.toEuclideanLin ((Aᴴ * A).toEuclideanLin (e i)) = e i :=
      LinearMap.congr_fun hBA (e i)
    rw [hAe, map_smul] at h1
    calc B.toEuclideanLin (e i)
        = (((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ * ((T.singularValues i ^ 2 : ℝ) : ℂ)) •
            B.toEuclideanLin (e i) := by rw [inv_mul_cancel₀ hsq_ne, one_smul]
      _ = (((T.singularValues i ^ 2)⁻¹ : ℝ) : ℂ) • e i := by rw [mul_smul, h1]; push_cast; rfl
  have hσpos : 0 < minSingularValue A := minSingularValue_pos_of_rank_eq hKb hRank
  let iLast : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin Kb))) := ⟨Kb - 1, by rw [hfin]; omega⟩
  have hB_ge : (minSingularValue A ^ 2)⁻¹ ≤ ‖B‖ := by
    rw [Matrix.cstar_norm_def, minSingularValue_def]
    have hle := (Matrix.toEuclideanCLM (n := Fin Kb) (𝕜 := ℂ) B).le_opNorm (e iLast)
    rw [Matrix.toEuclideanCLM_apply, hBeig iLast, norm_smul, e.norm_eq_one, mul_one,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  have hB_le : ‖B‖ ≤ (minSingularValue A ^ 2)⁻¹ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    have hBadj : LinearMap.adjoint B.toEuclideanLin = B.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_conjTranspose, hBHerm.eq]
    have hinner : ∀ i, ⟪e i, B.toEuclideanLin x⟫_ℂ =
        (((T.singularValues i ^ 2)⁻¹ : ℝ) : ℂ) * ⟪e i, x⟫_ℂ := fun i ↦ by
      rw [← LinearMap.adjoint_inner_left, hBadj, hBeig i, inner_smul_left]; simp
    have hparseval : ∀ y : EuclideanSpace ℂ (Fin Kb),
        ‖y‖ ^ 2 = ∑ i, ‖⟪e i, y⟫_ℂ‖ ^ 2 := fun y ↦ by
      rw [← e.repr.norm_map y, EuclideanSpace.norm_sq_eq]; simp [e.repr_apply_apply]
    have hsq_le : ‖B.toEuclideanLin x‖ ^ 2 ≤ ((minSingularValue A ^ 2)⁻¹ * ‖x‖) ^ 2 := by
      rw [hparseval (B.toEuclideanLin x), mul_pow, hparseval x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hinner i, norm_mul, Complex.norm_real]
      have hanti : minSingularValue A ≤ T.singularValues i := by
        rw [minSingularValue_def]; exact T.singularValues_antitone (by have := i.isLt; omega)
      have hi_pos : 0 < T.singularValues i := lt_of_lt_of_le hσpos hanti
      rw [Real.norm_of_nonneg (by positivity), mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
      exact inv_anti₀ (pow_pos hσpos 2) (pow_le_pow_left₀ hσpos.le hanti 2)
    have hrhs_nn : 0 ≤ (minSingularValue A ^ 2)⁻¹ * ‖x‖ := by positivity
    nlinarith [norm_nonneg (B.toEuclideanLin x)]
  rw [le_antisymm hB_le hB_ge, ← inv_pow] at hnorm_sq_eq
  nlinarith [norm_nonneg A.pinv, inv_pos.mpr hσpos]

/-- For full-column-rank matrices `A₁, A₂ : Matrix (Fin K) (Fin Kb) ℂ` (`0 < Kb`), minimizing
`‖A.pinv‖₂` is strictly equivalent to maximizing `minSingularValue A`. -/
theorem l2_opNorm_pinv_le_iff_minSingularValue_le {K Kb : ℕ} (hKb : 0 < Kb)
    {A₁ A₂ : Matrix (Fin K) (Fin Kb) ℂ} (h₁ : A₁.rank = Kb) (h₂ : A₂.rank = Kb) :
    ‖A₁.pinv‖ ≤ ‖A₂.pinv‖ ↔ minSingularValue A₂ ≤ minSingularValue A₁ := by
  rw [l2_opNorm_pinv_eq_inv_minSingularValue hKb h₁,
    l2_opNorm_pinv_eq_inv_minSingularValue hKb h₂]
  exact inv_le_inv₀ (minSingularValue_pos_of_rank_eq hKb h₁)
    (minSingularValue_pos_of_rank_eq hKb h₂)

section OptimalSelection
variable {K N Kb : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
  (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)

/-- Existence of an optimal point-selection sampling operator `κ_opt : Fin K → Fin N` maximizing
`σ_{min}(samplingMatrix κ * \mathcal{V}_{K_b}^{(α)})` while guaranteeing full column rank `Kb`. -/
theorem exists_optimal_samplingMatrix (hKb0 : 0 < Kb) (hKbK : Kb ≤ K) (hKbN : Kb ≤ N) :
    ∃ κ_opt : Fin K → Fin N,
      (samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN).rank = Kb ∧
      0 < minSingularValue (samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN) ∧
      ∀ κ : Fin K → Fin N,
        minSingularValue (samplingMatrix κ * bandlimitedBasisMatrix H b hb hH α hKbN) ≤
          minSingularValue (samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN) := by
  let V := bandlimitedBasisMatrix H b hb hH α hKbN
  obtain ⟨r, c, hdet⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := V)).mp
    (bandlimitedBasisMatrix_rank hb hH α hKbN).ge
  let κ₀ : Fin K → Fin N := fun i ↦ if hi : (i : ℕ) < Kb then r ⟨i.1, hi⟩ else r ⟨0, hKb0⟩
  have hκ₀_rank : (samplingMatrix κ₀ * V).rank = Kb := by
    refine le_antisymm (Matrix.rank_le_width _) ?_
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]; refine ⟨firstColsEmb hKbK, c, ?_⟩
    have hsub : (samplingMatrix κ₀ * V).submatrix (firstColsEmb hKbK) c = V.submatrix r c := by
      ext j l; simp [samplingMatrix_mul_eq_submatrix, κ₀, j.isLt]
    rwa [hsub]
  have : Nonempty (Fin K → Fin N) := ⟨κ₀⟩
  obtain ⟨κ_opt, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun κ : Fin K → Fin N ↦ minSingularValue (samplingMatrix κ * V)) Finset.univ_nonempty
  have hpos_opt : 0 < minSingularValue (samplingMatrix κ_opt * V) :=
    lt_of_lt_of_le (minSingularValue_pos_of_rank_eq hKb0 hκ₀_rank) (hmax κ₀ (Finset.mem_univ κ₀))
  exact ⟨κ_opt, (minSingularValue_pos_iff_rank_eq hKb0 _).mp hpos_opt, hpos_opt,
    fun κ ↦ hmax κ (Finset.mem_univ κ)⟩
/-- Any `minSingularValue`-maximizing point-selection operator `κ_opt` achieves the global
minimum left-inverse spectral norm `‖(samplingMatrix κ_opt * V).pinv‖₂ ≤ ‖U‖₂` over all
point-selection operators `κ` and all left inverses `U` (`U * (samplingMatrix κ * V) = 1`). -/
theorem optimal_samplingMatrix_pinv_opNorm_le (hKb0 : 0 < Kb) (hKbN : Kb ≤ N)
    {κ_opt : Fin K → Fin N}
    (hRankOpt : (samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN).rank = Kb)
    (hMax : ∀ κ : Fin K → Fin N,
      minSingularValue (samplingMatrix κ * bandlimitedBasisMatrix H b hb hH α hKbN) ≤
        minSingularValue (samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN))
    (κ : Fin K → Fin N) {U : Matrix (Fin Kb) (Fin K) ℂ}
    (hU : U * (samplingMatrix κ * bandlimitedBasisMatrix H b hb hH α hKbN) = 1) :
    ‖(samplingMatrix κ_opt * bandlimitedBasisMatrix H b hb hH α hKbN).pinv‖ ≤ ‖U‖ := by
  let V := bandlimitedBasisMatrix H b hb hH α hKbN
  obtain ⟨_, hUle⟩ := l2_opNorm_pinv_le_of_leftInverse hU
  have hRankκ : (samplingMatrix κ * V).rank = Kb :=
    (sampling_rank_iff_exists_leftInverse hb hH α hKbN (samplingMatrix κ)).mpr ⟨U, hU⟩
  exact le_trans
    ((l2_opNorm_pinv_le_iff_minSingularValue_le hKb0 hRankOpt hRankκ).mpr (hMax κ)) hUle
end OptimalSelection

end OptimalSampling

end Papers.arxiv_2605_00042
