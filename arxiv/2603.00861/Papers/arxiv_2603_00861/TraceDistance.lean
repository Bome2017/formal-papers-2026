module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, Swarnalakshmi
   Lakshmanan, "Unbounded length minimal synchronizing words for quantum channels over qutrits",
   arXiv:2603.00861 (v1), https://arxiv.org/abs/2603.00861v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2603_00861.Automaton

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Trace Distance, Quantum Channel Contractivity, Schatten–Hölder, and Perturbation Bounds

This module formalizes Section 3 (Main results, Definition 4 and Lemmas 5–8, lines 168–285) of
Bjørn Kjos-Hanssen and Swarnalakshmi Lakshmanan, *Unbounded length minimal synchronizing words
for quantum channels over qutrits* (`arXiv:2603.00861v1`), on canonical `PaperLib` carriers
(`Matrix.traceDist`, `Matrix.IsQuantumChannel`, `Matrix.schattenNorm`, and `Matrix.traceNorm`):

1. **Definition 4 (Trace distance)**: square-root trace characterization
   `Matrix.traceDist ρ σ = (1 / 2) re tr(√((ρ - σ)²))` (`traceDist_eq_half_re_trace_sqrt_sq`),
   together with `Matrix.traceDist |e₂⟩⟨e₂| |e₃⟩⟨e₃| = 1` (`traceDist_qutritBasisState_one_two`)
   and its invariance under `A^j` (`traceDist_iterate_channelA_qutritBasisState_one_two`).
2. **Lemma 5 (`\label{contracts}`, Quantum channel trace-distance contractivity)**:
   `Matrix.traceDist (Φ ρ) (Φ σ) ≤ Matrix.traceDist ρ σ` for every quantum channel
   `Matrix.IsQuantumChannel Φ` (`traceDist_map_le_of_isQuantumChannel`,
   `traceDist_map_le_of_isQuantumChannel_isHermitian`,
   `traceDist_iterate_map_le_of_isQuantumChannel`).
3. **Lemma 6 (`\label{schatten}`, Hölder inequality for Schatten norms)**: extended
   `ℝ≥0∞`-indexed Schatten norm `matrixSchatten p A` and
   `matrixSchatten r (A * B) ≤ matrixSchatten p A * matrixSchatten q B` for `1 ≤ p, q, r ≤ ∞`
   with `1 / r ≤ 1 / p + 1 / q` (`matrixSchatten_mul_le`,
   `traceNorm_mul_le_opNorm_mul_traceNorm`, `traceNorm_mul_mul_le`).
4. **Lemma 7 (`\label{chat}`, Rank-one perturbation bound near the identity)**: for any `3 × 3`
   real matrix `B = I + E` with `|E_{ij}| ≤ ε ≤ 2 / 9` and any qutrit density matrix `ρ`,
   `Matrix.traceDist ρ (B ρ Bᵀ) ≤ 4 ε` (`traceNorm_conj_sub_le_opNorm_mul`,
   `l2_opNorm_fin_three_le_frobenius_le_three_mul`, `traceDist_unitaryChannel_real_le_four_mul`).
5. **Lemma 8 (Rotation entrywise perturbation bound)**: `|(B_n - I)_{ij}| ≤ |θ_n|` and
   `Matrix.traceDist (B_n(ρ)) ρ ≤ 4 |θ_n|` (`abs_cos_sub_one_le`,
   `abs_realRotMatrixB_sub_one_le`, `abs_realMatrixBn_sub_one_le`,
   `traceDist_channelBn_le_four_mul`).

## Main declarations

- `Papers.arxiv_2603_00861.traceNorm_eq_re_trace_sqrt_sq`,
  `Papers.arxiv_2603_00861.traceDist_eq_half_re_trace_sqrt_sq`,
  `Papers.arxiv_2603_00861.traceDist_qutritBasisState_one_two`,
  `Papers.arxiv_2603_00861.traceDist_iterate_channelA_qutritBasisState_one_two`.
- `Papers.arxiv_2603_00861.traceNorm_map_le_of_isQuantumChannel`,
  `Papers.arxiv_2603_00861.traceDist_map_le_of_isQuantumChannel_isHermitian`,
  `Papers.arxiv_2603_00861.traceDist_map_le_of_isQuantumChannel`,
  `Papers.arxiv_2603_00861.traceDist_iterate_map_le_of_isQuantumChannel`.
- `Papers.arxiv_2603_00861.matrixSchatten`,
  `Papers.arxiv_2603_00861.matrixSchatten_mul_le`,
  `Papers.arxiv_2603_00861.traceNorm_mul_le_opNorm_mul_traceNorm`,
  `Papers.arxiv_2603_00861.traceNorm_mul_le_traceNorm_mul_opNorm`,
  `Papers.arxiv_2603_00861.traceNorm_mul_mul_le`.
- `Papers.arxiv_2603_00861.traceNorm_conj_sub_le_opNorm_mul`,
  `Papers.arxiv_2603_00861.l2_opNorm_fin_three_le_frobenius_le_three_mul`,
  `Papers.arxiv_2603_00861.traceDist_unitaryChannel_real_le_four_mul`.
- `Papers.arxiv_2603_00861.abs_cos_sub_one_le`,
  `Papers.arxiv_2603_00861.abs_realRotMatrixB_sub_one_le`,
  `Papers.arxiv_2603_00861.abs_realMatrixBn_sub_one_le`,
  `Papers.arxiv_2603_00861.traceDist_channelB_le_four_mul_abs`,
  `Papers.arxiv_2603_00861.traceDist_channelBn_le_four_mul`.

## Source correspondence

- `conference_101719.tex`, lines 168–171 (Definition 4):
  `Matrix.traceDist`, `traceDist_eq_half_traceNorm`, `traceDist_eq_half_re_trace_sqrt_sq`.
- `conference_101719.tex`, lines 173–179 (Lemma 5): `traceDist_map_le_of_isQuantumChannel`,
  `traceDist_map_le_of_isQuantumChannel_isHermitian`.
- `conference_101719.tex`, lines 182–205 (Lemma 6): `matrixSchatten`, `matrixSchatten_mul_le`,
  `traceNorm_mul_le_opNorm_mul_traceNorm`, `traceNorm_mul_mul_le`.
- `conference_101719.tex`, lines 209–272 (Lemma 7,
  and Equation (2)): `traceNorm_conj_sub_le_opNorm_mul`,
  `l2_opNorm_fin_three_le_frobenius_le_three_mul`, `traceDist_unitaryChannel_real_le_four_mul`.
- `conference_101719.tex`, lines 275–285 (Lemma 8):
  `abs_cos_sub_one_le`, `abs_realRotMatrixB_sub_one_le`, `abs_realMatrixBn_sub_one_le`,
  `traceDist_channelB_le_four_mul_abs`, `traceDist_channelBn_le_four_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_00861

open Complex Matrix
open scoped ENNReal NNReal Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Definition 4: Trace distance square-root formula and basis-state distance -/

section TraceDistance

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The Schatten `1`-norm `Matrix.schattenNorm 1 A` coincides with `Matrix.traceNorm A`. -/
theorem schattenNorm_one_eq_traceNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 1 A = A.traceNorm := by
  rw [Matrix.schattenNorm_one, Matrix.traceNorm_eq_sum_singularValues]

/-- `Matrix.traceDist ρ σ` equals `(1 / 2) * (ρ - σ).traceNorm`. -/
theorem traceDist_eq_half_traceNorm [DecidableEq n] (ρ σ : Matrix n n 𝕜) :
    Matrix.traceDist ρ σ = (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  rw [Matrix.traceDist_def, schattenNorm_one_eq_traceNorm]
  ring

/-- For a Hermitian matrix `A : Matrix n n 𝕜`, `CFC.abs A = CFC.sqrt (A ^ 2)` and therefore
`A.traceNorm = re tr(√(A²))`. -/
theorem traceNorm_eq_re_trace_sqrt_sq [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : A.traceNorm = RCLike.re (CFC.sqrt (A ^ 2)).trace := by
  have habs : CFC.abs A = CFC.sqrt (A ^ 2) := by
    rw [CFC.abs, star_eq_conjTranspose, hA.eq, sq]
  rw [← habs, ← (Matrix.posSemidef_abs A).traceNorm_eq_re_trace,
    Matrix.traceNorm_eq_sum_singularValues, Matrix.traceNorm_eq_sum_singularValues]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.singularValues_eq_of_norm_apply_eq (Matrix.norm_toEuclideanLin_abs A)]

/-- **Definition 4 (`conference_101719.tex:168-171`)**: for Hermitian matrices `ρ, σ : Matrix n n 𝕜`
(in particular any density matrices), `D_tr(ρ, σ) = (1 / 2) re tr(√((ρ - σ)²))`. -/
theorem traceDist_eq_half_re_trace_sqrt_sq [DecidableEq n] {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Matrix.traceDist ρ σ = (1 / 2 : ℝ) * RCLike.re (CFC.sqrt ((ρ - σ) ^ 2)).trace := by
  rw [traceDist_eq_half_traceNorm, traceNorm_eq_re_trace_sqrt_sq (hρ.sub hσ)]

/-- The trace distance between the qutrit basis states `|e₂⟩⟨e₂|` and `|e₃⟩⟨e₃|` is `1`. -/
@[simp]
theorem traceDist_qutritBasisState_one_two :
    Matrix.traceDist (qutritBasisState 1) (qutritBasisState 2) = 1 := by
  have hdiag : qutritBasisState 1 - qutritBasisState 2 =
      Matrix.diagonal ![0, (1 : ℂ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qutritBasisState_apply]
  rw [traceDist_eq_half_traceNorm, hdiag, Matrix.traceNorm_diagonal]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    norm_zero, norm_one]; norm_num

/-- The trace distance between `|e₃⟩⟨e₃|` and `|e₂⟩⟨e₂|` is `1`. -/
@[simp]
theorem traceDist_qutritBasisState_two_one :
    Matrix.traceDist (qutritBasisState 2) (qutritBasisState 1) = 1 := by
  rw [Matrix.traceDist_comm, traceDist_qutritBasisState_one_two]

/-- For every `j : ℕ`, `A^j` preserves the trace distance `1` between `|e₂⟩⟨e₂|` and `|e₃⟩⟨e₃|`. -/
@[simp]
theorem traceDist_iterate_channelA_qutritBasisState_one_two (j : ℕ) :
    Matrix.traceDist ((⇑channelA)^[j] (qutritBasisState 1))
      ((⇑channelA)^[j] (qutritBasisState 2)) = 1 := by
  rw [iterate_channelA_qutritBasisState_one, iterate_channelA_qutritBasisState_two]
  split_ifs
  · exact traceDist_qutritBasisState_one_two
  · exact traceDist_qutritBasisState_two_one

end TraceDistance

/-! ### 2. Lemma 5: Quantum channel trace-distance contractivity -/

section ChannelContractivity

variable {n k : Type*} [Fintype n] [Fintype k]

private theorem traceNorm_sum_le {ι m l 𝕜 : Type*} [Fintype m] [Fintype l] [RCLike 𝕜]
    (s : Finset ι) (f : ι → Matrix m l 𝕜) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Every density matrix `ρ : Matrix n n ℂ` has trace norm `1`. -/
theorem traceNorm_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.traceNorm = 1 := by
  rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]

private theorem isDensityMatrix_unitary_conj_single [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (i : n) :
    ((U : Matrix n n ℂ) * Matrix.single i i (1 : ℂ) * (U : Matrix n n ℂ)ᴴ).IsDensityMatrix := by
  have hstd : (Matrix.single i i (1 : ℂ)).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · have hvec : Matrix.single i i (1 : ℂ) =
          Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
        ext a b
        simp only [Matrix.single, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
          Matrix.of_apply]
        by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, Ne.symm]
      rw [hvec]
      exact Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))
    · simp [Matrix.trace, Matrix.diag, Matrix.single]
  exact hstd.conj_of_conjTranspose_mul_self
    (by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2)

private theorem isHermitian_eq_sum_eigenvalues_smul_unitary_conj [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    M = ∑ i : n, (hM.eigenvalues i : ℂ) •
      ((hM.eigenvectorUnitary : Matrix n n ℂ) * Matrix.single i i (1 : ℂ) *
        (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) =
      ∑ i : n, (hM.eigenvalues i : ℂ) • Matrix.single i i (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro i _ hia; simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
  conv_lhs => rw [hspec]
  change U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ = _
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Every quantum channel `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ` is a trace-norm contraction on
Hermitian matrices: `‖Φ(X)‖₁ ≤ ‖X‖₁`. -/
theorem traceNorm_map_le_of_isQuantumChannel
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ} (hΦ : Matrix.IsQuantumChannel Φ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (Φ X).traceNorm ≤ X.traceNorm := by
  classical
  let U := hX.eigenvectorUnitary
  let ω : n → Matrix n n ℂ := fun i ↦
    (U : Matrix n n ℂ) * Matrix.single i i (1 : ℂ) * (U : Matrix n n ℂ)ᴴ
  have hω_dens (i : n) : (ω i).IsDensityMatrix := isDensityMatrix_unitary_conj_single U i
  have hΦX : Φ X = ∑ i : n, (hX.eigenvalues i : ℂ) • Φ (ω i) := by
    conv_lhs => rw [isHermitian_eq_sum_eigenvalues_smul_unitary_conj hX]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul Φ (hX.eigenvalues i : ℂ) (ω i)
  rw [hΦX]
  calc (∑ i : n, (hX.eigenvalues i : ℂ) • Φ (ω i)).traceNorm
      ≤ ∑ i : n, ((hX.eigenvalues i : ℂ) • Φ (ω i)).traceNorm :=
        traceNorm_sum_le Finset.univ _
    _ = ∑ i : n, |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          traceNorm_of_isDensityMatrix (hΦ.isDensityMatrix (hω_dens i)), mul_one]
    _ = X.traceNorm := hX.traceNorm_eq_sum_abs_eigenvalues.symm

/-- **Lemma 5 for Hermitian matrices**: for any quantum channel `Φ` and any
Hermitian matrices `ρ, σ : Matrix n n ℂ`, `D_tr(Φ(ρ), Φ(σ)) ≤ D_tr(ρ, σ)`. -/
theorem traceDist_map_le_of_isQuantumChannel_isHermitian [DecidableEq n] [DecidableEq k]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ} (hΦ : Matrix.IsQuantumChannel Φ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Matrix.traceDist (Φ ρ) (Φ σ) ≤ Matrix.traceDist ρ σ := by
  rw [traceDist_eq_half_traceNorm, traceDist_eq_half_traceNorm, ← map_sub Φ ρ σ]
  exact mul_le_mul_of_nonneg_left (traceNorm_map_le_of_isQuantumChannel hΦ (hρ.sub hσ))
    (by norm_num)

/-- **Lemma 5 (`\label{contracts}`, `conference_101719.tex:173-179`)**: for any quantum channel `Φ`
and any density matrices `ρ, σ : Matrix n n ℂ`, `D_tr(Φ(ρ), Φ(σ)) ≤ D_tr(ρ, σ)`. -/
theorem traceDist_map_le_of_isQuantumChannel [DecidableEq n] [DecidableEq k]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ} (hΦ : Matrix.IsQuantumChannel Φ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.traceDist (Φ ρ) (Φ σ) ≤ Matrix.traceDist ρ σ := by
  have h1 := hΦ.hockeyStickDiv_le 1 hρ.isHermitian hσ.isHermitian
  rw [Matrix.hockeyStickDiv_def, Matrix.hockeyStickDiv_def, RCLike.ofReal_one, one_smul, one_smul,
    Matrix.posPartTrace_sub_eq_traceDist (hΦ.isHermitian hρ.isHermitian)
      (hΦ.isHermitian hσ.isHermitian)
      (by rw [(hΦ.isDensityMatrix hρ).re_trace, (hΦ.isDensityMatrix hσ).re_trace]),
    Matrix.posPartTrace_sub_eq_traceDist hρ.isHermitian hσ.isHermitian
      (by rw [hρ.re_trace, hσ.re_trace])] at h1
  exact h1

/-- Iterating a quantum channel `Φ` `m` times is contractive with respect to `Matrix.traceDist` on
Hermitian matrices. -/
theorem traceDist_iterate_map_le_of_isQuantumChannel [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsQuantumChannel Φ) (m : ℕ)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Matrix.traceDist ((⇑Φ)^[m] ρ) ((⇑Φ)^[m] σ) ≤ Matrix.traceDist ρ σ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : ∃ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
        Matrix.IsQuantumChannel Ψ ∧ ∀ X, (⇑Φ)^[m + 1] X = Ψ X := by
      clear ih hρ hσ ρ σ
      induction m with
      | zero => exact ⟨Φ, hΦ, fun _ ↦ rfl⟩
      | succ m ihm =>
        rcases ihm with ⟨Ψ, hΨ, hΨeq⟩
        refine ⟨Φ.comp Ψ, hΦ.comp hΨ, fun X ↦ ?_⟩
        rw [Function.iterate_succ_apply', hΨeq X, LinearMap.comp_apply]
    rcases hpow with ⟨Ψ, hΨ, hΨeq⟩
    rw [hΨeq ρ, hΨeq σ]
    exact traceDist_map_le_of_isQuantumChannel_isHermitian hΨ hρ hσ

end ChannelContractivity

/-! ### 3. Lemma 6: Hölder inequality for Schatten norms -/

section SchattenHolder

variable {𝕜 m l n : Type*} [RCLike 𝕜] [Fintype m] [Fintype l] [Fintype n]

/-- The extended matrix Schatten `p`-norm `‖X‖_p` for `p : ℝ≥0∞`, defined as `‖X‖` (the maximum
singular value `s₀(X)`) when `p = ∞` and `Matrix.schattenNorm p.toReal X = (∑ᵢ sᵢ(X)^p)^(1/p)` when
`p < ∞`. -/
def matrixSchatten [DecidableEq n] (p : ℝ≥0∞) (A : Matrix m n 𝕜) : ℝ :=
  if p = ⊤ then ‖A‖ else Matrix.schattenNorm p.toReal A

/-- Definitional unfolding of `matrixSchatten`. -/
theorem matrixSchatten_def [DecidableEq n] (p : ℝ≥0∞) (A : Matrix m n 𝕜) :
    matrixSchatten p A = if p = ⊤ then ‖A‖ else Matrix.schattenNorm p.toReal A := by rfl

/-- At `p = ∞`, `matrixSchatten ⊤ A` is the Euclidean operator norm `‖A‖`. -/
@[simp, grind =]
theorem matrixSchatten_top [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixSchatten ⊤ A = ‖A‖ := by simp [matrixSchatten]

/-- At `p = ∞`, `matrixSchatten ⊤ A` equals the maximum singular value
`A.toEuclideanLin.singularValues 0`. -/
theorem matrixSchatten_top_eq_singularValues_zero [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixSchatten ⊤ A = A.toEuclideanLin.singularValues 0 := by
  rw [matrixSchatten_top, Matrix.l2_opNorm_def]
  exact (toEuclideanLin A).norm_toContinuousLinearMap_eq_singularValues_zero

/-- For finite `p ≠ ∞`, `matrixSchatten p A` equals `Matrix.schattenNorm p.toReal A`. -/
theorem matrixSchatten_of_ne_top [DecidableEq n] {p : ℝ≥0∞} (hp : p ≠ ⊤) (A : Matrix m n 𝕜) :
    matrixSchatten p A = Matrix.schattenNorm p.toReal A := by simp [matrixSchatten, hp]

/-- For finite `p ≠ ∞` on a square matrix `A : Matrix n n 𝕜`, `matrixSchatten p A` is given by the
trace-power formula `(re tr(|A|^p))^(1/p) = (re tr((A^* A)^(p/2)))^(1/p)`. -/
theorem matrixSchatten_eq_re_trace_rpow [DecidableEq n] {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (A : Matrix n n 𝕜) :
    matrixSchatten p A = (RCLike.re (((CFC.abs A) ^ p.toReal).trace)) ^ (1 / p.toReal) := by
  rw [matrixSchatten_of_ne_top hp, Matrix.schattenNorm_eq_re_trace_rpow]

/-- At `p = 1`, `matrixSchatten 1 A` equals the matrix trace norm `A.traceNorm`. -/
@[simp, grind =]
theorem matrixSchatten_one [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixSchatten 1 A = A.traceNorm := by
  rw [matrixSchatten_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one,
    schattenNorm_one_eq_traceNorm]

/-- Nonnegativity of `matrixSchatten p A`. -/
theorem matrixSchatten_nonneg [DecidableEq n] (p : ℝ≥0∞) (A : Matrix m n 𝕜) :
    0 ≤ matrixSchatten p A := by
  by_cases hp : p = ⊤
  · subst hp; exact norm_nonneg A
  · rw [matrixSchatten_of_ne_top hp]; exact Matrix.schattenNorm_nonneg _ _

/-- Monotonicity of `matrixSchatten p A` in the exponent `p ∈ (0, ∞]`: for `p ≠ 0` and `p ≤ q`,
`matrixSchatten q A ≤ matrixSchatten p A`. -/
theorem matrixSchatten_anti_left [DecidableEq n] {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q)
    (A : Matrix m n 𝕜) : matrixSchatten q A ≤ matrixSchatten p A := by
  by_cases hq : q = ⊤
  · subst hq
    by_cases hp_top : p = ⊤
    · subst hp_top; exact le_rfl
    · rw [matrixSchatten_top, matrixSchatten_of_ne_top hp_top]
      exact Matrix.l2_opNorm_le_schattenNorm (ENNReal.toReal_pos hp hp_top) A
  · have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
    rw [matrixSchatten_of_ne_top hq, matrixSchatten_of_ne_top hp_top]
    exact Matrix.schattenNorm_anti_left (ENNReal.toReal_pos hp hp_top)
      (ENNReal.toReal_mono hq hpq) A

/-- **Lemma 6 (`\label{schatten}`, Hölder inequality for Schatten norms,
`conference_101719.tex:182-205`)**: for any conformable matrices `A : Matrix m l 𝕜` and
`B : Matrix l n 𝕜` (`𝕜 = ℝ` or `ℂ`) and exponents `1 ≤ p, q, r ≤ ∞` satisfying
`1 / r ≤ 1 / p + 1 / q`, `‖A * B‖_r ≤ ‖A‖_p * ‖B‖_q`. -/
theorem matrixSchatten_mul_le [DecidableEq l] [DecidableEq n] {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : r⁻¹ ≤ p⁻¹ + q⁻¹)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    matrixSchatten r (A * B) ≤ matrixSchatten p A * matrixSchatten q B := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases hp_top : p = ⊤
  · subst hp_top
    by_cases hq_top : q = ⊤
    · subst hq_top
      have hr_top : r = ⊤ := by simpa using hpqr
      subst hr_top
      simpa only [matrixSchatten_top] using Matrix.l2_opNorm_mul A B
    · have hqr : q ≤ r := by
        rw [← ENNReal.inv_le_inv]
        simpa using hpqr
      calc matrixSchatten r (A * B)
          ≤ matrixSchatten q (A * B) := matrixSchatten_anti_left hq0 hqr (A * B)
        _ = Matrix.schattenNorm q.toReal (A * B) := matrixSchatten_of_ne_top hq_top (A * B)
        _ ≤ ‖A‖ * Matrix.schattenNorm q.toReal B :=
            Matrix.schattenNorm_mul_le_l2_opNorm_mul (ENNReal.toReal_pos hq0 hq_top) A B
        _ = matrixSchatten ⊤ A * matrixSchatten q B := by
            rw [matrixSchatten_top, matrixSchatten_of_ne_top hq_top]
  · by_cases hq_top : q = ⊤
    · subst hq_top
      have hpr : p ≤ r := by
        rw [← ENNReal.inv_le_inv]
        simpa using hpqr
      calc matrixSchatten r (A * B)
          ≤ matrixSchatten p (A * B) := matrixSchatten_anti_left hp0 hpr (A * B)
        _ = Matrix.schattenNorm p.toReal (A * B) := matrixSchatten_of_ne_top hp_top (A * B)
        _ ≤ Matrix.schattenNorm p.toReal A * ‖B‖ :=
            Matrix.schattenNorm_mul_le_mul_l2_opNorm (ENNReal.toReal_pos hp0 hp_top) A B
        _ = matrixSchatten p A * matrixSchatten ⊤ B := by
            rw [matrixSchatten_of_ne_top hp_top, matrixSchatten_top]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      let r₀ : ℝ := (1 / p.toReal + 1 / q.toReal)⁻¹
      have hr₀_pos : 0 < r₀ :=
        inv_pos.mpr (add_pos (one_div_pos.mpr hp_pos) (one_div_pos.mpr hq_pos))
      have hr₀_eq : 1 / r₀ = 1 / p.toReal + 1 / q.toReal := by simp [r₀]
      rw [matrixSchatten_of_ne_top hp_top, matrixSchatten_of_ne_top hq_top]
      refine le_trans ?_ (Matrix.schattenNorm_mul_le hp_pos hq_pos hr₀_pos hr₀_eq A B)
      by_cases hr_top : r = ⊤
      · subst hr_top
        rw [matrixSchatten_top]
        exact Matrix.l2_opNorm_le_schattenNorm hr₀_pos (A * B)
      · rw [matrixSchatten_of_ne_top hr_top]
        have hp_inv_ne_top : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
        have hq_inv_ne_top : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
        have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp_inv_ne_top, hq_inv_ne_top⟩)
          hpqr
        rw [ENNReal.toReal_add hp_inv_ne_top hq_inv_ne_top, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_inv] at htoReal
        have hr₀_le : r₀ ≤ r.toReal := by
          rw [← one_div_le_one_div (ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr_top)
            hr₀_pos, hr₀_eq]
          simpa only [one_div] using htoReal
        exact Matrix.schattenNorm_anti_left hr₀_pos hr₀_le (A * B)

/-- Left operator-norm ideal specialization of Lemma 6 (`p = ∞, q = 1, r = 1`,
`conference_101719.tex:203`): `‖A * B‖₁ ≤ ‖A‖_∞ * ‖B‖₁`. -/
theorem traceNorm_mul_le_opNorm_mul_traceNorm [DecidableEq l]
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    (A * B).traceNorm ≤ ‖A‖ * B.traceNorm := by
  classical
  have h := matrixSchatten_mul_le (p := ⊤) (q := 1) (r := 1)
    le_top le_rfl le_rfl (by simp) A B
  simpa only [matrixSchatten_one, matrixSchatten_top] using h

/-- Right operator-norm ideal specialization of Lemma 6 (`p = 1, q = ∞, r = 1`):
`‖A * B‖₁ ≤ ‖A‖₁ * ‖B‖_∞`. -/
theorem traceNorm_mul_le_traceNorm_mul_opNorm [DecidableEq n]
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    (A * B).traceNorm ≤ A.traceNorm * ‖B‖ := by
  classical
  have h := matrixSchatten_mul_le (p := 1) (q := ⊤) (r := 1)
    le_rfl le_top le_rfl (by simp) A B
  simpa only [matrixSchatten_one, matrixSchatten_top] using h

/-- Two-sided trace-norm product bound used in the proof of Lemma 7 (`conference_101719.tex:235`):
`‖X * Y * Z‖₁ ≤ ‖X‖_∞ * ‖Y‖₁ * ‖Z‖_∞`. -/
theorem traceNorm_mul_mul_le {k : Type*} [Fintype k] [DecidableEq l]
    [DecidableEq k] (X : Matrix m l 𝕜) (Y : Matrix l n 𝕜) (Z : Matrix n k 𝕜) :
    (X * Y * Z).traceNorm ≤ ‖X‖ * Y.traceNorm * ‖Z‖ := by
  calc (X * Y * Z).traceNorm
      ≤ (X * Y).traceNorm * ‖Z‖ := traceNorm_mul_le_traceNorm_mul_opNorm (X * Y) Z
    _ ≤ (‖X‖ * Y.traceNorm) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (traceNorm_mul_le_opNorm_mul_traceNorm X Y) (norm_nonneg Z)

end SchattenHolder

/-! ### 4. Lemma 7: Perturbation bound for a `3 × 3` real matrix near `I` -/

section PerturbationBound

/-- Equation (2) (`\label{boxed}`, `conference_101719.tex:245`): for any square complex matrix `B`
and any matrix `ρ` with `‖ρ‖₁ ≤ 1` (in particular any density matrix `ρ`, where `‖ρ‖₁ = tr ρ = 1`),
`‖B ρ B^* - ρ‖₁ ≤ ‖B - 1‖_∞ (‖B‖_∞ + 1)`. -/
theorem traceNorm_conj_sub_le_opNorm_mul {n : Type*} [Fintype n] [DecidableEq n]
    (B ρ : Matrix n n ℂ) (hρ : ρ.traceNorm ≤ 1) :
    (B * ρ * Bᴴ - ρ).traceNorm ≤ ‖B - 1‖ * (‖B‖ + 1) := by
  have hdecomp : B * ρ * Bᴴ - ρ = (B - 1) * ρ * Bᴴ + ρ * (Bᴴ - 1) := by
    noncomm_ring
  have hB1 : ‖Bᴴ - 1‖ = ‖B - 1‖ := by
    have hconj : Bᴴ - 1 = (B - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one]
    rw [hconj, Matrix.l2_opNorm_conjTranspose]
  have hB_adj : ‖Bᴴ‖ = ‖B‖ := Matrix.l2_opNorm_conjTranspose B
  calc (B * ρ * Bᴴ - ρ).traceNorm
      = ((B - 1) * ρ * Bᴴ + ρ * (Bᴴ - 1)).traceNorm := by rw [hdecomp]
    _ ≤ ((B - 1) * ρ * Bᴴ).traceNorm + (ρ * (Bᴴ - 1)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ ‖B - 1‖ * ρ.traceNorm * ‖Bᴴ‖ + ρ.traceNorm * ‖Bᴴ - 1‖ :=
        add_le_add (traceNorm_mul_mul_le (B - 1) ρ Bᴴ)
          (traceNorm_mul_le_traceNorm_mul_opNorm ρ (Bᴴ - 1))
    _ = ρ.traceNorm * (‖B - 1‖ * (‖B‖ + 1)) := by
        rw [hB_adj, hB1]
        ring
    _ ≤ 1 * (‖B - 1‖ * (‖B‖ + 1)) :=
        mul_le_mul_of_nonneg_right hρ (mul_nonneg (norm_nonneg _) (by positivity))
    _ = ‖B - 1‖ * (‖B‖ + 1) := one_mul _

/-- For any `3 × 3` complex matrix `M` whose entries satisfy `‖M i j‖ ≤ ε`, the Euclidean operator
norm `‖M‖_∞` and Schatten `2`-norm (Frobenius norm) `‖M‖_2` satisfy `‖M‖_∞ ≤ ‖M‖_2 ≤ 3 ε`
(`conference_101719.tex:250`). -/
theorem l2_opNorm_fin_three_le_frobenius_le_three_mul (M : Matrix (Fin 3) (Fin 3) ℂ) {ε : ℝ}
    (hM : ∀ i j : Fin 3, ‖M i j‖ ≤ ε) :
    ‖M‖ ≤ Matrix.schattenNorm 2 M ∧ Matrix.schattenNorm 2 M ≤ 3 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg (M 0 0)).trans (hM 0 0)
  refine ⟨Matrix.l2_opNorm_le_schattenNorm (by norm_num : (0 : ℝ) < 2) M, ?_⟩
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 M) (by positivity)).mp ?_
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.trace, map_sum]
  have hrow (j : Fin 3) :
      RCLike.re ((Mᴴ * M) j j) ≤ 3 * ε ^ 2 := by
    rw [Matrix.mul_apply, map_sum]
    calc ∑ i : Fin 3, RCLike.re ((Mᴴ) j i * M i j)
        ≤ ∑ _i : Fin 3, ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.mul_conj,
            ← RCLike.ofReal_pow, RCLike.ofReal_re]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      _ = 3 * ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ∑ j : Fin 3, RCLike.re (Matrix.diag (Mᴴ * M) j)
      ≤ ∑ _j : Fin 3, (3 * ε ^ 2) := Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (3 * ε) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lemma 7 (`\label{chat}`, `conference_101719.tex:209-272`)**: Let `B` be a `3 × 3` real matrix
and `Φ(ρ) = B ρ Bᵀ` (`Matrix.unitaryChannel (B.map Complex.ofReal)`). If every entry of `B - I` has
absolute value at most `ε ≤ 2 / 9`, then for any qutrit density matrix `ρ`,
`D_tr(ρ, Φ(ρ)) ≤ 4 ε`. -/
theorem traceDist_unitaryChannel_real_le_four_mul {B : Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ}
    (hE : ∀ i j : Fin 3, |(B - 1) i j| ≤ ε) (hε : ε ≤ 2 / 9)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist ρ (Matrix.unitaryChannel (B.map Complex.ofReal) ρ) ≤ 4 * ε := by
  have hε_nonneg : 0 ≤ ε := (abs_nonneg ((B - 1) 0 0)).trans (hE 0 0)
  let Bc : Matrix (Fin 3) (Fin 3) ℂ := B.map Complex.ofReal
  have hBc_sub_entry : ∀ i j : Fin 3, ‖(Bc - 1) i j‖ ≤ ε := by
    intro i j
    have hij : (Bc - 1) i j = ((B - 1) i j : ℂ) := by
      fin_cases i <;> fin_cases j <;> simp [Bc]
    rw [hij, Complex.norm_real, Real.norm_eq_abs]
    exact hE i j
  have hBc_sub : ‖Bc - 1‖ ≤ 3 * ε :=
    (l2_opNorm_fin_three_le_frobenius_le_three_mul (Bc - 1) hBc_sub_entry).1.trans
      (l2_opNorm_fin_three_le_frobenius_le_three_mul (Bc - 1) hBc_sub_entry).2
  have h1_norm : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hBc_norm : ‖Bc‖ ≤ 1 + 3 * ε := by
    calc ‖Bc‖ = ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) + (Bc - 1)‖ := by
          congr 1; abel
      _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ + ‖Bc - 1‖ := norm_add_le _ _
      _ ≤ 1 + 3 * ε := add_le_add h1_norm hBc_sub
  have hρ_tn : ρ.traceNorm ≤ 1 := (traceNorm_of_isDensityMatrix hρ).le
  have hboxed := traceNorm_conj_sub_le_opNorm_mul Bc ρ hρ_tn
  rw [Matrix.traceDist_comm, traceDist_eq_half_traceNorm, Matrix.unitaryChannel_apply]
  have hquad : (1 / 2 : ℝ) * (Bc * ρ * Bcᴴ - ρ).traceNorm ≤ 3 * ε + (9 / 2 : ℝ) * ε ^ 2 := by
    calc (1 / 2 : ℝ) * (Bc * ρ * Bcᴴ - ρ).traceNorm
        ≤ (1 / 2 : ℝ) * (‖Bc - 1‖ * (‖Bc‖ + 1)) :=
          mul_le_mul_of_nonneg_left hboxed (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((3 * ε) * ((1 + 3 * ε) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hBc_sub (add_le_add_left hBc_norm 1)
            (by positivity) (by positivity)
      _ = 3 * ε + (9 / 2 : ℝ) * ε ^ 2 := by ring
  have hlin : 3 * ε + (9 / 2 : ℝ) * ε ^ 2 ≤ 4 * ε := by
    nlinarith
  exact hquad.trans hlin

end PerturbationBound

/-! ### 5. Lemma 8: Entrywise bound for `B = B_n` -/

section RotationEntryBound

/-- Elementary trigonometric bound `|cos θ - 1| ≤ |θ|` used in Lemma 8
(`conference_101719.tex:284`). -/
theorem abs_cos_sub_one_le (θ : ℝ) : |Real.cos θ - 1| ≤ |θ| := by
  have hhalf : Real.cos θ - 1 = -(2 * Real.sin (θ / 2) ^ 2) := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    have h2 := Real.cos_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin_le_one : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
  have hsin_le_abs : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    simpa [abs_div] using (@Real.abs_sin_le_abs (θ / 2))
  rw [hhalf, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  calc 2 * (|Real.sin (θ / 2)| * |Real.sin (θ / 2)|)
      ≤ 2 * (1 * (|θ| / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hsin_le_one hsin_le_abs (abs_nonneg _) zero_le_one
    _ = |θ| := by ring

/-- **Lemma 8 (`conference_101719.tex:275-285`)** for general angle `θ`: every entry of
`realRotMatrixB θ - 1` is bounded in absolute value by `|θ|`. -/
theorem abs_realRotMatrixB_sub_one_le (θ : ℝ) (i j : Fin 3) :
    |(realRotMatrixB θ - 1) i j| ≤ |θ| := by
  fin_cases i <;> fin_cases j <;>
    simp [realRotMatrixB_apply, abs_cos_sub_one_le, Real.abs_sin_le_abs]

/-- **Lemma 8 (`conference_101719.tex:275-285`)** for `B = B_n`: every entry of
`realMatrixBn n - 1` is bounded in absolute value by `|thetaN n|`. -/
theorem abs_realMatrixBn_sub_one_le (n : ℕ) (i j : Fin 3) :
    |(realMatrixBn n - 1) i j| ≤ |thetaN n| := by
  rw [realMatrixBn_def]
  exact abs_realRotMatrixB_sub_one_le (thetaN n) i j

/-- Combining Lemma 7 and Lemma 8 for `channelB θ`: when `|θ| ≤ 2 / 9` and `ρ` is a qutrit density
matrix, `D_tr(channelB θ ρ, ρ) ≤ 4 |θ|`. -/
theorem traceDist_channelB_le_four_mul_abs {θ : ℝ} (hθ : |θ| ≤ 2 / 9)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist (channelB θ ρ) ρ ≤ 4 * |θ| := by
  rw [Matrix.traceDist_comm, channelB_def, rotMatrixB_def]
  exact traceDist_unitaryChannel_real_le_four_mul (abs_realRotMatrixB_sub_one_le θ) hθ hρ

/-- Combining Lemma 7 and Lemma 8 for `channelBn n`: when `|thetaN n| ≤ 2 / 9` and `ρ` is a qutrit
density matrix, `D_tr(channelBn n ρ, ρ) ≤ 4 |thetaN n|`. -/
theorem traceDist_channelBn_le_four_mul {n : ℕ} (hθ : |thetaN n| ≤ 2 / 9)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist (channelBn n ρ) ρ ≤ 4 * |thetaN n| := by
  rw [channelBn_def]
  exact traceDist_channelB_le_four_mul_abs hθ hρ

end RotationEntryBound

end Papers.arxiv_2603_00861
