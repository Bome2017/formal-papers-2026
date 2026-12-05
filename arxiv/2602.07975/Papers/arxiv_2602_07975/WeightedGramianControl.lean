module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2602_07975.Defs

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Block-Diagonal Pencils, Spectral Abscissa, and Weighted Gramian Stabilization

This module develops the block-diagonal Kronecker calculus, spectral-abscissa bounds, and
weighted controllability Gramian feedback stabilization theory for leader-following consensus over
jointly connected switching networks under standard Lean axioms:

1. **Kronecker and block-diagonal matrices (`blockDiagMatrix`)**: block-diagonal identity for
   $I_k \otimes A - \mathrm{diag}(\lambda) \otimes B$, transpose, matrix exponential, blockwise
   $\ell^2$-operator norm bounds, and Kronecker-exponential left products.
2. **Spectral abscissa (`Matrix.spectralAbscissa`)**: equivalence between
   $\lambda_{\max}(A) < \lambda^*$ and Hurwitz stability of $A - \lambda^* I_n$
   (`isHurwitzStable_sub_smul_of_spectralAbscissa_lt`), and exponential growth
   $\|\mathrm{e}^{t A}\| \le C_1 \mathrm{e}^{\lambda^* t}$
   (`exists_exp_norm_le_of_spectralAbscissa_lt`).
3. **Weighted Gramian (`weightedGramian`) and feedback gain (`feedbackGain`)**: integral
   representation, symmetry, positive definiteness, invertibility, Loewner sandwich bounds,
   continuous Lyapunov identity, and closed-loop stabilization $\|\mathrm{e}^{t(A - \lambda BK)}\|
   \le \sqrt{\lambda_{\max}/\lambda_{\min}} \mathrm{e}^{\alpha t^*/2} \mathrm{e}^{-\alpha t}$ with
   $\sqrt{\lambda_{\max}/\lambda_{\min}} \mathrm{e}^{\alpha t^*/2} \ge 1$.

## Main declarations (`Papers.arxiv_2602_07975`)

- `blockDiagMatrix`, `blockDiagMatrix_def`, `blockDiagMatrix_apply`, `blockDiagMatrix_transpose`,
  `blockDiagMatrix_eq_kronecker`, `exp_blockDiagMatrix`, `l2_opNorm_blockDiagMatrix_le`,
  `kronecker_exp_leftProd`.
- `isHurwitzStable_sub_smul_of_spectralAbscissa_lt`, `exists_exp_norm_le_of_spectralAbscissa_lt`.
- `weightedGramian`, `weightedGramian_def`, `weightedGramian_eq_integral`,
  `isSymm_weightedGramian`, `isControllable_smul_left`, `posDef_weightedGramian`,
  `isUnit_weightedGramian`, `weightedGramian_sandwich`, `feedbackGain`, `feedbackGain_def`,
  `mul_weightedGramian_add_mul_transpose`, `exists_pos_forall_mul_dotProduct_le`,
  `le_eigenvalues₀_zero_dotProduct_mulVec`, `exp_closedLoop_norm_le_of_quad_bounds`,
  `exp_closedLoop_norm_le`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`): Section I & III; Section IV-A; Section IV-B;
  Section IV-C; Section V.

## Formalization notes

See `Papers/arxiv_2602_07975/PolynomialGramianBound.lean`.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Kronecker Product and Block-Diagonal Matrix Calculus -/

section BlockDiagKronecker

/-- Block-diagonal matrix on `Fin k × Fin n` with diagonal blocks `D r`. -/
def blockDiagMatrix {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun (r₁, i₁) (r₂, i₂) ↦ if r₁ = r₂ then D r₁ i₁ i₂ else 0

/-- Definitional expansion of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    blockDiagMatrix D =
      Matrix.of fun (r₁, i₁) (r₂, i₂) ↦ if r₁ = r₂ then D r₁ i₁ i₂ else 0 := by rfl

/-- Entrywise evaluation of `blockDiagMatrix`. -/
@[simp, grind =] theorem blockDiagMatrix_apply {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin k × Fin n) :
    blockDiagMatrix D p q = if p.1 = q.1 then D p.1 p.2 q.2 else 0 := by rfl

/-- Transpose of a block-diagonal matrix acts blockwise on each diagonal block. -/
theorem blockDiagMatrix_transpose {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (blockDiagMatrix D)ᵀ = blockDiagMatrix fun r ↦ (D r)ᵀ := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; by_cases hr : r₁ = r₂
  · subst hr; simp
  · simp [hr, Ne.symm hr]

/-- Kronecker-pencil identity for `1 ⊗ₖ A - Matrix.diagonal lam ⊗ₖ B`. -/
theorem blockDiagMatrix_eq_kronecker {k n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin k → ℝ) :
    (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ A - Matrix.diagonal lam ⊗ₖ B =
      blockDiagMatrix fun r ↦ A - lam r • B := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; by_cases hr : r₁ = r₂ <;> simp [hr]

private lemma blockDiagMatrix_one {k n : ℕ} :
    (1 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ) = blockDiagMatrix fun _ ↦ 1 := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hi : i₁ = i₂ <;>
    simp [Matrix.one_apply, Prod.ext_iff, hr, hi]

private lemma blockDiagMatrix_mul {k n : ℕ} (D₁ D₂ : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    blockDiagMatrix D₁ * blockDiagMatrix D₂ = blockDiagMatrix fun r ↦ D₁ r * D₂ r := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  simp only [Matrix.mul_apply, blockDiagMatrix_apply, ← Finset.univ_product_univ,
    Finset.sum_product]
  by_cases hr : r₁ = r₂
  · subst hr; rw [Finset.sum_eq_single r₁]
    · simp
    · intro r _ hne; simp [hne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : r₁ = r <;> [ (subst h1; simp [hr]); simp [h1] ]

private lemma blockDiagMatrix_pow {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    blockDiagMatrix D ^ m = blockDiagMatrix fun r ↦ D r ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using blockDiagMatrix_one
  | succ m ih => rw [pow_succ, ih, blockDiagMatrix_mul]; rfl

private lemma blockDiagMatrix_smul {k n : ℕ} (c : ℝ) (D : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    c • blockDiagMatrix D = blockDiagMatrix fun r ↦ c • D r := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; by_cases hr : r₁ = r₂ <;> simp [hr]

private lemma blockDiagMatrix_add {k n : ℕ} (D₁ D₂ : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    blockDiagMatrix D₁ + blockDiagMatrix D₂ = blockDiagMatrix fun r ↦ D₁ r + D₂ r := by
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩; by_cases hr : r₁ = r₂ <;> simp [hr]

/-- Matrix exponential commutes with forming block-diagonal matrices. -/
theorem exp_blockDiagMatrix {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (blockDiagMatrix D) = blockDiagMatrix fun r ↦ NormedSpace.exp (D r) := by
  let : NormedAlgebra ℚ (Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let φ : (Fin k → Matrix (Fin n) (Fin n) ℝ) →L[ℝ] Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := blockDiagMatrix, map_add' := fun D₁ D₂ ↦ (blockDiagMatrix_add D₁ D₂).symm
        map_smul' := fun c D ↦ (blockDiagMatrix_smul c D).symm }
  have hpi : HasSum (fun m : ℕ ↦ fun r : Fin k ↦ (m.factorial : ℝ)⁻¹ • D r ^ m)
      (fun r : Fin k ↦ NormedSpace.exp (D r)) := Pi.hasSum.mpr fun r ↦ by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (D r)).congr
      fun m ↦ NormedSpace.expSeries_apply_eq (D r) m).hasSum
  have hmap : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • blockDiagMatrix D ^ m)
      (blockDiagMatrix fun r ↦ NormedSpace.exp (D r)) := (φ.hasSum hpi).congr_fun fun m ↦ by
    change (m.factorial : ℝ)⁻¹ • blockDiagMatrix D ^ m =
      blockDiagMatrix fun r ↦ (m.factorial : ℝ)⁻¹ • D r ^ m
    rw [← blockDiagMatrix_smul, ← blockDiagMatrix_pow]
  have hexp : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • blockDiagMatrix D ^ m)
      (NormedSpace.exp (blockDiagMatrix D)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (blockDiagMatrix D)).congr
      fun m ↦ NormedSpace.expSeries_apply_eq (blockDiagMatrix D) m).hasSum
  exact hexp.unique hmap

/-- Blockwise $\ell^2$-operator norm bound for `blockDiagMatrix`. -/
theorem l2_opNorm_blockDiagMatrix_le {k n : ℕ} (D : Fin k → Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ r : Fin k, ‖D r‖ ≤ C) : ‖blockDiagMatrix D‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  let zr : Fin k → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (r, i)
  have hslice (r : Fin k) (i : Fin n) :
      ((Matrix.toEuclideanLin (blockDiagMatrix D)) z).ofLp (r, i) =
        ((D r).toEuclideanLin (zr r)).ofLp i := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockDiagMatrix_apply,
      ← Finset.univ_product_univ, Finset.sum_product, zr, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne; simp [hne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hnorm_slice (r : Fin k) :
      ∑ i : Fin n, ‖((Matrix.toEuclideanLin (blockDiagMatrix D)) z).ofLp (r, i)‖ ^ 2 =
        ‖(D r).toEuclideanLin (zr r)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hslice r i]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  change ∑ r : Fin k, ∑ i : Fin n,
      ‖((Matrix.toEuclideanLin (blockDiagMatrix D)) z).ofLp (r, i)‖ ^ 2 ≤ (C * ‖z‖) ^ 2
  rw [Finset.sum_congr rfl fun r _ ↦ hnorm_slice r]
  calc ∑ r : Fin k, ‖(D r).toEuclideanLin (zr r)‖ ^ 2
      ≤ ∑ r : Fin k, (‖D r‖ * ‖zr r‖) ^ 2 := Finset.sum_le_sum fun r _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((D r).l2_opNorm_mulVec (zr r)) 2
    _ ≤ ∑ r : Fin k, (C * ‖zr r‖) ^ 2 := Finset.sum_le_sum fun r _ ↦
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hD r) (norm_nonneg _)) 2
    _ = (C * ‖z‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
        simp_rw [mul_pow, ← Finset.mul_sum]; simp_rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma exp_smul_add_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

/-- Left product of Kronecker-exponential matrices factors across the summed durations. -/
theorem kronecker_exp_leftProd {N n : ℕ} (P : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℕ → ℝ) (a b : ℕ) :
    leftProd (fun r ↦ P r ⊗ₖ NormedSpace.exp (τ r • A)) a b =
      leftProd P a b ⊗ₖ NormedSpace.exp ((∑ r ∈ Finset.Ico a b, τ r) • A) := by
  by_cases hab : b ≤ a
  · rw [leftProd_of_le _ hab, leftProd_of_le _ hab, Finset.Ico_eq_empty_of_le hab,
      Finset.sum_empty, zero_smul, NormedSpace.exp_zero, Matrix.one_kronecker_one]
  · push Not at hab; have hle : a + 1 ≤ b := hab; clear hab
    induction b, hle using Nat.le_induction with
    | base => simp [leftProd_succ_right _ le_rfl]
    | succ k hk ih =>
      have hak : a ≤ k := by omega
      rw [leftProd_succ_right _ hak, ih, ← Matrix.mul_kronecker_mul, ← leftProd_succ_right P hak,
        ← exp_smul_add_matrix, Finset.sum_Ico_succ_top hak, add_comm (τ k)]

end BlockDiagKronecker

/-! ### 2. Spectral Abscissa Shift and Exponential Growth Bound -/

section SpectralAbscissa

/-- Shifting $A$ by $-\lambda^* I$ with `A.spectralAbscissa < lamStar` gives a Hurwitz matrix
(`0 < n`). -/
theorem isHurwitzStable_sub_smul_of_spectralAbscissa_lt {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {lamStar : ℝ} (h : A.spectralAbscissa < lamStar) :
    (A - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHurwitzStable := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hshift : (A + (-lamStar) • (1 : Matrix (Fin n) (Fin n) ℝ)).spectralAbscissa =
      A.spectralAbscissa + -lamStar := by
    simpa using Matrix.spectralAbscissa_add_ofReal_smul_one A (-lamStar)
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, sub_eq_add_neg, ← neg_smul, hshift]
  linarith

private lemma exp_smul_one_eq_exp_smul {n : ℕ} (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [show c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun _ ↦ c from by
    ext i j; by_cases hij : i = j <;> simp [hij], Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> [ (subst hij; simp [Real.exp_eq_exp_ℝ]); simp [hij] ]

/-- Exponential operator-norm growth bound for `NormedSpace.exp (t • A)` when
`A.spectralAbscissa < lamStar` (`0 < n`). -/
theorem exists_exp_norm_le_of_spectralAbscissa_lt {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {lamStar : ℝ} (h : A.spectralAbscissa < lamStar) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t) := by
  let B : Matrix (Fin n) (Fin n) ℝ := A - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    (isHurwitzStable_sub_smul_of_spectralAbscissa_lt hn A h).exists_l2_opNorm_exp_smul_le
  refine ⟨max K 1, le_max_right K 1, fun t ht ↦ ?_⟩
  have hsplit : t • A = t • B + (t * lamStar) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [B]; rw [smul_sub, smul_smul, sub_add_cancel]
  have hcomm : Commute (t • B) ((t * lamStar) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ((Commute.one_right B).smul_left t).smul_right (t * lamStar)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq_exp_smul, Matrix.mul_smul,
    Matrix.mul_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hKB : ‖NormedSpace.exp (t • B)‖ ≤ max K 1 :=
    (hdecay t ht).trans (((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith)) hK.le).trans_eq (mul_one K)).trans
      (le_max_left K 1))
  rw [mul_comm t lamStar]
  exact (mul_le_mul_of_nonneg_left hKB (Real.exp_pos _).le).trans_eq (mul_comm _ _)

end SpectralAbscissa

/-! ### 3. Weighted Controllability Gramian, Feedback Gain, and Exponential Stabilization -/

section WeightedGramianControl

/-- Weighted continuous-time controllability Gramian $W_c(\alpha, t^*)$. -/
noncomputable def weightedGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.weightedControllabilityGramian ((1 / 2 : ℝ) • A) B (fun s ↦ Real.exp (-α * s)) 0 tStar

/-- Definitional expansion of `weightedGramian`. -/
theorem weightedGramian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) :
    weightedGramian A B α tStar =
      Matrix.weightedControllabilityGramian ((1 / 2 : ℝ) • A) B
        (fun s ↦ Real.exp (-α * s)) 0 tStar := by rfl

/-- Explicit interval-integral representation of `weightedGramian`. -/
theorem weightedGramian_eq_integral {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) :
    weightedGramian A B α tStar =
      ∫ s in (0 : ℝ)..tStar, Real.exp (-α * s) •
        (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)) * B * Bᵀ *
          NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ)) := by
  rw [weightedGramian_def, Matrix.weightedControllabilityGramian_def]

/-- Symmetry of `weightedGramian`. -/
theorem isSymm_weightedGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) :
    (weightedGramian A B α tStar).IsSymm := by
  rw [weightedGramian_def]; exact Matrix.isSymm_weightedControllabilityGramian _ _ _ _ _

private lemma dotProduct_self_nonneg' {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma continuous_dotProduct_self {m : ℕ} {f : ℝ → Fin m → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ ↦ f s ⬝ᵥ f s := by
  change Continuous fun s : ℝ ↦ ∑ i : Fin m, f s i * f s i; fun_prop

private lemma dotProduct_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (w : Fin m → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_exp_smul_transpose_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)
  refine continuous_pi fun i ↦ ?_
  change Continuous fun s : ℝ ↦
    ∑ j : Fin n, Bᵀ i j * ∑ k : Fin n, NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) j k * x k
  fun_prop

/-- Nonzero scalar rescaling of the state matrix preserves Kalman controllability. -/
theorem isControllable_smul_left {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {c : ℝ} (hc : c ≠ 0) (hctrl : Matrix.IsControllable A B) :
    Matrix.IsControllable (c • A) B := by
  rw [Matrix.isControllable_iff, Matrix.reachableSubmodule_def] at hctrl ⊢
  have hrange (k : ℕ) : LinearMap.range (((c • A) ^ k * B).mulVecLin) =
      LinearMap.range ((A ^ k * B).mulVecLin) := by
    rw [smul_pow, Matrix.smul_mul]
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨c ^ k • v, by simpa only [Matrix.mulVec_smul] using hv⟩,
      fun ⟨v, hv⟩ ↦ ⟨(c ^ k)⁻¹ • v, ?_⟩⟩
    rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero k hc), one_smul, hv]
  simpa only [hrange] using hctrl

/-- Positive definiteness of `weightedGramian` under controllability (`0 ≤ α`, `0 < tStar`). -/
theorem posDef_weightedGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α tStar : ℝ} (hctrl : Matrix.IsControllable A B)
    (_hα : 0 ≤ α) (htStar : 0 < tStar) : (weightedGramian A B α tStar).PosDef := by
  rw [weightedGramian_def]
  exact Matrix.posDef_weightedControllabilityGramian_of_isControllable
    (isControllable_smul_left (by norm_num) hctrl) htStar (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨tStar / 2, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩

/-- Invertibility (`IsUnit`) of `weightedGramian A B α tStar` under controllability. -/
theorem isUnit_weightedGramian {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {α tStar : ℝ} (hctrl : Matrix.IsControllable A B)
    (hα : 0 ≤ α) (htStar : 0 < tStar) : IsUnit (weightedGramian A B α tStar) :=
  (posDef_weightedGramian hctrl hα htStar).isUnit

/-- Quadratic-form sandwich inequality comparing `weightedGramian A B α tStar` and
`weightedGramian A B 0 tStar` for `0 ≤ α` and `0 < tStar`. -/
theorem weightedGramian_sandwich {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {α tStar : ℝ} (hα : 0 ≤ α) (htStar : 0 < tStar)
    (x : Fin n → ℝ) :
    Real.exp (-α * tStar) * (x ⬝ᵥ (weightedGramian A B 0 tStar *ᵥ x)) ≤
      x ⬝ᵥ (weightedGramian A B α tStar *ᵥ x) ∧
    x ⬝ᵥ (weightedGramian A B α tStar *ᵥ x) ≤
      x ⬝ᵥ (weightedGramian A B 0 tStar *ᵥ x) := by
  simp_rw [weightedGramian_def]
  rw [Matrix.dotProduct_weightedControllabilityGramian_mulVec ((1 / 2 : ℝ) • A) B htStar.le
      (S := fun s ↦ Real.exp (-α * s)) (by fun_prop) x,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec ((1 / 2 : ℝ) • A) B htStar.le
      (S := fun s ↦ Real.exp (-(0 : ℝ) * s)) (by fun_prop) x]
  let u : ℝ → Fin m → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x)
  have hu_cont : Continuous u := continuous_exp_smul_transpose_mulVec A B x
  have hg_nn : ∀ s : ℝ, 0 ≤ u s ⬝ᵥ u s := fun s ↦ dotProduct_self_nonneg' (u s)
  have hint_g := (continuous_dotProduct_self hu_cont).intervalIntegrable (μ := volume) 0 tStar
  have hint_ag := ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).mul
    (continuous_dotProduct_self hu_cont)).intervalIntegrable (μ := volume) 0 tStar
  change Real.exp (-α * tStar) *
      (∫ s in (0 : ℝ)..tStar, Real.exp (-(0 : ℝ) * s) * (u s ⬝ᵥ u s)) ≤
      (∫ s in (0 : ℝ)..tStar, Real.exp (-α * s) * (u s ⬝ᵥ u s)) ∧
    (∫ s in (0 : ℝ)..tStar, Real.exp (-α * s) * (u s ⬝ᵥ u s)) ≤
      ∫ s in (0 : ℝ)..tStar, Real.exp (-(0 : ℝ) * s) * (u s ⬝ᵥ u s)
  have h0_eq : (∫ s in (0 : ℝ)..tStar, Real.exp (-(0 : ℝ) * s) * (u s ⬝ᵥ u s)) =
      ∫ s in (0 : ℝ)..tStar, u s ⬝ᵥ u s := intervalIntegral.integral_congr fun s _ ↦ by simp
  rw [h0_eq, ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on htStar.le (hint_g.const_mul _) hint_ag fun s hs ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])) (hg_nn s),
    intervalIntegral.integral_mono_on htStar.le hint_ag hint_g fun s hs ↦
      (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
        (hg_nn s)).trans_eq (one_mul _)⟩

/-- Feedback gain matrix $K = \mu B^\top W_c(\alpha, t^*)^{-1}$. -/
noncomputable def feedbackGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar μ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  μ • (Bᵀ * (weightedGramian A B α tStar)⁻¹)

/-- Definitional expansion of `feedbackGain`. -/
theorem feedbackGain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar μ : ℝ) :
    feedbackGain A B α tStar μ = μ • (Bᵀ * (weightedGramian A B α tStar)⁻¹) := by rfl

private lemma exp_smul_half_shift_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α s : ℝ) :
    NormedSpace.exp (s • (-(1 / 2 : ℝ) • (A + α • (1 : Matrix (Fin n) (Fin n) ℝ)))) =
      Real.exp (-α * s / 2) • NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)) := by
  have hsplit : s • (-(1 / 2 : ℝ) • (A + α • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (-s) • ((1 / 2 : ℝ) • A) + (-α * s / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> [ (simp [hij]; ring); simp [hij] ]
  rw [hsplit, Matrix.exp_add_of_commute _ _ (((Commute.one_right _).smul_left _).smul_right _),
    exp_smul_one_eq_exp_smul, Matrix.mul_smul, Matrix.mul_one]

private lemma exp_smul_half_shift_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α s : ℝ) :
    NormedSpace.exp (s • (-(1 / 2 : ℝ) • (A + α • (1 : Matrix (Fin n) (Fin n) ℝ)))ᵀ) =
      Real.exp (-α * s / 2) • NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) := by
  rw [← Matrix.transpose_smul, Matrix.exp_transpose, exp_smul_half_shift_eq,
    Matrix.transpose_smul, ← Matrix.exp_transpose, Matrix.transpose_smul]

private lemma weightedGramian_eq_continuousControllabilityGramian {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) :
    weightedGramian A B α tStar =
      Matrix.continuousControllabilityGramian
        (-(1 / 2 : ℝ) • (A + α • (1 : Matrix (Fin n) (Fin n) ℝ))) B tStar := by
  rw [weightedGramian_def, Matrix.weightedControllabilityGramian_def,
    Matrix.continuousControllabilityGramian_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [exp_smul_half_shift_eq, exp_smul_half_shift_transpose_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1; rw [← Real.exp_add]; ring_nf

/-- Continuous Lyapunov identity satisfied by `weightedGramian A B α tStar`. -/
theorem mul_weightedGramian_add_mul_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (α tStar : ℝ) :
    (A + α • 1) * weightedGramian A B α tStar + weightedGramian A B α tStar * (Aᵀ + α • 1) =
      (2 : ℝ) • (B * Bᵀ - Real.exp (-α * tStar) •
        (NormedSpace.exp ((-tStar / 2) • A) * B * Bᵀ * NormedSpace.exp ((-tStar / 2) • Aᵀ))) := by
  let M : Matrix (Fin n) (Fin n) ℝ := -(1 / 2 : ℝ) • (A + α • (1 : Matrix (Fin n) (Fin n) ℝ))
  let W := weightedGramian A B α tStar
  have hftc := Matrix.mul_continuousControllabilityGramian_add_mul_transpose M B tStar
  rw [← weightedGramian_eq_continuousControllabilityGramian A B α tStar] at hftc
  have hMT : Mᵀ = -(1 / 2 : ℝ) • (Aᵀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    simp [M, Matrix.transpose_smul, Matrix.transpose_add]
  have hlhs : M * W + W * Mᵀ = -(1 / 2 : ℝ) • ((A + α • 1) * W + W * (Aᵀ + α • 1)) := by
    rw [hMT, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  have hexpL : NormedSpace.exp (tStar • M) =
      Real.exp (-α * tStar / 2) • NormedSpace.exp ((-tStar / 2) • A) := by
    rw [exp_smul_half_shift_eq A α tStar]; congr 2; ext i j; simp; ring
  have hexpR : NormedSpace.exp (tStar • Mᵀ) =
      Real.exp (-α * tStar / 2) • NormedSpace.exp ((-tStar / 2) • Aᵀ) := by
    rw [exp_smul_half_shift_transpose_eq A α tStar]; congr 2; ext i j; simp; ring
  have hrhs : NormedSpace.exp (tStar • M) * (B * Bᵀ) * NormedSpace.exp (tStar • Mᵀ) =
      Real.exp (-α * tStar) •
        (NormedSpace.exp ((-tStar / 2) • A) * B * Bᵀ * NormedSpace.exp ((-tStar / 2) • Aᵀ)) := by
    rw [hexpL, hexpR]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; rw [← Real.exp_add]; ring_nf
  rw [hlhs, hrhs] at hftc
  have hscaled := congrArg ((-2 : ℝ) • ·) hftc
  rw [smul_smul, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num, one_smul] at hscaled
  rw [hscaled]; ext i j; simp; ring

private lemma dotProduct_mulVec_eq_sum_eigenvalues {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hH : Q.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) =
      ∑ i : Fin d, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr (WithLp.toLp 2 x) i‖ ^ 2 ∧
    x ⬝ᵥ x = ∑ i : Fin d, ‖hH.eigenvectorBasis.repr (WithLp.toLp 2 x) i‖ ^ 2 := by
  let xlp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  refine ⟨?_, ?_⟩
  · have hinner := hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis
      (fun i ↦ hH.eigenvectorBasis.repr xlp i)
    rw [hH.eigenvectorBasis.sum_repr xlp, show ⟪xlp, (Matrix.toEuclideanLin Q) xlp⟫_ℝ =
      x ⬝ᵥ (Q *ᵥ x) from by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [xlp, Matrix.toLpLin_apply, dotProduct_comm]] at hinner
    simpa using hinner
  · rw [← show ‖xlp‖ ^ 2 = x ⬝ᵥ x from by
        rw [EuclideanSpace.norm_sq_eq]; simp [xlp, dotProduct, sq],
      ← hH.eigenvectorBasis.repr.norm_map xlp, EuclideanSpace.norm_sq_eq]

private lemma eigenvalues₀_min_mul_dotProduct_le {d : ℕ} (hd : 0 < d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hH : Q.IsHermitian) (x : Fin d → ℝ) :
    hH.eigenvalues₀ (Fin.mk (d - 1) (by simpa using Nat.sub_lt hd Nat.one_pos)) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (Q *ᵥ x) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hH x
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.IsHermitian.eigenvalues]
  exact hH.eigenvalues₀_antitone (Nat.le_pred_of_lt (by simpa using (e.symm i).isLt))

/-- Uniform positive Rayleigh quadratic lower bound for a positive definite matrix on `Fin d`. -/
theorem exists_pos_forall_mul_dotProduct_le {d : ℕ} (hd : 0 < d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∃ γ > 0, ∀ x : Fin d → ℝ, γ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  have : NeZero (Fintype.card (Fin d)) := ⟨by simpa using hd.ne'⟩
  let hH := hQ.isHermitian
  let idx : Fin (Fintype.card (Fin d)) :=
    Fin.mk (d - 1) (by simpa using Nat.sub_lt hd Nat.one_pos)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hγ_pos : 0 < hH.eigenvalues₀ idx := by
    rw [← show hH.eigenvalues (e idx) = hH.eigenvalues₀ idx by
      simp [Matrix.IsHermitian.eigenvalues, e]]
    exact hQ.eigenvalues_pos _
  exact ⟨hH.eigenvalues₀ idx, hγ_pos, fun x ↦ eigenvalues₀_min_mul_dotProduct_le hd hH x⟩

/-- Rayleigh quadratic upper bound for a real symmetric matrix on `Fin d` (`0 < d`). -/
theorem le_eigenvalues₀_zero_dotProduct_mulVec {d : ℕ} (hd : 0 < d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (x : Fin d → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) ≤
      (Matrix.isHermitian_iff_isSymm.mpr hQ).eigenvalues₀ (Fin.mk 0 (by simpa using hd)) *
        (x ⬝ᵥ x) := by
  have : NeZero (Fintype.card (Fin d)) := ⟨by simpa using hd.ne'⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hH x
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.IsHermitian.eigenvalues]; exact hH.eigenvalues₀_antitone (Fin.zero_le _)

private lemma inv_weightedGramian_quad_bounds {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α tStar cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hW : (weightedGramian A B α tStar).PosDef)
    (hLo : ∀ u : Fin n → ℝ, cLo * (u ⬝ᵥ u) ≤ u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u))
    (hHi : ∀ u : Fin n → ℝ, u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) ≤ cHi * (u ⬝ᵥ u))
    (v : Fin n → ℝ) :
    cHi⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((weightedGramian A B α tStar)⁻¹ *ᵥ v) ∧
      v ⬝ᵥ ((weightedGramian A B α tStar)⁻¹ *ᵥ v) ≤ cLo⁻¹ * (v ⬝ᵥ v) := by
  let W := weightedGramian A B α tStar
  have hW_mul : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW.det_pos.ne')
  have hW_symm : Wᵀ = W := (isSymm_weightedGramian A B α tStar).eq
  let u : Fin n → ℝ := W⁻¹ *ᵥ v
  have hWu : W *ᵥ u = v := by rw [Matrix.mulVec_mulVec, hW_mul, Matrix.one_mulVec]
  rw [dotProduct_comm v u]
  refine ⟨?_, ?_⟩
  · have hw_nn : 0 ≤ (u - cHi⁻¹ • v) ⬝ᵥ (W *ᵥ (u - cHi⁻¹ • v)) := by
      simpa using hW.posSemidef.dotProduct_mulVec_nonneg (u - cHi⁻¹ • v)
    have hWuv : v ⬝ᵥ (W *ᵥ u) = u ⬝ᵥ (W *ᵥ v) := by
      rw [dotProduct_comm, dotProduct_mulVec_left, hW_symm]
    rw [show (u - cHi⁻¹ • v) ⬝ᵥ (W *ᵥ (u - cHi⁻¹ • v)) =
        u ⬝ᵥ (W *ᵥ u) - 2 * cHi⁻¹ * (u ⬝ᵥ (W *ᵥ v)) + (cHi⁻¹) ^ 2 * (v ⬝ᵥ (W *ᵥ v)) from by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hWuv]
          ring,
      hWu, show u ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ v from by rw [← hWuv, hWu, dotProduct_comm]] at hw_nn
    have hterm : (cHi⁻¹) ^ 2 * (v ⬝ᵥ (W *ᵥ v)) ≤ cHi⁻¹ * (v ⬝ᵥ v) :=
      (mul_le_mul_of_nonneg_left (hHi v) (sq_nonneg _)).trans_eq (by field_simp [hcHi.ne'])
    linarith
  · have hexpand : (u - cLo⁻¹ • v) ⬝ᵥ (u - cLo⁻¹ • v) =
        u ⬝ᵥ u - 2 * cLo⁻¹ * (u ⬝ᵥ v) + (cLo⁻¹) ^ 2 * (v ⬝ᵥ v) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v u]; ring
    have hmul : 0 ≤ cLo * (u ⬝ᵥ u) - 2 * (u ⬝ᵥ v) + cLo⁻¹ * (v ⬝ᵥ v) :=
      ((mul_nonneg hcLo.le (dotProduct_self_nonneg' (u - cLo⁻¹ • v))).trans_eq
        (by rw [hexpand])).trans_eq (by field_simp [hcLo.ne'])
    have hcuu : cLo * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by simpa only [W, hWu] using hLo u
    linarith

private lemma closedLoop_lyapunov_quad_nonpos {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {α tStar μ lamH lam : ℝ} (hW : (weightedGramian A B α tStar).PosDef)
    (hlam : 0 < lamH) (hlam_le : lamH ≤ lam) (hμ : 1 / lamH ≤ μ) (z : Fin n → ℝ) :
    let W := weightedGramian A B α tStar
    let M := A - lam • (B * feedbackGain A B α tStar μ) + α • (1 : Matrix (Fin n) (Fin n) ℝ)
    z ⬝ᵥ ((Mᵀ * W⁻¹ + W⁻¹ * M) *ᵥ z) ≤ 0 := by
  intro W M
  have hdet : W.det ≠ 0 := hW.det_pos.ne'
  have hW_mul : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet)
  have hmul_W : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdet)
  have hW_symm : Wᵀ = W := (isSymm_weightedGramian A B α tStar).eq
  have hWinv_symm : (W⁻¹)ᵀ = W⁻¹ := by rw [Matrix.transpose_nonsing_inv, hW_symm]
  let y : Fin n → ℝ := W⁻¹ *ᵥ z
  have hWy : W *ᵥ y = z := by rw [Matrix.mulVec_mulVec, hW_mul, Matrix.one_mulVec]
  have hquad_eq : z ⬝ᵥ ((Mᵀ * W⁻¹ + W⁻¹ * M) *ᵥ z) = y ⬝ᵥ ((W * Mᵀ + M * W) *ᵥ y) := by
    calc z ⬝ᵥ ((Mᵀ * W⁻¹ + W⁻¹ * M) *ᵥ z)
        = y ⬝ᵥ ((W * (Mᵀ * W⁻¹ + W⁻¹ * M) * W) *ᵥ y) := by
          rw [← hWy, dotProduct_mulVec_left W y, hW_symm, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ ((W * Mᵀ + M * W) *ᵥ y) := by
          congr 2; rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc, hmul_W, Matrix.mul_one]
          rw [← Matrix.mul_assoc W W⁻¹ (M * W), hW_mul, Matrix.one_mul]
  have hWM_eq : W * Mᵀ + M * W =
      (A + α • 1) * W + W * (Aᵀ + α • 1) - (2 * lam * μ) • (B * Bᵀ) := by
    have hM_eq : M = (A + α • 1) - (lam * μ) • (B * Bᵀ * W⁻¹) := by
      dsimp only [M]; rw [feedbackGain_def, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]; abel
    have hMT_eq : Mᵀ = (Aᵀ + α • 1) - (lam * μ) • (W⁻¹ * (B * Bᵀ)) := by
      dsimp only [M]; simp only [feedbackGain_def, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.smul_mul, smul_smul]
      rw [show (weightedGramian A B α tStar)⁻¹ᵀ = W⁻¹ from hWinv_symm, Matrix.mul_assoc W⁻¹ B Bᵀ]
      abel
    rw [hMT_eq, hM_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc W W⁻¹ (B * Bᵀ), hW_mul, Matrix.one_mul,
      Matrix.mul_assoc (B * Bᵀ) W⁻¹ W, hmul_W, Matrix.mul_one,
      show (2 * lam * μ) • (B * Bᵀ) = (lam * μ) • (B * Bᵀ) + (lam * μ) • (B * Bᵀ) by
        rw [← add_smul]; congr 1; ring]; abel
  rw [hquad_eq, hWM_eq, mul_weightedGramian_add_mul_transpose A B α tStar,
    show (2 : ℝ) • (B * Bᵀ - Real.exp (-α * tStar) •
        (NormedSpace.exp ((-tStar / 2) • A) * B * Bᵀ * NormedSpace.exp ((-tStar / 2) • Aᵀ))) -
        (2 * lam * μ) • (B * Bᵀ) =
      (2 * (1 - lam * μ)) • (B * Bᵀ) - (2 * Real.exp (-α * tStar)) •
        (NormedSpace.exp ((-tStar / 2) • A) * B * Bᵀ * NormedSpace.exp ((-tStar / 2) • Aᵀ)) by
      ext i j; simp; ring,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hq1 : 0 ≤ y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm y, dotProduct_mulVec_left]
    exact dotProduct_self_nonneg' _
  have hq2 : 0 ≤ y ⬝ᵥ ((NormedSpace.exp ((-tStar / 2) • A) * B * Bᵀ *
      NormedSpace.exp ((-tStar / 2) • Aᵀ)) *ᵥ y) := by
    rw [Matrix.mul_assoc (NormedSpace.exp ((-tStar / 2) • A) * B) Bᵀ _,
      ← Matrix.mulVec_mulVec, dotProduct_comm y, dotProduct_mulVec_left,
      Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
    exact dotProduct_self_nonneg' _
  have hlmu : 1 ≤ lam * μ := (mul_one_div_cancel hlam.ne').symm.trans_le
    (mul_le_mul hlam_le hμ (by positivity) (hlam.le.trans hlam_le))
  nlinarith [Real.exp_pos (-α * tStar)]

/-- Closed-loop exponential operator-norm decay from explicit positive quadratic bounds
`cLo ≤ W_c(α, t^*) ≤ cHi` on `weightedGramian A B α tStar`. -/
theorem exp_closedLoop_norm_le_of_quad_bounds {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α tStar μ lamH cLo cHi : ℝ}
    (hlam : 0 < lamH) (hμ : 1 / lamH ≤ μ) (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hW : (weightedGramian A B α tStar).PosDef)
    (hLo : ∀ u : Fin n → ℝ, cLo * (u ⬝ᵥ u) ≤ u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u))
    (hHi : ∀ u : Fin n → ℝ, u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) ≤ cHi * (u ⬝ᵥ u)) :
    ∀ lam : ℝ, lamH ≤ lam → ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (A - lam • (B * feedbackGain A B α tStar μ)))‖ ≤
        Real.sqrt (cHi / cLo) * Real.exp (-α * t) := by
  intro lam hlam_le t ht
  let W := weightedGramian A B α tStar
  let Acl : Matrix (Fin n) (Fin n) ℝ := A - lam • (B * feedbackGain A B α tStar μ)
  let M : Matrix (Fin n) (Fin n) ℝ := Acl + α • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hflow_bound : ∀ x₀ : Fin n → ℝ,
      (NormedSpace.exp (t • M) *ᵥ x₀) ⬝ᵥ (W⁻¹ *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) ≤
        x₀ ⬝ᵥ (W⁻¹ *ᵥ x₀) := fun x₀ ↦ by
    let φ : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp (s • M) *ᵥ x₀
    let V : ℝ → ℝ := fun s ↦ φ s ⬝ᵥ (W⁻¹ *ᵥ φ s)
    have hVderiv : ∀ s : ℝ, HasDerivAt V (φ s ⬝ᵥ ((Mᵀ * W⁻¹ + W⁻¹ * M) *ᵥ φ s)) s := fun s ↦ by
      have hφ : HasDerivAt φ (M *ᵥ φ s) s :=
        (Matrix.hasDerivAt_exp_smul_mulVec M x₀ s).congr_deriv
          (Matrix.mulVec_mulVec x₀ M (NormedSpace.exp (s • M))).symm
      have hφ_c : ∀ i : Fin n, HasDerivAt (fun r ↦ φ r i) ((M *ᵥ φ s) i) s := fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          s hφ
      have hWφ_c : ∀ i : Fin n, HasDerivAt (fun r ↦ (W⁻¹ *ᵥ φ r) i)
          ((W⁻¹ *ᵥ (M *ᵥ φ s)) i) s := fun i ↦ by
        simpa only [Matrix.mulVec, dotProduct] using
          HasDerivAt.fun_sum fun j _ ↦ (hφ_c j).const_mul (W⁻¹ i j)
      refine (HasDerivAt.fun_sum fun i _ ↦ (hφ_c i).mul (hWφ_c i)).congr_deriv ?_
      rw [show (∑ i : Fin n, ((M *ᵥ φ s) i * (W⁻¹ *ᵥ φ s) i + φ s i * (W⁻¹ *ᵥ (M *ᵥ φ s)) i)) =
          (M *ᵥ φ s) ⬝ᵥ (W⁻¹ *ᵥ φ s) + φ s ⬝ᵥ (W⁻¹ *ᵥ (M *ᵥ φ s)) by
          simp only [Finset.sum_add_distrib, dotProduct],
        dotProduct_mulVec_left M (φ s) (W⁻¹ *ᵥ φ s), Matrix.mulVec_mulVec (φ s) Mᵀ W⁻¹,
        Matrix.mulVec_mulVec (φ s) W⁻¹ M, ← dotProduct_add, ← Matrix.add_mulVec]
    simpa [V, φ] using (antitone_of_deriv_nonpos (fun s ↦ (hVderiv s).differentiableAt) fun s ↦
      (hVderiv s).deriv ▸ closedLoop_lyapunov_quad_nonpos A B hW hlam hlam_le hμ (φ s)) ht
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let x₀ : Fin n → ℝ := v.ofLp
  let yt : Fin n → ℝ := NormedSpace.exp (t • Acl) *ᵥ x₀
  have hnorm_yt : ‖(Matrix.toEuclideanLin (NormedSpace.exp (t • Acl))) v‖ ^ 2 = yt ⬝ᵥ yt := by
    rw [EuclideanSpace.norm_sq_eq]; simp [yt, x₀, Matrix.toLpLin_apply, dotProduct, sq]
  have hnorm_x₀ : ‖v‖ ^ 2 = x₀ ⬝ᵥ x₀ := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x₀, dotProduct, sq]
  have hexp_M : NormedSpace.exp (t • M) *ᵥ x₀ = Real.exp (α * t) • yt := by
    rw [show t • M = t • Acl + (α * t) • (1 : Matrix (Fin n) (Fin n) ℝ) from by
        dsimp only [M]; rw [smul_add, smul_smul, mul_comm t α],
      Matrix.exp_add_of_commute _ _ (((Commute.one_right Acl).smul_left t).smul_right (α * t)),
      exp_smul_one_eq_exp_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  have hV_yt : (NormedSpace.exp (t • M) *ᵥ x₀) ⬝ᵥ (W⁻¹ *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) =
      Real.exp (2 * α * t) * (yt ⬝ᵥ (W⁻¹ *ᵥ yt)) := by
    rw [hexp_M, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hflow := hflow_bound x₀; rw [hV_yt] at hflow
  have h2 : yt ⬝ᵥ (W⁻¹ *ᵥ yt) ≤ Real.exp (-2 * α * t) * (x₀ ⬝ᵥ (W⁻¹ *ᵥ x₀)) :=
    (show yt ⬝ᵥ (W⁻¹ *ᵥ yt) = Real.exp (-(2 * α * t)) * (Real.exp (2 * α * t) *
        (yt ⬝ᵥ (W⁻¹ *ᵥ yt))) by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]).trans_le
      ((mul_le_mul_of_nonneg_left hflow (Real.exp_pos _).le).trans_eq (by ring_nf))
  have hcomb := (inv_weightedGramian_quad_bounds hcLo hcHi hW hLo hHi yt).1.trans
    (h2.trans (mul_le_mul_of_nonneg_left
      (inv_weightedGramian_quad_bounds hcLo hcHi hW hLo hHi x₀).2 (Real.exp_pos _).le))
  have hyt_le : yt ⬝ᵥ yt ≤ (cHi / cLo) * Real.exp (-2 * α * t) * (x₀ ⬝ᵥ x₀) :=
    ((mul_le_mul_of_nonneg_left hcomb hcHi.le).trans_eq'
      (by field_simp [hcHi.ne'])).trans_eq (by field_simp [hcLo.ne'])
  change ‖(Matrix.toEuclideanLin (NormedSpace.exp (t • Acl))) v‖ ^ 2 ≤
    (Real.sqrt (cHi / cLo) * Real.exp (-α * t) * ‖v‖) ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, hnorm_yt, hnorm_x₀]
  exact hyt_le.trans_eq (by ring_nf)

/-- Closed-loop exponential stabilization for `feedbackGain A B α tStar μ`: for `0 ≤ α` and
`0 < tStar`, `1 ≤ sqrt (lamMax / lamMin) * exp (α * tStar / 2)` and for all `lam ≥ lamH` and
`t ≥ 0`, `‖exp (t • (A - lam • (B * K)))‖` is bounded by
`sqrt (lamMax / lamMin) * exp (α * tStar / 2) * exp (-α * t)`. -/
theorem exp_closedLoop_norm_le {n m : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {α tStar μ lamH : ℝ}
    (hα : 0 ≤ α) (htStar : 0 < tStar) (hlam : 0 < lamH) (hμ : 1 / lamH ≤ μ) :
    let K := feedbackGain A B α tStar μ
    let lamMax := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedGramian A B 0 tStar)).eigenvalues₀ (Fin.mk 0 (by simpa using hn))
    let lamMin := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedGramian A B 0 tStar)).eigenvalues₀
      (Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos))
    0 < lamMin ∧ lamMin ≤ lamMax ∧
      1 ≤ Real.sqrt (lamMax / lamMin) * Real.exp (α * tStar / 2) ∧
      ∀ lam : ℝ, lamH ≤ lam → ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • (A - lam • (B * K)))‖ ≤
          Real.sqrt (lamMax / lamMin) * Real.exp (α * tStar / 2) * Real.exp (-α * t) := by
  intro K lamMax lamMin
  have : NeZero (Fintype.card (Fin n)) := ⟨by simpa using hn.ne'⟩
  have hW₀ : (weightedGramian A B 0 tStar).PosDef := posDef_weightedGramian hctrl le_rfl htStar
  have hWα : (weightedGramian A B α tStar).PosDef := posDef_weightedGramian hctrl hα htStar
  let hH₀ := Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedGramian A B 0 tStar)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idxMin : Fin (Fintype.card (Fin n)) :=
    Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos)
  have hmin_pos : 0 < lamMin := by
    rw [← show hH₀.eigenvalues (e idxMin) = lamMin by
      simp [Matrix.IsHermitian.eigenvalues, lamMin, idxMin, e]]
    exact hW₀.eigenvalues_pos _
  have hmin_max : lamMin ≤ lamMax := hH₀.eigenvalues₀_antitone (Fin.zero_le idxMin)
  have hC₀_ge : 1 ≤ Real.sqrt (lamMax / lamMin) * Real.exp (α * tStar / 2) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr ((one_le_div hmin_pos).mpr hmin_max))
      (Real.one_le_exp (by positivity))
  refine ⟨hmin_pos, hmin_max, hC₀_ge, fun lam hlam_le t ht ↦ ?_⟩
  have hmax_pos : 0 < lamMax := hmin_pos.trans_le hmin_max
  have hLo : ∀ u : Fin n → ℝ,
      (Real.exp (-α * tStar) * lamMin) * (u ⬝ᵥ u) ≤
        u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) := fun u ↦
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
      (eigenvalues₀_min_mul_dotProduct_le hn hH₀ u) (Real.exp_pos _).le)).trans
      (weightedGramian_sandwich A B hα htStar u).1
  have hHi : ∀ u : Fin n → ℝ,
      u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) ≤ lamMax * (u ⬝ᵥ u) := fun u ↦
    (weightedGramian_sandwich A B hα htStar u).2.trans
      (le_eigenvalues₀_zero_dotProduct_mulVec hn (isSymm_weightedGramian A B 0 tStar) u)
  have hbound := exp_closedLoop_norm_le_of_quad_bounds hlam hμ
    (mul_pos (Real.exp_pos _) hmin_pos) hmax_pos hWα hLo hHi lam hlam_le t ht
  refine hbound.trans_eq ?_
  have hdiv : lamMax / (Real.exp (-α * tStar) * lamMin) =
      (lamMax / lamMin) * Real.exp (α * tStar) := by
    rw [show -α * tStar = -(α * tStar) by ring, Real.exp_neg]; field_simp [hmin_pos.ne']
  rw [hdiv, Real.sqrt_mul (by positivity), ← Real.exp_half]

end WeightedGramianControl

end Papers.arxiv_2602_07975
