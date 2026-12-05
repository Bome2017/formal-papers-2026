module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josip Tambača, Ninoslav Truhar, "Optimal
   placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework",
   arXiv:2606.17748, https://arxiv.org/abs/2606.17748. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17748.FEMString
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Boundary-Case Counterexamples for Weighted Lyapunov Integrals, P1 Hat Derivatives, and Modal
Weights

Machine-checked counterexamples on canonical matrix and finite element carriers illustrating
four mathematical edge cases in the formulation of vibrating-string Lyapunov optimization:

1. **Weighted Lyapunov integrals (Section 4, line 796)**: the unweighted integral
   `∫_0^∞ exp(Aᵀ t) exp(A t) dt` solves `Aᵀ X + X A = -I`, so omitting the right-hand side
   factor `R_hs` inside the integrand fails whenever `R_hs ≠ I`.
2. **Piecewise hat derivatives (Section 1, Remark 1, lines 409–421)**: closed overlapping
   intervals `[x_{j-1}, x_j]` and `[x_j, x_{j+1}]` assign conflicting values `1/h ≠ -1/h` at
   the interior node `x_j`, where `hatFun` is non-differentiable.
3. **Spectral-band selector (Section 5.1, line 1266)**: `diag(0_{s₁}, I_{s₀ - s₁}, 0)` places `s₁`
   leading zeros and `s₀ - s₁` ones instead of `s₁ - 1` leading zeros and `s₀ - s₁ + 1` ones for
   1-based modes `s₁..s₀`.
4. **Modal-projected damping (Section 2, line 514)**: `C_Φ = Φᵀ D Φ` requires the internal
   damping term `Φᵀ D₀ Φ` in addition to the rank-one damper sum when `D₀ ≠ 0`.
===

## Main declarations (`Papers.«arxiv-2606.17748»`)

* `unweightedLyapIntegral`, `weightedLyapIntegral`, `erratum_lyap_integral_omits_rhs`,
  `erratum_lyap_integral_omits_rhs_scaled`.
* `erratum_remark1_overlap_conflict`, `erratum_remark1_not_differentiableAt_node`.
* `paperLine1266Block`, `modeBandWeightBlock`, `erratum_line1266_band_weight_mismatch`,
  `erratum_line1266_zero_based_mismatch`.
* `erratum_line514_omits_internal_damping`.
-/

public section

noncomputable section

open Set Matrix MeasureTheory Finset
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2606_17748

/-! ### 1. Section 4 (Line 796): Omitted Right-Hand Side `R_hs` in Lyapunov Integral -/

/-- Unweighted improper integral `∫_0^∞ exp(Aᵀ t) exp(A t) dt` written in line 796 of
`StringZAMM2026.tex`. -/
@[expose] def unweightedLyapIntegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • Aᵀ) * NormedSpace.exp (t • A)

/-- Weighted improper integral `∫_0^∞ exp(Aᵀ t) R_hs exp(A t) dt` solving
`Aᵀ X + X A = -R_hs` for Hurwitz `A`. -/
@[expose] def weightedLyapIntegral {n : ℕ} (A Rhs : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A)

private lemma exp_smul_neg_one (t : ℝ) :
    NormedSpace.exp (t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsmul : t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [smul_neg, neg_smul]
  rw [hsmul, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hterm : ∀ n : ℕ,
      ((n.factorial : ℚ)⁻¹ • ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ n) =
        ((n.factorial : ℚ)⁻¹ • (-t) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro n
    rw [smul_pow, one_pow]
    simp
  simp_rw [hterm]
  rw [(NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℚ) (-t) (by
    rw [Metric.mem_eball, edist_zero_right, NormedSpace.expSeries_radius_eq_top]
    exact ENNReal.coe_lt_top)).tsum_smul_const _, NormedSpace.exp_eq_tsum ℚ]

/-- Exact evaluation `unweightedLyapIntegral (-I₂) = (1 / 2) • I₂`. -/
theorem unweightedLyapIntegral_neg_one :
    unweightedLyapIntegral (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold unweightedLyapIntegral
  have htr : (-(1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [transpose_neg, transpose_one]
  simp_rw [htr, exp_smul_neg_one]
  have hprod : ∀ t : ℝ,
      (Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.exp (-2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro t
    rw [smul_mul_smul_comm, mul_one, ← Real.exp_add]
    ring_nf
  simp_rw [hprod]
  rw [integral_smul_const, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
  norm_num

/-- Counterexample to line 796 (`StringZAMM2026.tex`): for Hurwitz `A = -I₂` and `R_hs = 0`,
`X = ∫_0^∞ exp(Aᵀ t) exp(A t) dt = (1/2) I₂` satisfies `Aᵀ X + X A = -I₂ ≠ 0 = -R_hs`,
whereas `weightedLyapIntegral A R_hs = 0` solves `Aᵀ X + X A = -R_hs`. -/
theorem erratum_lyap_integral_omits_rhs :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Rhs : Matrix (Fin 2) (Fin 2) ℝ := 0
    Aᵀ * unweightedLyapIntegral A + unweightedLyapIntegral A * A ≠ -Rhs ∧
      Aᵀ * weightedLyapIntegral A Rhs + weightedLyapIntegral A Rhs * A = -Rhs := by
  dsimp only
  rw [unweightedLyapIntegral_neg_one]
  have hw : weightedLyapIntegral (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 = 0 := by
    simp [weightedLyapIntegral]
  rw [hw]
  constructor
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp at h00
  · simp

/-- Scaled right-hand side counterexample (`R_hs = 2 • I₂`): `unweightedLyapIntegral (-I₂)` yields
`Aᵀ X + X A = -I₂ ≠ -2 I₂ = -R_hs`. -/
theorem erratum_lyap_integral_omits_rhs_scaled :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Rhs : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Aᵀ * unweightedLyapIntegral A + unweightedLyapIntegral A * A ≠ -Rhs := by
  dsimp only
  rw [unweightedLyapIntegral_neg_one]
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp at h00
  norm_num at h00

/-! ### 2. Section 1, Remark 1: Overlapping Intervals and Node Kink -/

/-- Counterexample to Remark 1 (`\label{rsmooth}`, lines 409–421): on the uniform mesh with
`N = 2` (`n = 1`, `L = 1`), the interior node `x₁ = 1 / 2` belongs to both closed subintervals
`[x₀, x₁]` and `[x₁, x₂]`, where the two formulas `1 / h = 2` and `-1 / h = -2` disagree. -/
theorem erratum_remark1_overlap_conflict :
    let x := uniformMeshNode 1 2
    let p := centerNode x (0 : Fin 1)
    p ∈ Icc (leftNode x (0 : Fin 1)) (centerNode x (0 : Fin 1)) ∧
      p ∈ Icc (centerNode x (0 : Fin 1)) (rightNode x (0 : Fin 1)) ∧
      1 / (centerNode x (0 : Fin 1) - leftNode x (0 : Fin 1)) ≠
        -(1 / (rightNode x (0 : Fin 1) - centerNode x (0 : Fin 1))) := by
  dsimp only
  have hleft : leftNode (uniformMeshNode 1 2) (0 : Fin 1) = 0 := by
    change uniformMeshNode 1 2 ⟨0, by omega⟩ = 0
    rw [uniformMeshNode_def]
    norm_num
  have hcenter : centerNode (uniformMeshNode 1 2) (0 : Fin 1) = 1 / 2 := by
    change uniformMeshNode 1 2 ⟨1, by omega⟩ = 1 / 2
    rw [uniformMeshNode_def]
    norm_num
  have hright : rightNode (uniformMeshNode 1 2) (0 : Fin 1) = 1 := by
    change uniformMeshNode 1 2 ⟨2, by omega⟩ = 1
    rw [uniformMeshNode_def]
    norm_num
  rw [hleft, hcenter, hright]
  refine ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩, ?_⟩
  norm_num

/-- Non-differentiability of the `P1` hat basis function `φ₁` at the interior node `x₁ = 1 / 2`
(`N = 2`, `n = 1`, `L = 1`). -/
theorem erratum_remark1_not_differentiableAt_node :
    ¬ DifferentiableAt ℝ (hatFun (uniformMeshNode 1 2) (0 : Fin 1))
      (centerNode (uniformMeshNode 1 2) (0 : Fin 1)) :=
  not_differentiableAt_hatFun_node (isValidMesh_uniformMeshNode zero_lt_one (by norm_num)) 0

/-! ### 3. Section 5 (Line 1266): Band-Selection Diagonal Matrix Count -/

/-- Literal block `diag(0_{s₁}, I_{s₀ - s₁}, 0)` from line 1266 of `StringZAMM2026.tex`, which
places `s₁` leading zeros (`0 ≤ k < s₁`) and `s₀ - s₁` ones (`s₁ ≤ k < s₀`). -/
@[expose] def paperLine1266Block (n s₁ s₀ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun k : Fin n ↦ if s₁ ≤ k.1 ∧ k.1 < s₀ then (1 : ℝ) else 0)

/-- Intended 1-based spectral band selector `diag(0_{s₁ - 1}, I_{s₀ - s₁ + 1}, 0_{n - s₀})`
retaining modes `s₁, s₁ + 1, ..., s₀`. -/
@[expose] def modeBandWeightBlock (n s₁ s₀ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun k : Fin n ↦ if s₁ ≤ k.1 + 1 ∧ k.1 + 1 ≤ s₀ then (1 : ℝ) else 0)

/-- Counterexample to line 1266 (`StringZAMM2026.tex`): for `n = 2` and `s₁ = 1, s₀ = 1` (selecting
the single first mode `ω₁`), `diag(0_{s₁}, I_{s₀ - s₁}, 0)` has trace `0` instead of `1` and does
not equal `Z_{s₀} = diag(1, 0)`. -/
theorem erratum_line1266_band_weight_mismatch :
    Matrix.trace (paperLine1266Block 2 1 1) = 0 ∧
      Matrix.trace (modeBandWeightBlock 2 1 1) = 1 ∧
      paperLine1266Block 2 1 1 ≠ modeBandWeightBlock 2 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [paperLine1266Block, Matrix.trace]
  · simp [modeBandWeightBlock, Matrix.trace]
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [paperLine1266Block, modeBandWeightBlock] at h00

/-- Zero-based range counterexample (`s₁ = 0, s₀ = 1, n = 2`): `diag(0_{s₁}, I_{s₀ - s₁}, 0)` has
`s₀ - s₁ = 1` active entry instead of `s₀ - s₁ + 1 = 2`. -/
theorem erratum_line1266_zero_based_mismatch :
    Matrix.trace (paperLine1266Block 2 0 1) = 1 ∧
      Matrix.trace (paperLine1266Block 2 0 1) ≠ (2 : ℝ) := by
  have htr : Matrix.trace (paperLine1266Block 2 0 1) = 1 := by
    simp [paperLine1266Block, Matrix.trace]
  exact ⟨htr, by rw [htr]; norm_num⟩

/-! ### 4. Section 2 (Line 514): Omitted Internal Damping `Φᵀ D₀ Φ` in `C_Φ` -/

/-- Counterexample to line 514 (`StringZAMM2026.tex`): with `D₀ = I₁`, `Φ = I₁`, and `v = 0`,
`Φᵀ D Φ = Φᵀ D₀ Φ = I₁`, whereas the damper-only sum `∑_k v_k Φᵀ d̂(p_k) d̂(p_k)ᵀ Φ = 0`. -/
theorem erratum_line514_omits_internal_damping :
    let D₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x := uniformMeshNode 1 2
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let v : Fin 1 → ℝ := fun _ ↦ 0
    Φᵀ * totalDampingMatrix (r := 1) D₀ x p v * Φ = 1 ∧
      (∑ k : Fin 1, v k • (Φᵀ * vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k)) * Φ)) = 0 ∧
      Φᵀ * totalDampingMatrix (r := 1) D₀ x p v * Φ ≠
        ∑ k : Fin 1, v k • (Φᵀ * vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k)) * Φ) := by
  dsimp only
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
      totalDampingMatrix (r := 1) 1 (uniformMeshNode 1 2) (fun _ ↦ 1 / 2) (fun _ ↦ 0) * 1 = 1 := by
    rw [totalDampingMatrix_def]
    simp
  have h2 : (∑ k : Fin 1, (0 : ℝ) •
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
        vecMulVec (modalHatVec (uniformMeshNode 1 2) (1 / 2))
          (modalHatVec (uniformMeshNode 1 2) (1 / 2)) * 1)) = 0 := by
    simp
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp at h00

end Papers.arxiv_2606_17748

end
