module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2603_00910.CurvatureGain
public import Papers.arxiv_2603_00910.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tikhonov Surrogate Spectral Shift, Positive Definiteness, and Bias Asymptotics

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of the exact minimum-eigenvalue shift, positive-definiteness threshold, indefinite-block witness,
singular positive-semidefinite boundary behavior, and strict positive-definite asymptotics for
the relative regularization bias ratio `τ / λ_min(H_kk + τ • 1)` in Section 2.2 and Appendix B.3
of Amaefuna, Vaidya, Chhabra, and Mali, *"Curvature-Weighted Capacity
Allocation: A Minimum Description Length Framework for Layer-Adaptive Large Language Model
Optimization"* (`arXiv:2603.00910v3`, `camera_ready.tex`).

## Main results

- **Exact spectral shift and positive-definiteness threshold** (`camera_ready.tex:1566-1569`):
  `minEigenvalue_tikhonovSurrogate_eq`, `minEigenvalue_tikhonovSurrogate_add_le`, and
  `posDef_tikhonovSurrogate_iff` establish `λ_min(H_kk + τ • 1) = λ_min(H_kk) + τ` for any
  Hermitian `H_kk` and prove `(tikhonovSurrogate H_kk τ).PosDef ↔ -hH.minEigenvalue < τ`.
- **Indefinite-block witness (`τ / λ_min > 1`)** (`camera_ready.tex:1566-1569`):
  `indefinite_tikhonovSurrogate_ratio_gt_one_witness` instantiates the indefinite regime on
  `H_kk = Matrix.diagonal ![2, -1]` with `τ = 2`, showing `λ_min(H_kk) = -1`, `τ > -λ_min(H_kk)`,
  `(tikhonovSurrogate H_kk τ).PosDef`, `λ_min(H_kk + τ • 1) = 1 < τ`, and
  `1 < τ / λ_min(H_kk + τ • 1)`.
- **Singular `PosSemidef` boundary (`H_kk = 0`)** (`camera_ready.tex:1564-1565`):
  `minEigenvalue_tikhonovSurrogate_zero`, `div_minEigenvalue_tikhonovSurrogate_zero_eq_one`, and
  `tendsto_div_minEigenvalue_tikhonovSurrogate_zero_one` show that at the singular `PosSemidef`
  boundary `H_kk = 0`, `λ_min(H_kk + τ • 1) = τ`, so `τ / λ_min(H_kk + τ • 1) = 1` for all
  `τ > 0` and converges to `1` as `τ → 0⁺`, contrasting with strict `PosDef`.
- **Strict `PosDef` asymptotic vanishing** (`camera_ready.tex:1562-1569`):
  `tendsto_div_minEigenvalue_tikhonovSurrogate_zero_of_posDef` proves
  `Tendsto (fun τ ↦ τ / λ_min(H_kk + τ • 1)) (𝓝[>] 0) (𝓝 0)` whenever `H_kk.PosDef`, together
  with the non-diagonal positive witness `posDef_tikhonovSurrogate_asymptotic_witness`.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2603_00910

/-! ### Exact Spectral Shift for Tikhonov Surrogates -/

section SpectralShift

private lemma spectral_real_of_isHermitian_bias {p_k : ℕ}
    {B : Matrix (Fin p_k) (Fin p_k) ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ)ᵀ * hB.eigenvectorUnitary = 1 ∧
      B = hB.eigenvectorUnitary * Matrix.diagonal hB.eigenvalues *
        (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ)ᵀ := by
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hB.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · have hmem := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using hmem
  · have hspec := hB.spectral_theorem
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec

private lemma quad_unit_eigenvector_eq_eigenvalue {p_k : ℕ}
    {B : Matrix (Fin p_k) (Fin p_k) ℝ} (hB : B.IsHermitian) (i : Fin p_k) :
    let v : Fin p_k → ℝ := (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ) *ᵥ
      Pi.single i (1 : ℝ)
    dotProduct v v = 1 ∧ dotProduct v (B *ᵥ v) = hB.eigenvalues i := by
  intro v
  obtain ⟨hU, hspec⟩ := spectral_real_of_isHermitian_bias hB
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hB.eigenvectorUnitary
  have hUtv : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
    dsimp only [v, U]
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hvv : dotProduct v v = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtv]
    simp
  refine ⟨hvv, ?_⟩
  calc dotProduct v (B *ᵥ v)
      = dotProduct v ((U * Matrix.diagonal hB.eigenvalues * Uᵀ) *ᵥ v) := by
        conv_lhs => rw [hspec]
    _ = dotProduct v (U *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct (Pi.single i (1 : ℝ))
          (Matrix.diagonal hB.eigenvalues *ᵥ Pi.single i (1 : ℝ)) := by
        rw [hUtv]
    _ = hB.eigenvalues i := by simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]

/-- Exact minimum-eigenvalue shift for Tikhonov surrogates of any Hermitian matrix:
`λ_min(H_kk + τ • 1) = λ_min(H_kk) + τ` for every `τ : ℝ` (`camera_ready.tex:1566-1567`). -/
theorem minEigenvalue_tikhonovSurrogate_eq {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.IsHermitian) (τ : ℝ) :
    (isHermitian_tikhonovSurrogate hH τ).minEigenvalue = hH.minEigenvalue + τ := by
  have hHerm := isHermitian_tikhonovSurrogate hH τ
  have hle : hH.minEigenvalue + τ ≤ hHerm.minEigenvalue := by
    obtain ⟨i, hi⟩ := hHerm.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨hvv, hquad⟩ := quad_unit_eigenvector_eq_eigenvalue hHerm i
    let v : Fin p_k → ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ) *ᵥ
      Pi.single i (1 : ℝ)
    have hsurr : dotProduct v (tikhonovSurrogate H_kk τ *ᵥ v) =
        dotProduct v (H_kk *ᵥ v) + τ := by
      rw [tikhonovSurrogate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have hmin_le := hH.minEigenvalue_mul_dotProduct_le v
    rw [hvv, mul_one] at hmin_le
    linarith [hi, hquad, hsurr]
  have hge : hHerm.minEigenvalue ≤ hH.minEigenvalue + τ := by
    obtain ⟨j, hj⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨huu, hquad⟩ := quad_unit_eigenvector_eq_eigenvalue hH j
    let u : Fin p_k → ℝ := (hH.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ) *ᵥ
      Pi.single j (1 : ℝ)
    have hsurr : dotProduct u (tikhonovSurrogate H_kk τ *ᵥ u) =
        dotProduct u (H_kk *ᵥ u) + τ := by
      rw [tikhonovSurrogate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, huu, mul_one]
    have hmin_le := hHerm.minEigenvalue_mul_dotProduct_le u
    rw [huu, mul_one] at hmin_le
    linarith [hj, hquad, hsurr]
  exact le_antisymm hge hle

/-- Lower bound `λ_min(H_kk) + τ ≤ λ_min(H_kk + τ • 1)` for any Hermitian `H_kk` and `τ : ℝ`,
obtained from `minEigenvalue_tikhonovSurrogate_eq`. -/
theorem minEigenvalue_tikhonovSurrogate_add_le {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.IsHermitian) (τ : ℝ) :
    hH.minEigenvalue + τ ≤ (isHermitian_tikhonovSurrogate hH τ).minEigenvalue :=
  (minEigenvalue_tikhonovSurrogate_eq hH τ).ge

/-- Positive-definiteness threshold for Tikhonov surrogates: `H_kk + τ • 1` is positive definite
iff `τ > -λ_min(H_kk)` (`camera_ready.tex:1568-1569`). -/
theorem posDef_tikhonovSurrogate_iff {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.IsHermitian) (τ : ℝ) :
    (tikhonovSurrogate H_kk τ).PosDef ↔ -hH.minEigenvalue < τ := by
  rw [(isHermitian_tikhonovSurrogate hH τ).posDef_iff_minEigenvalue_pos,
    minEigenvalue_tikhonovSurrogate_eq hH τ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end SpectralShift

/-! ### Indefinite-Block Witness (`τ / λ_min > 1`) -/

section IndefiniteWitness

/-- Concrete indefinite diagonal `2 × 2` Hessian block `diag(2, -1)` and damping `τ = 2`
(`camera_ready.tex:1566-1569`): `λ_min(H_kk) = -1` and `τ > -λ_min(H_kk)`, so the Tikhonov
surrogate `H_kk + τ • 1 = diag(4, 1)` is positive definite, yet `λ_min(H_kk + τ • 1) = 1 < τ`
and the relative damping ratio satisfies `τ / λ_min(H_kk + τ • 1) = 2 > 1`. -/
theorem indefinite_tikhonovSurrogate_ratio_gt_one_witness :
    let H_kk : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
    let τ : ℝ := 2
    ∃ hH : H_kk.IsHermitian,
      ¬ H_kk.PosSemidef ∧
      hH.minEigenvalue = -1 ∧
      -hH.minEigenvalue < τ ∧
      (tikhonovSurrogate H_kk τ).PosDef ∧
      (isHermitian_tikhonovSurrogate hH τ).minEigenvalue = 1 ∧
      (isHermitian_tikhonovSurrogate hH τ).minEigenvalue < τ ∧
      1 < τ / (isHermitian_tikhonovSurrogate hH τ).minEigenvalue := by
  intro H_kk τ
  have hH : H_kk.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose ![2, -1]
  have htr : H_kk.trace = 1 := by
    simp [H_kk, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hdet : H_kk.det = -2 := by
    simp [H_kk]
  have hmin : hH.minEigenvalue = -1 := by
    have hfin := hH.minEigenvalue_fin_two
    simp only [RCLike.re_to_real] at hfin
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - 4 * (-2)) = 3 := by
      have hsq : (1 : ℝ) ^ 2 - 4 * (-2) = 3 ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hfin, htr, hdet, hsqrt]
    norm_num
  have hnotpsd : ¬ H_kk.PosSemidef := fun hpsd ↦ by
    have hnn := hH.posSemidef_iff_minEigenvalue_nonneg.mp hpsd
    linarith [hmin]
  have hpd : (tikhonovSurrogate H_kk τ).PosDef :=
    (posDef_tikhonovSurrogate_iff hH τ).mpr (by rw [hmin]; norm_num [τ])
  have hmin_surr : (isHermitian_tikhonovSurrogate hH τ).minEigenvalue = 1 := by
    rw [minEigenvalue_tikhonovSurrogate_eq hH τ, hmin]
    norm_num [τ]
  refine ⟨hH, hnotpsd, hmin, by rw [hmin]; norm_num [τ], hpd, hmin_surr, ?_, ?_⟩
  · rw [hmin_surr]; norm_num [τ]
  · rw [hmin_surr]; norm_num [τ]

end IndefiniteWitness

/-! ### Singular Positive Semidefinite Boundary (`H_kk = 0`) -/

section SingularPsdBoundary

/-- For the singular positive semidefinite matrix `H_kk = 0`, the minimum eigenvalue of
`tikhonovSurrogate 0 τ = τ • 1` equals `τ` for every `τ : ℝ` (`camera_ready.tex:1564-1565`). -/
theorem minEigenvalue_tikhonovSurrogate_zero {p_k : ℕ} [NeZero p_k] (τ : ℝ) :
    (isHermitian_tikhonovSurrogate (Matrix.PosSemidef.zero :
      (0 : Matrix (Fin p_k) (Fin p_k) ℝ).PosSemidef).isHermitian τ).minEigenvalue = τ := by
  rw [minEigenvalue_tikhonovSurrogate_eq
    (Matrix.PosSemidef.zero : (0 : Matrix (Fin p_k) (Fin p_k) ℝ).PosSemidef).isHermitian τ]
  simp only [Matrix.IsHermitian.minEigenvalue_zero, zero_add]

/-- For `H_kk = 0` and any `τ > 0`, the relative regularization bias ratio
`τ / λ_min(H_kk + τ • 1)` is identically equal to `1` (`camera_ready.tex:1564-1565`). -/
theorem div_minEigenvalue_tikhonovSurrogate_zero_eq_one {p_k : ℕ} [NeZero p_k]
    {τ : ℝ} (hτ : 0 < τ) :
    τ / (isHermitian_tikhonovSurrogate (Matrix.PosSemidef.zero :
      (0 : Matrix (Fin p_k) (Fin p_k) ℝ).PosSemidef).isHermitian τ).minEigenvalue = 1 := by
  rw [minEigenvalue_tikhonovSurrogate_zero τ, div_self hτ.ne']

/-- For `H_kk = 0 : Matrix (Fin 1) (Fin 1) ℝ`, the relative bias ratio
`τ / λ_min(H_kk + τ • 1)` converges to `1` (not `0`) as `τ → 0⁺`
(`camera_ready.tex:1564-1565`). -/
theorem tendsto_div_minEigenvalue_tikhonovSurrogate_zero_one :
    let H_kk : Matrix (Fin 1) (Fin 1) ℝ := 0
    ∀ hH : H_kk.PosSemidef,
      Tendsto (fun τ : ℝ ↦ τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue)
        (𝓝[>] 0) (𝓝 1) := by
  intro H_kk hH
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (div_minEigenvalue_tikhonovSurrogate_zero_eq_one hτ).symm

end SingularPsdBoundary

/-! ### Sharp Positive-Definite Asymptotic Theorem and Witness -/

section PosDefAsymptotics

/-- Under the sharp positive-definiteness assumption `H_kk.PosDef`, the relative regularization
bias ratio `τ / λ_min(H_kk + τ • 1)` vanishes as `τ → 0⁺` (`camera_ready.tex:1562-1569`). -/
theorem tendsto_div_minEigenvalue_tikhonovSurrogate_zero_of_posDef {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosDef) :
    Tendsto (fun τ : ℝ ↦ τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue)
      (𝓝[>] 0) (𝓝 0) := by
  have hlam_pos : 0 < hH.isHermitian.minEigenvalue := hH.minEigenvalue_pos
  have hcont : ContinuousAt (fun τ : ℝ ↦ τ / (hH.isHermitian.minEigenvalue + τ)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simpa using hlam_pos.ne')
  have hlim : Tendsto (fun τ : ℝ ↦ τ / (hH.isHermitian.minEigenvalue + τ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) / (hH.isHermitian.minEigenvalue + 0) = 0 := by simp
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards with τ
  rw [minEigenvalue_tikhonovSurrogate_eq hH.isHermitian τ]

/-- Positive non-degenerate `2 × 2` non-diagonal witness `H_kk = ![![2, 1], ![1, 2]]`
instantiating `H_kk.PosDef`, `div_minEigenvalue_tikhonovSurrogate_mem_Ioc`, and
`tendsto_div_minEigenvalue_tikhonovSurrogate_zero_of_posDef`. -/
theorem posDef_tikhonovSurrogate_asymptotic_witness :
    let H_kk : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ hH : H_kk.PosDef,
      (∀ τ : ℝ, 0 < τ →
        τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue ∈ Set.Ioc 0 1) ∧
      Tendsto (fun τ : ℝ ↦ τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue)
        (𝓝[>] 0) (𝓝 0) ∧
      (isHermitian_tikhonovSurrogate hH.isHermitian 1).minEigenvalue = 2 ∧
      (1 : ℝ) / (isHermitian_tikhonovSurrogate hH.isHermitian 1).minEigenvalue = 1 / 2 := by
  intro H_kk
  have hH : H_kk.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H_kk]
    · have hquad : dotProduct x (H_kk *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
        simp [H_kk, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [star_trivial, hquad]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hmin0 : hH.isHermitian.minEigenvalue = 1 := by
    have hsymm : H_kk.IsSymm := hH.isHermitian.isSymm
    have htr : H_kk.trace = 4 := by
      simp [H_kk, Matrix.trace, Fin.sum_univ_two]
      norm_num
    have hdet : H_kk.det = 3 := by
      simp [H_kk, Matrix.det_fin_two]
      norm_num
    have hfin2 := Matrix.minEigenvalue_fin_two_of_isSymm hsymm
    have hcongr : hH.isHermitian.minEigenvalue =
        (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr rfl _ _
    have hsqrt : Real.sqrt ((4 : ℝ) ^ 2 - 4 * 3) = 2 := by
      have hsq : (4 : ℝ) ^ 2 - 4 * 3 = 2 ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hcongr, hfin2, htr, hdet, hsqrt]
    norm_num
  have hmin1 : (isHermitian_tikhonovSurrogate hH.isHermitian 1).minEigenvalue = 2 := by
    rw [minEigenvalue_tikhonovSurrogate_eq hH.isHermitian 1, hmin0]
    norm_num
  refine ⟨hH, fun τ hτ ↦ div_minEigenvalue_tikhonovSurrogate_mem_Ioc hH.posSemidef hτ,
    tendsto_div_minEigenvalue_tikhonovSurrogate_zero_of_posDef hH, hmin1, ?_⟩
  rw [hmin1]

end PosDefAsymptotics

end Papers.arxiv_2603_00910
