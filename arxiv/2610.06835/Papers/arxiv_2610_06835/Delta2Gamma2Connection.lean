module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.FilteredFidelitySign
public import Papers.arxiv_2610_06835.FilteredFidelityAnalytic
public import Papers.arxiv_2610_06835.DistGamma2Query
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 8.2 & Appendix D.3: Distributional Filtered $\delta_2$ and Analogy with $\bar{\gamma}_2$

This module formalizes Definition 8.4 (`def:filtered-delta2`) and Proposition 8.5
(`prop:delta2-gamma2-connection`, proved in Appendix D.3) of arXiv:2610.06835:

- `distDelta2`: the distributional filtered $\delta_2$ measure
  `\bar{\delta}_2^\mu(A, B | {S_i}) := sup_{c > 1} (-2 log F_c(A ⊙ |μ⟩⟨μ|, B ⊙ |μ⟩⟨μ|)) / log c`
  (valued in `EReal`, taking `⊤` if `F_c = 0` for some `c > 1`).
- `matLog`: spectral matrix logarithm for Hermitian matrices, together with unitary invariance
  (`matLog_eq_of_unitary_diag`), inversion (`matLog_posDef_inv`), scaling (`matLog_smul`),
  sign-filter commutation (`matLog_hadamard_signFilterMat`), operator monotonicity (`matLog_mono`,
  proved via iterated square-root monotonicity `posSemidef_le_of_sq_le`), and trace-log Jensen's
  inequality (`hsInnerRe_matLog_le_log`).
- `delta2_gamma2_connection` (`prop:delta2-gamma2-connection`): for Gram matrices `Φ, Ψ`,
  `(1/2) \bar{\gamma}_2^\mu(Φ - Ψ) = sup_{c > 1} (1 - F_c²) / (c - 1) = \bar{\delta}_2^\mu(Φ, Ψ)`.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Topology

public section

/-! ### Definition 8.4: Distributional filtered $\delta_2$ measure -/

section DistDelta2Def

/-- Definition 8.4 (`def:filtered-delta2`): the distributional filtered `δ_2` measure
`\bar{δ}_2^μ(A, B | {S_i}) = sup_{c > 1} (-2 log F_c(A ⊙ |μ⟩⟨μ|, B ⊙ |μ⟩⟨μ| | {S_i})) / log c`
in `EReal`, taking `⊤` whenever `F_c = 0` for some `c > 1`. Note that the ratio
`(-2 log F_c) / log c` is independent of the logarithm base. -/
@[expose] noncomputable def distDelta2 {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) (A B : Matrix Dom Dom ℂ) : EReal :=
  ⨆ (c : ℝ) (_ : 1 < c),
    let f := filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)
    if f = 0 then (⊤ : EReal) else (((-2 * Real.log f / Real.log c : ℝ) : EReal))

lemma distDelta2_def {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) (A B : Matrix Dom Dom ℂ) :
    distDelta2 inp μ A B = ⨆ (c : ℝ) (_ : 1 < c),
      let f := filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)
      if f = 0 then (⊤ : EReal) else (((-2 * Real.log f / Real.log c : ℝ) : EReal)) := rfl

/-- Ratio helper for a single `c > 1` in `distDelta2`. -/
lemma le_distDelta2_of_gt_one {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) (A B : Matrix Dom Dom ℂ) {c : ℝ} (hc : 1 < c) :
    (let f := filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)
      if f = 0 then (⊤ : EReal) else (((-2 * Real.log f / Real.log c : ℝ) : EReal))) ≤
      distDelta2 inp μ A B :=
  le_iSup₂_of_le c hc le_rfl

/-- Upper-bound characterization of `distDelta2` by a real number `M`. -/
lemma distDelta2_le_coe_iff {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    (inp : Dom → ι → Bool) (μ : Dom → ℝ) (A B : Matrix Dom Dom ℂ) (M : ℝ) :
    distDelta2 inp μ A B ≤ (M : EReal) ↔
      ∀ c : ℝ, 1 < c →
        let f := filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp)
        f ≠ 0 ∧ -2 * Real.log f / Real.log c ≤ M := by
  constructor
  · intro h c hc
    have hc_le := (le_distDelta2_of_gt_one inp μ A B hc).trans h
    dsimp only at hc_le ⊢
    by_cases hf : filteredFidelity c (A ⊙ distProj μ) (B ⊙ distProj μ) (signFilterMat inp) = 0
    · simp only [hf, ↓reduceIte] at hc_le
      exact absurd hc_le (not_le_of_gt (EReal.coe_lt_top M))
    · simp only [hf, ↓reduceIte] at hc_le
      exact ⟨hf, EReal.coe_le_coe_iff.mp hc_le⟩
  · intro h
    refine iSup₂_le fun c hc => ?_
    obtain ⟨hf, hle⟩ := h c hc
    dsimp only at hf hle ⊢
    simp only [hf, ↓reduceIte]
    exact EReal.coe_le_coe_iff.mpr hle

end DistDelta2Def

/-! ### Matrix logarithm and its operator properties -/

section MatrixLog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral matrix logarithm for Hermitian matrices (zero on non-Hermitian matrices). -/
@[expose] noncomputable def matLog (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  else 0

lemma matLog_isHermitian (A : Matrix ι ι ℂ) : (matLog A).IsHermitian := by
  unfold matLog
  split_ifs with hA
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdiag : (Matrix.diagonal fun i => (Real.log (hA.eigenvalues i) : ℂ)).map (starRingEnd ℂ) =
        Matrix.diagonal fun i => (Real.log (hA.eigenvalues i) : ℂ) := by
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    have hdiag' : Matrix.diagonal (star fun i => (Real.log (hA.eigenvalues i) : ℂ)) =
        Matrix.diagonal fun i => (Real.log (hA.eigenvalues i) : ℂ) := by
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    rw [hdiag', Matrix.mul_assoc]
  · exact isHermitian_zero

/-- Unitary diagonalization formula for `matLog`: if `A = U * diag(d) * Uᴴ` with `U` unitary and
real diagonal entries `d`, then `matLog A = U * diag(log ∘ d) * Uᴴ`. -/
lemma matLog_eq_of_unitary_diag {U A : Matrix ι ι ℂ} {d : ι → ℝ}
    (hU : U ∈ unitaryGroup ι ℂ) (hA_eq : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    matLog A = U * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * Uᴴ := by
  have hA : A.IsHermitian := by
    rw [hA_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdiag : Matrix.diagonal (star fun i => (d i : ℂ)) =
        Matrix.diagonal fun i => (d i : ℂ) := by
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    rw [hdiag, Matrix.mul_assoc]
  unfold matLog
  simp only [hA, ↓reduceDIte]
  let V : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ unitaryGroup ι ℂ := hA.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hVV : V * Vᴴ = 1 := (mem_unitaryGroup_iff).mp hV
  have hVhV : Vᴴ * V = 1 := (mem_unitaryGroup_iff').mp hV
  have hV_spec : Vᴴ * A * V = Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Function.comp_def] using h
  have hA_V : A = V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ := by
    rw [← hV_spec]
    calc A = (V * Vᴴ) * A * (V * Vᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  let W : Matrix ι ι ℂ := Uᴴ * V
  have hcomm : Matrix.diagonal (fun i => (d i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    calc Matrix.diagonal (fun i => (d i : ℂ)) * W
        = (Uᴴ * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * V) := by
            rw [hUhU, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) * V := by
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * A * V := by rw [hA_eq]
      _ = Uᴴ * (V * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Vᴴ) * V := by
            conv_lhs => rw [hA_V]
      _ = (Uᴴ * V) * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
            rw [hVhV, Matrix.mul_one]
  have hcomm_log : Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => (Real.log (hA.eigenvalues j) : ℂ)) := by
    ext i j
    have hij := congr_fun (congr_fun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hWij : W i j = 0
    · simp [hWij]
    · have hd_eq : (d i : ℂ) = (hA.eigenvalues j : ℂ) := by
        have hsub : ((d i : ℂ) - (hA.eigenvalues j : ℂ)) * W i j = 0 := by linear_combination hij
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hWij)
      have hr : d i = hA.eigenvalues j := Complex.ofReal_injective hd_eq
      rw [hr, mul_comm]
  calc V * Matrix.diagonal (fun j => (Real.log (hA.eigenvalues j) : ℂ)) * Vᴴ
      = (U * Uᴴ) * V * Matrix.diagonal (fun j => (Real.log (hA.eigenvalues j) : ℂ)) * Vᴴ := by
          rw [hUU, Matrix.one_mul]
    _ = U * (W * Matrix.diagonal (fun j => (Real.log (hA.eigenvalues j) : ℂ))) * Vᴴ := by
          simp only [W, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * W) * Vᴴ := by rw [← hcomm_log]
    _ = U * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * Uᴴ * (V * Vᴴ) := by
          simp only [W, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * Uᴴ := by rw [hVV, Matrix.mul_one]

/-- Spectral factorization of any Hermitian matrix `A = U * diag(λ) * Uᴴ`. -/
lemma isHermitian_eq_unitary_diag {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2
  have hspec : Uᴴ * A * U = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Function.comp_def] using hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [← hspec]
  calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]

lemma matLog_posDef_inv {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    matLog A⁻¹ = -matLog A := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hA_eq : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_eq_unitary_diag hA.isHermitian
  have hAinv_eq : A⁻¹ =
      U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => arg 1; rw [hA_eq]
    calc (U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))) *
            Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext x y; by_cases hxy : x = y
            · subst hxy
              have hne : hA.isHermitian.eigenvalues x ≠ 0 := ne_of_gt (hA.eigenvalues_pos x)
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
                mul_inv_cancel₀ hne, Complex.ofReal_one]
            · simp [hxy]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  rw [matLog_eq_of_unitary_diag hU hAinv_eq, matLog_eq_of_unitary_diag hU hA_eq]
  have hdiag_neg : Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i)⁻¹ : ℂ)) =
      -Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [Real.log_inv]
    · simp [hxy]
  rw [hdiag_neg, Matrix.mul_neg, Matrix.neg_mul]

lemma matLog_smul {c : ℝ} (hc : 0 < c) {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    matLog ((c : ℂ) • A) = matLog A + (Real.log c : ℂ) • (1 : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hA_eq : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_eq_unitary_diag hA.isHermitian
  have hcA_eq : (c : ℂ) • A =
      U * Matrix.diagonal (fun i => (((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
    conv_lhs => rw [hA_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy, Complex.ofReal_mul]
  rw [matLog_eq_of_unitary_diag hU hcA_eq, matLog_eq_of_unitary_diag hU hA_eq]
  have hdiag_add : Matrix.diagonal (fun i => (Real.log (c * hA.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) +
      (Real.log c : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext x y; by_cases hxy : x = y
    · subst hxy
      simp [Real.log_mul (ne_of_gt hc) (ne_of_gt (hA.eigenvalues_pos x)), add_comm]
    · simp [hxy]
  rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hUU]

lemma matLog_conj_unitary {D A : Matrix ι ι ℂ} (hD : D ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian) :
    matLog (D * A * Dᴴ) = D * matLog A * Dᴴ := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hA.eigenvectorUnitary.2
  have hDU : D * U ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ hD hU
  have hA_eq : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_eq_unitary_diag hA
  have hDAD_eq : D * A * Dᴴ =
      (D * U) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (D * U)ᴴ := by
    conv_lhs => rw [hA_eq]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [matLog_eq_of_unitary_diag hDU hDAD_eq, matLog_eq_of_unitary_diag hU hA_eq,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma matLog_hadamard_signFilterMat {κ : Type*} (inp : ι → κ → Bool) (i : κ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    matLog (A ⊙ signFilterMat inp i) = matLog A ⊙ signFilterMat inp i := by
  have hD : signDiagMat inp i ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, signDiagMat_conjTranspose,
      signDiagMat_mul_self]
  rw [hadamard_signFilterMat_eq_conj, hadamard_signFilterMat_eq_conj]
  simpa only [signDiagMat_conjTranspose] using matLog_conj_unitary hD hA

/-- Iterated matrix square root `A^{1/2^m}` via `CFC.sqrt`. -/
private noncomputable def matIterSqrt : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, A => A
  | m + 1, A => CFC.sqrt (matIterSqrt m A)

private lemma matIterSqrt_posDef (m : ℕ) {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (matIterSqrt m A).PosDef := by
  induction m with
  | zero => exact hA
  | succ m ih => exact posDef_cfc_sqrt ih

private lemma matIterSqrt_mono (m : ℕ) {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matIterSqrt m A ≤ matIterSqrt m B := by
  induction m with
  | zero => exact hAB
  | succ m ih =>
    have hAm : (matIterSqrt m A).PosDef := matIterSqrt_posDef m hA
    have hBm : (matIterSqrt m B).PosDef := matIterSqrt_posDef m hB
    have hSA_psd : (CFC.sqrt (matIterSqrt m A)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hSB_pd : (CFC.sqrt (matIterSqrt m B)).PosDef := posDef_cfc_sqrt hBm
    refine posSemidef_le_of_sq_le hSA_psd hSB_pd ?_
    change CFC.sqrt (matIterSqrt m A) * CFC.sqrt (matIterSqrt m A) ≤
      CFC.sqrt (matIterSqrt m B) * CFC.sqrt (matIterSqrt m B)
    rw [CFC.sqrt_mul_sqrt_self _ hAm.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hBm.posSemidef.nonneg]
    exact ih

private lemma matIterSqrt_unitary_diag (m : ℕ) {U A : Matrix ι ι ℂ} {d : ι → ℝ}
    (hU : U ∈ unitaryGroup ι ℂ) (hd : ∀ i, 0 < d i)
    (hA_eq : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    matIterSqrt m A =
      U * Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ m) : ℝ) : ℂ)) * Uᴴ := by
  have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  induction m with
  | zero => simpa [matIterSqrt] using hA_eq
  | succ m ih =>
    change CFC.sqrt (matIterSqrt m A) = _
    let X : Matrix ι ι ℂ :=
      U * Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ)) * Uᴴ
    have hX_psd : X.PosSemidef := by
      have hd_psd : (Matrix.diagonal (fun i =>
          ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact Complex.zero_le_real.mpr (le_of_lt (Real.rpow_pos_of_pos (hd i) _))
      have hX_rew : X = (Uᴴ)ᴴ *
          Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ)) * Uᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hX_rew]
      exact hd_psd.conjTranspose_mul_mul_same Uᴴ
    have hX_sq : X * X = matIterSqrt m A := by
      rw [ih]
      calc X * X
          = U * (Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ))) *
              Uᴴ := by simp only [X, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ (m + 1)) : ℝ) : ℂ))) * Uᴴ := by
              rw [hUhU, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => ((d i ^ ((1 / 2 : ℝ) ^ m) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext x y; by_cases hxy : x = y
              · subst hxy
                simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
                congr 1
                rw [← Real.rpow_add (hd x), pow_succ]
                congr 1; ring
              · simp [hxy]
    rw [← hX_sq]
    exact CFC.sqrt_mul_self X hX_psd.nonneg

/-- Scalar limit `2^m (λ^{1/2^m} - 1) → log λ` for `λ > 0`. -/
private lemma tendsto_two_pow_mul_rpow_sub_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * (lam ^ ((1 / 2 : ℝ) ^ m) -
      1)) atTop (𝓝 (Real.log lam)) := by
  let f : ℝ → ℝ := fun t => Real.exp (t * Real.log lam)
  have hf : HasDerivAt f (Real.log lam) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log lam) (1 * Real.log lam) 0 :=
      (hasDerivAt_id 0).mul_const (Real.log lam)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log lam))
        (Real.exp (0 * Real.log lam) * (1 * Real.log lam)) 0 := h1.exp
    simpa [f] using h2
  have hslope : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[≠] 0) (𝓝 (Real.log lam)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf
    refine h.congr fun t => ?_
    simp [slope_def_field]
  have ht : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Filter.Eventually.of_forall fun m =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (by positivity))⟩
  have hcomp := hslope.comp ht
  refine hcomp.congr fun m => ?_
  dsimp only [Function.comp_def, f]
  rw [zero_mul, Real.exp_zero, Real.rpow_def_of_pos hlam, mul_comm (Real.log lam)]
  have h2m : ((1 / 2 : ℝ) ^ m) = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
  rw [h2m, div_inv_eq_mul, mul_comm]

/-- Operator monotonicity of the matrix logarithm: `0 ≺ A ⪯ B → matLog A ⪯ matLog B`. -/
theorem matLog_mono {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matLog A ≤ matLog B := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(matLog_isHermitian B).sub (matLog_isHermitian A), fun v => ?_⟩
  have hquad_tendsto : ∀ (M : Matrix ι ι ℂ) (hM : M.PosDef),
      Tendsto (fun m : ℕ =>
          (2 : ℝ) ^ m * ((star v ⬝ᵥ (matIterSqrt m M *ᵥ v)).re - (star v ⬝ᵥ v).re))
        atTop (𝓝 (star v ⬝ᵥ (matLog M *ᵥ v)).re) := by
    intro M hM
    let U : Matrix ι ι ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU : U ∈ unitaryGroup ι ℂ := hM.isHermitian.eigenvectorUnitary.2
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    have hM_eq : M = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
      isHermitian_eq_unitary_diag hM.isHermitian
    let w : ι → ℂ := Uᴴ *ᵥ v
    have hquad_diag : ∀ g : ι → ℝ,
        (star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) *ᵥ v)).re =
          ∑ i : ι, ‖w i‖ ^ 2 * g i := by
      intro g
      have h1 : star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) *ᵥ v) =
          star w ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) *ᵥ w) := by
        calc star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) *ᵥ v)
            = star v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) *ᵥ w)) := by
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) *ᵥ w) := by
                rw [dotProduct_mulVec]
          _ = star w ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) *ᵥ w) := by
                have hstar : star w = star v ᵥ* U := by
                  ext j
                  simp only [w, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
                    Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
                  refine Finset.sum_congr rfl fun k _ => mul_comm _ _
                rw [hstar]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Matrix.mulVec_diagonal]
      rw [← mul_assoc, mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hvv : (star v ⬝ᵥ v).re = ∑ i : ι, ‖w i‖ ^ 2 := by
      have h := hquad_diag (fun _ => (1 : ℝ))
      simpa [hUU] using h
    have hlog_eq : (star v ⬝ᵥ (matLog M *ᵥ v)).re =
        ∑ i : ι, ‖w i‖ ^ 2 * Real.log (hM.isHermitian.eigenvalues i) := by
      rw [matLog_eq_of_unitary_diag hU hM_eq, hquad_diag]
    rw [hlog_eq]
    have hsum_tendsto : Tendsto (fun m : ℕ =>
        ∑ i : ι, ‖w i‖ ^ 2 * ((2 : ℝ) ^ m *
          ((hM.isHermitian.eigenvalues i) ^ ((1 / 2 : ℝ) ^ m) - 1)))
        atTop (𝓝 (∑ i : ι, ‖w i‖ ^ 2 * Real.log (hM.isHermitian.eigenvalues i))) := by
      have hstep : ∀ s : Finset ι, Tendsto (fun m : ℕ =>
          ∑ i ∈ s, ‖w i‖ ^ 2 * ((2 : ℝ) ^ m *
            ((hM.isHermitian.eigenvalues i) ^ ((1 / 2 : ℝ) ^ m) - 1)))
          atTop (𝓝 (∑ i ∈ s, ‖w i‖ ^ 2 * Real.log (hM.isHermitian.eigenvalues i))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (tendsto_const_nhds.mul
            (tendsto_two_pow_mul_rpow_sub_one (hM.eigenvalues_pos a))).add ih
      exact hstep Finset.univ
    refine hsum_tendsto.congr fun m => ?_
    rw [matIterSqrt_unitary_diag m hU hM.eigenvalues_pos hM_eq, hquad_diag, hvv,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hle_m : ∀ m : ℕ,
      (2 : ℝ) ^ m * ((star v ⬝ᵥ (matIterSqrt m A *ᵥ v)).re - (star v ⬝ᵥ v).re) ≤
      (2 : ℝ) ^ m * ((star v ⬝ᵥ (matIterSqrt m B *ᵥ v)).re - (star v ⬝ᵥ v).re) := fun m => by
    have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.le_iff.mp (matIterSqrt_mono m hA hB hAB))).2 v
    have hre := (Complex.nonneg_iff.mp hdiff).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hre_le : (star v ⬝ᵥ (matLog A *ᵥ v)).re ≤ (star v ⬝ᵥ (matLog B *ᵥ v)).re :=
    le_of_tendsto_of_tendsto' (hquad_tendsto A hA) (hquad_tendsto B hB) hle_m
  have him_zero : (star v ⬝ᵥ ((matLog B - matLog A) *ᵥ v)).im = 0 := by
    have hH : (matLog B - matLog A).IsHermitian :=
      (matLog_isHermitian B).sub (matLog_isHermitian A)
    have hconj : star (star v ⬝ᵥ ((matLog B - matLog A) *ᵥ v)) =
        star v ⬝ᵥ ((matLog B - matLog A) *ᵥ v) := by
      calc star (star v ⬝ᵥ ((matLog B - matLog A) *ᵥ v))
          = star ((matLog B - matLog A) *ᵥ v) ⬝ᵥ v := by
              rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star v ᵥ* (matLog B - matLog A)ᴴ) ⬝ᵥ v := by
              rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ ((matLog B - matLog A) *ᵥ v) := by
              rw [hH.eq, dotProduct_mulVec]
    have him := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, him_zero.symm⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

/-- Trace-log Jensen's inequality: for `Γ ≻ 0` and `A ⪰ 0` with `Tr(A) = 1`,
`0 < ⟨Γ, A⟩` and `⟨log Γ, A⟩ ≤ log ⟨Γ, A⟩`. -/
lemma hsInnerRe_matLog_le_log {Γ A : Matrix ι ι ℂ}
    (hΓ : Γ.PosDef) (hA : A.PosSemidef) (htr : A.trace.re = 1) :
    0 < hsInnerRe Γ A ∧ hsInnerRe (matLog Γ) A ≤ Real.log (hsInnerRe Γ A) := by
  let U : Matrix ι ι ℂ := (hΓ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hΓ.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hΓ_eq : Γ = U * Matrix.diagonal (fun i => (hΓ.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_eq_unitary_diag hΓ.isHermitian
  let B : Matrix ι ι ℂ := Uᴴ * A * U
  have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same U
  have hB_diag_nn : ∀ i : ι, 0 ≤ (B i i).re := fun i => by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2 (Pi.single i 1)
    have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq] at hq
    exact (Complex.nonneg_iff.mp hq).1
  have hB_tr : ∑ i : ι, (B i i).re = 1 := by
    have h1 : B.trace = A.trace := by
      calc (Uᴴ * A * U).trace = (U * Uᴴ * A).trace := by rw [Matrix.trace_mul_cycle]
        _ = A.trace := by rw [hUU, Matrix.one_mul]
    rw [← htr, ← h1, Matrix.trace, Complex.re_sum]; rfl
  have hhs_diag : ∀ g : ι → ℝ,
      hsInnerRe (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) A =
        ∑ i : ι, (B i i).re * g i := fun g => by
    have hH : (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
      have hd : Matrix.diagonal (star fun i => (g i : ℂ)) = Matrix.diagonal (fun i => (g i : ℂ)) :=
        by ext x y; by_cases hxy : x = y <;> simp [hxy]
      rw [hd, Matrix.mul_assoc]
    have htr_eq : hsInner (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) A =
        (Matrix.diagonal (fun i => (g i : ℂ)) * B).trace := by
      rw [hsInner_def, hH.eq]
      calc (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ * A).trace
          = (U * (Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ * A)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ * A * U).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun i => (g i : ℂ)) * B).trace := by
              simp only [B, Matrix.mul_assoc]
    rw [hsInnerRe_def, htr_eq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  have hΓA : hsInnerRe Γ A = ∑ i : ι, (B i i).re * hΓ.isHermitian.eigenvalues i := by
    conv_lhs => rw [hΓ_eq]
    exact hhs_diag hΓ.isHermitian.eigenvalues
  have hlogΓA : hsInnerRe (matLog Γ) A =
      ∑ i : ι, (B i i).re * Real.log (hΓ.isHermitian.eigenvalues i) := by
    rw [matLog_eq_of_unitary_diag hU hΓ_eq]
    exact hhs_diag (fun i => Real.log (hΓ.isHermitian.eigenvalues i))
  have hpos : 0 < hsInnerRe Γ A := by
    rw [hΓA]
    have hex : ∃ i₀ : ι, 0 < (B i₀ i₀).re := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ i : ι, (B i i).re ≤ 0 :=
        Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (hΓ.eigenvalues_pos i₀))
      (Finset.single_le_sum (fun i _ => mul_nonneg (hB_diag_nn i) (le_of_lt (hΓ.eigenvalues_pos i)))
        (Finset.mem_univ i₀))
  refine ⟨hpos, ?_⟩
  set S : ℝ := hsInnerRe Γ A
  have hterm : ∀ i : ι,
      (B i i).re * (Real.log (hΓ.isHermitian.eigenvalues i) - Real.log S) ≤
        (B i i).re * (hΓ.isHermitian.eigenvalues i / S - 1) := fun i => by
    refine mul_le_mul_of_nonneg_left ?_ (hB_diag_nn i)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hΓ.eigenvalues_pos i) hpos)
    rwa [Real.log_div (ne_of_gt (hΓ.eigenvalues_pos i)) (ne_of_gt hpos)] at hlog
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hL : ∑ i : ι, (B i i).re * (Real.log (hΓ.isHermitian.eigenvalues i) - Real.log S) =
      hsInnerRe (matLog Γ) A - Real.log S := by
    rw [hlogΓA]
    calc ∑ i : ι, (B i i).re * (Real.log (hΓ.isHermitian.eigenvalues i) - Real.log S)
        = (∑ i : ι, (B i i).re * Real.log (hΓ.isHermitian.eigenvalues i)) -
            (∑ i : ι, (B i i).re) * Real.log S := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : ι, (B i i).re * Real.log (hΓ.isHermitian.eigenvalues i)) - Real.log S := by
              rw [hB_tr, one_mul]
  have hR : ∑ i : ι, (B i i).re * (hΓ.isHermitian.eigenvalues i / S - 1) = 0 := by
    calc ∑ i : ι, (B i i).re * (hΓ.isHermitian.eigenvalues i / S - 1)
        = (∑ i : ι, (B i i).re * hΓ.isHermitian.eigenvalues i) / S - ∑ i : ι, (B i i).re := by
              rw [Finset.sum_div, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = S / S - 1 := by rw [← hΓA, hB_tr]
      _ = 0 := by rw [div_self (ne_of_gt hpos), sub_self]
  linarith

end MatrixLog

/-! ### Proposition 8.5 (`prop:delta2-gamma2-connection`, Appendix D.3) -/

section Delta2Gamma2

/-- Helper: eigenvalues of a Hermitian matrix are bounded in absolute value by `opNorm`. -/
private lemma abs_eigenvalue_le_opNorm {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    {Γ : Matrix Dom Dom ℂ} (hΓ : Γ.IsHermitian) (i : Dom) :
    |hΓ.eigenvalues i| ≤ opNorm Γ := by
  have hle := (opNorm_le_iff_loewner hΓ (opNorm_nonneg Γ)).mp le_rfl
  let v : Dom → ℂ := (hΓ.eigenvectorBasis i).ofLp
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := hΓ.eigenvectorBasis.orthonormal.1 i
    have hsq : (star v ⬝ᵥ v).re = 1 := by
      have heuc : (star v ⬝ᵥ v).re = ‖hΓ.eigenvectorBasis i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [v, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [heuc, h1, one_pow]
    have him : (star v ⬝ᵥ v).im = 0 := by
      rw [dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_im]
    exact Complex.ext (by simpa using hsq) (by simpa using him)
  have hΓv : Γ *ᵥ v = (hΓ.eigenvalues i : ℂ) • v := by
    ext x
    have h := congr_fun (hΓ.mulVec_eigenvectorBasis i) x
    simpa [v, Complex.real_smul] using h
  have hq : star v ⬝ᵥ (Γ *ᵥ v) = (hΓ.eigenvalues i : ℂ) := by
    rw [hΓv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have hupper : hΓ.eigenvalues i ≤ opNorm Γ := by
    have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hle.2)).2 v
    have hre := (Complex.nonneg_iff.mp hdiff).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      hv_norm, hq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_re] at hre
    linarith
  have hlower : -opNorm Γ ≤ hΓ.eigenvalues i := by
    have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hle.1)).2 v
    have hre := (Complex.nonneg_iff.mp hdiff).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
      dotProduct_smul, Matrix.one_mulVec, hv_norm, hq, smul_eq_mul, mul_one, sub_neg_eq_add,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Helper for Step 3 of Proposition 8.5: for every Hermitian `Γ` with `‖Γ ⊙ Δ_i‖ ≤ 1`,
`⟨Γ, (Φ - Ψ) ⊙ |μ⟩⟨μ|⟩ ≤ 2 R`. -/
private lemma gamma2_hermitian_le_two_mul_R {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ}
    {Φ Ψ Γ : Matrix Dom Dom ℂ}
    (hA_psd : (Φ ⊙ distProj μ).PosSemidef) (hB_psd : (Ψ ⊙ distProj μ).PosSemidef)
    (hA_tr : (Φ ⊙ distProj μ).trace.re = 1) (hB_tr : (Ψ ⊙ distProj μ).trace.re = 1)
    (hΓ : Γ.IsHermitian) (hfilt : ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1)
    {R : ℝ}
    (hR_ub : ∀ c : ℝ, 1 < c →
      (1 - filteredFidelity c (Φ ⊙ distProj μ) (Ψ ⊙ distProj μ) (signFilterMat inp) ^ 2) /
        (c - 1) ≤ R) :
    hsInnerRe Γ ((Φ - Ψ) ⊙ distProj μ) ≤ 2 * R := by
  let A := Φ ⊙ distProj μ
  let B := Ψ ⊙ distProj μ
  let a : ℝ := hsInnerRe Γ A
  let b : ℝ := hsInnerRe Γ B
  have hab : hsInnerRe Γ ((Φ - Ψ) ⊙ distProj μ) = a - b := by
    have hAB_eq : (Φ - Ψ) ⊙ distProj μ = A - B := by
      ext x y; simp [A, B, Matrix.hadamard_apply, sub_mul]
    rw [hAB_eq]; simp [a, b, hsInnerRe_def, hsInner_sub_right]
  rw [hab]
  let M : ℝ := opNorm Γ + 1
  have hM_ge1 : 1 ≤ M := by linarith [opNorm_nonneg Γ]
  have hM_pos : 0 < M := by linarith
  let C : ℝ := |2 * M ^ 2 - a * b| + 2 * |a| * M ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hbound_t : ∀ t : ℝ, 0 < t → t < 1 / (2 * M) →
      (1 - t * M) * ((a - b) / 2 - (C / 2) * t) ≤ R := by
    intro t ht_pos ht_lt
    have htM_lt : t * M < 1 / 2 := by
      have h1 : t * M < 1 / (2 * M) * M := mul_lt_mul_of_pos_right ht_lt hM_pos
      have h2 : 1 / (2 * M) * M = 1 / 2 := by field_simp
      linarith
    have h1tM_pos : 0 < 1 - t * M := by linarith
    have ht_le1 : t ≤ 1 := by nlinarith
    let Γt : Matrix Dom Dom ℂ := (1 : Matrix Dom Dom ℂ) - (t : ℂ) • Γ
    let U : Matrix Dom Dom ℂ := (hΓ.eigenvectorUnitary : Matrix Dom Dom ℂ)
    have hU : U ∈ unitaryGroup Dom ℂ := hΓ.eigenvectorUnitary.2
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    have hΓ_eq : Γ = U * Matrix.diagonal (fun i => (hΓ.eigenvalues i : ℂ)) * Uᴴ :=
      isHermitian_eq_unitary_diag hΓ
    have h1_eq : (1 : Matrix Dom Dom ℂ) =
      U * Matrix.diagonal (fun _ : Dom => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hΓt_eq : Γt = U * Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i : ℝ) : ℂ))) *
        Uᴴ := by
      dsimp only [Γt]
      conv_lhs => rw [h1_eq, hΓ_eq]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext x y; by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    have heig_bound : ∀ i : Dom, |hΓ.eigenvalues i| ≤ M := fun i =>
      (abs_eigenvalue_le_opNorm hΓ i).trans (by linarith)
    have h1tl_ge : ∀ i : Dom, 1 - t * M ≤ 1 - t * hΓ.eigenvalues i := fun i => by
      have h := (abs_le.mp (heig_bound i)).2; nlinarith
    have h1tl_pos : ∀ i : Dom, 0 < 1 - t * hΓ.eigenvalues i := fun i => by
      linarith [h1tl_ge i]
    have hΓt_ge : (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) ≤ Γt := by
      rw [hΓt_eq, Matrix.le_iff]
      have hsc : (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) =
          U * Matrix.diagonal (fun _ : Dom => ((1 - t * M : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [h1_eq]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext x y; by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      rw [hsc, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd_psd : (Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) -
          Matrix.diagonal (fun _ : Dom => ((1 - t * M : ℝ) : ℂ))).PosSemidef := by
        have hrew : Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) -
            Matrix.diagonal (fun _ : Dom => ((1 - t * M : ℝ) : ℂ)) =
            Matrix.diagonal (fun i => (((t * M - t * hΓ.eigenvalues i : ℝ) : ℂ))) := by
          ext x y; by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hrew, Matrix.posSemidef_diagonal_iff]
        intro i; exact Complex.zero_le_real.mpr (by linarith [h1tl_ge i])
      have hrewU : U * (Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) -
          Matrix.diagonal (fun _ : Dom => ((1 - t * M : ℝ) : ℂ))) * Uᴴ =
          (Uᴴ)ᴴ * (Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) -
          Matrix.diagonal (fun _ : Dom => ((1 - t * M : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hrewU]; exact hd_psd.conjTranspose_mul_mul_same Uᴴ
    have hΓt_pd : Γt.PosDef := by
      have h1 : ((((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ)).PosDef :=
        Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨h1tM_pos, rfl⟩)
      have h2 : (Γt - (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ)).PosSemidef :=
        Matrix.le_iff.mp hΓt_ge
      have hrew : Γt = (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) +
          (Γt - (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ)) := by abel
      rw [hrew]; exact h1.add_posSemidef h2
    let ct : ℝ := 1 + 2 * t / (1 - t * M)
    have hct_gt1 : 1 < ct := by
      dsimp only [ct]; linarith [div_pos (by linarith : 0 < 2 * t) h1tM_pos]
    have hΓt_filt : ∀ i : ι, Γt ⊙ signFilterMat inp i ≤ (ct : ℂ) • Γt := fun i => by
      have hhad : Γt ⊙ signFilterMat inp i =
          Γt + (((2 * t : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i) := by
        ext x y
        simp only [Γt, Matrix.hadamard_apply, signFilterMat_eq_allOnes_sub, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp [disagreeMat_apply]
        · simp [hxy]; ring
      rw [hhad]
      have hM_herm : (Γ ⊙ disagreeMat inp i).IsHermitian := by
        ext x y
        have h1 := congr_fun (congr_fun hΓ.eq x) y
        have h2 := congr_fun (congr_fun (disagreeMat_isHermitian inp i).eq x) y
        simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply] at h1 h2 ⊢
        rw [star_mul', h1, h2]
      have hΔ_le1 : Γ ⊙ disagreeMat inp i ≤ (1 : Matrix Dom Dom ℂ) := by
        have := ((opNorm_le_iff_loewner hM_herm zero_le_one).mp (hfilt i)).2
        simpa using this
      have h1_le_Γt : (1 : Matrix Dom Dom ℂ) ≤ (((1 - t * M)⁻¹ : ℝ) : ℂ) • Γt := by
        rw [Matrix.le_iff]
        have hsc := (Matrix.le_iff.mp hΓt_ge).smul
          (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr h1tM_pos)))
        have hrew : (((1 - t * M)⁻¹ : ℝ) : ℂ) •
            (Γt - (((1 - t * M : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ)) =
            (((1 - t * M)⁻¹ : ℝ) : ℂ) • Γt - 1 := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt h1tM_pos),
            Complex.ofReal_one, one_smul]
        rwa [hrew] at hsc
      have hterm_le : (((2 * t : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i) ≤
          (((2 * t / (1 - t * M) : ℝ) : ℂ)) • Γt := by
        have h1 := (Matrix.le_iff.mp (hΔ_le1.trans h1_le_Γt)).smul
          (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ 2 * t))
        rw [Matrix.le_iff]
        have hrew : (((2 * t : ℝ) : ℂ)) • ((((1 - t * M)⁻¹ : ℝ) : ℂ) • Γt -
            Γ ⊙ disagreeMat inp i) =
            (((2 * t / (1 - t * M) : ℝ) : ℂ)) • Γt -
            (((2 * t : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i) := by
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv]
        rwa [hrew] at h1
      rw [Matrix.le_iff]
      have hrew : (ct : ℂ) • Γt - (Γt + (((2 * t : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i)) =
          (((2 * t / (1 - t * M) : ℝ) : ℂ)) • Γt -
          (((2 * t : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i) := by
        ext x y; simp [ct]; ring
      rw [hrew]; exact Matrix.le_iff.mp hterm_le
    have hΓt_inv_le : Γt⁻¹ ≤ (1 : Matrix Dom Dom ℂ) + (t : ℂ) • Γ +
        (((2 * t ^ 2 * M ^ 2 : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) := by
      have hΓt_inv : Γt⁻¹ =
          U * Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hΓt_eq]
        calc (U * Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) *
                (Uᴴ * U) *
                Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => ((1 - t * hΓ.eigenvalues i : ℝ) : ℂ)) *
                Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
                rw [hUhU, Matrix.mul_one]
          _ = U * 1 * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext x y; by_cases hxy : x = y
                · subst hxy
                  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
                    ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (h1tl_pos x)),
                    Complex.ofReal_one]
                · simp [hxy]
          _ = 1 := by rw [Matrix.mul_one, hUU]
      have hRHS_eq : (1 : Matrix Dom Dom ℂ) + (t : ℂ) • Γ +
          (((2 * t ^ 2 * M ^ 2 : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ) =
          U * Matrix.diagonal (fun i =>
            (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 : ℝ) : ℂ))) * Uᴴ := by
        conv_lhs => rw [h1_eq, hΓ_eq]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext x y; by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      rw [hΓt_inv, hRHS_eq, Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd_psd : (Matrix.diagonal (fun i =>
          (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 : ℝ) : ℂ))) -
          Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))).PosSemidef := by
        have hrew : Matrix.diagonal (fun i =>
            (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 : ℝ) : ℂ))) -
            Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ)) =
            Matrix.diagonal (fun i =>
              (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 -
                (1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))) := by
          ext x y; by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hrew, Matrix.posSemidef_diagonal_iff]
        intro i
        refine Complex.zero_le_real.mpr ?_
        have hden : 1 / 2 ≤ 1 - t * hΓ.eigenvalues i := by linarith [h1tl_ge i]
        have hsq_le : (hΓ.eigenvalues i) ^ 2 ≤ M ^ 2 := by
          have h := heig_bound i
          rw [← sq_abs (hΓ.eigenvalues i)]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have hdiff_eq : (1 - t * hΓ.eigenvalues i)⁻¹ - (1 + t * hΓ.eigenvalues i) =
            t ^ 2 * (hΓ.eigenvalues i) ^ 2 / (1 - t * hΓ.eigenvalues i) := by
          have hne : 1 - t * hΓ.eigenvalues i ≠ 0 := ne_of_gt (h1tl_pos i)
          field_simp; ring
        have hfrac_le : t ^ 2 * (hΓ.eigenvalues i) ^ 2 / (1 - t * hΓ.eigenvalues i) ≤
            2 * t ^ 2 * M ^ 2 := by
          rw [div_le_iff₀ (h1tl_pos i)]
          have h1 : t ^ 2 * (hΓ.eigenvalues i) ^ 2 ≤ t ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t)
          have h2 : t ^ 2 * M ^ 2 ≤ 2 * t ^ 2 * M ^ 2 * (1 - t * hΓ.eigenvalues i) := by
            have htm : 0 ≤ t ^ 2 * M ^ 2 := by positivity
            nlinarith
          linarith
        linarith
      have hrewU : U * (Matrix.diagonal (fun i =>
          (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 : ℝ) : ℂ))) -
          Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ =
          (Uᴴ)ᴴ * (Matrix.diagonal (fun i =>
          (((1 + t * hΓ.eigenvalues i + 2 * t ^ 2 * M ^ 2 : ℝ) : ℂ))) -
          Matrix.diagonal (fun i => (((1 - t * hΓ.eigenvalues i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hrewU]; exact hd_psd.conjTranspose_mul_mul_same Uᴴ
    have hF_le := filteredFidelity_le_of_posDef (A := A) (B := B) hΓt_pd hΓt_filt
    have hΓtA : hsInnerRe Γt A = 1 - t * a := by
      dsimp only [Γt, a]
      rw [hsInnerRe_def, hsInner_sub_left, hsInner_smul_left]
      have h1 : (hsInner (1 : Matrix Dom Dom ℂ) A).re = 1 := by simpa [hsInner_def] using hA_tr
      simp only [hsInnerRe_def, Complex.sub_re, Complex.mul_re, Complex.star_def,
        Complex.conj_ofReal,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1]
    have hΓtA_nn : 0 ≤ 1 - t * a := by
      rw [← hΓtA]; exact hsInnerRe_nonneg_of_posSemidef hΓt_pd.posSemidef hA_psd
    have hΓtB_le : hsInnerRe Γt⁻¹ B ≤ 1 + t * b + 2 * t ^ 2 * M ^ 2 := by
      have h := hsInnerRe_mono_left hΓt_inv_le hB_psd
      have hR_val : hsInnerRe ((1 : Matrix Dom Dom ℂ) + (t : ℂ) • Γ +
          (((2 * t ^ 2 * M ^ 2 : ℝ) : ℂ)) • (1 : Matrix Dom Dom ℂ)) B =
          1 + t * b + 2 * t ^ 2 * M ^ 2 := by
        dsimp only [b]
        rw [hsInnerRe_def, hsInner_add_left, hsInner_add_left, hsInner_smul_left,
          hsInner_smul_left]
        have h1 : (hsInner (1 : Matrix Dom Dom ℂ) B).re = 1 := by simpa [hsInner_def] using hB_tr
        simp only [hsInnerRe_def, Complex.add_re, Complex.mul_re, Complex.star_def,
          Complex.conj_ofReal,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, mul_one]
      rwa [hR_val] at h
    have hF2_le : filteredFidelity ct A B (signFilterMat inp) ^ 2 ≤
        1 - t * (a - b) + t ^ 2 * C := by
      have hF_nn := filteredFidelity_nonneg (le_of_lt hct_gt1) A B
        (signFilterMat_isGramMatrix inp)
      have hΓtB_nn := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓt_pd).posSemidef hB_psd
      have hsq : filteredFidelity ct A B (signFilterMat inp) ^ 2 ≤
          hsInnerRe Γt A * hsInnerRe Γt⁻¹ B := by
        calc filteredFidelity ct A B (signFilterMat inp) ^ 2
            ≤ Real.sqrt (hsInnerRe Γt A * hsInnerRe Γt⁻¹ B) ^ 2 :=
              pow_le_pow_left₀ hF_nn hF_le 2
          _ = hsInnerRe Γt A * hsInnerRe Γt⁻¹ B :=
              Real.sq_sqrt (mul_nonneg (hΓtA ▸ hΓtA_nn) hΓtB_nn)
      have hmul : hsInnerRe Γt A * hsInnerRe Γt⁻¹ B ≤
          (1 - t * a) * (1 + t * b + 2 * t ^ 2 * M ^ 2) := by
        rw [hΓtA]; exact mul_le_mul_of_nonneg_left hΓtB_le hΓtA_nn
      have hquad : (1 - t * a) * (1 + t * b + 2 * t ^ 2 * M ^ 2) ≤
          1 - t * (a - b) + t ^ 2 * C := by
        have h1 : 2 * M ^ 2 - a * b ≤ |2 * M ^ 2 - a * b| := le_abs_self _
        have h2 : -2 * t * a * M ^ 2 ≤ 2 * |a| * M ^ 2 := by
          have ha_le : -a ≤ |a| := neg_le_abs a
          have hta : t * (-a) ≤ |a| := by nlinarith [abs_nonneg a]
          nlinarith [sq_nonneg M]
        have hexp : (1 - t * a) * (1 + t * b + 2 * t ^ 2 * M ^ 2) =
            1 - t * (a - b) + t ^ 2 * ((2 * M ^ 2 - a * b) + (-2 * t * a * M ^ 2)) := by ring
        rw [hexp]
        have hC_ge : (2 * M ^ 2 - a * b) + (-2 * t * a * M ^ 2) ≤ C := by
          dsimp only [C]; linarith
        nlinarith [sq_nonneg t]
      linarith
    have hquot_ge : (1 - t * M) * ((a - b) / 2 - (C / 2) * t) ≤
        (1 - filteredFidelity ct A B (signFilterMat inp) ^ 2) / (ct - 1) := by
      have hct_sub : ct - 1 = 2 * t / (1 - t * M) := by dsimp only [ct]; ring
      rw [hct_sub, div_div_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * t)]
      have hnum : t * (a - b) - t ^ 2 * C ≤
          1 - filteredFidelity ct A B (signFilterMat inp) ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt h1tM_pos)
      linarith
    exact hquot_ge.trans (hR_ub ct hct_gt1)
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (a - b) / 2 - R
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let K : ℝ := M * (|a - b| / 2 + 1) + C / 2 + 1
  have hK_pos : 0 < K := by positivity
  let t : ℝ := min (1 / (4 * M)) (ε / (2 * K))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε_pos (by positivity))
  have ht_lt : t < 1 / (2 * M) :=
    lt_of_le_of_lt (min_le_left _ _)
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hbt := hbound_t t ht_pos ht_lt
  have ht_le_K : t ≤ ε / (2 * K) := min_le_right _ _
  have hdiff : (a - b) / 2 - (1 - t * M) * ((a - b) / 2 - (C / 2) * t) ≤ t * K := by
    have h1 : (a - b) / 2 - (1 - t * M) * ((a - b) / 2 - (C / 2) * t) =
        t * (M * ((a - b) / 2) + (1 - t * M) * (C / 2)) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ht_pos)
    have ha1 : (a - b) / 2 ≤ |a - b| / 2 + 1 := by linarith [le_abs_self (a - b)]
    have hC1 : (1 - t * M) * (C / 2) ≤ C / 2 := by
      have htM_nn : 0 ≤ t * M := mul_nonneg (le_of_lt ht_pos) (le_of_lt hM_pos)
      nlinarith
    dsimp only [K]; nlinarith
  have htK_lt : t * K < ε := by
    have h1 : t * K ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right ht_le_K (le_of_lt hK_pos)
    have h2 : (ε / (2 * K)) * K = ε / 2 := by have := ne_of_gt hK_pos; field_simp
    linarith
  dsimp only [ε] at htK_lt
  linarith

/-- Proposition 8.5 (`prop:delta2-gamma2-connection`, Appendix D.3):
For Gram matrices `Φ, Ψ` (`IsGramMatrix Φ`, `IsGramMatrix Ψ`), injective oracle `inp`,
and probability distribution `μ`,
`(1/2) \bar{γ}_2^μ(Φ - Ψ | {Δ_i}) = sup_{c > 1} (1 - F_c²) / (c - 1) =
  \bar{δ}_2^μ(Φ, Ψ | {S_i})`. -/
theorem delta2_gamma2_connection {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Φ Ψ : Matrix Dom Dom ℂ} (hΦ : IsGramMatrix Φ) (hΨ : IsGramMatrix Ψ) :
    let A := Φ ⊙ distProj μ
    let B := Ψ ⊙ distProj μ
    let R := sSup {v : ℝ | ∃ c : ℝ, 1 < c ∧
      v = (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / (c - 1)}
    ((distGamma2 μ (Φ - Ψ) (disagreeMat inp) / 2 : ℝ) : EReal) = (R : EReal) ∧
      (R : EReal) = distDelta2 inp μ Φ Ψ := by
  intro A B R
  set γ : ℝ := distGamma2 μ (Φ - Ψ) (disagreeMat inp)
  have hA_psd : A.PosSemidef := hΦ.1.hadamard (distProj_posSemidef μ)
  have hB_psd : B.PosSemidef := hΨ.1.hadamard (distProj_posSemidef μ)
  have hA_tr : A.trace.re = 1 := by
    have htr : A.trace = 1 := by
      rw [Matrix.trace]
      have hsum : ∑ x : Dom, A.diag x = ∑ x : Dom, ((μ x : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [A, Matrix.diag_apply, Matrix.hadamard_apply, hΦ.2 x, one_mul, distProj_apply,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
      rw [hsum, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
    simp [htr]
  have hB_tr : B.trace.re = 1 := by
    have htr : B.trace = 1 := by
      rw [Matrix.trace]
      have hsum : ∑ x : Dom, B.diag x = ∑ x : Dom, ((μ x : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [B, Matrix.diag_apply, Matrix.hadamard_apply, hΨ.2 x, one_mul, distProj_apply,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
      rw [hsum, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
    simp [htr]
  have hcov : FiltersCoverSupport μ (Φ - Ψ) (disagreeMat inp) := by
    refine fun x y _ _ hne => filtersCover_disagreeMat_of_zeroDiag hinj (fun z => ?_) x y hne
    simp [hΦ.2 z, hΨ.2 z]
  have hγ_herm := distGamma2_eq_hermitian_sSup hμ (hΦ.1.isHermitian.sub hΨ.1.isHermitian)
    (fun i => disagreeMat_isHermitian inp i) hcov
  have hγ_bdd : BddAbove {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
      (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) ∧
      v = hsInnerRe Γ ((Φ - Ψ) ⊙ distProj μ)} := by
    obtain ⟨M, hM⟩ := distGamma2_bddAbove hμ hcov
    exact ⟨M, by rintro _ ⟨Γ, _, hΓ, rfl⟩; exact (Complex.re_le_norm _).trans (hM ⟨Γ, hΓ, rfl⟩)⟩
  -- Step 1: δ ≤ γ / 2 (and simultaneously 0 < F_c ≤ 1 for all c > 1)
  have hF_bounds : ∀ c : ℝ, 1 < c →
      0 < filteredFidelity c A B (signFilterMat inp) ∧
      filteredFidelity c A B (signFilterMat inp) ≤ 1 ∧
      -2 * Real.log (filteredFidelity c A B (signFilterMat inp)) / Real.log c ≤ γ / 2 := by
    intro c hc
    have hc1 : 1 ≤ c := le_of_lt hc
    have hc_pos : 0 < c := by linarith
    have hlogc_pos : 0 < Real.log c := Real.log_pos hc
    have hF_le_one : filteredFidelity c A B (signFilterMat inp) ≤ 1 := by
      have h1 := filteredFidelity_le_of_posDef (A := A) (B := B) Matrix.PosDef.one
        (one_feasible_filteredFidelity hc1 (signFilterMat_isGramMatrix inp))
      have hA1 : hsInnerRe (1 : Matrix Dom Dom ℂ) A = 1 := by
        simpa [hsInnerRe_def, hsInner_def] using hA_tr
      have hB1 : hsInnerRe (1 : Matrix Dom Dom ℂ) B = 1 := by
        simpa [hsInnerRe_def, hsInner_def] using hB_tr
      simpa [hA1, hB1] using h1
    have hF_ge_exp : Real.exp (-(γ / 4) * Real.log c) ≤
        filteredFidelity c A B (signFilterMat inp) := by
      refine le_csInf ⟨_, 1, Matrix.PosDef.one,
        one_feasible_filteredFidelity hc1 (signFilterMat_isGramMatrix inp), rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      have hlog_op : ∀ i : ι, opNorm (matLog Γ ⊙ disagreeMat inp i) ≤ Real.log c / 2 := by
        intro i
        let D := signDiagMat inp i
        have hDD : D * D = 1 := signDiagMat_mul_self inp i
        have hDh : Dᴴ = D := signDiagMat_conjTranspose inp i
        have hΓS_pd : (Γ ⊙ signFilterMat inp i).PosDef := by
          rw [hadamard_signFilterMat_eq_conj]
          have hD_unit : IsUnit D := ⟨⟨D, D, hDD, hDD⟩, rfl⟩
          have hpsd : (D * Γ * D).PosSemidef := by
            have h := hΓ.posSemidef.conjTranspose_mul_mul_same D
            rwa [hDh] at h
          exact hpsd.posDef_iff_isUnit.mpr
            ((hD_unit.mul (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ)).mul hD_unit)
        have hcΓ_pd : ((c : ℂ) • Γ).PosDef := hΓ.smul (Complex.lt_def.mpr ⟨hc_pos, rfl⟩)
        have hcinvΓ_pd : (((c⁻¹ : ℝ) : ℂ) • Γ).PosDef :=
          hΓ.smul (Complex.lt_def.mpr ⟨inv_pos.mpr hc_pos, rfl⟩)
        have hlower_loew : ((c⁻¹ : ℝ) : ℂ) • Γ ≤ Γ ⊙ signFilterMat inp i := by
          have hconj := (Matrix.le_iff.mp (hfilt i)).conjTranspose_mul_mul_same D
          have hrew : Dᴴ * ((c : ℂ) • Γ - Γ ⊙ signFilterMat inp i) * D =
              (c : ℂ) • (Γ ⊙ signFilterMat inp i) - Γ := by
            rw [hadamard_signFilterMat_eq_conj, hDh, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            calc D * (D * Γ * D) * D = (D * D) * Γ * (D * D) := by simp only [Matrix.mul_assoc]
              _ = Γ := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
          rw [hrew] at hconj
          have hsc := hconj.smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hc_pos)))
          rw [Matrix.le_iff]
          have hrew2 : ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • (Γ ⊙ signFilterMat inp i) - Γ) =
              Γ ⊙ signFilterMat inp i - ((c⁻¹ : ℝ) : ℂ) • Γ := by
            rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc_pos),
              Complex.ofReal_one, one_smul]
          rwa [hrew2] at hsc
        have hlog_upper := matLog_mono hΓS_pd hcΓ_pd (hfilt i)
        have hlog_lower := matLog_mono hcinvΓ_pd hΓS_pd hlower_loew
        rw [matLog_hadamard_signFilterMat inp i hΓ.isHermitian, matLog_smul hc_pos hΓ] at hlog_upper
        rw [matLog_hadamard_signFilterMat inp i hΓ.isHermitian,
          matLog_smul (inv_pos.mpr hc_pos) hΓ, Real.log_inv] at hlog_lower
        have hhad_split : matLog Γ ⊙ signFilterMat inp i =
            matLog Γ - (2 : ℂ) • (matLog Γ ⊙ disagreeMat inp i) := by
          ext x y
          simp only [Matrix.hadamard_apply, signFilterMat_eq_allOnes_sub, Matrix.sub_apply,
            Matrix.smul_apply, allOnes_apply, smul_eq_mul]; ring
        rw [hhad_split] at hlog_upper hlog_lower
        have hM_herm : (matLog Γ ⊙ disagreeMat inp i).IsHermitian := by
          ext x y
          have h1 := congr_fun (congr_fun (matLog_isHermitian Γ).eq x) y
          have h2 := congr_fun (congr_fun (disagreeMat_isHermitian inp i).eq x) y
          simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply] at h1 h2 ⊢
          rw [star_mul', h1, h2]
        rw [opNorm_le_iff_loewner hM_herm (by positivity)]
        constructor
        · rw [Matrix.le_iff]
          have h1 := (Matrix.le_iff.mp hlog_upper).smul
            (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          have hrew : ((1 / 2 : ℝ) : ℂ) •
              ((matLog Γ + (Real.log c : ℂ) • (1 : Matrix Dom Dom ℂ)) -
                (matLog Γ - (2 : ℂ) • (matLog Γ ⊙ disagreeMat inp i))) =
              matLog Γ ⊙ disagreeMat inp i - -(((Real.log c / 2 : ℝ) : ℂ) • 1) := by
            ext x y; simp; ring
          rwa [hrew] at h1
        · rw [Matrix.le_iff]
          have h1 := (Matrix.le_iff.mp hlog_lower).smul
            (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          have hrew : ((1 / 2 : ℝ) : ℂ) •
              ((matLog Γ - (2 : ℂ) • (matLog Γ ⊙ disagreeMat inp i)) -
                (matLog Γ + ((-Real.log c : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ))) =
              (((Real.log c / 2 : ℝ) : ℂ) • (1 : Matrix Dom Dom ℂ)) -
                matLog Γ ⊙ disagreeMat inp i := by
            ext x y; simp; ring
          rwa [hrew] at h1
      let H : Matrix Dom Dom ℂ := ((-(2 / Real.log c) : ℝ) : ℂ) • matLog Γ
      have hH_herm : H.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (matLog_isHermitian Γ).eq]
      have hH_filt : ∀ i : ι, opNorm (H ⊙ disagreeMat inp i) ≤ 1 := fun i => by
        have hhad : H ⊙ disagreeMat inp i =
            ((-(2 / Real.log c) : ℝ) : ℂ) • (matLog Γ ⊙ disagreeMat inp i) := by
          ext x y; simp [H, Matrix.hadamard_apply, mul_assoc]
        rw [hhad, opNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos two_pos hlogc_pos)]
        calc (2 / Real.log c) * opNorm (matLog Γ ⊙ disagreeMat inp i)
            ≤ (2 / Real.log c) * (Real.log c / 2) :=
              mul_le_mul_of_nonneg_left (hlog_op i) (by positivity)
          _ = 1 := by field_simp
      have hH_le_γ : hsInnerRe H ((Φ - Ψ) ⊙ distProj μ) ≤ γ := by
        dsimp only [γ]; rw [hγ_herm]
        exact le_csSup hγ_bdd ⟨H, hH_herm, hH_filt, rfl⟩
      have hAB_eq : (Φ - Ψ) ⊙ distProj μ = A - B := by
        ext x y; simp [A, B, Matrix.hadamard_apply, sub_mul]
      have hH_inner : hsInnerRe H ((Φ - Ψ) ⊙ distProj μ) =
          -(2 / Real.log c) * (hsInnerRe (matLog Γ) A - hsInnerRe (matLog Γ) B) := by
        rw [hAB_eq]
        simp only [H, hsInnerRe_def, hsInner_smul_left, hsInner_sub_right, Complex.star_def,
          Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.sub_re]
        ring
      obtain ⟨hΓA_pos, hjA⟩ := hsInnerRe_matLog_le_log hΓ hA_psd hA_tr
      obtain ⟨hΓB_pos, hjB⟩ := hsInnerRe_matLog_le_log (posDef_inv hΓ) hB_psd hB_tr
      rw [matLog_posDef_inv hΓ] at hjB
      have hnegB : hsInnerRe (-matLog Γ) B = -hsInnerRe (matLog Γ) B := by
        simp [hsInnerRe_def, hsInner_def, Matrix.conjTranspose_neg, Matrix.trace_neg]
      rw [hnegB] at hjB
      have hlog_prod : hsInnerRe (matLog Γ) A - hsInnerRe (matLog Γ) B ≤
          Real.log (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) := by
        rw [Real.log_mul (ne_of_gt hΓA_pos) (ne_of_gt hΓB_pos)]; linarith
      have hlog_ge : -(γ / 2) * Real.log c ≤ Real.log (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) := by
        have h1 : -(γ / 2) * Real.log c ≤ hsInnerRe (matLog Γ) A - hsInnerRe (matLog Γ) B := by
          rw [hH_inner] at hH_le_γ
          have hmul := mul_le_mul_of_nonneg_left hH_le_γ (le_of_lt (div_pos hlogc_pos two_pos))
          have hsimp : Real.log c / 2 *
              (-(2 / Real.log c) * (hsInnerRe (matLog Γ) A - hsInnerRe (matLog Γ) B)) =
              -(hsInnerRe (matLog Γ) A - hsInnerRe (matLog Γ) B) := by
            have hne : Real.log c ≠ 0 := ne_of_gt hlogc_pos; field_simp
          linarith
        linarith
      have hexp_le : Real.exp (-(γ / 2) * Real.log c) ≤ hsInnerRe Γ A * hsInnerRe Γ⁻¹ B := by
        calc Real.exp (-(γ / 2) * Real.log c)
            ≤ Real.exp (Real.log (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)) :=
              Real.exp_le_exp.mpr hlog_ge
          _ = hsInnerRe Γ A * hsInnerRe Γ⁻¹ B := Real.exp_log (mul_pos hΓA_pos hΓB_pos)
      have hsq_exp : Real.exp (-(γ / 4) * Real.log c) ^ 2 = Real.exp (-(γ / 2) * Real.log c) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (sq_le_sq₀ (le_of_lt (Real.exp_pos _)) (Real.sqrt_nonneg _)).mp
        (by rw [hsq_exp, Real.sq_sqrt (le_of_lt (mul_pos hΓA_pos hΓB_pos))]; exact hexp_le)
    have hF_pos : 0 < filteredFidelity c A B (signFilterMat inp) :=
      lt_of_lt_of_le (Real.exp_pos _) hF_ge_exp
    refine ⟨hF_pos, hF_le_one, ?_⟩
    have hlogF : -(γ / 4) * Real.log c ≤ Real.log (filteredFidelity c A B (signFilterMat inp)) := by
      have h := Real.log_le_log (Real.exp_pos _) hF_ge_exp
      rwa [Real.log_exp] at h
    rw [div_le_iff₀ hlogc_pos]
    linarith
  have hδ_le_γ : distDelta2 inp μ Φ Ψ ≤ ((γ / 2 : ℝ) : EReal) :=
    (distDelta2_le_coe_iff inp μ Φ Ψ (γ / 2)).mpr fun c hc =>
      ⟨ne_of_gt (hF_bounds c hc).1, (hF_bounds c hc).2.2⟩
  -- Step 2: R ≤ δ (in EReal) and R is bounded above
  have hR_elem_le : ∀ c : ℝ, 1 < c →
      (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / (c - 1) ≤
        -2 * Real.log (filteredFidelity c A B (signFilterMat inp)) / Real.log c := by
    intro c hc
    obtain ⟨hF_pos, hF_le_one, _⟩ := hF_bounds c hc
    have hlogc_pos : 0 < Real.log c := Real.log_pos hc
    have hlogc_le : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hF2_pos : 0 < filteredFidelity c A B (signFilterMat inp) ^ 2 := sq_pos_of_pos hF_pos
    have hF2_le : filteredFidelity c A B (signFilterMat inp) ^ 2 ≤ 1 := by nlinarith
    have h1_sub : 1 - filteredFidelity c A B (signFilterMat inp) ^ 2 ≤
        -2 * Real.log (filteredFidelity c A B (signFilterMat inp)) := by
      have h := Real.log_le_sub_one_of_pos hF2_pos
      rw [Real.log_pow] at h; push_cast at h; linarith
    calc (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / (c - 1)
        ≤ (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / Real.log c :=
          div_le_div_of_nonneg_left (by linarith) hlogc_pos hlogc_le
      _ ≤ (-2 * Real.log (filteredFidelity c A B (signFilterMat inp))) / Real.log c :=
          div_le_div_of_nonneg_right h1_sub (le_of_lt hlogc_pos)
  have hR_bdd : BddAbove {v : ℝ | ∃ c : ℝ, 1 < c ∧
      v = (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / (c - 1)} :=
    ⟨γ / 2, by rintro _ ⟨c, hc, rfl⟩; exact (hR_elem_le c hc).trans (hF_bounds c hc).2.2⟩
  have hR_ne : {v : ℝ | ∃ c : ℝ, 1 < c ∧
      v = (1 - filteredFidelity c A B (signFilterMat inp) ^ 2) / (c - 1)}.Nonempty :=
    ⟨_, 2, by norm_num, rfl⟩
  have hR_le_δ : (R : EReal) ≤ distDelta2 inp μ Φ Ψ := by
    by_cases htop : distDelta2 inp μ Φ Ψ = ⊤
    · rw [htop]; exact le_top
    have hbot : distDelta2 inp μ Φ Ψ ≠ ⊥ := by
      intro hbot
      have h2 := le_distDelta2_of_gt_one inp μ Φ Ψ (c := 2) (by norm_num)
      rw [hbot] at h2
      have hne0 : filteredFidelity 2 (Φ ⊙ distProj μ) (Ψ ⊙ distProj μ) (signFilterMat inp) ≠ 0 :=
        ne_of_gt (hF_bounds 2 (by norm_num)).1
      dsimp only at h2; simp only [hne0, ↓reduceIte] at h2
      exact absurd h2 (not_le_of_gt (EReal.bot_lt_coe _))
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le hR_ne ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc_le := le_distDelta2_of_gt_one inp μ Φ Ψ hc
    have hne0 : filteredFidelity c (Φ ⊙ distProj μ) (Ψ ⊙ distProj μ) (signFilterMat inp) ≠ 0 :=
      ne_of_gt (hF_bounds c hc).1
    dsimp only at hc_le; simp only [hne0, ↓reduceIte] at hc_le
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hc_le
    exact (hR_elem_le c hc).trans hc_le
  -- Step 3: γ / 2 ≤ R via gamma2_hermitian_le_two_mul_R
  have hγ_le_R : γ / 2 ≤ R := by
    have hγ_le_2R : γ ≤ 2 * R := by
      dsimp only [γ]; rw [hγ_herm]
      refine csSup_le ⟨0, 0, isHermitian_zero, fun _ => by simp, by simp [hsInnerRe_def,
        hsInner_def]⟩ ?_
      rintro _ ⟨Γ, hΓ, hfilt, rfl⟩
      exact gamma2_hermitian_le_two_mul_R hA_psd hB_psd hA_tr hB_tr hΓ hfilt
        (fun c hc => le_csSup hR_bdd ⟨c, hc, rfl⟩)
    linarith
  have h1 : ((γ / 2 : ℝ) : EReal) = (R : EReal) :=
    le_antisymm (EReal.coe_le_coe_iff.mpr hγ_le_R) (hR_le_δ.trans hδ_le_γ)
  have h2 : (R : EReal) = distDelta2 inp μ Φ Ψ :=
    le_antisymm hR_le_δ (hδ_le_γ.trans (le_of_eq h1))
  exact ⟨h1, h2⟩

end Delta2Gamma2

end

end Papers.arxiv_2610_06835
