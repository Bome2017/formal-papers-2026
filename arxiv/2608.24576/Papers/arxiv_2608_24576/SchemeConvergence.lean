module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2608_24576.FiniteDifference
public import Papers.arxiv_2608_24576.HermitianSkewSplitting
public import Papers.arxiv_2608_24576.Schemes

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Positivity

/-!
# HSS Convergence, Sparsity, Eigenvalue Bounds, and Counterexamples for Schemes A and B

Formalizes unconditional and small-step HSS convergence for Schemes A and B, quantitative
`minEigenvalue` bounds explaining the `11 / 6` dominance in Tables 1–2, 5-point / 15-entry
row-sparsity bounds on 1D fourth-order Neumann grids, an intended-domain joint witness, and
counterexamples for source discrepancies in `arXiv:2608.24576v1`, under standard Lean axioms.

## Source correspondence
`BDF3_Scheme_DE_no_tilde_algebra.tex`:
- Sec. 3.1 (`\label{sec:HSS}`, ll. 1124–1131) & Sec. 4.2.1 (Tables 1–2, ll. 1374–1425):
  `re_pos_of_mem_spectrum_of_isStrictlyAccretive`, `hss_convergence_schemeA_const`,
  `hss_convergence_schemeB_const`, `hss_convergence_schemes_neumann1D_3D`,
  `isStrictlyAccretive_schemeAMat_of_step_bound`, `isStrictlyAccretive_schemeBMat_of_step_bound`,
  `exists_small_step_hss_convergence_schemes`, `minEigenvalue_hermitianPart_schemeAMat_ge`,
  `minEigenvalue_hermitianPart_schemeBMat_ge`, `micromagnetic_schemes_joint_witness`.
- Secs. 3.1, 4.1, and 5 (sparsity): `fourthOrderNeumannLaplacian1D_row_support_card_le`,
  `schemeA_neumann1D_row_support_card_le`, `schemeB_neumann1D_row_support_card_le`.

## Formalization notes
Counterexamples and sharp repairs (see `Papers/arxiv_2608_24576/README.md`
(`## Formalization Notes`)): (1) Sec. 2.2 / 4.2.1 splitting symmetry/accretivity of `A = H₁ + S₁`
(`exists_schemeA_printedS_not_skewSymm_and_not_isStrictlyAccretive`); (2) Sec. 2.3 `(2, 3)` entry
(`exists_schemeB_printed_entry23_ne_actual`) and `B = H₂ + S₂`
(`exists_schemeB_printedH_not_symm_and_not_isStrictlyAccretive`); (3) Sec. 2.2 `m̂ · f̂` sign
(`exists_schemeA_f_sign_discrepancy`); (4) Sec. 3.1 spectral real-part implication
(`exists_spectrum_re_pos_not_isStrictlyAccretive`, repaired by
`re_pos_of_mem_spectrum_of_isStrictlyAccretive`).
-/

public section
open Filter Matrix
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2608_24576

/-! ### Strict Accretivity, Unconditional & Small-Step HSS Convergence, Eigenvalues & Sparsity -/

section SchemeConvergence
private lemma isSymm_of_neg_posSemidef {J : Type*} {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    Δh.IsSymm := neg_injective <| by
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg] using hΔ.isHermitian.eq

private lemma posDef_smul_one_add_posSemidef {I : Type*} [Fintype I] [DecidableEq I] {c : ℝ}
    (hc : 0 < c) {P : Matrix I I ℝ} (hP : P.PosSemidef) :
    (c • (1 : Matrix I I ℝ) + P).PosDef ∧
      ∀ x : I → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((c • (1 : Matrix I I ℝ) + P) *ᵥ x) := by
  have hI : (c • (1 : Matrix I I ℝ)).PosDef := by
    rw [show c • (1 : Matrix I I ℝ) = diagonal fun _ : I ↦ c by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact PosDef.diagonal fun _ ↦ hc
  refine ⟨hI.add_posSemidef hP, fun x ↦ ?_⟩
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [show 0 ≤ x ⬝ᵥ (P *ᵥ x) by simpa [star_trivial] using hP.dotProduct_mulVec_nonneg x]

private lemma real_split_parts {I : Type*} {A H S : Matrix I I ℝ} (hA : A = H + S)
    (hH : H.IsSymm) (hS : Sᵀ = -S) :
    H.map Complex.ofReal = (A.map Complex.ofReal).hermitianPart ∧
      S.map Complex.ofReal = (skewAdjointPart ℝ (A.map Complex.ofReal) : Matrix I I ℂ) :=
  eq_hermitianPart_and_skewAdjointPart_of_add_eq
    (by rw [hA]; ext i j; simp) (by ext i j; simp [Matrix.conjTranspose_apply, hH.apply i j])
    (by ext i j; have hij := congrFun (congrFun hS i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
        simp [Matrix.conjTranspose_apply, hij])

private lemma isStrictlyAccretive_and_parts_of_posDef_add_skew {I : Type*} [Fintype I]
    [DecidableEq I] {A H S : Matrix I I ℝ} (hA : A = H + S) (hH : H.PosDef) (hS : Sᵀ = -S) :
    (A.map Complex.ofReal).IsStrictlyAccretive ∧
      (A.map Complex.ofReal).hermitianPart = H.map Complex.ofReal ∧
      (skewAdjointPart ℝ (A.map Complex.ofReal) : Matrix I I ℂ) = S.map Complex.ofReal := by
  have hHsym : H.IsSymm := by
    rw [Matrix.IsSymm]; simpa [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hsp := real_split_parts hA hHsym hS
  refine ⟨?_, hsp.1.symm, hsp.2.symm⟩
  rw [isStrictlyAccretive_map_ofReal_iff, hA, Matrix.transpose_add, hHsym.eq, hS]
  convert hH using 1; ext i j; simp; ring

/-- `schemeAPrintedH` is symmetric positive definite with lower quadratic bound `11 / 6`. -/
theorem schemeAPrintedH_posDef {J : Type*} [Fintype J] [DecidableEq J] {k α ε : ℝ}
    (hkae : 0 ≤ k * α * ε) {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    (schemeAPrintedH k α ε Δh).PosDef ∧
      ∀ x : Fin 3 × J → ℝ, (11 / 6 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (schemeAPrintedH k α ε Δh *ᵥ x) := by
  simpa [schemeAPrintedH_def, smul_neg, sub_eq_add_neg] using posDef_smul_one_add_posSemidef
    (show (0 : ℝ) < 11 / 6 by norm_num) ((posSemidef_neg_blockLaplacian hΔ).smul hkae)

/-- For spatially constant `mHat = const v`, `schemeBPrintedH` is symmetric positive definite with
lower quadratic bound `11 / 6`. -/
theorem schemeBPrintedH_const_posDef {J : Type*} [Fintype J] [DecidableEq J] {k α ε : ℝ}
    (hkae : 0 ≤ k * α * ε) (v : EuclideanSpace ℝ (Fin 3)) {Δh : Matrix J J ℝ}
    (hΔ : (-Δh).PosSemidef) :
    (schemeBPrintedH k α ε (fun _ ↦ v) Δh).PosDef ∧ ∀ x : Fin 3 × J → ℝ,
      (11 / 6 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (schemeBPrintedH k α ε (fun _ ↦ v) Δh *ᵥ x) := by
  simpa [schemeBPrintedH_def] using posDef_smul_one_add_posSemidef
    (show (0 : ℝ) < 11 / 6 by norm_num) ((posSemidef_doubleCrossLaplacianMat_const v hΔ).smul hkae)

/-- For spatially constant `mHat = const v`, Scheme A's matrix is unconditionally strictly
accretive, with exact HSS splitting `(H₁, S₁)`. -/
theorem isStrictlyAccretive_schemeAMat_const {J : Type*} [Fintype J] [DecidableEq J] {k α ε : ℝ}
    (hkae : 0 ≤ k * α * ε) (v : EuclideanSpace ℝ (Fin 3)) {Δh : Matrix J J ℝ}
    (hΔ : (-Δh).PosSemidef) :
    ((schemeAMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).IsStrictlyAccretive ∧
      ((schemeAMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).hermitianPart =
        (schemeAPrintedH k α ε Δh).map Complex.ofReal ∧
      (skewAdjointPart ℝ ((schemeAMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal) :
          Matrix (Fin 3 × J) (Fin 3 × J) ℂ) =
        (schemeAPrintedS k ε (fun _ ↦ v) Δh).map Complex.ofReal :=
  isStrictlyAccretive_and_parts_of_posDef_add_skew (schemeAMat_eq_printedH_add_printedS k α ε _ Δh)
    (schemeAPrintedH_posDef hkae hΔ).1 (by
      rw [schemeAPrintedS_def, Matrix.transpose_smul,
        transpose_crossLaplacianMat_const v (isSymm_of_neg_posSemidef hΔ), smul_neg])

/-- For spatially constant `mHat = const v`, Scheme B's matrix is unconditionally strictly
accretive, with exact HSS splitting `(H₂, S₂)`. -/
theorem isStrictlyAccretive_schemeBMat_const {J : Type*} [Fintype J] [DecidableEq J] {k α ε : ℝ}
    (hkae : 0 ≤ k * α * ε) (v : EuclideanSpace ℝ (Fin 3)) {Δh : Matrix J J ℝ}
    (hΔ : (-Δh).PosSemidef) :
    ((schemeBMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).IsStrictlyAccretive ∧
      ((schemeBMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).hermitianPart =
        (schemeBPrintedH k α ε (fun _ ↦ v) Δh).map Complex.ofReal ∧
      (skewAdjointPart ℝ ((schemeBMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal) :
          Matrix (Fin 3 × J) (Fin 3 × J) ℂ) =
        (schemeBPrintedS k ε (fun _ ↦ v) Δh).map Complex.ofReal :=
  isStrictlyAccretive_and_parts_of_posDef_add_skew (schemeBMat_eq_printedH_add_printedS k α ε _ Δh)
    (schemeBPrintedH_const_posDef hkae v hΔ).1 (by
      rw [schemeBPrintedS_def, Matrix.transpose_smul,
        transpose_crossLaplacianMat_const v (isSymm_of_neg_posSemidef hΔ), smul_neg])

/-- For constant `v ≠ 0`, `k ε ≠ 0`, and nonzero symmetric `Δh`, both Scheme A and Scheme B
produce genuinely non-Hermitian matrices. -/
theorem not_isHermitian_schemeA_and_schemeB_const {J : Type*} [DecidableEq J] {k α ε : ℝ}
    (hke : k * ε ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    {Δh : Matrix J J ℝ} (hΔsym : Δh.IsSymm) (hΔ : Δh ≠ 0) :
    ¬((schemeAMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).IsHermitian ∧
      ¬((schemeBMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal).IsHermitian := by
  have hcr : TauCeti.crossProductMatrix ℝ v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2
    (funext fun a ↦ by
      have h01 := congrFun (congrFun h0 0) 1; have h02 := congrFun (congrFun h0 0) 2
      have h12 := congrFun (congrFun h0 1) 2
      simp only [TauCeti.crossProductMatrix_apply, Matrix.zero_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_eq_zero] at h01 h02 h12
      fin_cases a <;> assumption))
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 3, TauCeti.crossProductMatrix ℝ v.ofLp a b ≠ 0 := by
    by_contra h; push Not at h; exact hcr (Matrix.ext h)
  obtain ⟨i, j, hij⟩ : ∃ i j : J, Δh i j ≠ 0 := by
    by_contra h; push Not at h; exact hΔ (Matrix.ext h)
  have hSne : schemeAPrintedS k ε (fun _ ↦ v) Δh ≠ 0 := fun h0 ↦
    mul_ne_zero hke (mul_ne_zero hab hij) (by
      simpa [schemeAPrintedS_apply, crossLaplacianMat_apply] using
        congrFun (congrFun h0 (a, i)) (b, j))
  have hSk : (schemeAPrintedS k ε (fun _ ↦ v) Δh)ᵀ = -schemeAPrintedS k ε (fun _ ↦ v) Δh := by
    rw [schemeAPrintedS_def, Matrix.transpose_smul,
      transpose_crossLaplacianMat_const v hΔsym, smul_neg]
  have hnotH : ∀ {A H : Matrix (Fin 3 × J) (Fin 3 × J) ℝ},
      A = H + schemeAPrintedS k ε (fun _ ↦ v) Δh → H.IsSymm → ¬(A.map Complex.ofReal).IsHermitian :=
    fun hA hH hHerm ↦ by
      have hs := (real_split_parts hA hH hSk).2
      rw [skewAdjointPart_eq_zero_of_isHermitian hHerm] at hs
      exact hSne (Matrix.ext fun p q ↦ Complex.ofReal_eq_zero.mp (congrFun (congrFun hs p) q))
  refine ⟨hnotH (schemeAMat_eq_printedH_add_printedS k α ε _ Δh) (by
      rw [schemeAPrintedH_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_smul, (isSymm_blockLaplacian hΔsym).eq]),
    hnotH (by rw [schemeBMat_eq_printedH_add_printedS, schemeBPrintedS_def, ← schemeAPrintedS_def])
      (by rw [schemeBPrintedH_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_smul,
        (isSymm_doubleCrossLaplacianMat_const v hΔsym).eq])⟩

private lemma hss_convergence_of_acc {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    spectralRadius ℂ (hssIterMatrix A β) ≤ ENNReal.ofReal (hssSigma A β) ∧ hssSigma A β < 1 ∧
      0 < hssOptBeta A ∧
      hssSigma A (hssOptBeta A) = (Real.sqrt A.hermitianPart.l2CondNumber - 1) /
        (Real.sqrt A.hermitianPart.l2CondNumber + 1) ∧
      ∀ b : I → ℂ, (∃! xStar, A *ᵥ xStar = b) ∧
        ∀ x₀, Tendsto (fun ℓ : ℕ ↦ (hssStep A β b)^[ℓ] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  have hc := hss_convergence hA hβ; have ho := hss_optimal_beta hA
  exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, ho.1, ho.2.2.2.2, hc.2.2.2.2.2⟩

/-- Unconditional HSS convergence and optimal-parameter characterization for Scheme A with
spatially constant `mHat` on any nonempty finite grid `J`. -/
theorem hss_convergence_schemeA_const {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {k α ε β : ℝ} (hkae : 0 ≤ k * α * ε) (hβ : 0 < β) (v : EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    let A := (schemeAMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal
    spectralRadius ℂ (hssIterMatrix A β) ≤ ENNReal.ofReal (hssSigma A β) ∧
      hssSigma A β < 1 ∧ 0 < hssOptBeta A ∧
      hssSigma A (hssOptBeta A) = (Real.sqrt A.hermitianPart.l2CondNumber - 1) /
        (Real.sqrt A.hermitianPart.l2CondNumber + 1) ∧
      ∀ b : Fin 3 × J → ℂ, (∃! xStar, A *ᵥ xStar = b) ∧
        ∀ x₀, Tendsto (fun ℓ : ℕ ↦ (hssStep A β b)^[ℓ] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  hss_convergence_of_acc (isStrictlyAccretive_schemeAMat_const hkae v hΔ).1 hβ

/-- Unconditional HSS convergence and optimal-parameter characterization for Scheme B with
spatially constant `mHat` on any nonempty finite grid `J`. -/
theorem hss_convergence_schemeB_const {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {k α ε β : ℝ} (hkae : 0 ≤ k * α * ε) (hβ : 0 < β) (v : EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    let B := (schemeBMat k α ε (fun _ ↦ v) Δh).map Complex.ofReal
    spectralRadius ℂ (hssIterMatrix B β) ≤ ENNReal.ofReal (hssSigma B β) ∧
      hssSigma B β < 1 ∧ 0 < hssOptBeta B ∧
      hssSigma B (hssOptBeta B) = (Real.sqrt B.hermitianPart.l2CondNumber - 1) /
        (Real.sqrt B.hermitianPart.l2CondNumber + 1) ∧
      ∀ b : Fin 3 × J → ℂ, (∃! xStar, B *ᵥ xStar = b) ∧
        ∀ x₀, Tendsto (fun ℓ : ℕ ↦ (hssStep B β b)^[ℓ] x₀) atTop (nhds (B⁻¹ *ᵥ b)) :=
  hss_convergence_of_acc (isStrictlyAccretive_schemeBMat_const hkae v hΔ).1 hβ

/-- Specialization of constant-field HSS strict accretivity and contraction to the 1D and 3D
fourth-order discrete homogeneous Neumann Laplacians. -/
theorem hss_convergence_schemes_neumann1D_3D {N Nx Ny Nz : ℕ}
    [NeZero N] [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {h hx hy hz k α ε β : ℝ} (hkae : 0 ≤ k * α * ε) (hβ : 0 < β) (v : EuclideanSpace ℝ (Fin 3)) :
    let A1 := (schemeAMat k α ε (fun _ : Fin N ↦ v)
      (fourthOrderNeumannLaplacian1D N h)).map Complex.ofReal
    let B1 := (schemeBMat k α ε (fun _ : Fin N ↦ v)
      (fourthOrderNeumannLaplacian1D N h)).map Complex.ofReal
    let A3 := (schemeAMat k α ε (fun _ : Fin Nx × Fin Ny × Fin Nz ↦ v)
      (fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz)).map Complex.ofReal
    let B3 := (schemeBMat k α ε (fun _ : Fin Nx × Fin Ny × Fin Nz ↦ v)
      (fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz)).map Complex.ofReal
    A1.IsStrictlyAccretive ∧ hssSigma A1 β < 1 ∧ B1.IsStrictlyAccretive ∧ hssSigma B1 β < 1 ∧
      A3.IsStrictlyAccretive ∧ hssSigma A3 β < 1 ∧ B3.IsStrictlyAccretive ∧ hssSigma B3 β < 1 := by
  dsimp only
  have h1 := posSemidef_neg_fourthOrderNeumannLaplacian1D N h
  have h3 := posSemidef_neg_fourthOrderNeumannLaplacian3D Nx Ny Nz hx hy hz
  have hA1 := (isStrictlyAccretive_schemeAMat_const hkae v h1).1
  have hB1 := (isStrictlyAccretive_schemeBMat_const hkae v h1).1
  have hA3 := (isStrictlyAccretive_schemeAMat_const hkae v h3).1
  have hB3 := (isStrictlyAccretive_schemeBMat_const hkae v h3).1
  exact ⟨hA1, hssSigma_lt_one hA1 hβ, hB1, hssSigma_lt_one hB1 hβ,
    hA3, hssSigma_lt_one hA3 hβ, hB3, hssSigma_lt_one hB3 hβ⟩

/-- AM-GM quadratic-form bound:
`|x ⬝ᵥ (M *ᵥ x)| ≤ ∑ i, ((∑ j, |M i j| + ∑ j, |M j i|) / 2) * (x i) ^ 2`. -/
theorem abs_dotProduct_mulVec_le_avg_rowColSum {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (x : I → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ ∑ i : I, ((∑ j : I, |M i j| + ∑ j : I, |M j i|) / 2) * (x i) ^ 2 := by
  have h1 : |x ⬝ᵥ (M *ᵥ x)| ≤ ∑ i : I, ∑ j : I, |M i j| * ((x i ^ 2 + x j ^ 2) / 2) := calc
    |x ⬝ᵥ (M *ᵥ x)| = |∑ i : I, ∑ j : I, M i j * (x i * x j)| := by
        congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : I, |∑ j : I, M i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, ∑ j : I, |M i j * (x i * x j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, ∑ j : I, |M i j| * ((x i ^ 2 + x j ^ 2) / 2) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  refine h1.trans_eq ?_
  have hsp : (∑ i : I, ∑ j : I, |M i j| * ((x i ^ 2 + x j ^ 2) / 2)) =
      (∑ i : I, ∑ j : I, |M i j| * (x i ^ 2 / 2)) +
        (∑ i : I, ∑ j : I, |M i j| * (x j ^ 2 / 2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsp, Finset.sum_comm (f := fun i j ↦ |M i j| * (x j ^ 2 / 2)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [← Finset.sum_mul]; ring

private lemma symmPart_add_dotProduct_decomp {I : Type*} [Fintype I] (H M : Matrix I I ℝ)
    (x : I → ℝ) :
    x ⬝ᵥ ((H + M).symmetricPart *ᵥ x) =
        x ⬝ᵥ (H *ᵥ x) + x ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ x) ∧
      |x ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ x)| ≤
        ∑ i : I, (∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j|) * x i ^ 2 := by
  set E : Matrix I I ℝ := (2⁻¹ : ℝ) • (M + Mᵀ)
  have htr : ∀ A : Matrix I I ℝ, x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := fun A ↦ by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm, dotProduct_mulVec]
  have hq : x ⬝ᵥ ((H + M).symmetricPart *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + x ⬝ᵥ (E *ᵥ x) := by
    simp only [Matrix.symmetricPart_def, E, Matrix.transpose_add, smul_mulVec, add_mulVec,
      dotProduct_smul, dotProduct_add, htr, smul_eq_mul]; ring
  have hEb := abs_dotProduct_mulVec_le_avg_rowColSum E x
  simp_rw [show ∀ i, (∑ j : I, |E i j| + ∑ j : I, |E j i|) / 2 = ∑ j : I, |E i j| from fun i ↦ by
    simp_rw [show ∀ j, E j i = E i j from fun j ↦ by simp [E, add_comm]]; ring] at hEb
  exact ⟨hq, hEb⟩

private lemma symmPart_add_dotProduct_ge {I : Type*} [Fintype I] {H M : Matrix I I ℝ} {c δ : ℝ}
    (hH : ∀ x : I → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x))
    (hrow : ∀ i : I, ∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j| ≤ δ) (x : I → ℝ) :
    (c - δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((H + M).symmetricPart *ᵥ x) := by
  have ⟨hq, hEb⟩ := symmPart_add_dotProduct_decomp H M x
  have hle : ∑ i : I, (∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j|) * x i ^ 2 ≤ δ * (x ⬝ᵥ x) :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)).trans_eq
      (by simp only [dotProduct, Finset.mul_sum, sq])
  rw [hq]; linarith [neg_abs_le (x ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ x)), hH x]

private lemma symmPart_add_dotProduct_lt {I : Type*} [Fintype I] {H M : Matrix I I ℝ} {c : ℝ}
    (hH : ∀ x : I → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x))
    (hrow : ∀ i : I, ∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j| < c) {x : I → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((H + M).symmetricPart *ᵥ x) := by
  have ⟨hq, hEb⟩ := symmPart_add_dotProduct_decomp H M x
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hlt : ∑ i : I, (∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j|) * x i ^ 2 < c * (x ⬝ᵥ x) :=
    (Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_lt_mul_of_pos_right (hrow i₀) (pow_two_pos_of_ne_zero hi₀)⟩).trans_eq
      (by simp only [dotProduct, Finset.mul_sum, sq])
  rw [hq]; linarith [neg_abs_le (x ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ x)), hH x]

/-- Perturbation criterion for strict accretivity via symmetric-part row sums. -/
theorem isStrictlyAccretive_add_of_symmPart_rowSum_lt {I : Type*} [Fintype I] [DecidableEq I]
    {H M : Matrix I I ℝ} {c : ℝ} (hH : ∀ x : I → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x))
    (hrow : ∀ i : I, ∑ j : I, |((2⁻¹ : ℝ) • (M + Mᵀ)) i j| < c) :
    ((H + M).map Complex.ofReal).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_map_ofReal_iff_posDef_symmetricPart, Matrix.posDef_iff_dotProduct_mulVec]
  exact ⟨(H + M).isSymm_symmetricPart, fun {x} hx ↦ by
    simpa [star_trivial] using symmPart_add_dotProduct_lt hH hrow hx⟩

private lemma schemeA_symmPart_rowSum_eq {J : Type*} [Fintype J] (k ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (p : Fin 3 × J) :
    ∑ q : Fin 3 × J, |((2⁻¹ : ℝ) • (schemeAPrintedS k ε mHat Δh +
        (schemeAPrintedS k ε mHat Δh)ᵀ)) p q| =
      |k * ε| * ∑ q : Fin 3 × J,
        |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| := by
  have hs : ∀ q : Fin 3 × J, |((2⁻¹ : ℝ) • (schemeAPrintedS k ε mHat Δh +
      (schemeAPrintedS k ε mHat Δh)ᵀ)) p q| = |k * ε| * |((2⁻¹ : ℝ) •
      (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| := fun q ↦ by
    simp only [schemeAPrintedS_def, Matrix.transpose_smul, ← smul_add, Matrix.smul_apply,
      smul_eq_mul, abs_mul]; ring
  simp_rw [hs, ← Finset.mul_sum]

private lemma schemeB_symmPart_rowSum_le {J : Type*} [Fintype J] (k α ε : ℝ)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ) (p : Fin 3 × J) :
    ∑ q : Fin 3 × J, |((2⁻¹ : ℝ) • ((k * ε) • crossLaplacianMat mHat Δh +
        (k * α * ε) • doubleCrossLaplacianMat mHat Δh + ((k * ε) • crossLaplacianMat mHat Δh +
          (k * α * ε) • doubleCrossLaplacianMat mHat Δh)ᵀ)) p q| ≤
      |k * ε| * ∑ q : Fin 3 × J,
          |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| +
        |k * α * ε| * ∑ q : Fin 3 × J, |((2⁻¹ : ℝ) • (doubleCrossLaplacianMat mHat Δh +
          (doubleCrossLaplacianMat mHat Δh)ᵀ)) p q| := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hsp : ((2⁻¹ : ℝ) • ((k * ε) • crossLaplacianMat mHat Δh +
      (k * α * ε) • doubleCrossLaplacianMat mHat Δh + ((k * ε) • crossLaplacianMat mHat Δh +
        (k * α * ε) • doubleCrossLaplacianMat mHat Δh)ᵀ)) p q =
      (k * ε) * ((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q +
      (k * α * ε) * ((2⁻¹ : ℝ) • (doubleCrossLaplacianMat mHat Δh +
        (doubleCrossLaplacianMat mHat Δh)ᵀ)) p q := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]; ring
  rw [hsp]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul (k * ε), abs_mul (k * α * ε)])

/-- Small-step strict accretivity for Scheme A with spatially varying `mHat`. -/
theorem isStrictlyAccretive_schemeAMat_of_step_bound {J : Type*} [Fintype J] [DecidableEq J]
    {k α ε : ℝ} (hkae : 0 ≤ k * α * ε) (mHat : J → EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef)
    (hbound : ∀ p : Fin 3 × J, |k * ε| * ∑ q : Fin 3 × J,
        |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| < 11 / 6) :
    ((schemeAMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive := by
  rw [schemeAMat_eq_printedH_add_printedS]
  exact isStrictlyAccretive_add_of_symmPart_rowSum_lt (schemeAPrintedH_posDef hkae hΔ).2
    fun p ↦ (schemeA_symmPart_rowSum_eq k ε mHat Δh p).symm ▸ hbound p

/-- Small-step strict accretivity for Scheme B with spatially varying `mHat`. -/
theorem isStrictlyAccretive_schemeBMat_of_step_bound {J : Type*} [Fintype J] [DecidableEq J]
    {k α ε : ℝ} (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ)
    (hbound : ∀ p : Fin 3 × J, |k * ε| * ∑ q : Fin 3 × J,
          |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| +
        |k * α * ε| * ∑ q : Fin 3 × J, |((2⁻¹ : ℝ) • (doubleCrossLaplacianMat mHat Δh +
          (doubleCrossLaplacianMat mHat Δh)ᵀ)) p q| < 11 / 6) :
    ((schemeBMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive := by
  rw [show schemeBMat k α ε mHat Δh = (11 / 6 : ℝ) • 1 + ((k * ε) • crossLaplacianMat mHat Δh +
      (k * α * ε) • doubleCrossLaplacianMat mHat Δh) by rw [schemeBMat_def, add_assoc]]
  exact isStrictlyAccretive_add_of_symmPart_rowSum_lt (c := 11 / 6)
    (fun x ↦ by rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul])
    fun p ↦ lt_of_le_of_lt (schemeB_symmPart_rowSum_le k α ε mHat Δh p) (hbound p)

private lemma minEigenvalue_hermitianPart_of_dotProduct_ge {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} {a : ℝ}
    (ha : ∀ x : I → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A.symmetricPart *ᵥ x)) :
    a ≤ (A.map Complex.ofReal).isHermitian_hermitianPart.minEigenvalue := by
  set hH := (A.map Complex.ofReal).isHermitian_hermitianPart
  obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let w : EuclideanSpace ℂ I := hH.eigenvectorBasis i₀
  let u : I → ℝ := fun i ↦ (w.ofLp i).re; let v : I → ℝ := fun i ↦ (w.ofLp i).im
  have huv_one : u ⬝ᵥ u + v ⬝ᵥ v = 1 := by
    have hnorm := congrArg (· ^ 2) (hH.eigenvectorBasis.norm_eq_one i₀)
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hnorm
    have hns : ∀ i : I, ‖hH.eigenvectorBasis i₀ i‖ ^ 2 = u i * u i + v i * v i := fun i ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ hns i] at hnorm
    simpa only [u, v, dotProduct, ← Finset.sum_add_distrib] using hnorm
  have heig : (star w.ofLp ⬝ᵥ ((A.map Complex.ofReal).hermitianPart *ᵥ w.ofLp)).re =
      hH.minEigenvalue := by
    rw [hH.mulVec_eigenvectorBasis i₀, hi₀, dotProduct_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hww : (star w.ofLp ⬝ᵥ w.ofLp).re = 1 := by
      simpa only [u, v, dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib] using
        huv_one
    rw [hww, mul_one]
  have hquad : (star w.ofLp ⬝ᵥ ((A.map Complex.ofReal).hermitianPart *ᵥ w.ofLp)).re =
      u ⬝ᵥ (A.symmetricPart *ᵥ u) + v ⬝ᵥ (A.symmetricPart *ᵥ v) := by
    rw [Matrix.hermitianPart_map_ofReal]
    simp only [dotProduct, mulVec, map_apply, Finset.mul_sum, Complex.re_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [u, v, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith [ha u, ha v, show a * (u ⬝ᵥ u) + a * (v ⬝ᵥ v) = a by rw [← mul_add, huv_one, mul_one]]

/-- Minimum-eigenvalue perturbation lower bound for `(schemeAMat k α ε mHat Δh).map Complex.ofReal`
explaining `11 / 6` dominance in Tables 1–2. -/
theorem minEigenvalue_hermitianPart_schemeAMat_ge {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {k α ε δ : ℝ} (hkae : 0 ≤ k * α * ε) (mHat : J → EuclideanSpace ℝ (Fin 3))
    {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef)
    (hbound : ∀ p : Fin 3 × J, |k * ε| * ∑ q : Fin 3 × J,
        |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| ≤ δ) :
    (11 / 6 : ℝ) - δ ≤
      ((schemeAMat k α ε mHat Δh).map Complex.ofReal).isHermitian_hermitianPart.minEigenvalue := by
  rw [schemeAMat_eq_printedH_add_printedS]
  exact minEigenvalue_hermitianPart_of_dotProduct_ge <|
    symmPart_add_dotProduct_ge (schemeAPrintedH_posDef hkae hΔ).2
      fun p ↦ (schemeA_symmPart_rowSum_eq k ε mHat Δh p).symm ▸ hbound p

/-- Minimum-eigenvalue perturbation lower bound for `(schemeBMat k α ε mHat Δh).map Complex.ofReal`
explaining `11 / 6` dominance in Tables 1–2. -/
theorem minEigenvalue_hermitianPart_schemeBMat_ge {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {k α ε δ : ℝ} (mHat : J → EuclideanSpace ℝ (Fin 3)) (Δh : Matrix J J ℝ)
    (hbound : ∀ p : Fin 3 × J, |k * ε| * ∑ q : Fin 3 × J,
          |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q| +
        |k * α * ε| * ∑ q : Fin 3 × J, |((2⁻¹ : ℝ) • (doubleCrossLaplacianMat mHat Δh +
          (doubleCrossLaplacianMat mHat Δh)ᵀ)) p q| ≤ δ) :
    (11 / 6 : ℝ) - δ ≤
      ((schemeBMat k α ε mHat Δh).map Complex.ofReal).isHermitian_hermitianPart.minEigenvalue := by
  rw [show schemeBMat k α ε mHat Δh = (11 / 6 : ℝ) • 1 + ((k * ε) • crossLaplacianMat mHat Δh +
      (k * α * ε) • doubleCrossLaplacianMat mHat Δh) by rw [schemeBMat_def, add_assoc]]
  exact minEigenvalue_hermitianPart_of_dotProduct_ge <| symmPart_add_dotProduct_ge (c := 11 / 6)
    (fun x ↦ by rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul])
    fun p ↦ (schemeB_symmPart_rowSum_le k α ε mHat Δh p).trans (hbound p)

/-- For any finite grid `J`, `(-Δh).PosSemidef`, spatially varying `mHat`, and `α, ε ≥ 0`,
there exists `k₀ > 0` below which Schemes A and B are strictly accretive and HSS-convergent. -/
theorem exists_small_step_hss_convergence_schemes {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (mHat : J → EuclideanSpace ℝ (Fin 3)) {Δh : Matrix J J ℝ} (hΔ : (-Δh).PosSemidef) :
    ∃ k₀ > 0, ∀ k : ℝ, 0 < k → k < k₀ →
      ((schemeAMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive ∧
        ((schemeBMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive ∧
        ∀ β : ℝ, 0 < β →
          hssSigma ((schemeAMat k α ε mHat Δh).map Complex.ofReal) β < 1 ∧
            hssSigma ((schemeBMat k α ε mHat Δh).map Complex.ofReal) β < 1 := by
  let rC : Fin 3 × J → ℝ := fun p ↦ ∑ q : Fin 3 × J,
    |((2⁻¹ : ℝ) • (crossLaplacianMat mHat Δh + (crossLaplacianMat mHat Δh)ᵀ)) p q|
  let rD : Fin 3 × J → ℝ := fun p ↦ ∑ q : Fin 3 × J,
    |((2⁻¹ : ℝ) • (doubleCrossLaplacianMat mHat Δh + (doubleCrossLaplacianMat mHat Δh)ᵀ)) p q|
  let C : ℝ := 1 + |ε| * (∑ p, rC p) + |α * ε| * (∑ p, rD p)
  have hrC : ∀ p, 0 ≤ rC p := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrD : ∀ p, 0 ≤ rD p := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ p, rC p := Finset.sum_nonneg fun p _ ↦ hrC p
    have : 0 ≤ ∑ p, rD p := Finset.sum_nonneg fun p _ ↦ hrD p
    dsimp only [C]; positivity
  refine ⟨(11 / 6 : ℝ) / C, div_pos (by norm_num) hCpos, fun k hk hlt ↦ ?_⟩
  have hkC : k * C < 11 / 6 := (lt_div_iff₀ hCpos).mp hlt
  have hboundB : ∀ p, |k * ε| * rC p + |k * α * ε| * rD p < 11 / 6 := fun p ↦ by
    have h1 : |k * ε| * rC p ≤ k * (|ε| * ∑ q, rC q) := by
      rw [abs_mul, abs_of_pos hk, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun q _ ↦ hrC q) (Finset.mem_univ p)) (abs_nonneg _)) hk.le
    have h2 : |k * α * ε| * rD p ≤ k * (|α * ε| * ∑ q, rD q) := by
      rw [mul_assoc, abs_mul, abs_of_pos hk, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun q _ ↦ hrD q) (Finset.mem_univ p)) (abs_nonneg _)) hk.le
    dsimp only [C] at hkC; nlinarith
  have hA := isStrictlyAccretive_schemeAMat_of_step_bound
    (mul_nonneg (mul_nonneg hk.le hα) hε) mHat hΔ fun p ↦ by
      have hnn : 0 ≤ |k * α * ε| * rD p := mul_nonneg (abs_nonneg _) (hrD p)
      have hp := hboundB p; change |k * ε| * rC p < 11 / 6; linarith
  have hB := isStrictlyAccretive_schemeBMat_of_step_bound mHat Δh hboundB
  exact ⟨hA, hB, fun β hβ ↦ ⟨hssSigma_lt_one hA hβ, hssSigma_lt_one hB hβ⟩⟩

private lemma neumannLaplacian1D_ne_zero_imp {N : ℕ} {i j : Fin N}
    (h : Matrix.neumannLaplacian1D N i j ≠ 0) : i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 := by
  simp only [Matrix.neumannLaplacian1D_apply] at h; split_ifs at h <;> first | contradiction | omega

private lemma fourthOrderNeumannLaplacian1D_ne_zero_imp {N : ℕ} {h : ℝ} {i j : Fin N}
    (hne : fourthOrderNeumannLaplacian1D N h i j ≠ 0) : i.1 - 2 ≤ j.1 ∧ j.1 ≤ i.1 + 2 := by
  rw [fourthOrderNeumannLaplacian1D_apply] at hne
  rcases show Matrix.neumannLaplacian1D N i j ≠ 0 ∨ ((Matrix.neumannLaplacian1D N) ^ 2) i j ≠ 0 by
      by_contra h0; push Not at h0; exact hne (by rw [h0.1, h0.2]; simp) with h1 | h2
  · have := neumannLaplacian1D_ne_zero_imp h1; omega
  · rw [sq, Matrix.mul_apply] at h2; obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have := neumannLaplacian1D_ne_zero_imp (left_ne_zero_of_mul hr)
    have := neumannLaplacian1D_ne_zero_imp (right_ne_zero_of_mul hr); omega

private lemma card_filter_band_le_five (N : ℕ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ i.1 - 2 ≤ j.1 ∧ j.1 ≤ i.1 + 2).card ≤ 5 := by
  let s := Finset.univ.filter fun j : Fin N ↦ i.1 - 2 ≤ j.1 ∧ j.1 ≤ i.1 + 2
  calc s.card = (s.image Fin.val).card := (Finset.card_image_of_injective s Fin.val_injective).symm
    _ ≤ (Finset.Icc (i.1 - 2) (i.1 + 2)).card := Finset.card_le_card <|
        Finset.image_subset_iff.mpr fun j hj ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
    _ ≤ 5 := by rw [Nat.card_Icc]; omega

private lemma blockMat_neumann1D_row_support_card_le {N : ℕ} (h : ℝ)
    {M : Matrix (Fin 3 × Fin N) (Fin 3 × Fin N) ℝ} (p : Fin 3 × Fin N)
    (hzero : ∀ q : Fin 3 × Fin N, p.2 ≠ q.2 → fourthOrderNeumannLaplacian1D N h p.2 q.2 = 0 →
      M p q = 0) :
    (Finset.univ.filter fun q : Fin 3 × Fin N ↦ M p q ≠ 0).card ≤ 15 := by
  let band := Finset.univ.filter fun j : Fin N ↦ p.2.1 - 2 ≤ j.1 ∧ j.1 ≤ p.2.1 + 2
  have hsub : (Finset.univ.filter fun q : Fin 3 × Fin N ↦ M p q ≠ 0) ⊆
      (Finset.univ : Finset (Fin 3)) ×ˢ band := fun q hq ↦ by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ q.2,
      ?_⟩⟩
    by_cases hpq : p.2 = q.2
    · rw [hpq]; omega
    · exact fourthOrderNeumannLaplacian1D_ne_zero_imp fun hΔ0 ↦
        (Finset.mem_filter.mp hq).2 (hzero q hpq hΔ0)
  have hband : band.card ≤ 5 := card_filter_band_le_five N p.2
  calc _ ≤ ((Finset.univ : Finset (Fin 3)) ×ˢ band).card := Finset.card_le_card hsub
    _ = 3 * band.card := by simp [Finset.card_product]
    _ ≤ 15 := by linarith

/-- Every row of the 1D fourth-order discrete Neumann Laplacian has at most `5` nonzero entries
(§3.1, §4.1, and §5 sparsity). -/
theorem fourthOrderNeumannLaplacian1D_row_support_card_le (N : ℕ) (h : ℝ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ fourthOrderNeumannLaplacian1D N h i j ≠ 0).card ≤ 5 :=
  (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    fourthOrderNeumannLaplacian1D_ne_zero_imp (Finset.mem_filter.mp hj).2⟩).trans
    (card_filter_band_le_five N i)

/-- Every row of `schemeAMat` on the 1D fourth-order Neumann grid `Fin N` has at most `15`
nonzero entries (§3.1, §4.1, and §5 sparsity). -/
theorem schemeA_neumann1D_row_support_card_le (N : ℕ) (h k α ε : ℝ)
    (mHat : Fin N → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 × Fin N) :
    (Finset.univ.filter fun q : Fin 3 × Fin N ↦
      schemeAMat k α ε mHat (fourthOrderNeumannLaplacian1D N h) p q ≠ 0).card ≤ 15 :=
  blockMat_neumann1D_row_support_card_le h p fun q hpq hΔ0 ↦ by
    have hne : p ≠ q := fun heq ↦ hpq (congrArg Prod.snd heq)
    simp only [schemeAMat_apply, crossLaplacianMat_apply, blockLaplacian_apply, hΔ0,
      Matrix.one_apply, hne, ite_false, mul_zero, add_zero, ite_self, sub_zero]

/-- Every row of `schemeBMat` on the 1D fourth-order Neumann grid `Fin N` has at most `15`
nonzero entries (§3.1, §4.1, and §5 sparsity). -/
theorem schemeB_neumann1D_row_support_card_le (N : ℕ) (h k α ε : ℝ)
    (mHat : Fin N → EuclideanSpace ℝ (Fin 3)) (p : Fin 3 × Fin N) :
    (Finset.univ.filter fun q : Fin 3 × Fin N ↦
      schemeBMat k α ε mHat (fourthOrderNeumannLaplacian1D N h) p q ≠ 0).card ≤ 15 :=
  blockMat_neumann1D_row_support_card_le h p fun q hpq hΔ0 ↦ by
    have hne : p ≠ q := fun heq ↦ hpq (congrArg Prod.snd heq)
    simp only [schemeBMat_apply, crossLaplacianMat_apply, doubleCrossLaplacianMat_apply, hΔ0,
      Matrix.one_apply, hne, ite_false, mul_zero, add_zero]
end SchemeConvergence

/-! ### True Spectral Direction, Joint Non-Vacuity Witness, and Source Counterexamples -/

section CounterexamplesAndWitness
private lemma norm_toLp_basis {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have h : ‖(WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa using hab
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))]

private noncomputable def twoNodeUnitField : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
private lemma twoNodeUnitField_norm (j : Fin 2) : ‖twoNodeUnitField j‖ = 1 := by
  fin_cases j <;> exact norm_toLp_basis (by norm_num)

private lemma twoNode_matrix_entries :
    (∀ i j : Fin 2, fourthOrderNeumannLaplacian1D 2 1 i j =
      if i = j then -(7 / 6 : ℝ) else (7 / 6 : ℝ)) ∧
    (∀ p q : Fin 3 × Fin 2,
      crossLaplacianMat twoNodeUnitField (fourthOrderNeumannLaplacian1D 2 1) p q =
        (if p.2 = 0 then (![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]] : Matrix (Fin 3) (Fin 3) ℝ)
          else ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]) p.1 q.1 *
          (if p.2 = q.2 then -(7 / 6 : ℝ) else (7 / 6 : ℝ))) ∧
    (∀ p q : Fin 3 × Fin 2,
      doubleCrossLaplacianMat twoNodeUnitField (fourthOrderNeumannLaplacian1D 2 1) p q =
        (if p.2 = 0 then (![![0, 0, 0], ![0, -1, 0], ![0, 0, -1]] : Matrix (Fin 3) (Fin 3) ℝ)
          else ![![-1, 0, 0], ![0, 0, 0], ![0, 0, -1]]) p.1 q.1 *
          (if p.2 = q.2 then -(7 / 6 : ℝ) else (7 / 6 : ℝ))) := by
  have hL : ∀ i j : Fin 2, Matrix.neumannLaplacian1D 2 i j = if i = j then 1 else -1 := fun i j ↦ by
    rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [Matrix.neumannDiffMatrix_apply]
  have hL2 : ∀ i j : Fin 2, ((Matrix.neumannLaplacian1D 2) ^ 2) i j = if i = j then 2 else -2 :=
    fun i j ↦ by rw [sq, Matrix.mul_apply, Fin.sum_univ_two, hL, hL, hL, hL]
                 fin_cases i <;> fin_cases j <;> norm_num
  have hΔ : ∀ i j : Fin 2, fourthOrderNeumannLaplacian1D 2 1 i j =
      if i = j then -(7 / 6 : ℝ) else (7 / 6 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [fourthOrderNeumannLaplacian1D_apply, hL2] <;> norm_num
  refine ⟨hΔ, fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_, fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_⟩
  · rw [crossLaplacianMat_apply, hΔ]; congr 1
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [TauCeti.crossProductMatrix_apply, twoNodeUnitField]
  · rw [doubleCrossLaplacianMat_apply, hΔ]; congr 1; rw [crossProductMatrix_sq_eq]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [twoNodeUnitField]

/-- Joint intended-domain non-vacuity witness: on the 2-node 1D fourth-order Neumann grid with
spatially varying unit-sphere `mHat` and `k = 1/10, α = 1/2, ε = 1`, both Schemes A and B are
non-Hermitian and strictly accretive, so `hss_convergence` and `hss_optimal_beta` apply jointly. -/
theorem micromagnetic_schemes_joint_witness :
    ∃ mHat : Fin 2 → EuclideanSpace ℝ (Fin 3),
      let Δh := fourthOrderNeumannLaplacian1D 2 1
      let A := (schemeAMat (1 / 10) (1 / 2) 1 mHat Δh).map Complex.ofReal
      let B := (schemeBMat (1 / 10) (1 / 2) 1 mHat Δh).map Complex.ofReal
      (∀ j : Fin 2, ‖mHat j‖ = 1) ∧ mHat 0 ≠ mHat 1 ∧ ¬A.IsHermitian ∧ ¬B.IsHermitian ∧
        A.IsStrictlyAccretive ∧ B.IsStrictlyAccretive ∧
        hssSigma A (hssOptBeta A) < 1 ∧ hssSigma B (hssOptBeta B) < 1 := by
  refine ⟨twoNodeUnitField, ?_⟩; dsimp only; have ⟨_, hC, hD⟩ := twoNode_matrix_entries
  have hne : twoNodeUnitField 0 ≠ twoNodeUnitField 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [twoNodeUnitField] at h0
  have hnotA : ¬((schemeAMat (1 / 10) (1 / 2) 1 twoNodeUnitField
      (fourthOrderNeumannLaplacian1D 2 1)).map Complex.ofReal).IsHermitian := fun hH ↦ by
    have he := congrFun (congrFun hH.eq (1, 0)) (2, 0)
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_inj, schemeAMat_apply, hC, blockLaplacian_apply] at he; norm_num at he
  have hnotB : ¬((schemeBMat (1 / 10) (1 / 2) 1 twoNodeUnitField
      (fourthOrderNeumannLaplacian1D 2 1)).map Complex.ofReal).IsHermitian := fun hH ↦ by
    have he := congrFun (congrFun hH.eq (1, 0)) (2, 0)
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_inj, schemeBMat_apply, hC, hD] at he; norm_num at he
  have hA : ((schemeAMat (1 / 10) (1 / 2) 1 twoNodeUnitField
      (fourthOrderNeumannLaplacian1D 2 1)).map Complex.ofReal).IsStrictlyAccretive :=
    isStrictlyAccretive_schemeAMat_of_step_bound (by norm_num) twoNodeUnitField
      (posSemidef_neg_fourthOrderNeumannLaplacian1D 2 1) fun ⟨a, i⟩ ↦ by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hC]
        fin_cases a <;> fin_cases i <;> simp <;> norm_num
  have hB : ((schemeBMat (1 / 10) (1 / 2) 1 twoNodeUnitField
      (fourthOrderNeumannLaplacian1D 2 1)).map Complex.ofReal).IsStrictlyAccretive :=
    isStrictlyAccretive_schemeBMat_of_step_bound twoNodeUnitField
      (fourthOrderNeumannLaplacian1D 2 1) fun ⟨a, i⟩ ↦ by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hC, hD]
        fin_cases a <;> fin_cases i <;> simp <;> norm_num
  exact ⟨twoNodeUnitField_norm, hne, hnotA, hnotB, hA, hB,
    hssSigma_lt_one hA (hss_optimal_beta hA).1, hssSigma_lt_one hB (hss_optimal_beta hB).1⟩

/-- Every complex eigenvalue of a strictly accretive matrix `B` has strictly positive real part. -/
theorem re_pos_of_mem_spectrum_of_isStrictlyAccretive {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : 0 < μ.re := by
  have hroot : B.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [eval_charpoly, show scalar I μ - B = -(B - μ • 1) by
    ext i j; by_cases hij : i = j <;> simp [hij], det_neg, mul_eq_zero] at hroot
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hBv : B *ᵥ v = μ • v :=
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)
  have hpos := (Matrix.isStrictlyAccretive_iff_dotProduct.mp hB) v hv_ne
  change 0 < (star v ⬝ᵥ B *ᵥ v).re at hpos
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hvv_re : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i : I, Complex.normSq (v i) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_apply (v i)).symm
    exact hre ▸ Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hvv_im : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  rw [hBv, dotProduct_smul, smul_eq_mul, Complex.mul_re, hvv_im, mul_zero, sub_zero] at hpos
  exact pos_of_mul_pos_left hpos hvv_re.le

/-- Positive real parts of all complex eigenvalues of a non-Hermitian matrix `B` do not imply
`B.IsStrictlyAccretive`. -/
theorem exists_spectrum_re_pos_not_isStrictlyAccretive :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ ∈ spectrum ℂ B, 0 < μ.re) ∧ ¬B.IsStrictlyAccretive ∧ ¬B.IsHermitian := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 3], ![0, 1]]
  refine ⟨B, fun μ hμ ↦ ?_, fun hpd ↦ ?_, fun hHerm ↦ ?_⟩
  · have hroot : B.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμ
    rw [eval_charpoly, Matrix.det_fin_two,
      show (scalar (Fin 2) μ - B) 0 0 = μ - 1 by
        change (diagonal fun _ ↦ μ) 0 0 - B 0 0 = μ - 1; simp [B],
      show (scalar (Fin 2) μ - B) 1 1 = μ - 1 by
        change (diagonal fun _ ↦ μ) 1 1 - B 1 1 = μ - 1; simp [B],
      show (scalar (Fin 2) μ - B) 1 0 = 0 by
        change (diagonal fun _ ↦ μ) 1 0 - B 1 0 = 0; simp [B], mul_zero, sub_zero] at hroot
    rw [sub_eq_zero.mp (mul_self_eq_zero.mp hroot)]; norm_num
  · let x : Fin 2 → ℂ := ![1, -1]
    have hx : x ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [x] at h0
    have hpos := (Matrix.isStrictlyAccretive_iff_dotProduct.mp hpd) x hx
    change 0 < (star x ⬝ᵥ B *ᵥ x).re at hpos
    simp only [B, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos; norm_num at hpos
  · have h10 := congrFun (congrFun hHerm.eq 1) 0
    rw [Matrix.conjTranspose_apply] at h10; simp [B] at h10

private def twoNodeCounterexVec : Fin 3 × Fin 2 → ℝ
  | (0, 0) => 1 | (1, 0) => 1 | (2, 1) => 1 | _ => 0
private lemma twoNodeCounterexVec_ne_zero : (fun p ↦ (twoNodeCounterexVec p : ℂ)) ≠ 0 :=
  fun h ↦ by have h0 := congrFun h (0, 0); simp [twoNodeCounterexVec] at h0

/-- For spatially varying unit-sphere `mHat` on the 2-node 1D fourth-order Neumann grid, `S₁` is
not skew-symmetric, `(A.map ofReal).hermitianPart ≠ H₁.map ofReal`, and `A.map ofReal` fails
`Matrix.IsStrictlyAccretive`. -/
theorem exists_schemeA_printedS_not_skewSymm_and_not_isStrictlyAccretive :
    ∃ (k α ε : ℝ) (mHat : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      let Δh := fourthOrderNeumannLaplacian1D 2 1
      0 < k ∧ 0 < α ∧ 0 < ε ∧ (∀ j : Fin 2, ‖mHat j‖ = 1) ∧
        (schemeAPrintedS k ε mHat Δh)ᵀ ≠ -schemeAPrintedS k ε mHat Δh ∧
        ((schemeAMat k α ε mHat Δh).map Complex.ofReal).hermitianPart ≠
          (schemeAPrintedH k α ε Δh).map Complex.ofReal ∧
        ¬((schemeAMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive := by
  refine ⟨10, 1 / 2, 1, twoNodeUnitField, ?_⟩; dsimp only
  have ⟨hΔ, hC, _⟩ := twoNode_matrix_entries
  refine ⟨by norm_num, by norm_num, by norm_num, twoNodeUnitField_norm, ?_, ?_, ?_⟩
  · intro hsk; have he := congrFun (congrFun hsk (0, 0)) (2, 1)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, schemeAPrintedS_apply, hC] at he
    norm_num at he
  · intro hh; have he := congrFun (congrFun hh (0, 0)) (2, 1)
    simp only [Matrix.hermitianPart_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      schemeAMat_apply, schemeAPrintedH_apply, hC, blockLaplacian_apply] at he
    have hre := congrArg Complex.re he; norm_num at hre
  · intro hpd
    have hpos := (Matrix.isStrictlyAccretive_iff_dotProduct.mp hpd) _ twoNodeCounterexVec_ne_zero
    simp only [RCLike.re_to_complex, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_ofReal, schemeAMat_apply, hC, blockLaplacian_apply, hΔ,
      twoNodeCounterexVec] at hpos; norm_num at hpos

/-- For spatially varying unit-sphere `mHat` on the 2-node 1D fourth-order Neumann grid, even after
correcting the `(2, 3)` block entry, `H₂` is not symmetric, `S₂` is not skew-symmetric, and
`B.map ofReal` fails `Matrix.IsStrictlyAccretive`. -/
theorem exists_schemeB_printedH_not_symm_and_not_isStrictlyAccretive :
    ∃ (k α ε : ℝ) (mHat : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      let Δh := fourthOrderNeumannLaplacian1D 2 1
      0 < k ∧ 0 < α ∧ 0 < ε ∧ (∀ j : Fin 2, ‖mHat j‖ = 1) ∧
        ¬(schemeBPrintedH k α ε mHat Δh).IsSymm ∧
        (schemeBPrintedS k ε mHat Δh)ᵀ ≠ -schemeBPrintedS k ε mHat Δh ∧
        ¬((schemeBMat k α ε mHat Δh).map Complex.ofReal).IsStrictlyAccretive := by
  refine ⟨10, 1 / 2, 1, twoNodeUnitField, ?_⟩; dsimp only
  have ⟨_, hC, hD⟩ := twoNode_matrix_entries
  refine ⟨by norm_num, by norm_num, by norm_num, twoNodeUnitField_norm, ?_, ?_, ?_⟩
  · intro hsym; have he := hsym.apply (0, 0) (0, 1)
    simp only [schemeBPrintedH_apply, hD] at he; norm_num at he
  · intro hsk; have he := congrFun (congrFun hsk (0, 0)) (2, 1)
    simp only [Matrix.transpose_apply, Matrix.neg_apply, schemeBPrintedS_apply, hC] at he
    norm_num at he
  · intro hpd
    have hpos := (Matrix.isStrictlyAccretive_iff_dotProduct.mp hpd) _ twoNodeCounterexVec_ne_zero
    simp only [RCLike.re_to_complex, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_ofReal, schemeBMat_apply, hC, hD, twoNodeCounterexVec] at hpos; norm_num at hpos

/-- The `(1, 2)` entry of `(TauCeti.crossProductMatrix ℝ v.ofLp)²` disagrees with `v 0 * v 1` on
the unit sphere. -/
theorem exists_schemeB_printed_entry23_ne_actual :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      (TauCeti.crossProductMatrix ℝ v.ofLp * TauCeti.crossProductMatrix ℝ v.ofLp) 1 2 ≠
        v 0 * v 1 := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  have hnorm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; norm_num
    nlinarith [norm_nonneg v]
  refine ⟨v, hnorm, ?_⟩; rw [crossProductMatrix_sq_eq]
  simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
  positivity

/-- Replacing `-⟪m, f⟫` with `+⟪m, f⟫` in the expanded LLG damping term breaks equivalence with
`llgDoubleCrossVec` on the unit sphere. -/
theorem exists_schemeA_f_sign_discrepancy :
    ∃ m f : EuclideanSpace ℝ (Fin 3), ‖m‖ = 1 ∧
      llgDoubleCrossVec 1 1 m 0 f ≠
        (1 : ℝ) • ((1 : ℝ) • 0 + f) + (1 * (1 * 0 + inner ℝ m f)) • m -
          vec3Cross m ((1 : ℝ) • 0 + f) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀ : ‖e₀‖ = 1 := norm_toLp_basis (by norm_num)
  refine ⟨e₀, e₀, he₀, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  rw [llgDoubleCrossVec_apply, one_smul, zero_add, vec3Cross_self, neg_zero, vec3Cross_zero_right,
    smul_zero, sub_zero, real_inner_self_eq_norm_sq, he₀] at h0
  simp only [e₀, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    one_pow, mul_zero, zero_add, one_mul, Fin.isValue, Matrix.cons_val_zero] at h0; norm_num at h0
end CounterexamplesAndWitness

end Papers.arxiv_2608_24576
