module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Bačić, Carsten Hartmann, Philipp C.
   Böttcher, David Gross, Andrea Benigni, Dirk Witthaut, "Linear Approximations Provide Rigorous
   Conditions for Phase Locking in Oscillator Networks and Power Grids", arXiv:2610.24595 (v1),
   https://arxiv.org/abs/2610.24595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24595.NetworkAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Cycle-Space Projector, Loop-Flow Basis, and Bridge Properties

Formalizes the cycle-space projection geometry and bridge vs. cycle-edge dichotomy of
Sections 3 and 5 of *Linear Approximations Provide Rigorous Conditions for Phase Locking in
Oscillator Networks and Power Grids* (`arXiv:2610.24595v1`):

- Coupling-weighted inner product `kInner` ($\langle\boldsymbol{\xi},\boldsymbol{\zeta}\rangle_K
  = \boldsymbol{\xi}^\top \boldsymbol{K}^{-1}\boldsymbol{\zeta}$) and norm squared `kNormSq`
  ($\|\boldsymbol{\xi}\|_K^2$), with Cauchy–Schwarz inequality `kInner_sq_le_mul_kNormSq`.
- Cycle-space projector `cycleProjector` ($\boldsymbol{\Pi}_l = \mathds{1} -
  \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{E}$), satisfying
  $\boldsymbol{\Pi}_l^2 = \boldsymbol{\Pi}_l$, $\boldsymbol{E}\boldsymbol{\Pi}_l = 0$,
  and $\boldsymbol{K}\boldsymbol{\Pi}_l^\top = \boldsymbol{\Pi}_l\boldsymbol{K}$.
- Cycle-edge basis matrix `cycleBasisMatrix` ($\boldsymbol{C} \in \mathbb{R}^{|\mathcal{E}| \times
  (|\mathcal{E}| - |\mathcal{V}| + 1)}$) spanning $\ker(\boldsymbol{E})$, loop-flow decomposition
  $\boldsymbol{f} = \boldsymbol{f}^{\mathrm{DC}} + \boldsymbol{C}\boldsymbol{\ell}$, and
  zero-winding condition `IsZeroWinding`
  ($\boldsymbol{C}^\top\arcsin(\boldsymbol{K}^{-1}\boldsymbol{f}) = 0$).
- Vanishing of $\Pi_{e,e}$ on bridges and strict positivity $K_e \Pi_{e,e} > 0$ on non-bridges.

## Main declarations
- `kInner`, `kNormSq`, `kInner_sq_le_mul_kNormSq`: weighted inner product and Cauchy–Schwarz.
- `cycleProjector`, `cycleProjector_mul_self`, `incidenceMatrix_mul_cycleProjector`,
  `couplingMatrix_mul_cycleProjector_transpose`, `kInner_cycleProjector_left`: cycle projector.
- `cycleBasisMatrix`, `exists_loopFlow_decomp`, `IsZeroWinding`, `isZeroWinding_iff_exists_phases`:
  cycle basis and zero-winding branch characterization.
- `isBridge_imp_cycleProjector_diag_eq_zero`, `not_isBridge_imp_cycleProjector_diag_pos`:
  bridge vs. non-bridge diagonal entries of $\boldsymbol{\Pi}_l$.

## Source correspondence
Compiled TeX `main.tex` (`arXiv:2610.24595v1`):
- `\label{sec:graph-theory}`, `\label{eq:winding-condition}`: cycle-space projector
  $\boldsymbol{\Pi}_l$, cycle basis $\boldsymbol{C}$, and zero-winding branch $\boldsymbol{z} = 0$.
- `\label{thm:xi-a}` (proof, lines 390–486): vanishing on bridges and non-degeneracy
  $K_e\Pi_{e,e} > 0$ on non-bridge edges.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24595

open scoped BigOperators Matrix InnerProductSpace

section WeightedInner

variable {V : Type*} [Fintype V]

/-- Coupling-weighted inner product on edge flows:
$\langle\boldsymbol{\xi},\boldsymbol{\zeta}\rangle_K :=
\boldsymbol{\xi}^\top\boldsymbol{K}^{-1}\boldsymbol{\zeta} =
\sum_{e \in \mathcal{E}} K_e^{-1}\xi_e\zeta_e$. -/
noncomputable def kInner {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ : G.edgeSet → ℝ) : ℝ :=
  ∑ e : G.edgeSet, (K e)⁻¹ * ξ e * ζ e

/-- Definitional unfolding of `kInner`. -/
lemma kInner_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ : G.edgeSet → ℝ) :
    kInner K ξ ζ = ∑ e : G.edgeSet, (K e)⁻¹ * ξ e * ζ e := rfl

/-- Coupling-weighted squared norm $\|\boldsymbol{\xi}\|_K^2 :=
\langle\boldsymbol{\xi},\boldsymbol{\xi}\rangle_K$. -/
noncomputable def kNormSq {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ : G.edgeSet → ℝ) : ℝ :=
  kInner K ξ ξ

/-- Definitional unfolding of `kNormSq`. -/
lemma kNormSq_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ : G.edgeSet → ℝ) :
    kNormSq K ξ = kInner K ξ ξ := rfl

/-- Symmetry of `kInner`. -/
theorem kInner_comm {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ : G.edgeSet → ℝ) :
    kInner K ξ ζ = kInner K ζ ξ := by
  simp only [kInner_def]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Left additivity of `kInner`. -/
theorem kInner_add_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ₁ ξ₂ ζ : G.edgeSet → ℝ) :
    kInner K (ξ₁ + ξ₂) ζ = kInner K ξ₁ ζ + kInner K ξ₂ ζ := by
  simp only [kInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Right additivity of `kInner`. -/
theorem kInner_add_right {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ₁ ζ₂ : G.edgeSet → ℝ) :
    kInner K ξ (ζ₁ + ζ₂) = kInner K ξ ζ₁ + kInner K ξ ζ₂ := by
  rw [kInner_comm, kInner_add_left, kInner_comm K ζ₁, kInner_comm K ζ₂]

/-- Left subtraction in `kInner`. -/
theorem kInner_sub_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ₁ ξ₂ ζ : G.edgeSet → ℝ) :
    kInner K (ξ₁ - ξ₂) ζ = kInner K ξ₁ ζ - kInner K ξ₂ ζ := by
  simp only [kInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Right subtraction in `kInner`. -/
theorem kInner_sub_right {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ₁ ζ₂ : G.edgeSet → ℝ) :
    kInner K ξ (ζ₁ - ζ₂) = kInner K ξ ζ₁ - kInner K ξ ζ₂ := by
  rw [kInner_comm, kInner_sub_left, kInner_comm K ζ₁, kInner_comm K ζ₂]

/-- Left scalar multiplication in `kInner`. -/
theorem kInner_smul_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (c : ℝ) (ξ ζ : G.edgeSet → ℝ) :
    kInner K (c • ξ) ζ = c * kInner K ξ ζ := by
  simp only [kInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Right scalar multiplication in `kInner`. -/
theorem kInner_smul_right {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (c : ℝ) (ξ ζ : G.edgeSet → ℝ) :
    kInner K ξ (c • ζ) = c * kInner K ξ ζ := by
  rw [kInner_comm, kInner_smul_left, kInner_comm]

/-- Matrix representation $\langle\boldsymbol{\xi},\boldsymbol{\zeta}\rangle_K =
\boldsymbol{\xi}^\top \boldsymbol{K}^{-1}\boldsymbol{\zeta}$. -/
theorem kInner_eq_dotProduct {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (ξ ζ : G.edgeSet → ℝ) :
    kInner K ξ ζ = ξ ⬝ᵥ (invCouplingMatrix K *ᵥ ζ) := by
  classical
  simp only [kInner_def, dotProduct, invCouplingMatrix_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Nonnegativity of $\|\boldsymbol{\xi}\|_K^2$ when $K_e > 0$. -/
theorem kNormSq_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (ξ : G.edgeSet → ℝ) :
    0 ≤ kNormSq K ξ := by
  simp only [kNormSq_def, kInner_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have h1 : 0 ≤ (K e)⁻¹ * (ξ e) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt (hK e))) (sq_nonneg _)
  linarith [show (K e)⁻¹ * ξ e * ξ e = (K e)⁻¹ * (ξ e) ^ 2 by ring]

/-- Positive definiteness of $\|\boldsymbol{\xi}\|_K^2$ when $K_e > 0$. -/
theorem kNormSq_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (ξ : G.edgeSet → ℝ) :
    kNormSq K ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    simp only [kNormSq_def, kInner_def] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg] at h0
    · ext e
      have he := h0 e (Finset.mem_univ e)
      have he' : (K e)⁻¹ * (ξ e) ^ 2 = 0 := by
        linarith [show (K e)⁻¹ * ξ e * ξ e = (K e)⁻¹ * (ξ e) ^ 2 by ring]
      rcases mul_eq_zero.mp he' with hinv | hsq
      · exact False.elim ((ne_of_gt (inv_pos.mpr (hK e))) hinv)
      · exact sq_eq_zero_iff.mp hsq
    · intro e _
      linarith [show 0 ≤ (K e)⁻¹ * (ξ e) ^ 2 from
        mul_nonneg (inv_nonneg.mpr (le_of_lt (hK e))) (sq_nonneg _),
        show (K e)⁻¹ * ξ e * ξ e = (K e)⁻¹ * (ξ e) ^ 2 by ring]
  · rintro rfl
    simp [kNormSq_def, kInner_def]

/-- Expansion of $\|\boldsymbol{u} - \boldsymbol{v}\|_K^2$. -/
theorem kNormSq_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (u v : G.edgeSet → ℝ) :
    kNormSq K (u - v) = kNormSq K u - 2 * kInner K u v + kNormSq K v := by
  simp only [kNormSq_def, kInner_sub_left, kInner_sub_right, kInner_comm K v u]
  ring

/-- Cauchy–Schwarz inequality for the $K$-weighted inner product:
$\langle\boldsymbol{u},\boldsymbol{v}\rangle_K^2 \le
\|\boldsymbol{u}\|_K^2 \|\boldsymbol{v}\|_K^2$. -/
theorem kInner_sq_le_mul_kNormSq {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (u v : G.edgeSet → ℝ) :
    (kInner K u v) ^ 2 ≤ kNormSq K u * kNormSq K v := by
  by_cases hu : kNormSq K u = 0
  · have hu0 : u = 0 := (kNormSq_eq_zero_iff hK u).mp hu
    subst hu0
    simp [kInner_def, kNormSq_def]
  · have hupos : 0 < kNormSq K u := lt_of_le_of_ne (kNormSq_nonneg hK u) (Ne.symm hu)
    let t : ℝ := kInner K u v / kNormSq K u
    have hnonneg : 0 ≤ kNormSq K (t • u - v) := kNormSq_nonneg hK _
    rw [kNormSq_sub, kNormSq_def, kInner_smul_left, kInner_smul_right, kInner_smul_left] at hnonneg
    have hquad : 0 ≤ t ^ 2 * kNormSq K u - 2 * t * kInner K u v + kNormSq K v := by
      simp only [kNormSq_def] at hnonneg ⊢
      linarith [show t * (t * kInner K u u) - 2 * (t * kInner K u v) + kInner K v v =
        t ^ 2 * kInner K u u - 2 * t * kInner K u v + kInner K v v by ring]
    have hsimp : t ^ 2 * kNormSq K u - 2 * t * kInner K u v + kNormSq K v =
        kNormSq K v - (kInner K u v) ^ 2 / kNormSq K u := by
      dsimp only [t]
      field_simp [ne_of_gt hupos]
      ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hupos, mul_comm] at hquad
    exact hquad

end WeightedInner

section Projector

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Orthogonal projector onto the cycle space $\ker(\boldsymbol{E})$ with respect to
$\langle\cdot,\cdot\rangle_K$:
$\boldsymbol{\Pi}_l = \mathds{1} -
\boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{E}$. -/
noncomputable def cycleProjector (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) : Matrix G.edgeSet G.edgeSet ℝ :=
  1 - couplingMatrix K * (incidenceMatrix G src tgt)ᵀ *
    laplacianPinv G src tgt K * incidenceMatrix G src tgt

/-- Definitional unfolding of `cycleProjector`. -/
lemma cycleProjector_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    cycleProjector G src tgt K =
      1 - couplingMatrix K * (incidenceMatrix G src tgt)ᵀ *
        laplacianPinv G src tgt K * incidenceMatrix G src tgt := rfl

/-- Idempotence $\boldsymbol{\Pi}_l^2 = \boldsymbol{\Pi}_l$. -/
theorem cycleProjector_mul_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    cycleProjector G src tgt K * cycleProjector G src tgt K =
      cycleProjector G src tgt K := by
  let A := couplingMatrix K * (incidenceMatrix G src tgt)ᵀ *
    laplacianPinv G src tgt K * incidenceMatrix G src tgt
  have hAA : A * A = A := by
    calc
      A * A =
          couplingMatrix K * (incidenceMatrix G src tgt)ᵀ *
            (laplacianPinv G src tgt K *
              (incidenceMatrix G src tgt * couplingMatrix K * (incidenceMatrix G src tgt)ᵀ) *
              laplacianPinv G src tgt K) *
            incidenceMatrix G src tgt := by
        simp only [A, Matrix.mul_assoc]
      _ = couplingMatrix K * (incidenceMatrix G src tgt)ᵀ *
            laplacianPinv G src tgt K * incidenceMatrix G src tgt := by
        rw [← weightedLaplacian_def, laplacianPinv_mul_weightedLaplacian_mul_self]
      _ = A := rfl
  change (1 - A) * (1 - A) = 1 - A
  simp only [sub_mul, mul_sub, one_mul, mul_one, hAA]
  abel

/-- Range annihilation $\boldsymbol{E}\boldsymbol{\Pi}_l = 0$ on connected graphs. -/
theorem incidenceMatrix_mul_cycleProjector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) :
    incidenceMatrix G src tgt * cycleProjector G src tgt K = 0 := by
  ext n e
  have hcol (f : G.edgeSet → ℝ) :
      (incidenceMatrix G src tgt * cycleProjector G src tgt K) *ᵥ f = 0 := by
    rw [cycleProjector_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hL : incidenceMatrix G src tgt *ᵥ
        ((couplingMatrix K * (incidenceMatrix G src tgt)ᵀ) *ᵥ
          (laplacianPinv G src tgt K *ᵥ (incidenceMatrix G src tgt *ᵥ f))) =
        weightedLaplacian G src tgt K *ᵥ
          (laplacianPinv G src tgt K *ᵥ (incidenceMatrix G src tgt *ᵥ f)) := by
      rw [weightedLaplacian_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hL, weightedLaplacian_mulVec_laplacianPinv_mulVec hG h_edge hK
      (sum_incidenceMatrix_mulVec h_edge f), sub_self]
  have h := congrFun (hcol (Pi.single e 1)) n
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Symmetry with respect to coupling matrix:
$\boldsymbol{K}\boldsymbol{\Pi}_l^\top = \boldsymbol{\Pi}_l\boldsymbol{K}$. -/
theorem couplingMatrix_mul_cycleProjector_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) :
    couplingMatrix K * (cycleProjector G src tgt K)ᵀ =
      cycleProjector G src tgt K * couplingMatrix K := by
  have hKsym : (couplingMatrix K).IsSymm := by
    ext e₁ e₂
    simp only [Matrix.transpose_apply, couplingMatrix_def, Matrix.diagonal_apply]
    by_cases h : e₁ = e₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hLsym : (laplacianPinv G src tgt K).IsSymm := isSymm_laplacianPinv G src tgt K
  rw [cycleProjector_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hKsym.eq, hLsym.eq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- Self-adjointness of $\boldsymbol{\Pi}_l$ with respect to $\langle\cdot,\cdot\rangle_K$:
$\langle\boldsymbol{\Pi}_l\boldsymbol{\xi},\boldsymbol{\zeta}\rangle_K =
\langle\boldsymbol{\xi},\boldsymbol{\Pi}_l\boldsymbol{\zeta}\rangle_K$. -/
theorem kInner_cycleProjector_left {G : SimpleGraph V} [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (ξ ζ : G.edgeSet → ℝ) :
    kInner K (cycleProjector G src tgt K *ᵥ ξ) ζ =
      kInner K ξ (cycleProjector G src tgt K *ᵥ ζ) := by
  have hKinv : invCouplingMatrix K * couplingMatrix K = 1 := by
    ext e e'
    simp only [invCouplingMatrix_def, couplingMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : e = e'
    · subst h
      rw [Finset.sum_eq_single e]
      · simp [inv_mul_cancel₀ (ne_of_gt (hK e))]
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases hb : e = b
        · subst hb; simp [h]
        · simp [hb]
  have hKinv' : couplingMatrix K * invCouplingMatrix K = 1 := by
    ext e e'
    simp only [couplingMatrix_def, invCouplingMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : e = e'
    · subst h
      rw [Finset.sum_eq_single e]
      · simp [mul_inv_cancel₀ (ne_of_gt (hK e))]
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases hb : e = b
        · subst hb; simp [h]
        · simp [hb]
  have hcomm : invCouplingMatrix K * cycleProjector G src tgt K =
      (cycleProjector G src tgt K)ᵀ * invCouplingMatrix K := by
    calc
      invCouplingMatrix K * cycleProjector G src tgt K
        = invCouplingMatrix K * (cycleProjector G src tgt K * 1) := by rw [Matrix.mul_one]
      _ = invCouplingMatrix K * (cycleProjector G src tgt K *
            (couplingMatrix K * invCouplingMatrix K)) := by rw [hKinv']
      _ = invCouplingMatrix K * ((cycleProjector G src tgt K * couplingMatrix K) *
            invCouplingMatrix K) := by rw [Matrix.mul_assoc]
      _ = invCouplingMatrix K * ((couplingMatrix K * (cycleProjector G src tgt K)ᵀ) *
            invCouplingMatrix K) := by rw [couplingMatrix_mul_cycleProjector_transpose]
      _ = (invCouplingMatrix K * couplingMatrix K) * (cycleProjector G src tgt K)ᵀ *
            invCouplingMatrix K := by simp only [Matrix.mul_assoc]
      _ = (cycleProjector G src tgt K)ᵀ * invCouplingMatrix K := by rw [hKinv, Matrix.one_mul]
  rw [kInner_eq_dotProduct, kInner_eq_dotProduct, Matrix.dotProduct_mulVec]
  have hvec : (cycleProjector G src tgt K *ᵥ ξ) ᵥ* invCouplingMatrix K =
      ξ ᵥ* ((cycleProjector G src tgt K)ᵀ * invCouplingMatrix K) := by
    ext e'
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec, ← hcomm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Vectors in $\ker(\boldsymbol{E})$ are fixed by $\boldsymbol{\Pi}_l$. -/
theorem cycleProjector_mulVec_eq_self_of_ker (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) {ξ : G.edgeSet → ℝ}
    (hξ : incidenceMatrix G src tgt *ᵥ ξ = 0) :
    cycleProjector G src tgt K *ᵥ ξ = ξ := by
  rw [cycleProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    hξ, Matrix.mulVec_zero, sub_zero]

/-- Every projected vector $\boldsymbol{\Pi}_l\boldsymbol{\xi}$ lies in $\ker(\boldsymbol{E})$. -/
theorem incidenceMatrix_mulVec_cycleProjector_mulVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (ξ : G.edgeSet → ℝ) :
    incidenceMatrix G src tgt *ᵥ (cycleProjector G src tgt K *ᵥ ξ) = 0 := by
  rw [Matrix.mulVec_mulVec, incidenceMatrix_mul_cycleProjector hG h_edge hK, Matrix.zero_mulVec]

/-- Identity $K_e \Pi_{e,e} = \|\boldsymbol{\Pi}_l\boldsymbol{K}\boldsymbol{w}_e\|_K^2$,
showing in particular that $K_e \Pi_{e,e} \ge 0$ for every edge $e$. -/
theorem cycleProjector_diag_mul_coupling_eq_kNormSq (G : SimpleGraph V) [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (e : G.edgeSet) :
    K e * cycleProjector G src tgt K e e =
      kNormSq K (cycleProjector G src tgt K *ᵥ
        (couplingMatrix K *ᵥ Pi.single e 1)) := by
  let w : G.edgeSet → ℝ := Pi.single e 1
  have hKw : couplingMatrix K *ᵥ w = K e • w := by
    ext e'
    simp only [w, couplingMatrix_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : e' = e
    · subst h
      rw [Finset.sum_eq_single e']
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e'))
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases hb : e' = b
        · subst hb; simp [h]
        · simp [hb]
  have h1 := kInner_cycleProjector_left src tgt hK
    (couplingMatrix K *ᵥ w) (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ w))
  rw [kNormSq_def, h1, Matrix.mulVec_mulVec, cycleProjector_mul_self, hKw,
    kInner_smul_left, Matrix.mulVec_smul, kInner_smul_right, kInner_def]
  have hsum : (∑ e' : G.edgeSet, (K e')⁻¹ * w e' * (cycleProjector G src tgt K *ᵥ w) e') =
      (K e)⁻¹ * cycleProjector G src tgt K e e := by
    rw [Finset.sum_eq_single e]
    · simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro e' _ hne; simp [w, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
  rw [hsum]
  field_simp [ne_of_gt (hK e)]

end Projector

section CycleBasisAndWinding

variable {V : Type*} [Fintype V]

/-- Dimension of the cycle space $\dim \ker(\boldsymbol{E}) = |\mathcal{E}| - |\mathcal{V}| + 1$
for a finite connected graph. -/
theorem finrank_ker_incidenceMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (incidenceMatrix G src tgt))) =
      Fintype.card G.edgeSet + 1 - Fintype.card V := by
  classical
  let E_lin := Matrix.mulVecLin (incidenceMatrix G src tgt)
  let sumLin : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∑ v : V, p v
      map_add' := fun p q ↦ Finset.sum_add_distrib
      map_smul' := fun c p ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range E_lin = LinearMap.ker sumLin := by
    ext p
    simp only [LinearMap.mem_range, LinearMap.mem_ker, E_lin, Matrix.mulVecLin_apply, sumLin,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨f, rfl⟩
      exact sum_incidenceMatrix_mulVec h_edge f
    · intro hp
      exact ⟨dcFlow G src tgt (fun _ ↦ 1) p,
        incidenceMatrix_mulVec_dcFlow hG h_edge (fun _ ↦ zero_lt_one) hp⟩
  have hsum_surj : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨Pi.single v₀ r, ?_⟩
    simp [sumLin, Pi.single_apply]
  have hker_sum : Module.finrank ℝ (LinearMap.ker sumLin) + 1 = Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_pi, add_comm] at h
    exact h
  have hE := LinearMap.finrank_range_add_finrank_ker E_lin
  rw [hrange, Module.finrank_pi] at hE
  dsimp only [E_lin] at hE
  omega

/-- Cycle-edge incidence basis matrix
$\boldsymbol{C} \in \mathbb{R}^{|\mathcal{E}| \times (|\mathcal{E}| + 1 - |\mathcal{V}|)}$
whose columns form a basis of $\ker(\boldsymbol{E})$. -/
noncomputable def cycleBasisMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) :
    Matrix G.edgeSet (Fin (Fintype.card G.edgeSet + 1 - Fintype.card V)) ℝ :=
  let b := Module.finBasisOfFinrankEq ℝ
    (LinearMap.ker (Matrix.mulVecLin (incidenceMatrix G src tgt)))
    (finrank_ker_incidenceMatrix hG h_edge)
  Matrix.of fun e i ↦ (b i : G.edgeSet → ℝ) e

/-- Orthogonality $\boldsymbol{E}\boldsymbol{C} = 0$. -/
theorem incidenceMatrix_mul_cycleBasisMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) :
    incidenceMatrix G src tgt * cycleBasisMatrix G hG h_edge = 0 := by
  ext n i
  let b := Module.finBasisOfFinrankEq ℝ
    (LinearMap.ker (Matrix.mulVecLin (incidenceMatrix G src tgt)))
    (finrank_ker_incidenceMatrix hG h_edge)
  have hker : incidenceMatrix G src tgt *ᵥ (b i : G.edgeSet → ℝ) = 0 := (b i).2
  have h := congrFun hker n
  simpa [cycleBasisMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, b] using h

/-- Exactness $\mathrm{range}(\boldsymbol{C}) = \ker(\boldsymbol{E})$. -/
theorem mem_range_cycleBasisMatrix_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1) (ξ : G.edgeSet → ℝ) :
    ξ ∈ LinearMap.range (Matrix.mulVecLin (cycleBasisMatrix G hG h_edge)) ↔
      incidenceMatrix G src tgt *ᵥ ξ = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ
    (LinearMap.ker (Matrix.mulVecLin (incidenceMatrix G src tgt)))
    (finrank_ker_incidenceMatrix hG h_edge)
  constructor
  · rintro ⟨ℓ, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      incidenceMatrix_mul_cycleBasisMatrix G hG h_edge, Matrix.zero_mulVec]
  · intro hξ
    let x : LinearMap.ker (Matrix.mulVecLin (incidenceMatrix G src tgt)) := ⟨ξ, hξ⟩
    refine ⟨fun i ↦ b.repr x i, ?_⟩
    rw [Matrix.mulVecLin_apply]
    ext e
    have he := congrFun (congrArg Subtype.val (b.sum_repr x)) e
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at he
    change ∑ i, (b i : G.edgeSet → ℝ) e * b.repr x i = ξ e
    simpa only [mul_comm] using he

/-- Loop-flow decomposition: every balanced flow $\boldsymbol{f}$ satisfying
$\boldsymbol{E}\boldsymbol{f} = \boldsymbol{p}$ decomposes as
$\boldsymbol{f} = \boldsymbol{f}^{\mathrm{DC}} + \boldsymbol{C}\boldsymbol{\ell}$. -/
theorem exists_loopFlow_decomp [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f : G.edgeSet → ℝ} (hf : incidenceMatrix G src tgt *ᵥ f = p) :
    ∃ ℓ : Fin (Fintype.card G.edgeSet + 1 - Fintype.card V) → ℝ,
      f = dcFlow G src tgt K p + cycleBasisMatrix G hG h_edge *ᵥ ℓ := by
  have hp : ∑ n : V, p n = 0 := by
    rw [← hf]
    exact sum_incidenceMatrix_mulVec h_edge f
  have hdiff : incidenceMatrix G src tgt *ᵥ (f - dcFlow G src tgt K p) = 0 := by
    rw [Matrix.mulVec_sub, hf, incidenceMatrix_mulVec_dcFlow hG h_edge hK hp, sub_self]
  rcases (mem_range_cycleBasisMatrix_iff G hG h_edge _).mpr hdiff with ⟨ℓ, hℓ⟩
  refine ⟨ℓ, ?_⟩
  rw [Matrix.mulVecLin_apply] at hℓ
  ext e
  have he := congrFun hℓ e
  dsimp only [Pi.sub_apply] at he
  dsimp only [Pi.add_apply]
  linarith

/-- Zero-winding condition $\boldsymbol{z} = \boldsymbol{0}$ in Eq. (9):
$\boldsymbol{C}^\top \arcsin(\boldsymbol{K}^{-1}\boldsymbol{f}) = \boldsymbol{0}$. -/
noncomputable def IsZeroWinding (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) : Prop :=
  (cycleBasisMatrix G hG h_edge)ᵀ *ᵥ
    (fun e ↦ Real.arcsin ((K e)⁻¹ * f e)) = 0

/-- Definitional unfolding of `IsZeroWinding`. -/
lemma isZeroWinding_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) :
    IsZeroWinding G hG h_edge K f ↔
      (cycleBasisMatrix G hG h_edge)ᵀ *ᵥ
        (fun e ↦ Real.arcsin ((K e)⁻¹ * f e)) = 0 := Iff.rfl

/-- Zero-winding compatibility $\boldsymbol{C}^\top\arcsin(\boldsymbol{K}^{-1}\boldsymbol{f}) = 0$
holds if and only if $\arcsin(\boldsymbol{K}^{-1}\boldsymbol{f}) =
\boldsymbol{E}^\top\boldsymbol{\theta}$ for some nodal phase vector $\boldsymbol{\theta}$. -/
theorem isZeroWinding_iff_exists_phases (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) :
    IsZeroWinding G hG h_edge K f ↔
      ∃ θ : V → ℝ, ∀ e : G.edgeSet,
        Real.arcsin ((K e)⁻¹ * f e) = θ (src e) - θ (tgt e) := by
  classical
  let a : G.edgeSet → ℝ := fun e ↦ Real.arcsin ((K e)⁻¹ * f e)
  constructor
  · intro hz
    let TE := Matrix.toEuclideanLin (incidenceMatrix G src tgt)
    let TEt := Matrix.toEuclideanLin (incidenceMatrix G src tgt)ᵀ
    have hadj_inner (θ_euc : EuclideanSpace ℝ V) (x : EuclideanSpace ℝ G.edgeSet) :
        ⟪TEt θ_euc, x⟫_ℝ = ⟪θ_euc, TE x⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change x.ofLp ⬝ᵥ ((incidenceMatrix G src tgt)ᵀ *ᵥ θ_euc.ofLp) =
        (incidenceMatrix G src tgt *ᵥ x.ofLp) ⬝ᵥ θ_euc.ofLp
      have hvec : x.ofLp ᵥ* (incidenceMatrix G src tgt)ᵀ =
          incidenceMatrix G src tgt *ᵥ x.ofLp := by
        ext n; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [Matrix.dotProduct_mulVec, hvec, dotProduct_comm]
    let ya : EuclideanSpace ℝ G.edgeSet := WithLp.toLp 2 a
    have hya : ya ∈ TE.kerᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hEx : incidenceMatrix G src tgt *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
      rcases (mem_range_cycleBasisMatrix_iff G hG h_edge x.ofLp).mpr hEx with ⟨ℓ, hℓ⟩
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ya]
      have hdot : a ⬝ᵥ x.ofLp = 0 := by
        rw [← hℓ, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec]
        have hvec : a ᵥ* cycleBasisMatrix G hG h_edge =
            (cycleBasisMatrix G hG h_edge)ᵀ *ᵥ a := by
          ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hvec, hz, zero_dotProduct]
      simpa [dotProduct, mul_comm] using hdot
    have hker : TEt.rangeᗮ = TE.ker := by
      ext x
      simp only [Submodule.mem_orthogonal, LinearMap.mem_ker]
      constructor
      · intro hx
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        have h0 := hx (TEt (TE x)) ⟨TE x, rfl⟩
        rwa [hadj_inner (TE x) x] at h0
      · intro hx z hz
        rcases hz with ⟨θ_euc, rfl⟩
        rw [hadj_inner θ_euc x, hx, inner_zero_right]
    rw [← hker, Submodule.orthogonal_orthogonal] at hya
    rcases hya with ⟨θ_euc, hθ⟩
    refine ⟨θ_euc.ofLp, fun e ↦ ?_⟩
    have he := congrFun (congrArg WithLp.ofLp hθ) e
    have he' : ((incidenceMatrix G src tgt)ᵀ *ᵥ θ_euc.ofLp) e = a e := he
    rw [incidenceMatrix_transpose_mulVec_apply h_edge] at he'
    exact he'.symm
  · rintro ⟨θ, hθ⟩
    have ha : a = (incidenceMatrix G src tgt)ᵀ *ᵥ θ := by
      ext e
      rw [incidenceMatrix_transpose_mulVec_apply h_edge]
      exact hθ e
    rw [isZeroWinding_def]
    change (cycleBasisMatrix G hG h_edge)ᵀ *ᵥ a = 0
    rw [ha, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      incidenceMatrix_mul_cycleBasisMatrix G hG h_edge, Matrix.transpose_zero, Matrix.zero_mulVec]

end CycleBasisAndWinding

section BridgesAndCycleEdges

variable {V : Type*}

private noncomputable def walkFlow {G : SimpleGraph V} (src : G.edgeSet → V)
    {a b : V} (q : G.Walk a b) (e : G.edgeSet) : ℝ := by
  classical
  exact SimpleGraph.Walk.rec (motive := fun {_ _} _ ↦ ℝ) 0
    (fun {u v _} _ _ ih ↦
      (if s(u, v) = e.1 then (if u = src e then 1 else -1) else 0) + ih) q

private lemma walkFlow_nil {G : SimpleGraph V} (src : G.edgeSet → V)
    (a : V) (e : G.edgeSet) :
    walkFlow src (.nil : G.Walk a a) e = 0 := rfl

private lemma walkFlow_cons {G : SimpleGraph V} (src : G.edgeSet → V)
    {a c d : V} (hadj : G.Adj a c) (q' : G.Walk c d) (e : G.edgeSet) :
    walkFlow src (.cons hadj q') e = by
      classical
      exact (if s(a, c) = e.1 then (if a = src e then 1 else -1) else 0) + walkFlow src q' e :=
  rfl

private lemma walkFlow_eq_zero_of_notMem {G : SimpleGraph V} (src : G.edgeSet → V)
    {a b : V} (q : G.Walk a b) {e : G.edgeSet} (he : e.1 ∉ q.edges) :
    walkFlow src q e = 0 := by
  classical
  induction q with
  | nil => exact walkFlow_nil src _ e
  | @cons a c d hadj q' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    have hne : s(a, c) ≠ e.1 := Ne.symm he.1
    rw [walkFlow_cons]
    simp [hne, ih he.2]

private lemma walkFlow_ne_zero_of_nodup {G : SimpleGraph V} (src : G.edgeSet → V)
    {a b : V} (q : G.Walk a b) (hnodup : q.edges.Nodup)
    {e : G.edgeSet} (he : e.1 ∈ q.edges) :
    walkFlow src q e ≠ 0 := by
  classical
  induction q with
  | nil => simp at he
  | @cons a c d hadj q' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup he
    rw [walkFlow_cons]
    rcases he with he_eq | he'
    · have he_sym : s(a, c) = e.1 := he_eq.symm
      have hnotmem : e.1 ∉ q'.edges := he_eq ▸ hnodup.1
      simp only [he_sym, ↓reduceIte, walkFlow_eq_zero_of_notMem src q' hnotmem, add_zero]
      split_ifs <;> norm_num
    · have hneq : s(a, c) ≠ e.1 := fun h ↦ hnodup.1 (h ▸ he')
      simp only [hneq, ↓reduceIte, zero_add]
      exact ih hnodup.2 he'

variable [Fintype V]

private lemma incidenceMatrix_mulVec_walkFlow {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {a b : V} (q : G.Walk a b) (n : V) :
    (incidenceMatrix G src tgt *ᵥ walkFlow src q) n = by
      classical
      exact (if n = a then (1 : ℝ) else 0) - if n = b then 1 else 0 := by
  classical
  induction q with
  | nil =>
    simp only [walkFlow_nil, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, sub_self]
  | @cons a c d hadj q' ih =>
    let e₀ : G.edgeSet := ⟨s(a, c), G.mem_edgeSet.mpr hadj⟩
    have hstep (e : G.edgeSet) :
        incidenceMatrix G src tgt n e *
            (if s(a, c) = e.1 then (if a = src e then (1 : ℝ) else -1) else 0) =
          if e = e₀ then (if n = a then 1 else 0) - (if n = c then 1 else 0) else 0 := by
      by_cases he : e = e₀
      · subst he
        have hs : s(src e₀, tgt e₀) = s(a, c) := h_edge e₀
        have hne : a ≠ c := G.ne_of_adj hadj
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [e₀, incidenceMatrix_apply, ↓reduceIte, h1, h2, mul_one]
          by_cases hna : n = a
          · simp [hna, hne]
          · by_cases hnc : n = c
            · simp [hnc, hne.symm]
            · simp [hna, hnc]
        · simp only [e₀, incidenceMatrix_apply, ↓reduceIte, h1, h2, hne, mul_neg, mul_one]
          by_cases hna : n = a
          · simp [hna, hne]
          · by_cases hnc : n = c
            · simp [hnc, hne.symm]
            · simp [hna, hnc]
      · have hval : s(a, c) ≠ e.1 := fun h ↦ he (Subtype.ext h.symm)
        simp [he, hval]
    have hlin : (incidenceMatrix G src tgt *ᵥ walkFlow src (.cons hadj q')) n =
        (∑ e : G.edgeSet, incidenceMatrix G src tgt n e *
          (if s(a, c) = e.1 then (if a = src e then (1 : ℝ) else -1) else 0)) +
          (incidenceMatrix G src tgt *ᵥ walkFlow src q') n := by
      simp only [Matrix.mulVec, dotProduct, walkFlow_cons]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hlin]
    simp_rw [hstep]
    rw [Finset.sum_ite_eq' Finset.univ e₀]
    simp only [Finset.mem_univ, ↓reduceIte, ih]
    ring

/-- Every cycle flow $\boldsymbol{\xi} \in \ker(\boldsymbol{E})$ vanishes on every bridge. -/
theorem isBridge_imp_ker_incidence_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {e : G.edgeSet} (he : G.IsBridge e.1)
    {ξ : G.edgeSet → ℝ} (hξ : incidenceMatrix G src tgt *ᵥ ξ = 0) :
    ξ e = 0 := by
  classical
  have hnot_reach : ¬ (G.deleteEdges {e.1}).Reachable (src e) (tgt e) := by
    have he' : G.IsBridge s(src e, tgt e) := (h_edge e).symm ▸ he
    have hr := SimpleGraph.isBridge_iff.mp he'
    rwa [h_edge e] at hr
  let S : Finset V := Finset.univ.filter fun v ↦ (G.deleteEdges {e.1}).Reachable (src e) v
  have hsum0 : ∑ v ∈ S, (incidenceMatrix G src tgt *ᵥ ξ) v = 0 := by
    simp [hξ]
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hcol_sum (e' : G.edgeSet) :
      (∑ v ∈ S, if v = src e' then (1 : ℝ) else if v = tgt e' then -1 else 0) =
        if e' = e then 1 else 0 := by
    have hne : src e' ≠ tgt e' := src_ne_tgt h_edge e'
    by_cases h1 : src e' ∈ S <;> by_cases h2 : tgt e' ∈ S
    · rw [← Finset.add_sum_erase _ _ h1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩),
        Finset.sum_eq_zero]
      · simp only [↓reduceIte, hne.symm]
        split_ifs with heq
        · subst heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2
          exact False.elim (hnot_reach h2)
        · norm_num
      · intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hv1, hv'⟩
        simp [hv1, (Finset.mem_erase.mp hv').1]
    · rw [← Finset.add_sum_erase _ _ h1, Finset.sum_eq_zero]
      · simp only [↓reduceIte, add_zero, left_eq_ite_iff]
        intro hne_e
        exfalso
        apply h2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        refine h1.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨adj_src_tgt h_edge e', ?_⟩
        rw [Set.mem_singleton_iff, h_edge e']
        exact fun hval ↦ hne_e (Subtype.ext hval)
      · intro v hv
        have hv1 : v ≠ src e' := (Finset.mem_erase.mp hv).1
        have hv2 : v ≠ tgt e' := fun h ↦ h2 (h ▸ (Finset.mem_erase.mp hv).2)
        simp [hv1, hv2]
    · rw [← Finset.add_sum_erase _ _ h2, Finset.sum_eq_zero]
      · have hne' : tgt e' ≠ src e' := hne.symm
        simp only [hne', ↓reduceIte, add_zero]
        exfalso
        apply h1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
        by_cases heq : e' = e
        · subst heq; exact SimpleGraph.Reachable.refl _
        · refine h2.trans (SimpleGraph.Adj.reachable ?_).symm
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨adj_src_tgt h_edge e', ?_⟩
          rw [Set.mem_singleton_iff, h_edge e']
          exact fun hval ↦ heq (Subtype.ext hval)
      · intro v hv
        have hv2 : v ≠ tgt e' := (Finset.mem_erase.mp hv).1
        have hv1 : v ≠ src e' := fun h ↦ h1 (h ▸ (Finset.mem_erase.mp hv).2)
        simp [hv1, hv2]
    · rw [Finset.sum_eq_zero]
      · simp only [right_eq_ite_iff]
        rintro rfl
        exact False.elim
          (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩))
      · intro v hv
        have hv1 : v ≠ src e' := fun h ↦ h1 (h ▸ hv)
        have hv2 : v ≠ tgt e' := fun h ↦ h2 (h ▸ hv)
        simp [hv1, hv2]
  simp_rw [← Finset.sum_mul, hcol_sum] at hsum0
  rw [Finset.sum_eq_single e] at hsum0
  · simpa using hsum0
  · intro b _ hb; simp [hb]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ e))

/-- Every non-bridge edge lies on a simple cycle and hence supports a nonzero cycle flow
in $\ker(\boldsymbol{E})$. -/
theorem not_isBridge_imp_exists_ker_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {e : G.edgeSet} (he : ¬ G.IsBridge e.1) :
    ∃ ξ : G.edgeSet → ℝ, incidenceMatrix G src tgt *ᵥ ξ = 0 ∧ ξ e ≠ 0 := by
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem e.2] at he
  push Not at he
  rcases he with ⟨u, p, hp, he_mem⟩
  refine ⟨walkFlow src p, ?_, walkFlow_ne_zero_of_nodup src p hp.edges_nodup he_mem⟩
  ext n
  rw [incidenceMatrix_mulVec_walkFlow h_edge p n]
  simp

/-- For every bridge $e$, the diagonal entry $\Pi_{e,e}$ of the cycle projector vanishes. -/
theorem isBridge_imp_cycleProjector_diag_eq_zero [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {e : G.edgeSet} (he : G.IsBridge e.1) :
    cycleProjector G src tgt K e e = 0 := by
  let ξ := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)
  have hξ_ker : incidenceMatrix G src tgt *ᵥ ξ = 0 :=
    incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK _
  have hξ_e : ξ e = 0 := isBridge_imp_ker_incidence_eq_zero h_edge he hξ_ker
  have hξ_eq : ξ e = cycleProjector G src tgt K e e * K e := by
    dsimp only [ξ]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e]
    · simp [couplingMatrix_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
    · intro b _ hb
      have hb' : b ≠ e := hb
      have hk0 : (couplingMatrix K *ᵥ Pi.single e (1 : ℝ)) b = 0 := by
        simp [couplingMatrix_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Pi.single_apply, hb']
      rw [hk0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
  have hprod : K e * cycleProjector G src tgt K e e = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hKe | hPi
  · exact False.elim ((ne_of_gt (hK e)) hKe)
  · exact hPi

/-- For every non-bridge edge $e$, $K_e \Pi_{e,e} > 0$. -/
theorem not_isBridge_imp_cycleProjector_diag_pos [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {e : G.edgeSet} (he : ¬ G.IsBridge e.1) :
    0 < K e * cycleProjector G src tgt K e e := by
  rw [cycleProjector_diag_mul_coupling_eq_kNormSq G src tgt hK e]
  refine lt_of_le_of_ne (kNormSq_nonneg hK _) (Ne.symm ?_)
  intro h0
  have hproj0 : cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1) = 0 :=
    (kNormSq_eq_zero_iff hK _).mp h0
  rcases not_isBridge_imp_exists_ker_ne_zero h_edge he with ⟨ξ, hξ_ker, hξ_e⟩
  apply hξ_e
  have hfix : cycleProjector G src tgt K *ᵥ ξ = ξ :=
    cycleProjector_mulVec_eq_self_of_ker G src tgt K hξ_ker
  have hinner : kInner K (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) ξ =
      ξ e := by
    rw [kInner_cycleProjector_left src tgt hK, hfix, kInner_eq_dotProduct]
    simp only [couplingMatrix_def, invCouplingMatrix_def, dotProduct, Matrix.mulVec,
      Matrix.diagonal_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte, mul_one]
      exact mul_inv_cancel_left₀ (ne_of_gt (hK e)) _
    · intro b _ hb
      have hb' : b ≠ e := hb
      simp [hb']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
  rw [hproj0, kInner_def] at hinner
  simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hinner
  exact hinner.symm

end BridgesAndCycleEdges

end Papers.arxiv_2610_24595
