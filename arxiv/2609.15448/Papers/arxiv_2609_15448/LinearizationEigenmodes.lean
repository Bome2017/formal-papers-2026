module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gjerrit Meinsma, "Planar Pendulums in
   Complex Coordinates", arXiv:2609.15448, https://arxiv.org/abs/2609.15448. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_15448.EquationsOfMotion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearization at the Hanging Equilibrium and Eigenfrequency Sum Rule

This module formalizes Section 5 of the paper: the linearized equation of motion
`\theta'' = -A \theta` around the downward hanging position `\theta = 0`, the explicit matrix
factorization `\eqref{AAis}`, the existence and completeness of `n` positive real eigenvalues,
real eigenvectors, and complex eigenmodes (Lemma 5.1), and the generalization of Braun's
eigenfrequency sum rule `\sum_{k=1}^n 1 / \omega_k^2 = \ell_{\mathrm{tot}} / g` to arbitrary
planar pendulum trees (Lemma 5.2).

## Main declarations

* `linearizedMatrix`: `A = g ℳ_re(0)⁻¹ diag(ℓ ⊙ (Sᵀ m))`.
* `linearizedEOM_iff`: equivalence of `ℳ_re(0) θ̈ + g ℓ ⊙ (Sᵀ m) ⊙ θ = 0` and `θ̈ = -A θ`.
* `linearizedMatrix_eq_prod`: factorization `A = g diag(ℓ⁻¹) S⁻¹ diag(m⁻¹) S⁻ᵀ diag(Sᵀ m)`
  (`\eqref{AAis}`).
* `eigVal` / `eigFreq` / `eigVec`: positive eigenvalues `λ_k > 0`, eigenfrequencies
  `ω_k = √λ_k > 0`, and linearly independent real eigenvectors `v_1, ..., v_n` of `A` (Lemma 5.1).
* `eigVec_linearIndependent` / `eigVec_span` / `eigenmode_solves_linearized` /
  `linearized_solution_eq_re_sum_eigenmodes`: completeness of the eigenmodes (Lemma 5.1).
* `inv_linearizedMatrix_diag` / `trace_inv_linearizedMatrix` / `sum_inv_sq_eigFreq`:
  `(A⁻¹)_{kk} = ℓ_k / g`, `tr(A⁻¹) = ℓ_tot / g`, and `∑ 1 / ω_k^2 = ℓ_tot / g` (Lemma 5.2).

## Source correspondence

* Section 5 (`\label{sec5}`, `\eqref{eq:linz}`, `\eqref{eq:lin}`, `\eqref{AAis}`, `\eqref{eq:gek}`,
  Lemma 5.1, Lemma 5.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15448

open Complex Matrix

section Linearization

variable {n : ℕ}

/-- The linearization matrix `A := g ℳ_re(0)⁻¹ diag(ℓ ⊙ (Sᵀ m)) ∈ ℝ^{n×n}` (`\eqref{eq:lin}`). -/
noncomputable def linearizedMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ : Fin n → ℝ) (g : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  g • ((realMassMatrix S m ℓ 0)⁻¹ * diagonal (ℓ * (Sᵀ *ᵥ m)))

/-- Equivalence of `\eqref{eq:linz}` and `\eqref{eq:lin}`:
`ℳ_re(0) θ̈ + g ℓ ⊙ (Sᵀ m) ⊙ θ = 0 ↔ θ̈ = -A θ`. -/
theorem linearizedEOM_iff {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (θ θ'' : Fin n → ℝ) (g : ℝ) :
    realMassMatrix S m ℓ 0 *ᵥ θ'' + g • (ℓ * (Sᵀ *ᵥ m) * θ) = 0 ↔
      θ'' = -(linearizedMatrix S m ℓ g *ᵥ θ) := by
  have hunit := isUnit_realMassMatrix hS hm hℓ 0
  let : Invertible (realMassMatrix S m ℓ 0) := hunit.invertible
  rw [add_eq_zero_iff_eq_neg, linearizedMatrix, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    diagonal_mulVec_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((realMassMatrix S m ℓ 0)⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_smul] at hmul
    exact hmul
  · have hmul := congrArg (realMassMatrix S m ℓ 0 *ᵥ ·) h
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec] at hmul
    exact hmul

/-- **Equation `\eqref{AAis}`**:
`A = g diag(ℓ⁻¹) S⁻¹ diag(m⁻¹) S⁻ᵀ diag(Sᵀ m)`. -/
theorem linearizedMatrix_eq_prod {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (g : ℝ) :
    linearizedMatrix S m ℓ g =
      g • (diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
        diagonal (Sᵀ *ᵥ m)) := by
  have hSt : IsUnit Sᵀ := by
    rcases hS with ⟨u, rfl⟩
    exact ⟨⟨u.valᵀ, u.invᵀ,
      by rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]⟩, rfl⟩
  let : Invertible S := hS.invertible
  let : Invertible Sᵀ := hSt.invertible
  have hℓ_unit : IsUnit (diagonal ℓ) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hℓ i).ne')
  have hm_unit : IsUnit (diagonal m) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hm i).ne')
  let : Invertible (diagonal ℓ) := hℓ_unit.invertible
  let : Invertible (diagonal m) := hm_unit.invertible
  have hℓ_inv : (diagonal ℓ)⁻¹ = diagonal (fun i ↦ (ℓ i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hℓ i).ne']
      · simp [hij])
  have hm_inv : (diagonal m)⁻¹ = diagonal (fun i ↦ (m i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hm i).ne']
      · simp [hij])
  have hM0_inv :
      (realMassMatrix S m ℓ 0)⁻¹ =
        (diagonal ℓ)⁻¹ * S⁻¹ * (diagonal m)⁻¹ * (Sᵀ)⁻¹ * (diagonal ℓ)⁻¹ := by
    rw [realMassMatrix_zero]
    refine Matrix.inv_eq_right_inv ?_
    calc
      diagonal ℓ * Sᵀ * diagonal m * S * diagonal ℓ *
          ((diagonal ℓ)⁻¹ * S⁻¹ * (diagonal m)⁻¹ * (Sᵀ)⁻¹ * (diagonal ℓ)⁻¹)
        = diagonal ℓ * Sᵀ * diagonal m * S * (diagonal ℓ * (diagonal ℓ)⁻¹) *
            S⁻¹ * (diagonal m)⁻¹ * (Sᵀ)⁻¹ * (diagonal ℓ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = diagonal ℓ * Sᵀ * diagonal m * (S * S⁻¹) * (diagonal m)⁻¹ * (Sᵀ)⁻¹ * (diagonal ℓ)⁻¹ := by
          rw [Matrix.mul_inv_of_invertible]
          simp [Matrix.mul_assoc]
      _ = diagonal ℓ * Sᵀ * (diagonal m * (diagonal m)⁻¹) * (Sᵀ)⁻¹ * (diagonal ℓ)⁻¹ := by
          rw [Matrix.mul_inv_of_invertible]
          simp [Matrix.mul_assoc]
      _ = diagonal ℓ * (Sᵀ * (Sᵀ)⁻¹) * (diagonal ℓ)⁻¹ := by
          rw [Matrix.mul_inv_of_invertible]
          simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  have hdiag_cancel :
      diagonal (fun i ↦ (ℓ i)⁻¹) * diagonal (ℓ * (Sᵀ *ᵥ m)) = diagonal (Sᵀ *ᵥ m) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(hℓ i).ne']
    · simp [hij]
  rw [linearizedMatrix, hM0_inv, hℓ_inv, hm_inv]
  congr 1
  calc
    diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
        diagonal (fun i ↦ (ℓ i)⁻¹) * diagonal (ℓ * (Sᵀ *ᵥ m))
      = diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
          (diagonal (fun i ↦ (ℓ i)⁻¹) * diagonal (ℓ * (Sᵀ *ᵥ m))) := by
        simp [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
          diagonal (Sᵀ *ᵥ m) := by
        rw [hdiag_cancel]

/-- For a pendulum tree `T` and positive masses `m > 0`, every component of `Sᵀ m` is
strictly positive. -/
theorem transpose_connectivityMatrix_mulVec_pos (T : PendulumTree n)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (k : Fin n) :
    0 < (T.connectivityMatrixᵀ *ᵥ m) k := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · exact mul_nonneg (T.connectivityMatrix_nonneg j k) (hm j).le
  · simp [hm k]

/-- Positive diagonal weight vector `d = ℓ ⊙ (Sᵀ m)` in the symmetrization of `A`. -/
def stiffnessDiag (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ : Fin n → ℝ) : Fin n → ℝ :=
  ℓ * (Sᵀ *ᵥ m)

/-- Symmetrized matrix `Ã = g √D ℳ_re(0)⁻¹ √D` isomorphic to `A` (proof of Lemma 5.1). -/
noncomputable def symmLinearizedMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ : Fin n → ℝ) (g : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let sqrtD := diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))
  g • (sqrtD * (realMassMatrix S m ℓ 0)⁻¹ * sqrtD)

/-- The symmetrized matrix `Ã` is positive definite (and hence real symmetric). -/
theorem posDef_symmLinearizedMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) :
    (symmLinearizedMatrix S m ℓ g).PosDef := by
  have hMinv : (realMassMatrix S m ℓ 0)⁻¹.PosDef :=
    (posDef_realMassMatrix hS hm hℓ 0).inv
  have hsqrt_unit : IsUnit (diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
    exact isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  have hconj :
      (diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i)) * (realMassMatrix S m ℓ 0)⁻¹ *
        diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))).PosDef := by
    simpa [Matrix.diagonal_conjTranspose] using
      hMinv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hsqrt_unit)
  refine ⟨hconj.isHermitian.smul (IsSelfAdjoint.all g), fun x hx ↦ ?_⟩
  simp only [symmLinearizedMatrix, Matrix.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc,
    ← Finsupp.mul_sum]
  exact mul_pos hg (by simpa [Matrix.mul_assoc, mul_assoc, Finsupp.mul_sum] using hconj.2 hx)

/-- Similarity relation `A = D^{-1/2} Ã D^{1/2}` (proof of Lemma 5.1). -/
theorem linearizedMatrix_eq_conj_symmLinearizedMatrix
    (S : Matrix (Fin n) (Fin n) ℝ) {m ℓ : Fin n → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) (g : ℝ) :
    let sqrtD := diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))
    let invSqrtD := diagonal (fun i ↦ (Real.sqrt (stiffnessDiag S m ℓ i))⁻¹)
    linearizedMatrix S m ℓ g = invSqrtD * symmLinearizedMatrix S m ℓ g * sqrtD := by
  intro sqrtD invSqrtD
  have hinv_sqrt : invSqrtD * sqrtD = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
      simp [invSqrtD, sqrtD, (Real.sqrt_pos.mpr hd).ne']
    · simp [invSqrtD, sqrtD, hij]
  have hsqrt_sq : sqrtD * sqrtD = diagonal (stiffnessDiag S m ℓ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
      simp [sqrtD, Real.mul_self_sqrt hd.le]
    · simp [sqrtD, hij]
  simp only [linearizedMatrix, symmLinearizedMatrix, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    (realMassMatrix S m ℓ 0)⁻¹ * diagonal (ℓ * (Sᵀ *ᵥ m))
      = 1 * ((realMassMatrix S m ℓ 0)⁻¹ * (sqrtD * sqrtD)) := by
        rw [Matrix.one_mul, hsqrt_sq, stiffnessDiag]
    _ = (invSqrtD * sqrtD) * ((realMassMatrix S m ℓ 0)⁻¹ * (sqrtD * sqrtD)) := by
        rw [hinv_sqrt]
    _ = invSqrtD * (sqrtD * (realMassMatrix S m ℓ 0)⁻¹ * sqrtD) * sqrtD := by
        simp [Matrix.mul_assoc]

/-- The `n` eigenvalues `λ_1, ..., λ_n` of `A` (Lemma 5.1). -/
noncomputable def eigVal {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) : Fin n → ℝ :=
  (posDef_symmLinearizedMatrix hS hm hℓ hSm hg).isHermitian.eigenvalues

/-- The `n` eigenfrequencies `ω_k = √λ_k` of the linearization `\eqref{eq:lin}` (Lemma 5.1). -/
noncomputable def eigFreq {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) : ℝ :=
  Real.sqrt (eigVal hS hm hℓ hSm hg k)

/-- The `n` real eigenvectors `v_1, ..., v_n ∈ ℝⁿ` of `A` (Lemma 5.1). -/
noncomputable def eigVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) : Fin n → ℝ :=
  diagonal (fun i ↦ (Real.sqrt (stiffnessDiag S m ℓ i))⁻¹) *ᵥ
    ⇑((posDef_symmLinearizedMatrix hS hm hℓ hSm hg).isHermitian.eigenvectorBasis k)

/-- **Lemma 5.1 (Positivity of eigenvalues)**: `λ_k > 0` for all `k`. -/
theorem eigVal_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) :
    0 < eigVal hS hm hℓ hSm hg k := by
  have hpos := posDef_symmLinearizedMatrix hS hm hℓ hSm hg
  have hherm := hpos.isHermitian
  rw [eigVal, hherm.eigenvalues_eq k]
  have hne : (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) ≠ 0 := by
    intro hzero
    have horth := hherm.eigenvectorBasis.orthonormal.ne_zero k
    apply horth
    ext i
    exact congrFun hzero i
  simpa using hpos.dotProduct_mulVec_pos hne

/-- **Lemma 5.1 (Positivity of eigenfrequencies)**: `ω_k > 0` for all `k`. -/
theorem eigFreq_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) :
    0 < eigFreq hS hm hℓ hSm hg k :=
  Real.sqrt_pos.mpr (eigVal_pos hS hm hℓ hSm hg k)

@[simp]
theorem eigFreq_sq {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) :
    (eigFreq hS hm hℓ hSm hg k) ^ 2 = eigVal hS hm hℓ hSm hg k :=
  Real.sq_sqrt (eigVal_pos hS hm hℓ hSm hg k).le

/-- **Lemma 5.1 (Eigenvector equation)**: `A v_k = λ_k v_k` for all `k`. -/
theorem linearizedMatrix_mulVec_eigVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) :
    linearizedMatrix S m ℓ g *ᵥ eigVec hS hm hℓ hSm hg k =
      eigVal hS hm hℓ hSm hg k • eigVec hS hm hℓ hSm hg k := by
  let sqrtD := diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))
  let invSqrtD := diagonal (fun i ↦ (Real.sqrt (stiffnessDiag S m ℓ i))⁻¹)
  have hsqrt_inv : sqrtD * invSqrtD = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
      simp [sqrtD, invSqrtD, (Real.sqrt_pos.mpr hd).ne']
    · simp [sqrtD, invSqrtD, hij]
  have hherm := (posDef_symmLinearizedMatrix hS hm hℓ hSm hg).isHermitian
  rw [linearizedMatrix_eq_conj_symmLinearizedMatrix S hℓ hSm g, eigVec, eigVal]
  calc
    (invSqrtD * symmLinearizedMatrix S m ℓ g * sqrtD) *ᵥ
        (invSqrtD *ᵥ ⇑(hherm.eigenvectorBasis k))
      = invSqrtD *ᵥ (symmLinearizedMatrix S m ℓ g *ᵥ
          ((sqrtD * invSqrtD) *ᵥ ⇑(hherm.eigenvectorBasis k))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = invSqrtD *ᵥ (symmLinearizedMatrix S m ℓ g *ᵥ ⇑(hherm.eigenvectorBasis k)) := by
        rw [hsqrt_inv, Matrix.one_mulVec]
    _ = invSqrtD *ᵥ (hherm.eigenvalues k • ⇑(hherm.eigenvectorBasis k)) := by
        rw [hherm.mulVec_eigenvectorBasis k]
    _ = hherm.eigenvalues k • (invSqrtD *ᵥ ⇑(hherm.eigenvectorBasis k)) := by
        rw [Matrix.mulVec_smul]

/-- **Lemma 5.1 (Linear independence of eigenvectors)**: `v_1, ..., v_n` are linearly
independent in `ℝⁿ`. -/
theorem eigVec_linearIndependent {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) :
    LinearIndependent ℝ (eigVec hS hm hℓ hSm hg) := by
  let invSqrtD := diagonal (fun i ↦ (Real.sqrt (stiffnessDiag S m ℓ i))⁻¹)
  have hinv_unit : IsUnit invSqrtD := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hd).ne')
  have hherm := (posDef_symmLinearizedMatrix hS hm hℓ hSm hg).isHermitian
  have horth_li : LinearIndependent ℝ (fun k : Fin n ↦ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ)) :=
    hherm.eigenvectorBasis.orthonormal.linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker
  have hlin :
      LinearIndependent ℝ (fun k : Fin n ↦ invSqrtD.mulVecLin (⇑(hherm.eigenvectorBasis k))) :=
    horth_li.map' invSqrtD.mulVecLin
      (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hinv_unit))
  exact hlin

/-- **Lemma 5.1 (Basis property of eigenvectors)**: `v_1, ..., v_n` span `ℝⁿ`. -/
theorem eigVec_span {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) :
    Submodule.span ℝ (Set.range (eigVec hS hm hℓ hSm hg)) = ⊤ := by
  cases n with
  | zero =>
      ext v
      simp [Subsingleton.elim v 0]
  | succ n =>
      exact (eigVec_linearIndependent hS hm hℓ hSm hg).span_eq_top_of_card_eq_finrank
        (by simp [Module.finrank_fintype_fun_eq_card])

/-- Complex eigenmode `θ_k(t) = v_k e^{i ω_k t} ∈ ℂⁿ` (Lemma 5.1, line 661). -/
noncomputable def complexEigenmode {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g)
    (k : Fin n) (t : ℝ) : Fin n → ℂ :=
  Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ)) •
    ofRealVec (eigVec hS hm hℓ hSm hg k)

/-- **Lemma 5.1 (Complex eigenmodes solve `\eqref{eq:lin}`)**:
for every `k` and `t`, `θ_k(t) = v_k e^{i ω_k t}` has second time derivative `-A θ_k(t)`. -/
theorem eigenmode_solves_linearized {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) (k : Fin n) (t : ℝ) :
    let ω : ℂ := (eigFreq hS hm hℓ hSm hg k : ℂ)
    let v : Fin n → ℂ := ofRealVec (eigVec hS hm hℓ hSm hg k)
    (∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ complexEigenmode hS hm hℓ hSm hg k s j)
        ((Complex.I * ω * Complex.exp (Complex.I * ω * (t : ℂ))) * v j) t) ∧
    (∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ (Complex.I * ω * Complex.exp (Complex.I * ω * (s : ℂ))) * v j)
        (-(ofRealMat (linearizedMatrix S m ℓ g) *ᵥ
          complexEigenmode hS hm hℓ hSm hg k t) j) t) := by
  intro ω v
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have harg :
        HasDerivAt (fun s : ℝ ↦ Complex.I * ω * (s : ℂ)) (Complex.I * ω) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * ω))
    have hexp :
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ω * (s : ℂ)))
          (Complex.exp (Complex.I * ω * (t : ℂ)) * (Complex.I * ω)) t :=
      harg.cexp
    simpa [complexEigenmode, v, ω, mul_comm, mul_left_comm, mul_assoc] using hexp.mul_const (v j)
  · have harg :
        HasDerivAt (fun s : ℝ ↦ Complex.I * ω * (s : ℂ)) (Complex.I * ω) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * ω))
    have hexp :
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ω * (s : ℂ)))
          (Complex.exp (Complex.I * ω * (t : ℂ)) * (Complex.I * ω)) t :=
      harg.cexp
    have hderiv := (hexp.const_mul (Complex.I * ω)).mul_const (v j)
    have heig := congrFun (linearizedMatrix_mulVec_eigVec hS hm hℓ hSm hg k) j
    have heigc :
        (ofRealMat (linearizedMatrix S m ℓ g) *ᵥ ofRealVec (eigVec hS hm hℓ hSm hg k)) j =
          (ω ^ 2) * v j := by
      rw [ofRealMat_mulVec, ofRealVec_apply, heig, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, ← eigFreq_sq hS hm hℓ hSm hg k, Complex.ofReal_pow]
      rfl
    refine hderiv.congr_deriv ?_
    simp only [complexEigenmode, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, heigc, ω, v]
    calc
      Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) *
            (Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ)) *
              (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ))) *
            ofRealVec (eigVec hS hm hℓ hSm hg k) j
        = (Complex.I * Complex.I) *
            ((eigFreq hS hm hℓ hSm hg k : ℂ) ^ 2 *
              Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ)) *
              ofRealVec (eigVec hS hm hℓ hSm hg k) j) := by
          ring
      _ = -((Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ))) *
            ((eigFreq hS hm hℓ hSm hg k : ℂ) ^ 2 *
              ofRealVec (eigVec hS hm hℓ hSm hg k) j)) := by
          rw [Complex.I_mul_I]
          ring

private theorem harmonic_oscillator_unique {ω : ℝ} (hω : ω ≠ 0) {w w' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (-(ω ^ 2 * w t)) t)
    (hw0 : w 0 = 0) (hw'0 : w' 0 = 0) (t : ℝ) :
    w t = 0 := by
  let E : ℝ → ℝ := fun s ↦ (w' s) ^ 2 + ω ^ 2 * (w s) ^ 2
  have hE : ∀ s : ℝ, HasDerivAt E 0 s := by
    intro s
    have h1 : HasDerivAt (fun x ↦ w' x * w' x)
        (-(ω ^ 2 * w s) * w' s + w' s * -(ω ^ 2 * w s)) s :=
      (hw' s).fun_mul (hw' s)
    have h2 : HasDerivAt (fun x ↦ ω ^ 2 * (w x * w x))
        (ω ^ 2 * (w' s * w s + w s * w' s)) s :=
      ((hw s).fun_mul (hw s)).const_mul (ω ^ 2)
    have hE' : E = fun x ↦ w' x * w' x + ω ^ 2 * (w x * w x) := by
      ext x; simp [E, sq]
    rw [hE']
    convert h1.add h2 using 1
    ring
  have hEdiff : Differentiable ℝ E := fun s ↦ (hE s).differentiableAt
  have hEcont : ContinuousOn E Set.univ := hEdiff.continuous.continuousOn
  have hconst : E t = E 0 := by
    rcases le_total 0 t with ht | ht
    · exact constant_of_has_deriv_right_zero (hEcont.mono (Set.subset_univ _))
        (fun x _ ↦ (hE x).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    · exact (constant_of_has_deriv_right_zero (hEcont.mono (Set.subset_univ _))
        (fun x _ ↦ (hE x).hasDerivWithinAt) 0 ⟨ht, le_rfl⟩).symm
  have hE0 : E 0 = 0 := by simp [E, hw0, hw'0]
  rw [hE0] at hconst
  have hsq1 : 0 ≤ (w' t) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ω ^ 2 * (w t) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hwsq : ω ^ 2 * (w t) ^ 2 = 0 := by
    linarith [show E t = (w' t) ^ 2 + ω ^ 2 * (w t) ^ 2 from rfl]
  rcases mul_eq_zero.mp hwsq with hω2 | hwt2
  · exact (pow_ne_zero 2 hω hω2).elim
  · exact sq_eq_zero_iff.mp hwt2

/-- **Lemma 5.1 (General solution as real part of linear combination of complex eigenmodes)**:
every twice-differentiable solution `θ : ℝ → ℝⁿ` of `\ddot{θ} = -A θ` is the real part of a
complex linear combination `∑ k, c_k θ_k(t)` of the `n` complex eigenmodes. -/
theorem linearized_solution_eq_re_sum_eigenmodes {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g)
    {θ θ' : ℝ → Fin n → ℝ}
    (hθ : ∀ t j, HasDerivAt (fun s ↦ θ s j) (θ' t j) t)
    (hθ' : ∀ t j, HasDerivAt (fun s ↦ θ' s j) (-(linearizedMatrix S m ℓ g *ᵥ θ t) j) t) :
    ∃ c : Fin n → ℂ, ∀ (t : ℝ) (j : Fin n),
      θ t j = (∑ k : Fin n, c k * complexEigenmode hS hm hℓ hSm hg k t j).re := by
  let sqrtD := diagonal (fun i ↦ Real.sqrt (stiffnessDiag S m ℓ i))
  let invSqrtD := diagonal (fun i ↦ (Real.sqrt (stiffnessDiag S m ℓ i))⁻¹)
  have hinv_sqrt : invSqrtD * sqrtD = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
      simp [invSqrtD, sqrtD, (Real.sqrt_pos.mpr hd).ne']
    · simp [invSqrtD, sqrtD, hij]
  have hsqrt_inv : sqrtD * invSqrtD = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : 0 < stiffnessDiag S m ℓ i := mul_pos (hℓ i) (hSm i)
      simp [sqrtD, invSqrtD, (Real.sqrt_pos.mpr hd).ne']
    · simp [sqrtD, invSqrtD, hij]
  have hherm := (posDef_symmLinearizedMatrix hS hm hℓ hSm hg).isHermitian
  let b := hherm.eigenvectorBasis
  let u : Fin n → ℝ → ℝ := fun k t ↦ (⇑(b k) : Fin n → ℝ) ⬝ᵥ (sqrtD *ᵥ θ t)
  let u' : Fin n → ℝ → ℝ := fun k t ↦ (⇑(b k) : Fin n → ℝ) ⬝ᵥ (sqrtD *ᵥ θ' t)
  refine ⟨fun k ↦ (u k 0 : ℂ) - Complex.I * ((u' k 0 / eigFreq hS hm hℓ hSm hg k : ℝ) : ℂ), ?_⟩
  intro t j
  have hu_sol : ∀ k : Fin n,
      u k t = u k 0 * Real.cos (eigFreq hS hm hℓ hSm hg k * t) +
        (u' k 0 / eigFreq hS hm hℓ hSm hg k) * Real.sin (eigFreq hS hm hℓ hSm hg k * t) := by
    intro k
    let ω := eigFreq hS hm hℓ hSm hg k
    have hω : ω ≠ 0 := (eigFreq_pos hS hm hℓ hSm hg k).ne'
    let w : ℝ → ℝ := fun s ↦
      u k s - u k 0 * Real.cos (ω * s) - (u' k 0 / ω) * Real.sin (ω * s)
    let w' : ℝ → ℝ := fun s ↦
      u' k s + u k 0 * ω * Real.sin (ω * s) - u' k 0 * Real.cos (ω * s)
    have hdu : ∀ s, HasDerivAt (u k) (u' k s) s := by
      intro s
      simp only [u, u', dotProduct, Matrix.mulVec]
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hinner : ∀ r ∈ Finset.univ,
          HasDerivAt (fun x ↦ sqrtD i r * θ x r) (sqrtD i r * θ' s r) s :=
        fun r _ ↦ (hθ s r).const_mul (sqrtD i r)
      exact (HasDerivAt.fun_sum hinner).const_mul ((⇑(b k) : Fin n → ℝ) i)
    have hdu' : ∀ s, HasDerivAt (u' k) (-(ω ^ 2 * u k s)) s := by
      intro s
      have hraw :
          HasDerivAt (u' k)
            ((⇑(b k) : Fin n → ℝ) ⬝ᵥ (sqrtD *ᵥ -(linearizedMatrix S m ℓ g *ᵥ θ s))) s := by
        simp only [u', dotProduct, Matrix.mulVec]
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have hinner : ∀ r ∈ Finset.univ,
            HasDerivAt (fun x ↦ sqrtD i r * θ' x r)
              (sqrtD i r * -(linearizedMatrix S m ℓ g *ᵥ θ s) r) s :=
          fun r _ ↦ (hθ' s r).const_mul (sqrtD i r)
        exact (HasDerivAt.fun_sum hinner).const_mul ((⇑(b k) : Fin n → ℝ) i)
      convert hraw using 1
      have hsim :
          sqrtD * linearizedMatrix S m ℓ g = symmLinearizedMatrix S m ℓ g * sqrtD := by
        rw [linearizedMatrix_eq_conj_symmLinearizedMatrix S hℓ hSm g, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hsqrt_inv, Matrix.one_mul]
      have hdot :
          (⇑(b k) : Fin n → ℝ) ⬝ᵥ (sqrtD *ᵥ -(linearizedMatrix S m ℓ g *ᵥ θ s)) =
            -(eigVal hS hm hℓ hSm hg k * u k s) := by
        rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec, hsim,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hsymm_eq : (symmLinearizedMatrix S m ℓ g)ᵀ = symmLinearizedMatrix S m ℓ g := by
          simpa using hherm.eq
        have heig_b : symmLinearizedMatrix S m ℓ g *ᵥ (⇑(b k) : Fin n → ℝ) =
            eigVal hS hm hℓ hSm hg k • (⇑(b k) : Fin n → ℝ) :=
          hherm.mulVec_eigenvectorBasis k
        rw [hsymm_eq, heig_b, smul_dotProduct, smul_eq_mul]
      rw [hdot, eigFreq_sq]
    have hdw : ∀ s, HasDerivAt w (w' s) s := by
      intro s
      have harg : HasDerivAt (fun x ↦ ω * x) ω s := by simpa using (hasDerivAt_id s).const_mul ω
      have hcos : HasDerivAt (fun x ↦ u k 0 * Real.cos (ω * x))
          (u k 0 * (-Real.sin (ω * s) * ω)) s :=
        (Real.hasDerivAt_cos (ω * s)).comp s harg |>.const_mul (u k 0)
      have hsin : HasDerivAt (fun x ↦ (u' k 0 / ω) * Real.sin (ω * x))
          ((u' k 0 / ω) * (Real.cos (ω * s) * ω)) s :=
        (Real.hasDerivAt_sin (ω * s)).comp s harg |>.const_mul (u' k 0 / ω)
      convert ((hdu s).sub hcos).sub hsin using 1
      dsimp only [w']
      field_simp [hω]
      ring
    have hdw' : ∀ s, HasDerivAt w' (-(ω ^ 2 * w s)) s := by
      intro s
      have harg : HasDerivAt (fun x ↦ ω * x) ω s := by simpa using (hasDerivAt_id s).const_mul ω
      have hsin : HasDerivAt (fun x ↦ u k 0 * ω * Real.sin (ω * x))
          (u k 0 * ω * (Real.cos (ω * s) * ω)) s :=
        (Real.hasDerivAt_sin (ω * s)).comp s harg |>.const_mul (u k 0 * ω)
      have hcos : HasDerivAt (fun x ↦ u' k 0 * Real.cos (ω * x))
          (u' k 0 * (-Real.sin (ω * s) * ω)) s :=
        (Real.hasDerivAt_cos (ω * s)).comp s harg |>.const_mul (u' k 0)
      convert ((hdu' s).add hsin).sub hcos using 1
      dsimp only [w]
      field_simp [hω]
      ring
    have hw0 : w 0 = 0 := by simp [w]
    have hw'0 : w' 0 = 0 := by simp [w']
    have hwt := harmonic_oscillator_unique hω hdw hdw' hw0 hw'0 t
    dsimp only [w] at hwt
    linarith
  have hre_mode : ∀ k : Fin n,
      (((u k 0 : ℂ) - Complex.I * ((u' k 0 / eigFreq hS hm hℓ hSm hg k : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ))).re = u k t := by
    intro k
    have harg :
        Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ) =
          ((eigFreq hS hm hℓ hSm hg k * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, one_mul, zero_sub, sub_zero, Complex.add_re, Complex.sub_im,
      Complex.mul_im, Complex.add_im]
    rw [hu_sol k]
    ring
  have hrecon : sqrtD *ᵥ θ t = ∑ k : Fin n, u k t • (⇑(b k) : Fin n → ℝ) := by
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sqrtD *ᵥ θ t)
    have hy := b.sum_repr y
    ext i
    have hyi := congrFun (congrArg WithLp.ofLp hy) i
    simpa [u, y, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using hyi.symm
  have hθ_eq : θ t = ∑ k : Fin n, u k t • eigVec hS hm hℓ hSm hg k := by
    calc
      θ t = (invSqrtD * sqrtD) *ᵥ θ t := by rw [hinv_sqrt, Matrix.one_mulVec]
      _ = invSqrtD *ᵥ (sqrtD *ᵥ θ t) := by rw [Matrix.mulVec_mulVec]
      _ = invSqrtD *ᵥ (∑ k : Fin n, u k t • (⇑(b k) : Fin n → ℝ)) := by rw [hrecon]
      _ = ∑ k : Fin n, u k t • eigVec hS hm hℓ hSm hg k := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, eigVec, invSqrtD, b]
  rw [congrFun hθ_eq j, Finset.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, complexEigenmode, ofRealVec_apply]
  have hmul :
      ((u k 0 : ℂ) - Complex.I * ((u' k 0 / eigFreq hS hm hℓ hSm hg k : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ)) *
          (eigVec hS hm hℓ hSm hg k j : ℂ)) =
      (((u k 0 : ℂ) - Complex.I * ((u' k 0 / eigFreq hS hm hℓ hSm hg k : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (eigFreq hS hm hℓ hSm hg k : ℂ) * (t : ℂ))) *
        (eigVec hS hm hℓ hSm hg k j : ℂ) := by ring
  rw [hmul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_mode k]

/-- **Lemma 5.2 (Inverse of `A`, line 704)**:
`A⁻¹ = diag(Sᵀ m)⁻¹ Sᵀ diag(m) S diag(ℓ / g)`. -/
theorem inv_linearizedMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    (hSm : ∀ i, 0 < (Sᵀ *ᵥ m) i) {g : ℝ} (hg : 0 < g) :
    (linearizedMatrix S m ℓ g)⁻¹ =
      diagonal (fun i ↦ ((Sᵀ *ᵥ m) i)⁻¹) * Sᵀ * diagonal m * S * diagonal (fun i ↦ ℓ i / g) := by
  let R := diagonal (fun i ↦ ((Sᵀ *ᵥ m) i)⁻¹) * Sᵀ * diagonal m * S * diagonal (fun i ↦ ℓ i / g)
  refine Matrix.inv_eq_right_inv ?_
  rw [linearizedMatrix_eq_prod hS hm hℓ g, Matrix.smul_mul]
  have hSt : IsUnit Sᵀ := by
    rcases hS with ⟨u, rfl⟩
    exact ⟨⟨u.valᵀ, u.invᵀ,
      by rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]⟩, rfl⟩
  let : Invertible S := hS.invertible
  let : Invertible Sᵀ := hSt.invertible
  have hSm_cancel :
      diagonal (Sᵀ *ᵥ m) * diagonal (fun i ↦ ((Sᵀ *ᵥ m) i)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hSm i).ne']
    · simp [hij]
  have hm_cancel :
      diagonal (fun i ↦ (m i)⁻¹) * diagonal m = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hm i).ne']
    · simp [hij]
  have hℓ_cancel :
      g • (diagonal (fun i ↦ (ℓ i)⁻¹) * diagonal (fun i ↦ ℓ i / g)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply]
      field_simp [hg.ne', (hℓ i).ne']
    · simp [hij]
  calc
    g • ((diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
        diagonal (Sᵀ *ᵥ m)) *
      (diagonal (fun i ↦ ((Sᵀ *ᵥ m) i)⁻¹) * Sᵀ * diagonal m * S * diagonal (fun i ↦ ℓ i / g)))
      = g • (diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) * (Sᵀ)⁻¹ *
          (diagonal (Sᵀ *ᵥ m) * diagonal (fun i ↦ ((Sᵀ *ᵥ m) i)⁻¹)) *
          Sᵀ * diagonal m * S * diagonal (fun i ↦ ℓ i / g)) := by
        simp only [Matrix.mul_assoc]
    _ = g • (diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ * diagonal (fun i ↦ (m i)⁻¹) *
          ((Sᵀ)⁻¹ * Sᵀ) * diagonal m * S * diagonal (fun i ↦ ℓ i / g)) := by
        rw [hSm_cancel]
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = g • (diagonal (fun i ↦ (ℓ i)⁻¹) * S⁻¹ *
          (diagonal (fun i ↦ (m i)⁻¹) * diagonal m) * S * diagonal (fun i ↦ ℓ i / g)) := by
        rw [Matrix.inv_mul_of_invertible]
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = g • (diagonal (fun i ↦ (ℓ i)⁻¹) * (S⁻¹ * S) * diagonal (fun i ↦ ℓ i / g)) := by
        rw [hm_cancel]
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = g • (diagonal (fun i ↦ (ℓ i)⁻¹) * diagonal (fun i ↦ ℓ i / g)) := by
        simp only [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    _ = 1 := hℓ_cancel

/-- **Equation `\eqref{eq:gek}` (Lemma 5.2, line 708)**:
`(Sᵀ m)_k = (Sᵀ diag(m) S)_{kk}` for every pendulum tree `T`. -/
theorem transpose_mul_diagonal_mul_diag_eq (T : PendulumTree n) (m : Fin n → ℝ) (k : Fin n) :
    (T.connectivityMatrixᵀ * diagonal m * T.connectivityMatrix) k k =
      (T.connectivityMatrixᵀ *ᵥ m) k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases T.connectivityMatrix_mem_zero_one j k with h | h <;> simp [h]

/-- **Lemma 5.2 (Diagonal entries of `A⁻¹`, line 694)**:
`(A⁻¹)_{kk} = ℓ_k / g` for every pendulum tree `T`. -/
theorem inv_linearizedMatrix_diag (T : PendulumTree n)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    {g : ℝ} (hg : 0 < g) (k : Fin n) :
    (linearizedMatrix T.connectivityMatrix m ℓ g)⁻¹ k k = ℓ k / g := by
  have hSm := transpose_connectivityMatrix_mulVec_pos T hm
  rw [inv_linearizedMatrix T.isUnit_connectivityMatrix hm hℓ hSm hg]
  have hentry :
      (diagonal (fun i ↦ ((T.connectivityMatrixᵀ *ᵥ m) i)⁻¹) * T.connectivityMatrixᵀ *
          diagonal m * T.connectivityMatrix * diagonal (fun i ↦ ℓ i / g)) k k =
        ((T.connectivityMatrixᵀ *ᵥ m) k)⁻¹ *
          (T.connectivityMatrixᵀ * diagonal m * T.connectivityMatrix) k k * (ℓ k / g) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hentry, transpose_mul_diagonal_mul_diag_eq T m k, inv_mul_cancel₀ (hSm k).ne', one_mul]

/-- **Lemma 5.2 (Trace of `A⁻¹`, line 695)**:
`tr(A⁻¹) = (∑ k, ℓ_k) / g`. -/
theorem trace_inv_linearizedMatrix (T : PendulumTree n)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    {g : ℝ} (hg : 0 < g) :
    Matrix.trace (linearizedMatrix T.connectivityMatrix m ℓ g)⁻¹ = (∑ k : Fin n, ℓ k) / g := by
  simp only [Matrix.trace, Matrix.diag, inv_linearizedMatrix_diag T hm hℓ hg, Finset.sum_div]

/-- **Lemma 5.2 (Generalized Braun eigenfrequency sum rule, line 700)**:
`∑_{k=1}^n 1 / ω_k^2 = (∑_{k=1}^n ℓ_k) / g`. -/
theorem sum_inv_sq_eigFreq (T : PendulumTree n)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i)
    {g : ℝ} (hg : 0 < g) :
    ∑ k : Fin n, 1 / (eigFreq T.isUnit_connectivityMatrix hm hℓ
        (transpose_connectivityMatrix_mulVec_pos T hm) hg k) ^ 2 =
      (∑ k : Fin n, ℓ k) / g := by
  have hS := T.isUnit_connectivityMatrix
  have hSm := transpose_connectivityMatrix_mulVec_pos T hm
  let Atilde := symmLinearizedMatrix T.connectivityMatrix m ℓ g
  have hpos := posDef_symmLinearizedMatrix hS hm hℓ hSm hg
  have hherm := hpos.isHermitian
  let : Invertible Atilde := hpos.isUnit.invertible
  let sqrtD := diagonal (fun i ↦ Real.sqrt (stiffnessDiag T.connectivityMatrix m ℓ i))
  let invSqrtD := diagonal (fun i ↦ (Real.sqrt (stiffnessDiag T.connectivityMatrix m ℓ i))⁻¹)
  have hsqrt_unit : IsUnit sqrtD := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hℓ i) (hSm i))).ne'
  have hinv_sqrt_unit : IsUnit invSqrtD := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (hℓ i) (hSm i))).ne')
  let : Invertible sqrtD := hsqrt_unit.invertible
  let : Invertible invSqrtD := hinv_sqrt_unit.invertible
  have hinv_sqrt : invSqrtD * sqrtD = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [invSqrtD, sqrtD, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hℓ i) (hSm i))).ne'
    · simp [invSqrtD, sqrtD, hij]
  have hsi : sqrtD * invSqrtD = 1 := mul_eq_one_comm.mp hinv_sqrt
  have hA_inv :
      (linearizedMatrix T.connectivityMatrix m ℓ g)⁻¹ = invSqrtD * Atilde⁻¹ * sqrtD := by
    rw [linearizedMatrix_eq_conj_symmLinearizedMatrix T.connectivityMatrix hℓ hSm g]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (invSqrtD * Atilde * sqrtD) * (invSqrtD * Atilde⁻¹ * sqrtD)
        = invSqrtD * Atilde * (sqrtD * invSqrtD) * Atilde⁻¹ * sqrtD := by simp [Matrix.mul_assoc]
      _ = invSqrtD * (Atilde * Atilde⁻¹) * sqrtD := by
          rw [hsi]
          simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, hinv_sqrt]
  have htr :
      Matrix.trace (linearizedMatrix T.connectivityMatrix m ℓ g)⁻¹ = Matrix.trace Atilde⁻¹ := by
    rw [hA_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsi, Matrix.one_mul]
  have hAtilde_inv_herm : Atilde⁻¹.IsHermitian := hpos.inv.isHermitian
  have heig_inv : ∀ k : Fin n,
      Atilde⁻¹ *ᵥ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) =
        (eigVal hS hm hℓ hSm hg k)⁻¹ • (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) := by
    intro k
    have hlam_ne : eigVal hS hm hℓ hSm hg k ≠ 0 := (eigVal_pos hS hm hℓ hSm hg k).ne'
    have hv := hherm.mulVec_eigenvectorBasis k
    have hmul := congrArg (Atilde⁻¹ *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    change (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) =
      eigVal hS hm hℓ hSm hg k • (Atilde⁻¹ *ᵥ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ)) at hmul
    calc
      Atilde⁻¹ *ᵥ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ)
        = (eigVal hS hm hℓ hSm hg k)⁻¹ •
            (eigVal hS hm hℓ hSm hg k •
              (Atilde⁻¹ *ᵥ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ))) := by
          rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
      _ = (eigVal hS hm hℓ hSm hg k)⁻¹ • (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) := by
          rw [← hmul]
  have htr_sum :
      Matrix.trace Atilde⁻¹ =
        ∑ k : Fin n, 1 / (eigFreq hS hm hℓ hSm hg k) ^ 2 := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hherm.eigenvectorUnitary
    have htr_conj : Matrix.trace Atilde⁻¹ = Matrix.trace (Uᵀ * Atilde⁻¹ * U) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [htr_conj, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply]
    have hdiag : (Uᵀ * Atilde⁻¹ * U) k k =
        (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ
          (Atilde⁻¹ *ᵥ (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, U,
        IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hdiag, heig_inv k, dotProduct_smul, smul_eq_mul, eigFreq_sq]
    have hnorm :
        (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ
          (⇑(hherm.eigenvectorBasis k) : Fin n → ℝ) = 1 := by
      have h1 := orthonormal_iff_ite.mp hherm.eigenvectorBasis.orthonormal k k
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      exact h1
    rw [hnorm, mul_one, one_div]
  rw [← htr_sum, ← htr, trace_inv_linearizedMatrix T hm hℓ hg]

end Linearization

end Papers.arxiv_2609_15448
