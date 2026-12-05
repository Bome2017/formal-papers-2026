module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Adapted Krylov Basis, Luenberger Canonical Reduction, and High-Gain Scaling Asymptotics

This module constructs the multi-input Luenberger canonical form reduction via an adapted Krylov
filtration and establishes the high-gain matrix scaling limits and congruence positivity properties
underlying the nested parametric Lyapunov equation (PLE) asymptotic analysis:

1. **Block Luenberger scaling, nilpotent shift, and top-degree projection operators**:
   `Papers.«arxiv-2609.07281».luenbergerScale`, `luenbergerShift`, and `luenbergerTopProj`,
   with multiplicativity, nonsingular inversion, positivity, nilpotency, Hurwitz shifted stability,
   symmetry, idempotence, nonvanishing, and high-gain normalization limits.
2. **Luenberger canonical form predicate and high-gain limits**: `IsInLuenbergerForm`,
   input scaling invariance $L(\gamma) B_L = B_L$, the high-gain matrix limit
   $\gamma^{-1} L(\gamma) A_L L(\gamma)^{-1} \to \Psi$, and Kalman controllability of both
   $(\Psi, B_L)$ and $(A_L, B_L)$.
3. **Existence of Luenberger canonical reduction**:
   `Papers.«arxiv-2609.07281».exists_isInLuenbergerForm_of_isControllable` and
   `Papers.«arxiv-2609.07281».exists_square_luenberger_similarity_of_isControllable`.
4. **State-transformation spectral invariance and congruence positivity**: two-sided similarity and
   congruence transfer, `Papers.«arxiv-2609.07281».pos_lambdaMax_congruence_of_posDef`, and
   `Papers.«arxiv-2609.07281».tendsto_lambdaMax_div_pow_atTop_of_luenbergerScale`.

## Main declarations

- `Papers.«arxiv-2609.07281».luenbergerScale`, `luenbergerShift`, `luenbergerTopProj`,
  `Papers.«arxiv-2609.07281».tendsto_luenbergerScale_div_sup_atTop`.
- `Papers.«arxiv-2609.07281».IsInLuenbergerForm`, `Papers.«arxiv-2609.07281».luenbergerScale_mul_B`,
  `tendsto_scaled_luenberger_atTop`, `isControllable_luenbergerShift`,
  `Papers.«arxiv-2609.07281».IsInLuenbergerForm.isControllable`.
- `Papers.«arxiv-2609.07281».exists_isInLuenbergerForm_of_isControllable`,
  `Papers.«arxiv-2609.07281».exists_square_luenberger_similarity_of_isControllable`.
- `conjAlgEquivOfMulEqOne`, `lambdaMax_add_mul_sub_inv_congruence`,
  `Papers.«arxiv-2609.07281».pos_lambdaMax_congruence_of_posDef`,
  `Papers.«arxiv-2609.07281».tendsto_lambdaMax_div_pow_atTop_of_luenbergerScale`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`),
Appendix B (`\label{eqLx}`, `\label{eqLy}`, `\label{eqLp}`, `\label{defPiX}`, `\label{eigmaP}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Polynomial Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Block Luenberger Scaling, Shift, and Top-Degree Projection Operators -/

section LuenbergerOperators

variable {ι : Type*} [DecidableEq ι]

/-- Block-diagonal Luenberger high-gain scaling matrix
$L(\gamma) = \bigoplus_i \mathrm{diag}(\gamma^{\mu_i - 1}, \dots, 1)$ on `Σ i : ι, Fin (μ i)`. -/
def luenbergerScale (μ : ι → ℕ) (γ : ℝ) : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  Matrix.diagonal fun p ↦ γ ^ (μ p.1 - 1 - (p.2 : ℕ))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerScale`. -/
theorem luenbergerScale_def (μ : ι → ℕ) (γ : ℝ) :
    luenbergerScale μ γ = Matrix.diagonal fun p ↦ γ ^ (μ p.1 - 1 - (p.2 : ℕ)) := rfl

@[simp, grind =]
theorem luenbergerScale_apply_self (μ : ι → ℕ) (γ : ℝ) (p : Σ i : ι, Fin (μ i)) :
    luenbergerScale μ γ p p = γ ^ (μ p.1 - 1 - (p.2 : ℕ)) := by simp [luenbergerScale]

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».luenbergerScale`. -/
theorem luenbergerScale_apply (μ : ι → ℕ) (γ : ℝ) (p q : Σ i : ι, Fin (μ i)) :
    luenbergerScale μ γ p q = if p = q then γ ^ (μ p.1 - 1 - (p.2 : ℕ)) else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp [luenbergerScale]
  · simp [luenbergerScale, hpq]

/-- Off-diagonal entries of `luenbergerScale μ γ` vanish. -/
theorem luenbergerScale_apply_of_ne (μ : ι → ℕ) (γ : ℝ) {p q : Σ i : ι, Fin (μ i)} (hpq : p ≠ q) :
    luenbergerScale μ γ p q = 0 := by simp [luenbergerScale_apply, hpq]

@[simp, grind =]
theorem luenbergerScale_transpose (μ : ι → ℕ) (γ : ℝ) :
    (luenbergerScale μ γ)ᵀ = luenbergerScale μ γ := by simp [luenbergerScale]

/-- `luenbergerScale μ γ` is symmetric for every `γ : ℝ`. -/
theorem isSymm_luenbergerScale (μ : ι → ℕ) (γ : ℝ) : (luenbergerScale μ γ).IsSymm :=
  luenbergerScale_transpose μ γ

@[simp, grind =]
theorem luenbergerScale_one (μ : ι → ℕ) : luenbergerScale μ 1 = 1 := by simp [luenbergerScale]

/-- Multiplicativity `L(\gamma_1) L(\gamma_2) = L(\gamma_1 \gamma_2)` of `luenbergerScale`. -/
theorem luenbergerScale_mul [Fintype ι] (μ : ι → ℕ) (γ₁ γ₂ : ℝ) :
    luenbergerScale μ γ₁ * luenbergerScale μ γ₂ = luenbergerScale μ (γ₁ * γ₂) := by
  simp only [luenbergerScale, Matrix.diagonal_mul_diagonal]; congr 1; ext p; rw [← mul_pow]

/-- Determinant formula for `luenbergerScale μ γ` as the product of its diagonal powers. -/
theorem det_luenbergerScale [Fintype ι] (μ : ι → ℕ) (γ : ℝ) :
    (luenbergerScale μ γ).det = ∏ p : Σ i : ι, Fin (μ i), γ ^ (μ p.1 - 1 - (p.2 : ℕ)) := by
  rw [luenbergerScale, Matrix.det_diagonal]

/-- For every nonzero scalar `γ ≠ 0`, `luenbergerScale μ γ` has unit determinant. -/
theorem isUnit_det_luenbergerScale [Fintype ι] (μ : ι → ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (luenbergerScale μ γ).det := by
  rw [det_luenbergerScale, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hγ

/-- Explicit diagonal formula for `(luenbergerScale μ γ)⁻¹` when `γ ≠ 0`. -/
theorem luenbergerScale_inv [Fintype ι] (μ : ι → ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    (luenbergerScale μ γ)⁻¹ = Matrix.diagonal fun p ↦ (γ ^ (μ p.1 - 1 - (p.2 : ℕ)))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [luenbergerScale, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun p : Σ i : ι, Fin (μ i) ↦
      γ ^ (μ p.1 - 1 - (p.2 : ℕ)) * (γ ^ (μ p.1 - 1 - (p.2 : ℕ)))⁻¹) = fun _ ↦ 1 := by
    ext p; exact mul_inv_cancel₀ (pow_ne_zero _ hγ)
  rw [hdiag, Matrix.diagonal_one]

/-- For `γ ≠ 0`, `(luenbergerScale μ γ)⁻¹` coincides with `luenbergerScale μ γ⁻¹`. -/
theorem luenbergerScale_inv_eq [Fintype ι] (μ : ι → ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    (luenbergerScale μ γ)⁻¹ = luenbergerScale μ γ⁻¹ := by
  rw [luenbergerScale_inv μ hγ, luenbergerScale]; congr 1; ext p; rw [inv_pow]

/-- Right inverse identity `luenbergerScale μ γ * (luenbergerScale μ γ)⁻¹ = 1` for `γ ≠ 0`. -/
theorem luenbergerScale_mul_inv [Fintype ι] (μ : ι → ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    luenbergerScale μ γ * (luenbergerScale μ γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_luenbergerScale μ hγ)

/-- Left inverse identity `(luenbergerScale μ γ)⁻¹ * luenbergerScale μ γ = 1` for `γ ≠ 0`. -/
theorem inv_mul_luenbergerScale [Fintype ι] (μ : ι → ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    (luenbergerScale μ γ)⁻¹ * luenbergerScale μ γ = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_luenbergerScale μ hγ)

/-- For `0 < γ`, `luenbergerScale μ γ` is positive definite. -/
theorem posDef_luenbergerScale [Finite ι] (μ : ι → ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerScale μ γ).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_luenbergerScale μ γ)) fun x hx ↦ ?_
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx
  rw [star_trivial, luenbergerScale, dotProduct]
  refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · rw [Matrix.mulVec_diagonal, mul_left_comm]
    exact mul_nonneg (pow_pos hγ _).le (mul_self_nonneg (x p))
  · rw [Matrix.mulVec_diagonal, mul_left_comm]
    exact mul_pos (pow_pos hγ _) (mul_self_pos.mpr hp₀)

/-- The polynomial scaling family `γ ↦ luenbergerScale μ γ` is rational on every subset `S`. -/
theorem isRationalMatrixOn_luenbergerScale (μ : ι → ℕ) (S : Set ℝ) :
    IsRationalMatrixOn (luenbergerScale μ) S := fun p q ↦ by
  by_cases hpq : p = q
  · subst hpq; simpa [luenbergerScale_apply_self] using
      isRationalFunctionOn_eval (Polynomial.X ^ (μ p.1 - 1 - (p.2 : ℕ))) S
  · simpa [luenbergerScale_apply_of_ne μ _ hpq] using isRationalFunctionOn_const 0 S

/-- Block-diagonal nilpotent superdiagonal shift matrix $\Psi = \bigoplus_i \Psi_i$. -/
def luenbergerShift (μ : ι → ℕ) : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0

/-- Definitional expansion of `luenbergerShift`. -/
theorem luenbergerShift_def (μ : ι → ℕ) :
    luenbergerShift μ =
      Matrix.of fun p q ↦ if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem luenbergerShift_apply (μ : ι → ℕ) (p q : Σ i : ι, Fin (μ i)) :
    luenbergerShift μ p q = if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0 := rfl

/-- Exact entrywise formula for `(luenbergerShift μ) ^ k`. -/
theorem luenbergerShift_pow_apply [Fintype ι] (μ : ι → ℕ) (k : ℕ) (p q : Σ i : ι, Fin (μ i)) :
    ((luenbergerShift μ) ^ k) p q =
      if p.1 = q.1 ∧ (p.2 : ℕ) + k = (q.2 : ℕ) then 1 else 0 := by
  induction k generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hpq : p = q ↔ p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) :=
      ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
        rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩; dsimp only at h1 h2; subst h1
        exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext h2)⟩⟩
    simp [hpq]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, luenbergerShift_apply]
    rcases p with ⟨pi, pv⟩; rcases q with ⟨qi, qv⟩
    by_cases h : pi = qi ∧ (pv : ℕ) + (k + 1) = (qv : ℕ)
    · rcases h with ⟨hij, hval⟩; subst hij; simp only [true_and, hval, ↓reduceIte]
      let r₀ : Σ i : ι, Fin (μ i) := ⟨pi, ⟨(pv : ℕ) + k, by have := qv.isLt; omega⟩⟩
      rw [Finset.sum_eq_single r₀]
      · dsimp only [r₀]; simp [show (pv : ℕ) + k + 1 = (qv : ℕ) by omega]
      · intro r _ hr
        by_cases h1 : pi = r.1 ∧ (pv : ℕ) + k = (r.2 : ℕ)
        · rcases r with ⟨ri, rv⟩; rcases h1 with ⟨hpr1, hpr2⟩; dsimp only at hpr1 hpr2; subst hpr1
          exact (hr (Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext hpr2.symm)⟩)).elim
        · simp [h1]
      · exact fun hmem ↦ (hmem (Finset.mem_univ r₀)).elim
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : pi = r.1 ∧ (pv : ℕ) + k = (r.2 : ℕ)
      · have h2 : ¬(r.1 = qi ∧ (r.2 : ℕ) + 1 = (qv : ℕ)) := fun ⟨hrq1, hrq2⟩ ↦
          h ⟨h1.1.trans hrq1, by omega⟩
        simp [h1, h2]
      · simp [h1]

/-- If every block size satisfies `μ i ≤ N`, then `(luenbergerShift μ) ^ N = 0`. -/
theorem luenbergerShift_pow_eq_zero_of_forall_le [Fintype ι] {μ : ι → ℕ} {N : ℕ}
    (hN : ∀ i : ι, μ i ≤ N) : (luenbergerShift μ) ^ N = 0 := by
  ext p q; rw [luenbergerShift_pow_apply, Matrix.zero_apply]
  simp [show ¬(p.1 = q.1 ∧ (p.2 : ℕ) + N = (q.2 : ℕ)) by
    rintro ⟨_, _⟩; have := q.2.isLt; have := hN q.1; omega]

/-- `luenbergerShift μ` is nilpotent of index at most `Fintype.card (Σ i : ι, Fin (μ i))`. -/
theorem luenbergerShift_pow_card_eq_zero [Fintype ι] (μ : ι → ℕ) :
    (luenbergerShift μ) ^ Fintype.card (Σ i : ι, Fin (μ i)) = 0 :=
  luenbergerShift_pow_eq_zero_of_forall_le fun i ↦ by
    rw [show Fintype.card (Σ j : ι, Fin (μ j)) = ∑ j : ι, μ j by simp [Fintype.card_sigma]]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Every complex eigenvalue of `luenbergerShift μ` equals `0`. -/
theorem eq_zero_of_mem_eigenvalueMultiset_luenbergerShift [Fintype ι] (μ : ι → ℕ) {z : ℂ}
    (hz : z ∈ eigenvalueMultiset (luenbergerShift μ)) : z = 0 := by
  rw [mem_eigenvalueMultiset_iff_mem_spectrum, spectrum.mem_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  set M := (luenbergerShift μ).map (algebraMap ℝ ℂ)
  have hzv : M *ᵥ v = z • v := by
    have hsub : (z • (1 : Matrix _ _ ℂ) - M) *ᵥ v = 0 := by
      simpa [M, Algebra.algebraMap_eq_smul_one] using hv_eq
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] at hsub
  let N := Fintype.card (Σ i : ι, Fin (μ i))
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (z ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hzv, smul_smul, pow_succ]
  have hzero_mat : M ^ N = 0 := by
    rw [show M = (algebraMap ℝ ℂ).mapMatrix (luenbergerShift μ) by ext; rfl,
      ← map_pow, luenbergerShift_pow_card_eq_zero, map_zero]
  rcases smul_eq_zero.mp (by simpa [hzero_mat] using (hpow N).symm : (z ^ N) • v = 0) with hz0 | hv0
  · by_contra hz_ne; exact pow_ne_zero N hz_ne hz0
  · exact (hv_ne hv0).elim

/-- For every `0 < c`, `luenbergerShift μ - c • 1` is Hurwitz stable. -/
theorem isHurwitzStable_luenbergerShift_sub_smul_one [Fintype ι] (μ : ι → ℕ) {c : ℝ} (hc : 0 < c) :
    (luenbergerShift μ -
      c • (1 : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  have hmem := mem_eigenvalueMultiset_iff_aeval_charpoly.mpr hz
  rw [eigenvalueMultiset_sub_smul_one, Multiset.mem_map] at hmem
  obtain ⟨w, hw, rfl⟩ := hmem
  rw [eq_zero_of_mem_eigenvalueMultiset_luenbergerShift μ hw]; simpa using hc

/-- Asymptotic top-degree diagonal projection
$E_{\max} = \lim_{\gamma \to \infty} \gamma^{-(\mu_{\max} - 1)} L(\gamma)$. -/
def luenbergerTopProj [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  Matrix.diagonal fun p ↦
    if μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 then 1 else 0

/-- Definitional expansion of `luenbergerTopProj`. -/
theorem luenbergerTopProj_def [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    luenbergerTopProj μ = Matrix.diagonal fun p ↦
      if μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 then 1 else 0 := rfl

@[simp, grind =]
theorem luenbergerTopProj_apply_self [Fintype ι] [Nonempty ι] (μ : ι → ℕ)
    (p : Σ i : ι, Fin (μ i)) :
    luenbergerTopProj μ p p =
      if μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 then 1 else 0 := by
  simp [luenbergerTopProj]

/-- Entrywise evaluation of `luenbergerTopProj`. -/
theorem luenbergerTopProj_apply [Fintype ι] [Nonempty ι] (μ : ι → ℕ) (p q : Σ i : ι, Fin (μ i)) :
    luenbergerTopProj μ p q = if p = q then
      if μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 then 1 else 0
    else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp [luenbergerTopProj]
  · simp [luenbergerTopProj, hpq]

@[simp, grind =]
theorem luenbergerTopProj_transpose [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    (luenbergerTopProj μ)ᵀ = luenbergerTopProj μ := by simp [luenbergerTopProj]

/-- `luenbergerTopProj μ` is symmetric. -/
theorem isSymm_luenbergerTopProj [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    (luenbergerTopProj μ).IsSymm := luenbergerTopProj_transpose μ

/-- `luenbergerTopProj μ` is idempotent: `E_max * E_max = E_max`. -/
@[simp, grind =]
theorem luenbergerTopProj_mul_self [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    luenbergerTopProj μ * luenbergerTopProj μ = luenbergerTopProj μ := by
  rw [luenbergerTopProj, Matrix.diagonal_mul_diagonal]; congr 1; ext p
  by_cases h : μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 <;> simp [h]

/-- `luenbergerTopProj μ` is positive semidefinite. -/
theorem posSemidef_luenbergerTopProj [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    (luenbergerTopProj μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_luenbergerTopProj μ)) fun x ↦ ?_
  rw [star_trivial, luenbergerTopProj, dotProduct]; refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  by_cases h : μ p.1 - 1 - (p.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 <;>
    simp [h, mul_self_nonneg]

/-- Whenever at least one block has positive size `1 ≤ μ i`, `luenbergerTopProj μ` is nonzero. -/
theorem luenbergerTopProj_ne_zero [Fintype ι] [Nonempty ι] {μ : ι → ℕ} (hμ : ∃ i : ι, 1 ≤ μ i) :
    luenbergerTopProj μ ≠ 0 := by
  obtain ⟨j, hj⟩ := hμ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
  have hmax : 1 ≤ Finset.univ.sup' Finset.univ_nonempty μ :=
    hj.trans (Finset.le_sup' μ (Finset.mem_univ j))
  let p₀ : Σ i : ι, Fin (μ i) := ⟨i₀, ⟨0, by omega⟩⟩
  intro hzero
  have hentry : luenbergerTopProj μ p₀ p₀ = 0 := by rw [hzero]; rfl
  have hcond : μ p₀.1 - 1 - (p₀.2 : ℕ) = Finset.univ.sup' Finset.univ_nonempty μ - 1 := by
    simp [p₀, hi₀]
  simp [luenbergerTopProj_apply_self, hcond] at hentry

/-- High-gain normalization limit $(\gamma^{\mu_{\max} - 1})^{-1} L(\gamma) \to E_{\max}$ as
$\gamma \to \infty$. -/
theorem tendsto_luenbergerScale_div_sup_atTop [Fintype ι] [Nonempty ι] (μ : ι → ℕ) :
    Filter.Tendsto
      (fun γ : ℝ ↦
        ((γ ^ (Finset.univ.sup' Finset.univ_nonempty μ - 1))⁻¹) • luenbergerScale μ γ)
      Filter.atTop (nhds (luenbergerTopProj μ)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.smul_apply, smul_eq_mul, luenbergerScale_apply_self,
      luenbergerTopProj_apply_self]
    set M := Finset.univ.sup' Finset.univ_nonempty μ - 1
    set a := μ p.1 - 1 - (p.2 : ℕ)
    have haM : a ≤ M := by have := Finset.le_sup' μ (Finset.mem_univ p.1); omega
    by_cases heq : a = M
    · simp only [heq, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
      exact (inv_mul_cancel₀ (pow_ne_zero M hγ.ne')).symm
    · simp only [heq, ↓reduceIte]
      have hd_ne : M - a ≠ 0 := by omega
      refine (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hd_ne)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
      dsimp only [Function.comp_apply]
      have hsplit : γ ^ M = γ ^ a * γ ^ (M - a) := by rw [← pow_add, Nat.add_sub_of_le haM]
      rw [hsplit, mul_inv, mul_comm (γ ^ a)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hγ.ne'),
        mul_one]
  · simp [luenbergerScale_apply_of_ne μ _ hpq, luenbergerTopProj_apply, hpq]

end LuenbergerOperators

/-! ### 2. Luenberger Canonical Form Predicate and High-Gain Asymptotics -/

section LuenbergerForm

variable {ι m : Type*} [DecidableEq ι] [Fintype m]

/-- A matrix pair `(A_L, B_L)` on `Σ i : ι, Fin (μ i)` is in multi-input Luenberger canonical form
with block sizes `μ : ι → ℕ` if every block has size `1 ≤ μ i`, columns `0 < (q.2 : ℕ)` match
`luenbergerShift μ`, nonzero entries in columns `(q.2 : ℕ) = 0` satisfy
`μ p.1 - 1 - (p.2 : ℕ) < μ q.1`, and `B_L` vanishes above each block's bottom row while spanning
all bottom-row unit vectors. -/
def IsInLuenbergerForm (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) : Prop :=
  ∃ hμ : ∀ i : ι, 1 ≤ μ i,
    (∀ p q : Σ i : ι, Fin (μ i), 0 < (q.2 : ℕ) →
      A_L p q = if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0) ∧
    (∀ p q : Σ i : ι, Fin (μ i), (q.2 : ℕ) = 0 → A_L p q ≠ 0 →
      μ p.1 - 1 - (p.2 : ℕ) < μ q.1) ∧
    (∀ (p : Σ i : ι, Fin (μ i)) (col : m), (p.2 : ℕ) < μ p.1 - 1 → B_L p col = 0) ∧
    LinearMap.range B_L.mulVecLin =
      Submodule.span ℝ
        (Set.range fun i : ι ↦
          Pi.single (⟨i, ⟨μ i - 1, Nat.sub_lt (hμ i) Nat.one_pos⟩⟩ : Σ j : ι, Fin (μ j)) (1 : ℝ))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsInLuenbergerForm`. -/
theorem isInLuenbergerForm_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    IsInLuenbergerForm μ A_L B_L = (∃ hμ : ∀ i : ι, 1 ≤ μ i,
      (∀ p q : Σ i : ι, Fin (μ i), 0 < (q.2 : ℕ) →
        A_L p q = if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0) ∧
      (∀ p q : Σ i : ι, Fin (μ i), (q.2 : ℕ) = 0 → A_L p q ≠ 0 → μ p.1 - 1 - (p.2 : ℕ) < μ q.1) ∧
      (∀ (p : Σ i : ι, Fin (μ i)) (col : m), (p.2 : ℕ) < μ p.1 - 1 → B_L p col = 0) ∧
      LinearMap.range B_L.mulVecLin = Submodule.span ℝ (Set.range fun i : ι ↦
        Pi.single (⟨i, ⟨μ i - 1, Nat.sub_lt (hμ i) Nat.one_pos⟩⟩ : Σ j : ι, Fin (μ j)) (1 : ℝ))) :=
  rfl

@[simp, grind =]
theorem isInLuenbergerForm_iff {μ : ι → ℕ}
    {A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ}
    {B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ} :
    IsInLuenbergerForm μ A_L B_L ↔ ∃ hμ : ∀ i : ι, 1 ≤ μ i,
      (∀ p q : Σ i : ι, Fin (μ i), 0 < (q.2 : ℕ) →
        A_L p q = if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0) ∧
      (∀ p q : Σ i : ι, Fin (μ i), (q.2 : ℕ) = 0 → A_L p q ≠ 0 → μ p.1 - 1 - (p.2 : ℕ) < μ q.1) ∧
      (∀ (p : Σ i : ι, Fin (μ i)) (col : m), (p.2 : ℕ) < μ p.1 - 1 → B_L p col = 0) ∧
      LinearMap.range B_L.mulVecLin = Submodule.span ℝ (Set.range fun i : ι ↦
        Pi.single (⟨i, ⟨μ i - 1, Nat.sub_lt (hμ i) Nat.one_pos⟩⟩ : Σ j : ι, Fin (μ j)) (1 : ℝ)) :=
  Iff.rfl

section Projections

variable {μ : ι → ℕ} {A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ}
  {B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ}

/-- Every block index `μ i` in a Luenberger canonical form satisfies `1 ≤ μ i`. -/
theorem IsInLuenbergerForm.one_le (hL : IsInLuenbergerForm μ A_L B_L) (i : ι) : 1 ≤ μ i := hL.1 i

/-- Superdiagonal column structure of `A_L` for `0 < (q.2 : ℕ)`. -/
theorem IsInLuenbergerForm.apply_of_pos (hL : IsInLuenbergerForm μ A_L B_L)
    {p q : Σ i : ι, Fin (μ i)} (hq : 0 < (q.2 : ℕ)) :
    A_L p q = if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0 := hL.2.1 p q hq

/-- Degree bound `μ p.1 - 1 - (p.2 : ℕ) < μ q.1` on nonzero first-column entries of `A_L`. -/
theorem IsInLuenbergerForm.exp_lt_of_ne_zero (hL : IsInLuenbergerForm μ A_L B_L)
    {p q : Σ i : ι, Fin (μ i)} (hq : (q.2 : ℕ) = 0) (hne : A_L p q ≠ 0) :
    μ p.1 - 1 - (p.2 : ℕ) < μ q.1 := hL.2.2.1 p q hq hne

/-- Vanishing of `B_L` above the bottom row of each Luenberger block. -/
theorem IsInLuenbergerForm.input_eq_zero_of_lt (hL : IsInLuenbergerForm μ A_L B_L)
    {p : Σ i : ι, Fin (μ i)} (col : m) (hp : (p.2 : ℕ) < μ p.1 - 1) : B_L p col = 0 :=
  hL.2.2.2.1 p col hp

/-- Bottom-row unit vectors belong to `LinearMap.range B_L.mulVecLin`. -/
theorem IsInLuenbergerForm.bottom_single_mem_range (hL : IsInLuenbergerForm μ A_L B_L) (i : ι) :
    Pi.single (⟨i, ⟨μ i - 1, Nat.sub_lt (hL.one_le i) Nat.one_pos⟩⟩ : Σ j : ι, Fin (μ j))
      (1 : ℝ) ∈ LinearMap.range B_L.mulVecLin := by
  rw [hL.2.2.2.2]; exact Submodule.subset_span ⟨i, rfl⟩

/-- Nonemptiness of `Σ i : ι, Fin (μ i)` when `ι` is nonempty. -/
theorem IsInLuenbergerForm.nonempty_sigma [Nonempty ι] (hL : IsInLuenbergerForm μ A_L B_L) :
    Nonempty (Σ i : ι, Fin (μ i)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨⟨i, ⟨0, hL.one_le i⟩⟩⟩

/-- Replacing `A_L` by `luenbergerShift μ` preserves `IsInLuenbergerForm`. -/
theorem IsInLuenbergerForm.luenbergerShift (hL : IsInLuenbergerForm μ A_L B_L) :
    IsInLuenbergerForm μ (luenbergerShift μ) B_L :=
  ⟨hL.1, fun _ _ _ ↦ rfl, fun p q hq0 hne ↦
    (hne (by rw [luenbergerShift_apply]; simp [show ¬(p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ)) by
      rintro ⟨_, hv⟩; omega])).elim, hL.2.2.2.1, hL.2.2.2.2⟩

section FiniteBlocks

variable [Fintype ι]

/-- Nonvanishing of `luenbergerTopProj μ` when `ι` is nonempty. -/
theorem IsInLuenbergerForm.luenbergerTopProj_ne_zero [Nonempty ι]
    (hL : IsInLuenbergerForm μ A_L B_L) : luenbergerTopProj μ ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Papers.arxiv_2609_07281.luenbergerTopProj_ne_zero ⟨i, hL.one_le i⟩

/-- Input scaling invariance $L(\gamma) B_L = B_L$ for all $\gamma \in \mathbb{R}$. -/
theorem luenbergerScale_mul_B (hL : IsInLuenbergerForm μ A_L B_L) (γ : ℝ) :
    luenbergerScale μ γ * B_L = B_L := by
  ext p col; rw [luenbergerScale, Matrix.diagonal_mul]; have hp_lt := p.2.isLt
  by_cases hp : (p.2 : ℕ) < μ p.1 - 1
  · rw [hL.input_eq_zero_of_lt col hp, mul_zero]
  · rw [show μ p.1 - 1 - (p.2 : ℕ) = 0 by omega, pow_zero, one_mul]

/-- Transpose input scaling invariance $B_L^{\mathrm{T}} L(\gamma) = B_L^{\mathrm{T}}$. -/
theorem transpose_B_mul_luenbergerScale (hL : IsInLuenbergerForm μ A_L B_L) (γ : ℝ) :
    B_Lᵀ * luenbergerScale μ γ = B_Lᵀ := by
  rw [← luenbergerScale_transpose μ γ, ← Matrix.transpose_mul, luenbergerScale_mul_B hL γ]

/-- High-gain asymptotic limit $\lim_{\gamma \to \infty} \gamma^{-1} L(\gamma) A_L L(\gamma)^{-1}
= \Psi$. -/
theorem tendsto_scaled_luenberger_atTop (hL : IsInLuenbergerForm μ A_L B_L) :
    Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • (luenbergerScale μ γ * A_L * (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds (luenbergerShift μ)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  rcases p with ⟨pi, pv⟩; rcases q with ⟨qi, qv⟩
  have heq : ∀ᶠ γ : ℝ in Filter.atTop,
      (γ⁻¹ • (luenbergerScale μ γ * A_L * (luenbergerScale μ γ)⁻¹)) ⟨pi, pv⟩ ⟨qi, qv⟩ =
        γ⁻¹ * (γ ^ (μ pi - 1 - (pv : ℕ)) * A_L ⟨pi, pv⟩ ⟨qi, qv⟩ *
          (γ ^ (μ qi - 1 - (qv : ℕ)))⁻¹) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hmat : luenbergerScale μ γ * A_L * (luenbergerScale μ γ)⁻¹ =
        Matrix.of fun r s ↦
          γ ^ (μ r.1 - 1 - (r.2 : ℕ)) * A_L r s * (γ ^ (μ s.1 - 1 - (s.2 : ℕ)))⁻¹ := by
      ext r s
      rw [luenbergerScale_inv μ hγ.ne', luenbergerScale, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rfl
    rw [Matrix.smul_apply, smul_eq_mul, hmat, Matrix.of_apply]
  by_cases hq_pos : 0 < (qv : ℕ)
  · have hA : A_L ⟨pi, pv⟩ ⟨qi, qv⟩ = luenbergerShift μ ⟨pi, pv⟩ ⟨qi, qv⟩ :=
      hL.apply_of_pos hq_pos
    by_cases hcond : pi = qi ∧ (pv : ℕ) + 1 = (qv : ℕ)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [heq, Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ_eq hγ
      rw [hγ_eq, hA, luenbergerShift_apply]; rcases hcond with ⟨rfl, hpq2⟩
      simp only [true_and, hpq2, ↓reduceIte]; have hq_lt := qv.isLt
      let e := μ pi - 1 - (qv : ℕ)
      rw [show μ pi - 1 - (pv : ℕ) = e + 1 by dsimp only [e]; omega, pow_succ, mul_one]
      have h1 : 1 = (γ⁻¹ * γ) * (γ ^ e * (γ ^ e)⁻¹) := by
        rw [inv_mul_cancel₀ hγ.ne', mul_inv_cancel₀ (pow_ne_zero e hγ.ne'), mul_one]
      linear_combination h1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [heq] with γ hγ_eq; rw [hγ_eq, hA, luenbergerShift_apply]; simp [hcond]
  · have hq0 : (qv : ℕ) = 0 := by omega
    rw [show luenbergerShift μ ⟨pi, pv⟩ ⟨qi, qv⟩ = 0 by
      rw [luenbergerShift_apply]; simp [show ¬(pi = qi ∧ (pv : ℕ) + 1 = (qv : ℕ)) by omega]]
    by_cases hA0 : A_L ⟨pi, pv⟩ ⟨qi, qv⟩ = 0
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [heq] with γ hγ_eq; simp [hγ_eq, hA0]
    · have hdeg : μ pi - 1 - (pv : ℕ) < μ qi := hL.exp_lt_of_ne_zero hq0 hA0
      have hμq : 1 ≤ μ qi := hL.one_le qi
      let a := μ pi - 1 - (pv : ℕ); let b := μ qi
      have hlim : Filter.Tendsto (fun γ : ℝ ↦ A_L ⟨pi, pv⟩ ⟨qi, qv⟩ * (γ ^ (b - a))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by omega : b - a ≠ 0))).const_mul (A_L ⟨pi, pv⟩ ⟨qi, qv⟩)
      refine hlim.congr' ?_
      filter_upwards [heq, Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ_eq hγ
      rw [hγ_eq, show μ qi - 1 - (qv : ℕ) = b - 1 by dsimp only [b]; omega]
      have hb_pow : (γ * γ ^ (b - 1))⁻¹ = (γ ^ a)⁻¹ * (γ ^ (b - a))⁻¹ := by
        rw [← pow_succ', show b - 1 + 1 = a + (b - a) by omega, pow_add, mul_inv]
      have ha_inv : γ ^ a * (γ ^ a)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero a hγ.ne')
      rw [show γ⁻¹ * (γ ^ a * A_L ⟨pi, pv⟩ ⟨qi, qv⟩ * (γ ^ (b - 1))⁻¹) =
        A_L ⟨pi, pv⟩ ⟨qi, qv⟩ * (γ ^ a * (γ * γ ^ (b - 1))⁻¹) by rw [mul_inv]; ring,
        hb_pow, ← mul_assoc (γ ^ a), ha_inv, one_mul]

/-- Every pair `(A_L, B_L)` satisfying `IsInLuenbergerForm μ A_L B_L` is Kalman controllable. -/
theorem IsInLuenbergerForm.isControllable (hL : IsInLuenbergerForm μ A_L B_L) :
    Matrix.IsControllable A_L B_L := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  have hunit : ∀ (i : ι) (d : ℕ) (hd : d < μ i),
      Pi.single (⟨i, ⟨μ i - 1 - d, by omega⟩⟩ : Σ j : ι, Fin (μ j)) (1 : ℝ) ∈
        Matrix.reachableSubmodule A_L B_L := by
    intro i d
    induction d with
    | zero =>
      intro _; obtain ⟨u, hu⟩ := hL.bottom_single_mem_range i
      change B_L *ᵥ u = _ at hu; exact hu ▸ Matrix.mulVec_mem_reachableSubmodule A_L B_L u
    | succ d ih =>
      intro hd; have hprev := ih (Nat.lt_of_succ_lt hd)
      let q : Σ j : ι, Fin (μ j) := ⟨i, ⟨μ i - 1 - d, by omega⟩⟩
      let p : Σ j : ι, Fin (μ j) := ⟨i, ⟨μ i - 1 - (d + 1), by omega⟩⟩
      have hq_pos : 0 < (q.2 : ℕ) := by dsimp only [q]; omega
      have hmul : A_L *ᵥ Pi.single q (1 : ℝ) = Pi.single p (1 : ℝ) := by
        ext r
        have hlhs : (A_L *ᵥ Pi.single q (1 : ℝ)) r = A_L r q := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hlhs, hL.apply_of_pos hq_pos, Pi.single_apply]
        by_cases hrp : r = p
        · subst hrp; simp [p, q, show μ i - 1 - (d + 1) + 1 = μ i - 1 - d by omega]
        · have hnot : ¬(r.1 = q.1 ∧ (r.2 : ℕ) + 1 = (q.2 : ℕ)) := by
            rintro ⟨hri, hval⟩; apply hrp; rcases r with ⟨ri, rj⟩
            dsimp only [p, q] at hri hval hrp; subst hri
            exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
          simp [hrp, hnot]
      rw [← hmul]
      exact Matrix.map_mulVecLin_reachableSubmodule_le A_L B_L ⟨Pi.single q 1, hprev, rfl⟩
  intro x
  rw [show x = ∑ p : Σ i : ι, Fin (μ i), x p • Pi.single p (1 : ℝ) by
    ext q; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (x p) ?_
  rcases p with ⟨i, j⟩; have hj := j.isLt
  convert hunit i (μ i - 1 - (j : ℕ)) (by omega) using 2
  refine Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext ?_)⟩; dsimp only; omega

/-- The high-gain limit pair $(\Psi, B_L)$ of a Luenberger canonical system is Kalman
controllable. -/
theorem isControllable_luenbergerShift (hL : IsInLuenbergerForm μ A_L B_L) :
    Matrix.IsControllable (luenbergerShift μ) B_L :=
  hL.luenbergerShift.isControllable

end FiniteBlocks

end Projections

end LuenbergerForm

/-! ### 3. Adapted Krylov Filtration and Existence of Luenberger Reduction -/

section KrylovConstruction

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma reachableSubmoduleUpTo_succ_eq_sup_map (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (k : ℕ) :
    Matrix.reachableSubmoduleUpTo A B (k + 1) =
      LinearMap.range B.mulVecLin ⊔
        Submodule.map A.mulVecLin (Matrix.reachableSubmoduleUpTo A B k) := by
  induction k with
  | zero =>
    rw [Matrix.reachableSubmoduleUpTo_succ, Matrix.reachableSubmoduleUpTo_zero, bot_sup_eq,
      pow_zero, Matrix.one_mul, Submodule.map_bot, sup_bot_eq]
  | succ k ih =>
    conv_lhs => rw [Matrix.reachableSubmoduleUpTo_succ, ih]
    conv_rhs => rw [Matrix.reachableSubmoduleUpTo_succ]
    rw [Submodule.map_sup, sup_assoc]; congr 2; ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨(A ^ k * B) *ᵥ u, ⟨u, rfl⟩,
      by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hu]⟩,
      fun ⟨_, ⟨u, rfl⟩, hy⟩ ↦ ⟨u, by rw [← hy, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← pow_succ']⟩⟩

private def krylovFiltration (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℕ) :
    Submodule ℝ (n → ℝ) :=
  LinearMap.range B.mulVecLin ⊓
    Submodule.comap ((A ^ s).mulVecLin) (Matrix.reachableSubmoduleUpTo A B s)

private lemma krylovFiltration_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    krylovFiltration A B 0 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have h2 : ((A ^ 0) *ᵥ x) ∈ Matrix.reachableSubmoduleUpTo A B 0 := hx.2
  rwa [pow_zero, Matrix.one_mulVec, Matrix.reachableSubmoduleUpTo_zero] at h2

private lemma krylovFiltration_mono (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Monotone (krylovFiltration A B) :=
  monotone_nat_of_le_succ fun s x hx ↦
    ⟨hx.1, by
      change (A ^ (s + 1)) *ᵥ x ∈ Matrix.reachableSubmoduleUpTo A B (s + 1)
      rw [reachableSubmoduleUpTo_succ_eq_sup_map, pow_succ', ← Matrix.mulVec_mulVec]
      exact Submodule.mem_sup_right ⟨(A ^ s) *ᵥ x, hx.2, rfl⟩⟩

private lemma krylovFiltration_controllabilityIndex {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : Matrix.IsControllable A B) :
    krylovFiltration A B (controllabilityIndex A B) = LinearMap.range B.mulVecLin := by
  have htop : Matrix.reachableSubmoduleUpTo A B (controllabilityIndex A B) = ⊤ := by
    rw [reachableSubmoduleUpTo_controllabilityIndex, Matrix.isControllable_iff.mp hAB]
  simp [krylovFiltration, htop]

private lemma exists_submodule_compl_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P Q : Submodule ℝ V} (hPQ : P ≤ Q) :
    ∃ U : Submodule ℝ V, U ≤ Q ∧ Disjoint P U ∧ P ⊔ U = Q := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (P.comap Q.subtype)
  refine ⟨W.map Q.subtype, Submodule.map_subtype_le Q W, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]; rintro x ⟨hxP, y, hyW, rfl⟩
    have hy0 : y = 0 := (Submodule.mem_bot ℝ).mp (hW.inf_eq_bot ▸ ⟨hxP, hyW⟩); simp [hy0]
  · have hmapP : (P.comap Q.subtype).map Q.subtype = P := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hPQ]
    rw [← hmapP, ← Submodule.map_sup, hW.sup_eq_top]; simp

private lemma exists_sum_of_mem_biSup_range {V : Type*} [AddCommGroup V] [Module ℝ V]
    (U : ℕ → Submodule ℝ V) :
    ∀ (t : ℕ) {x : V}, x ∈ (⨆ s ∈ Finset.range t, U s) →
      ∃ y : ℕ → V, (∀ s < t, y s ∈ U s) ∧ ∑ s ∈ Finset.range t, y s = x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp only [Finset.range_zero, Finset.notMem_empty, iSup_false, iSup_bot,
      Submodule.mem_bot] at hx
    exact ⟨fun _ ↦ 0, fun _ hs ↦ by omega, by simp [hx]⟩
  | succ t ih =>
    intro x hx
    rw [Finset.range_add_one, Finset.iSup_insert, sup_comm, Submodule.mem_sup] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    obtain ⟨y₁, hy₁_mem, hy₁_sum⟩ := ih hx₁
    refine ⟨fun s ↦ if s = t then x₂ else y₁ s, fun s hs ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hst
      · simp [hx₂]
      · simp [hst.ne, hy₁_mem s hst]
    · rw [Finset.sum_range_succ]
      have hsum_eq : ∑ s ∈ Finset.range t, (if s = t then x₂ else y₁ s) =
          ∑ s ∈ Finset.range t, y₁ s :=
        Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_range.mp hs).ne]
      rw [hsum_eq, hy₁_sum]; simp

private lemma range_ne_bot_of_isControllable [Nonempty n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : Matrix.IsControllable A B) : LinearMap.range B.mulVecLin ≠ ⊥ := by
  intro hbot
  have hzero : ∀ k : ℕ, Matrix.reachableSubmoduleUpTo A B k = ⊥ := fun k ↦ by
    induction k with
    | zero => exact Matrix.reachableSubmoduleUpTo_zero A B
    | succ k ih =>
      rw [reachableSubmoduleUpTo_succ_eq_sup_map, hbot, ih, Submodule.map_bot, bot_sup_eq]
  have htop := Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hAB
  rw [hzero] at htop; exact bot_ne_top htop

private lemma exists_adapted_input_basis [Nonempty n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : Matrix.IsControllable A B) :
    ∃ (r : ℕ) (_ : Nonempty (Fin r)) (U : ℕ → Submodule ℝ (n → ℝ))
      (μ : Fin r → ℕ) (u : Fin r → n → ℝ),
      r = Module.finrank ℝ (LinearMap.range B.mulVecLin) ∧
      (∀ t : ℕ, krylovFiltration A B t = ⨆ s ∈ Finset.range t, U s) ∧
      (∀ (t : ℕ) (w : ℕ → n → ℝ),
        (∀ s < t, w s ∈ U s) → ∑ s ∈ Finset.range t, w s = 0 → ∀ s < t, w s = 0) ∧
      (∀ i : Fin r, 1 ≤ μ i ∧ μ i ≤ controllabilityIndex A B) ∧
      (∀ i : Fin r, u i ∈ U (μ i - 1) ∧ u i ∈ krylovFiltration A B (μ i)) ∧
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = LinearMap.range B.mulVecLin := by
  classical
  let R1 : Submodule ℝ (n → ℝ) := LinearMap.range B.mulVecLin
  let μ_c : ℕ := controllabilityIndex A B
  obtain ⟨x₀, hx₀R1, hx₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (range_ne_bot_of_isControllable hAB)
  have : Nontrivial R1 := ⟨⟨⟨x₀, hx₀R1⟩, 0, Subtype.coe_ne_coe.mp hx₀_ne⟩⟩
  let r : ℕ := Module.finrank ℝ R1
  let hFin : Nonempty (Fin r) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose U hU_le hU_disj hU_sup using
    fun s ↦ exists_submodule_compl_of_le (krylovFiltration_mono A B (Nat.le_succ s))
  have hK_eq_iSup : ∀ t : ℕ, krylovFiltration A B t = ⨆ s ∈ Finset.range t, U s := fun t ↦ by
    induction t with
    | zero => simp [krylovFiltration_zero]
    | succ t ih => rw [Finset.range_add_one, Finset.iSup_insert, sup_comm, ← ih, hU_sup t]
  have hU_indep : ∀ (t : ℕ) (w : ℕ → n → ℝ),
      (∀ s < t, w s ∈ U s) → ∑ s ∈ Finset.range t, w s = 0 → ∀ s < t, w s = 0 := by
    intro t
    induction t with
    | zero => intro _ _ _ s hs; omega
    | succ t ih =>
      intro w hw hsum; rw [Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at hsum
      have hmemK : w t ∈ krylovFiltration A B t := by
        rw [← hsum]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun s hs ↦ ?_)
        have hst : s < t := Finset.mem_range.mp hs
        exact krylovFiltration_mono A B (by omega : s + 1 ≤ t)
          (hU_le s (hw s (Nat.lt_succ_of_lt hst)))
      have hwt_inf : w t ∈ krylovFiltration A B t ⊓ U t := ⟨hmemK, hw t (Nat.lt_succ_self t)⟩
      have hwt0 : w t = 0 := (Submodule.mem_bot ℝ).mp ((hU_disj t).eq_bot ▸ hwt_inf)
      have hsum' : ∑ s ∈ Finset.range t, w s = 0 := neg_eq_zero.mp (hwt0 ▸ hsum)
      intro s hs
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hst
      · exact hwt0
      · exact ih w (fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)) hsum' s hst
  let d : Fin μ_c → ℕ := fun s ↦ Module.finrank ℝ (U s)
  let bU : ∀ s : Fin μ_c, Module.Basis (Fin (d s)) ℝ (U s) := fun s ↦ Module.finBasis ℝ (U s)
  let ι₀ := Σ s : Fin μ_c, Fin (d s)
  let u₀ : ι₀ → n → ℝ := fun idx ↦ (bU idx.1 idx.2 : n → ℝ)
  have hu₀_mem_U : ∀ s : Fin μ_c, ∀ j : Fin (d s), u₀ ⟨s, j⟩ ∈ U (s : ℕ) :=
    fun s j ↦ (bU s j).2
  have hu₀_mem_K : ∀ idx : ι₀, u₀ idx ∈ krylovFiltration A B ((idx.1 : ℕ) + 1) :=
    fun idx ↦ hU_le idx.1 (hu₀_mem_U idx.1 idx.2)
  have hu₀_linIndep : LinearIndependent ℝ u₀ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let g : ℕ → n → ℝ := fun s ↦
      if hs : s < μ_c then ∑ j : Fin (d ⟨s, hs⟩), c ⟨⟨s, hs⟩, j⟩ • u₀ ⟨⟨s, hs⟩, j⟩ else 0
    have hsumU : ∑ s ∈ Finset.range μ_c, g s = 0 := by
      rw [← Fin.sum_univ_eq_sum_range g]
      have hconv : (∑ s : Fin μ_c, g s) = ∑ idx : ι₀, c idx • u₀ idx := by
        rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun s _ ↦ by simp [g, s.isLt]
      rwa [hconv]
    have hall := hU_indep μ_c g (fun s hs ↦ by
      simp only [g, hs, ↓reduceDIte]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hu₀_mem_U ⟨s, hs⟩ j)) hsumU
    rintro ⟨s, j⟩; have hs0 := hall s s.isLt; simp only [g, s.isLt, ↓reduceDIte] at hs0
    have hsub : ∑ k : Fin (d s), c ⟨s, k⟩ • bU s k = 0 := Subtype.ext (by simpa [u₀] using hs0)
    exact Fintype.linearIndependent_iff.mp (bU s).linearIndependent (fun k ↦ c ⟨s, k⟩) hsub j
  have hspan_u₀ : Submodule.span ℝ (Set.range u₀) = R1 := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨idx, h⟩ ↦ h ▸ (hu₀_mem_K idx).1) ?_
    change LinearMap.range B.mulVecLin ≤ _
    rw [← krylovFiltration_controllabilityIndex hAB, hK_eq_iSup μ_c]
    refine iSup₂_le fun s hs x hx ↦ ?_
    let sFin : Fin μ_c := ⟨s, Finset.mem_range.mp hs⟩
    have hx_eq : x = ∑ j : Fin (d sFin), (bU sFin).repr ⟨x, hx⟩ j • u₀ ⟨sFin, j⟩ := by
      have h := congrArg (U sFin).subtype ((bU sFin).sum_repr ⟨x, hx⟩).symm
      rw [map_sum] at h; exact h
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨sFin, j⟩, rfl⟩)
  let u₀R1 : ι₀ → R1 := fun idx ↦ ⟨u₀ idx, (hu₀_mem_K idx).1⟩
  have hu₀R1_li : LinearIndependent ℝ u₀R1 :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hu₀_linIndep c
        (by simpa [u₀R1] using congrArg Subtype.val hc)
  have hu₀R1_span : ⊤ ≤ Submodule.span ℝ (Set.range u₀R1) := by
    rintro ⟨x, hx⟩ _
    have hx_mem : x ∈ Submodule.map R1.subtype (Submodule.span ℝ (Set.range u₀R1)) := by
      rw [Submodule.map_span, ← Set.range_comp]; exact hspan_u₀.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hx_mem
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext (show (y : n → ℝ) = x from hyx)
    exact hy_eq ▸ hy
  let bR1_₀ : Module.Basis ι₀ ℝ R1 := Module.Basis.mk hu₀R1_li hu₀R1_span
  have hcard : Fintype.card ι₀ = Fintype.card (Fin r) :=
    (Module.finrank_eq_card_basis bR1_₀).symm.trans (Fintype.card_fin r).symm
  let e_r : Fin r ≃ ι₀ := (Fintype.equivOfCardEq hcard).symm
  let μ : Fin r → ℕ := fun i ↦ ((e_r i).1 : ℕ) + 1
  let u : Fin r → n → ℝ := fun i ↦ u₀ (e_r i)
  refine ⟨r, hFin, U, μ, u, rfl, hK_eq_iSup, hU_indep,
    fun i ↦ ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (e_r i).1.isLt⟩,
    fun i ↦ ⟨hu₀_mem_U (e_r i).1 (e_r i).2, hu₀_mem_K (e_r i)⟩,
    hu₀_linIndep.comp e_r e_r.injective, ?_⟩
  have hrange : Set.range u = Set.range u₀ := by ext x; simp [u, e_r.surjective.exists]
  rw [hrange, hspan_u₀]

private lemma krylov_span_and_linearIndependent {r : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {U : ℕ → Submodule ℝ (n → ℝ)} {μ : Fin r → ℕ} {u : Fin r → n → ℝ}
    (hK_eq : ∀ t : ℕ, krylovFiltration A B t = ⨆ s ∈ Finset.range t, U s)
    (hU_indep : ∀ (t : ℕ) (w : ℕ → n → ℝ),
      (∀ s < t, w s ∈ U s) → ∑ s ∈ Finset.range t, w s = 0 → ∀ s < t, w s = 0)
    (hμ : ∀ i : Fin r, 1 ≤ μ i ∧ μ i ≤ controllabilityIndex A B)
    (hu_mem : ∀ i : Fin r, u i ∈ U (μ i - 1) ∧ u i ∈ krylovFiltration A B (μ i))
    (hu_li : LinearIndependent ℝ u)
    (hspan_u : Submodule.span ℝ (Set.range u) = LinearMap.range B.mulVecLin) :
    (∀ k : ℕ, Matrix.reachableSubmoduleUpTo A B k =
      Submodule.span ℝ
        { x : n → ℝ | ∃ (i : Fin r) (j : ℕ), j < min k (μ i) ∧ x = (A ^ j) *ᵥ u i }) ∧
    LinearIndependent ℝ
      (fun p : Σ i : Fin r, Fin (μ i) ↦ (A ^ (μ p.1 - 1 - (p.2 : ℕ))) *ᵥ u p.1) := by
  classical
  let μ_c := controllabilityIndex A B
  let S_span : ℕ → Submodule ℝ (n → ℝ) := fun k ↦
    Submodule.span ℝ { x : n → ℝ | ∃ (i : Fin r) (j : ℕ), j < min k (μ i) ∧ x = (A ^ j) *ᵥ u i }
  have hS_mono : Monotone S_span := fun k₁ k₂ hk ↦
    Submodule.span_mono fun x ⟨i, j, hj, hx⟩ ↦
      ⟨i, j, lt_of_lt_of_le hj (min_le_min_right (μ i) hk), hx⟩
  have hR_le_S : ∀ k : ℕ, Matrix.reachableSubmoduleUpTo A B k ≤ S_span k := fun k ↦ by
    induction k with
    | zero => simp [Matrix.reachableSubmoduleUpTo_zero]
    | succ k ih =>
      rw [reachableSubmoduleUpTo_succ_eq_sup_map]
      refine sup_le ?_ ((Submodule.map_mono ih).trans ?_)
      · rw [← hspan_u, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, 0, lt_min (Nat.succ_pos k) (hμ i).1, by simp⟩
      · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨x, ⟨i, j, hj, rfl⟩, rfl⟩
        change A *ᵥ ((A ^ j) *ᵥ u i) ∈ S_span (k + 1)
        rw [Matrix.mulVec_mulVec, ← pow_succ']
        have hjk : j < k := lt_of_lt_of_le hj (min_le_left k (μ i))
        have hjμ : j < μ i := lt_of_lt_of_le hj (min_le_right k (μ i))
        rcases lt_or_eq_of_le (show j + 1 ≤ μ i from hjμ) with hj_lt | hj_eq
        · exact Submodule.subset_span ⟨i, j + 1, lt_min (Nat.succ_lt_succ hjk) hj_lt, rfl⟩
        · rw [hj_eq]; exact hS_mono (Nat.le_succ k)
            (ih (Matrix.reachableSubmoduleUpTo_mono A B (by omega : μ i ≤ k) (hu_mem i).2.2))
  have hR_eq_S : ∀ k : ℕ, Matrix.reachableSubmoduleUpTo A B k = S_span k := fun k ↦
    le_antisymm (hR_le_S k) (Submodule.span_le.mpr fun _ ⟨i, j, hj, hx⟩ ↦ by
      obtain ⟨w, hw⟩ := (hu_mem i).2.1; rw [hx]
      change (A ^ j) *ᵥ u i ∈ Matrix.reachableSubmoduleUpTo A B k
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo
        (lt_of_lt_of_le hj (min_le_left _ _)) w)
  refine ⟨hR_eq_S, ?_⟩
  let κ := Σ i : Fin r, Fin (μ i)
  let v : κ → n → ℝ := fun p ↦ (A ^ (μ p.1 - 1 - (p.2 : ℕ))) *ᵥ u p.1
  rw [Fintype.linearIndependent_iff]; intro c hc
  let coeff : Fin r → ℕ → ℝ := fun i j ↦
    if hj : j < μ i then c ⟨i, ⟨μ i - 1 - j, by omega⟩⟩ else 0
  let w : ℕ → n → ℝ := fun j ↦ ∑ i : Fin r, coeff i j • u i
  have hsum_w : ∑ j ∈ Finset.range μ_c, (A ^ j) *ᵥ w j = 0 := by
    have hrewrite : (∑ p : κ, c p • v p) = ∑ j ∈ Finset.range μ_c, (A ^ j) *ᵥ w j := by
      rw [Fintype.sum_sigma]
      have hper_i : ∀ i : Fin r, (∑ l : Fin (μ i), c ⟨i, l⟩ • v ⟨i, l⟩) =
          ∑ j ∈ Finset.range μ_c, coeff i j • ((A ^ j) *ᵥ u i) := fun i ↦ by
        let rev : Fin (μ i) ≃ Fin (μ i) :=
          { toFun := fun l ↦ ⟨μ i - 1 - (l : ℕ), by omega⟩
            invFun := fun l ↦ ⟨μ i - 1 - (l : ℕ), by omega⟩
            left_inv := fun l ↦ Fin.ext (by dsimp; omega)
            right_inv := fun l ↦ Fin.ext (by dsimp; omega) }
        have hfin : (∑ d : Fin (μ i), c ⟨i, rev d⟩ • v ⟨i, rev d⟩) =
            ∑ j ∈ Finset.range (μ i), coeff i j • ((A ^ j) *ᵥ u i) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ coeff i j • ((A ^ j) *ᵥ u i))]
          refine Finset.sum_congr rfl fun d _ ↦ ?_; have hd := d.isLt
          simp [rev, coeff, hd, v, show μ i - 1 - (μ i - 1 - (d : ℕ)) = (d : ℕ) by omega]
        rw [← Equiv.sum_comp rev, hfin]
        refine Finset.sum_subset (Finset.range_mono (hμ i).2) fun j _ hj_not ↦ ?_
        simp [coeff, show ¬(j < μ i) from fun hlt ↦ hj_not (Finset.mem_range.mpr hlt)]
      simp_rw [hper_i]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [w, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rwa [← hrewrite]
  have hw_zero_above : ∀ m_step : ℕ, m_step ≤ μ_c →
      ∀ j : ℕ, μ_c - m_step ≤ j → j < μ_c → w j = 0 := by
    intro m_step
    induction m_step with
    | zero => intro _ j hj1 hj2; omega
    | succ m_step ih =>
      intro hm j hj_lo hj_lt
      by_cases hj_prev : μ_c - m_step ≤ j
      · exact ih (Nat.le_of_succ_le hm) j hj_prev hj_lt
      · have htail : ∀ k : ℕ, j < k → k < μ_c → w k = 0 := fun k hk1 hk2 ↦
          ih (Nat.le_of_succ_le hm) k (by omega) hk2
        have htrunc : ∑ k ∈ Finset.range (j + 1), (A ^ k) *ᵥ w k = 0 := by
          rw [← hsum_w]
          refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ μ_c))
            fun k hk_hi hk_not ↦ ?_
          have hkj : j < k := by
            have := Finset.mem_range.mp hk_hi
            have : ¬(k < j + 1) := Finset.mem_range.not.mp hk_not; omega
          rw [htail k hkj (Finset.mem_range.mp hk_hi), Matrix.mulVec_zero]
        rw [Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at htrunc
        have hw_mem_R1 : ∀ k : ℕ, w k ∈ LinearMap.range B.mulVecLin := fun _ ↦
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu_mem i).2.1
        have hAwj_Rj : (A ^ j) *ᵥ w j ∈ Matrix.reachableSubmoduleUpTo A B j := by
          rw [← htrunc]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
          obtain ⟨z, hz⟩ := hw_mem_R1 k; have hz' : B *ᵥ z = w k := hz
          rw [← hz', Matrix.mulVec_mulVec]
          exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (Finset.mem_range.mp hk) z
        have hwj_Kj : w j ∈ ⨆ s ∈ Finset.range j, U s := hK_eq j ▸ ⟨hw_mem_R1 j, hAwj_Rj⟩
        obtain ⟨y_low, hy_low_mem, hy_low_sum⟩ := exists_sum_of_mem_biSup_range U j hwj_Kj
        let y_all : ℕ → n → ℝ := fun s ↦
          if s < j then y_low s
          else -(∑ i : Fin r, if μ i - 1 = s then coeff i j • u i else 0)
        have hy_all_U : ∀ s < μ_c, y_all s ∈ U s := fun s _ ↦ by
          dsimp only [y_all]; split_ifs with hsj
          · exact hy_low_mem s hsj
          · refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
            split_ifs with hμs
            · exact hμs ▸ Submodule.smul_mem _ _ (hu_mem i).1
            · exact Submodule.zero_mem _
        have hwj_high : ∑ s ∈ Finset.Ico j μ_c,
            (∑ i : Fin r, if μ i - 1 = s then coeff i j • u i else 0) = w j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hji : j < μ i
          · rw [Finset.sum_eq_single (μ i - 1)]
            · simp
            · intro s _ hs_ne; simp [hs_ne.symm]
            · intro hmem; exfalso; apply hmem; rw [Finset.mem_Ico]; have := (hμ i).2; omega
          · simp [coeff, hji]
        have hy_all_sum : ∑ s ∈ Finset.range μ_c, y_all s = 0 := by
          rw [← Finset.sum_range_add_sum_Ico y_all (Nat.le_of_lt hj_lt)]
          have h1 : ∑ s ∈ Finset.range j, y_all s = w j := by
            rw [← hy_low_sum]
            exact Finset.sum_congr rfl fun s hs ↦ by simp [y_all, Finset.mem_range.mp hs]
          have h2 : ∑ s ∈ Finset.Ico j μ_c, y_all s = -w j := by
            rw [← hwj_high, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            simp [y_all, show ¬(s < j) by have := (Finset.mem_Ico.mp hs).1; omega]
          rw [h1, h2, add_neg_cancel]
        have hall0 := hU_indep μ_c y_all hy_all_U hy_all_sum
        rw [← hy_low_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs' : s < j := Finset.mem_range.mp hs
        simpa [y_all, hs'] using hall0 s (lt_trans hs' hj_lt)
  rintro ⟨i, l⟩
  let j₀ : ℕ := μ i - 1 - (l : ℕ); have hl_lt := l.isLt; have hj₀_μ : j₀ < μ i := by omega
  have hc_zero := Fintype.linearIndependent_iff.mp hu_li (fun i' ↦ coeff i' j₀)
    (hw_zero_above μ_c le_rfl j₀ (by omega) (lt_of_lt_of_le hj₀_μ (hμ i).2)) i
  simpa [coeff, hj₀_μ, j₀, show μ i - 1 - (μ i - 1 - (l : ℕ)) = (l : ℕ) by omega] using hc_zero

/-- **Luenberger Canonical Form Reduction**: for every Kalman controllable pair `(A, B)` on a
nonempty state index type `n`, setting `r = Module.finrank ℝ (LinearMap.range B.mulVecLin)`, there
exist `Nonempty (Fin r)`, controllability indices `μ : Fin r → ℕ`, two-sided inverse state
transformation matrices `P_inv` and `P_fwd`, and an index equivalence
`e : (Σ i : Fin r, Fin (μ i)) ≃ n` such that `(P_inv * A * P_fwd, P_inv * B)` is in Luenberger
canonical form with maximal block size equal to `controllabilityIndex A B`. -/
theorem exists_isInLuenbergerForm_of_isControllable [Nonempty n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : Matrix.IsControllable A B) :
    ∃ (r : ℕ) (hFin : Nonempty (Fin r)) (μ : Fin r → ℕ)
      (P_inv : Matrix (Σ i : Fin r, Fin (μ i)) n ℝ)
      (P_fwd : Matrix n (Σ i : Fin r, Fin (μ i)) ℝ)
      (_ : (Σ i : Fin r, Fin (μ i)) ≃ n),
      r = Module.finrank ℝ (LinearMap.range B.mulVecLin) ∧
      P_inv * P_fwd = 1 ∧ P_fwd * P_inv = 1 ∧
      IsInLuenbergerForm μ (P_inv * A * P_fwd) (P_inv * B) ∧
      Finset.univ.sup' (@Finset.univ_nonempty (Fin r) _ hFin) μ = controllabilityIndex A B := by
  classical
  let μ_c := controllabilityIndex A B
  obtain ⟨r, hFin, U, μ, u, hr_eq, hK_eq, hU_indep, hμ_bounds, hu_mem, hu_li, hspan_u⟩ :=
    exists_adapted_input_basis hAB
  obtain ⟨hR_eq_S, hv_li⟩ :=
    krylov_span_and_linearIndependent hK_eq hU_indep hμ_bounds hu_mem hu_li hspan_u
  let κ := Σ i : Fin r, Fin (μ i)
  let v : κ → n → ℝ := fun p ↦ (A ^ (μ p.1 - 1 - (p.2 : ℕ))) *ᵥ u p.1
  have hspan_v_top : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hrange_v : Set.range v =
        { x : n → ℝ | ∃ (i : Fin r) (j : ℕ), j < min μ_c (μ i) ∧ x = (A ^ j) *ᵥ u i } := by
      ext x; constructor
      · rintro ⟨⟨i, l⟩, rfl⟩; have hl := l.isLt; have hle := (hμ_bounds i).2
        exact ⟨i, μ i - 1 - (l : ℕ), by omega, rfl⟩
      · rintro ⟨i, j, hj, rfl⟩; have hjμ : j < μ i := lt_of_lt_of_le hj (min_le_right _ _)
        refine ⟨⟨i, ⟨μ i - 1 - j, by omega⟩⟩, ?_⟩
        dsimp only [v]; rw [show μ i - 1 - (μ i - 1 - j) = j by omega]
    rw [hrange_v, ← hR_eq_S μ_c, reachableSubmoduleUpTo_controllabilityIndex,
      Matrix.isControllable_iff.mp hAB]
  let b_v : Module.Basis κ ℝ (n → ℝ) := Module.Basis.mk hv_li (by rw [hspan_v_top])
  have hb_v_apply : ∀ p : κ, b_v p = v p := fun p ↦ congrFun (Module.Basis.coe_mk hv_li _) p
  have hcard_κ : Fintype.card κ = Fintype.card n := by
    have h1 := Module.finrank_eq_card_basis b_v
    rw [Module.finrank_pi (R := ℝ)] at h1; exact h1.symm
  let e : κ ≃ n := Fintype.equivOfCardEq hcard_κ
  let P_fwd : Matrix n κ ℝ := Matrix.of fun row p ↦ b_v p row
  let P_inv : Matrix κ n ℝ := Matrix.of fun p col ↦ b_v.repr (Pi.single col 1) p
  have hPfwd_mulVec : ∀ c : κ → ℝ, P_fwd *ᵥ c = b_v.equivFun.symm c := fun c ↦ by
    ext row; rw [Matrix.mulVec, dotProduct, b_v.equivFun_symm_apply]; simp [P_fwd, mul_comm]
  have hPinv_mulVec : ∀ x : n → ℝ, P_inv *ᵥ x = b_v.repr x := fun x ↦ by
    ext p; rw [Matrix.mulVec, dotProduct]
    have hx : x = ∑ col : n, x col • Pi.single col (1 : ℝ) := by ext col; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [P_inv, mul_comm]
  have hPfwd_single : ∀ p : κ, P_fwd *ᵥ Pi.single p 1 = v p := fun p ↦ by
    rw [hPfwd_mulVec, b_v.equivFun_symm_apply, Fintype.sum_eq_single p]
    · simp [hb_v_apply]
    · intro q hqp; simp [hqp]
  have hPinv_v : ∀ p : κ, P_inv *ᵥ v p = Pi.single p 1 := fun p ↦ by
    rw [← hb_v_apply, hPinv_mulVec]; ext q; rw [b_v.repr_self, Finsupp.single_eq_pi_single]
  have hP_inv_fwd : P_inv * P_fwd = 1 := Matrix.ext_of_mulVec_single fun p ↦ by
    rw [← Matrix.mulVec_mulVec, hPfwd_single, hPinv_v, Matrix.one_mulVec]
  have hP_fwd_inv : P_fwd * P_inv = 1 := Matrix.ext_of_mulVec_single fun col ↦ by
    rw [← Matrix.mulVec_mulVec, hPinv_mulVec, hPfwd_mulVec]
    change b_v.equivFun.symm (b_v.equivFun _) = _
    rw [LinearEquiv.symm_apply_apply, Matrix.one_mulVec]
  have hAL_col : ∀ q : κ, (P_inv * A * P_fwd) *ᵥ Pi.single q 1 = P_inv *ᵥ (A *ᵥ v q) := fun q ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPfwd_single]
  have hL : IsInLuenbergerForm μ (P_inv * A * P_fwd) (P_inv * B) := by
    refine ⟨fun i ↦ (hμ_bounds i).1, ?_, ?_, ?_, ?_⟩
    · intro p q hq_pos; have hq_lt := q.2.isLt
      let p_prev : κ := ⟨q.1, ⟨(q.2 : ℕ) - 1, by omega⟩⟩
      have hAvq : A *ᵥ v q = v p_prev := by
        dsimp only [v, p_prev]; rw [Matrix.mulVec_mulVec, ← pow_succ',
          show μ q.1 - 1 - (q.2 : ℕ) + 1 = μ q.1 - 1 - ((q.2 : ℕ) - 1) by omega]
      rw [show (P_inv * A * P_fwd) p q = ((P_inv * A * P_fwd) *ᵥ Pi.single q 1) p by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply], hAL_col, hAvq, hPinv_v, Pi.single_apply]
      by_cases hp : p = p_prev
      · subst hp; simp [p_prev, show (q.2 : ℕ) - 1 + 1 = (q.2 : ℕ) by omega]
      · have hnot : ¬(p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ)) := by
          rintro ⟨hpq1, hpq2⟩; apply hp; rcases p with ⟨pi, pj⟩
          dsimp only [p_prev] at hpq1 hpq2 hp; subst hpq1
          exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
        simp [hp, hnot]
    · intro p q hq0 hne
      have hAvq : A *ᵥ v q = (A ^ (μ q.1)) *ᵥ u q.1 := by
        dsimp only [v]; rw [hq0, Nat.sub_zero, Matrix.mulVec_mulVec, ← pow_succ',
          Nat.sub_add_cancel (hμ_bounds q.1).1]
      have hmem_R : A *ᵥ v q ∈ Matrix.reachableSubmoduleUpTo A B (μ q.1) :=
        hAvq.symm ▸ (hu_mem q.1).2.2
      rw [hR_eq_S (μ q.1)] at hmem_R
      have hmem_b : A *ᵥ v q ∈ Submodule.span ℝ
          { x : n → ℝ | ∃ p' : κ, μ p'.1 - 1 - (p'.2 : ℕ) < μ q.1 ∧ x = b_v p' } := by
        refine Submodule.span_mono ?_ hmem_R; rintro _ ⟨i, j, hj, rfl⟩
        have hjμ : j < μ i := lt_of_lt_of_le hj (min_le_right _ _)
        have hjq : j < μ q.1 := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨⟨i, ⟨μ i - 1 - j, by omega⟩⟩, by dsimp only; omega, ?_⟩
        rw [hb_v_apply]; dsimp only [v]; rw [show μ i - 1 - (μ i - 1 - j) = j by omega]
      by_contra hnot_lt; apply hne
      have hcoord_zero : b_v.repr (A *ᵥ v q) p = 0 := by
        refine Submodule.span_induction (p := fun x _ ↦ b_v.repr x p = 0)
          (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun c _ _ h1 ↦ by simp [h1]) hmem_b
        rcases hx with ⟨p', hp'_lt, rfl⟩; rw [b_v.repr_self, Finsupp.single_apply]
        simp [show p' ≠ p from fun h ↦ hnot_lt (h ▸ hp'_lt)]
      rw [show (P_inv * A * P_fwd) p q = ((P_inv * A * P_fwd) *ᵥ Pi.single q 1) p by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply], hAL_col, hPinv_mulVec, hcoord_zero]
    · intro p col hp_lt
      have hb_mem : B *ᵥ Pi.single col 1 ∈ Submodule.span ℝ (Set.range u) :=
        hspan_u.symm ▸ ⟨Pi.single col 1, rfl⟩
      have hcoord0 : b_v.repr (B *ᵥ Pi.single col 1) p = 0 := by
        refine Submodule.span_induction (p := fun x _ ↦ b_v.repr x p = 0)
          (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun c _ _ h1 ↦ by simp [h1]) hb_mem
        rcases hx with ⟨i, rfl⟩
        let p_bot : κ := ⟨i, ⟨μ i - 1, Nat.sub_lt (hμ_bounds i).1 Nat.one_pos⟩⟩
        have hui : u i = b_v p_bot := by
          rw [hb_v_apply]; dsimp only [v, p_bot]; rw [Nat.sub_self, pow_zero, Matrix.one_mulVec]
        have hp_ne : p_bot ≠ p := by rintro rfl; dsimp only [p_bot] at hp_lt; omega
        rw [hui, b_v.repr_self, Finsupp.single_apply]; simp [hp_ne]
      rw [show (P_inv * B) p col = ((P_inv * B) *ᵥ Pi.single col 1) p by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply],
        ← Matrix.mulVec_mulVec, hPinv_mulVec, hcoord0]
    · rw [Matrix.mulVecLin_mul, LinearMap.range_comp, ← hspan_u, Submodule.map_span,
        ← Set.range_comp]
      congr 1; ext y; simp only [Set.mem_range, Function.comp_apply, Matrix.mulVecLin_apply]
      refine exists_congr fun i ↦ ?_
      let p_bot : κ := ⟨i, ⟨μ i - 1, Nat.sub_lt (hμ_bounds i).1 Nat.one_pos⟩⟩
      have hui : u i = v p_bot := by
        dsimp only [v, p_bot]; rw [Nat.sub_self, pow_zero, Matrix.one_mulVec]
      rw [hui, hPinv_v]
  let hne_univ := @Finset.univ_nonempty (Fin r) _ hFin
  have hsup_eq : Finset.univ.sup' hne_univ μ = μ_c := by
    refine le_antisymm (Finset.sup'_le hne_univ μ fun i _ ↦ (hμ_bounds i).2) ?_
    let M := Finset.univ.sup' hne_univ μ
    have hRM : Matrix.reachableSubmoduleUpTo A B M = Matrix.reachableSubmodule A B := by
      rw [hR_eq_S M, show
        { x : n → ℝ | ∃ (i : Fin r) (j : ℕ), j < min M (μ i) ∧ x = (A ^ j) *ᵥ u i } =
        { x : n → ℝ | ∃ (i : Fin r) (j : ℕ), j < min μ_c (μ i) ∧ x = (A ^ j) *ᵥ u i } from by
        ext x; refine exists_congr fun i ↦ exists_congr fun j ↦ ?_
        rw [min_eq_right (Finset.le_sup' μ (Finset.mem_univ i)), min_eq_right (hμ_bounds i).2],
        ← hR_eq_S μ_c, reachableSubmoduleUpTo_controllabilityIndex]
    exact controllabilityIndex_le_of_eq hRM
  exact ⟨r, hFin, μ, P_inv, P_fwd, e, hr_eq, hP_inv_fwd, hP_fwd_inv, hL, hsup_eq⟩

/-- Square-matrix companion to `exists_isInLuenbergerForm_of_isControllable`: for every
controllable pair `(A, B)` on a nonempty state index type `n`, there exist `T : Matrix n n ℝ`
(`IsUnit T.det`) and `e : (Σ i : Fin r, Fin (μ i)) ≃ n` reindexing `(T * A * T⁻¹, T * B)` into
Luenberger canonical form with maximal block size `controllabilityIndex A B`. -/
theorem exists_square_luenberger_similarity_of_isControllable [Nonempty n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : Matrix.IsControllable A B) :
    ∃ (r : ℕ) (hFin : Nonempty (Fin r)) (μ : Fin r → ℕ)
      (T : Matrix n n ℝ) (e : (Σ i : Fin r, Fin (μ i)) ≃ n),
      IsUnit T.det ∧
      IsInLuenbergerForm μ ((T * A * T⁻¹).submatrix e e) ((T * B).submatrix e id) ∧
      Finset.univ.sup' (@Finset.univ_nonempty (Fin r) _ hFin) μ = controllabilityIndex A B := by
  obtain ⟨r, hFin, μ, P_inv, P_fwd, e, _, hP1, _, hL, hsup⟩ :=
    exists_isInLuenbergerForm_of_isControllable hAB
  let T : Matrix n n ℝ := P_inv.submatrix e.symm id
  let T_inv : Matrix n n ℝ := P_fwd.submatrix id e.symm
  have hTTinv : T * T_inv = 1 := by
    ext i j; have h := congrFun (congrFun hP1 (e.symm i)) (e.symm j)
    by_cases hij : i = j
    · subst hij; simpa [T, T_inv, Matrix.mul_apply] using h
    · simpa [T, T_inv, Matrix.mul_apply, Matrix.one_apply, hij,
        show e.symm i ≠ e.symm j from fun heq ↦ hij (e.symm.injective heq)] using h
  have hTdet : IsUnit T.det := by
    have hd := congrArg Matrix.det hTTinv; rw [Matrix.det_mul, Matrix.det_one] at hd
    exact IsUnit.of_mul_eq_one T_inv.det hd
  have hTA : (T * A * T⁻¹).submatrix e e = P_inv * A * P_fwd := by
    rw [Matrix.inv_eq_right_inv hTTinv]; ext p q; simp [T, T_inv, Matrix.mul_apply]
  have hTB : (T * B).submatrix e id = P_inv * B := by ext p col; simp [T, Matrix.mul_apply]
  rw [← hTA, ← hTB] at hL; exact ⟨r, hFin, μ, T, e, hTdet, hL, hsup⟩

end KrylovConstruction

/-! ### 4. State-Transformation Spectral Invariance and High-Gain Congruence Positivity -/

section TransformationAndCongruence

section TwoSidedSimilarity

variable {κ n m : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]

/-- If `U : Matrix κ n ℝ` and `V : Matrix n κ ℝ` satisfy `U * V = 1` and `V * U = 1`, then
`Fintype.card κ = Fintype.card n`. -/
theorem card_eq_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) : Fintype.card κ = Fintype.card n := by
  have htr : (U * V).trace = (V * U).trace := Matrix.trace_mul_comm U V
  rw [hUV, hVU, Matrix.trace_one, Matrix.trace_one] at htr; exact_mod_cast htr

/-- Algebra isomorphism `Matrix n n ℝ ≃ₐ[ℝ] Matrix κ κ ℝ` sending `M` to `U * M * V` for two-sided
inverse rectangular matrices `U * V = 1`, `V * U = 1`. -/
def conjAlgEquivOfMulEqOne {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) : Matrix n n ℝ ≃ₐ[ℝ] Matrix κ κ ℝ where
  toFun M := U * M * V
  invFun N := V * N * U
  left_inv M := by
    dsimp only; rw [Matrix.mul_assoc U M V, ← Matrix.mul_assoc V U (M * V), hVU, Matrix.one_mul,
      Matrix.mul_assoc, hVU, Matrix.mul_one]
  right_inv N := by
    dsimp only; rw [Matrix.mul_assoc V N U, ← Matrix.mul_assoc U V (N * U), hUV, Matrix.one_mul,
      Matrix.mul_assoc, hUV, Matrix.mul_one]
  map_mul' M₁ M₂ := by
    rw [show U * (M₁ * M₂) * V = (U * M₁) * (V * U) * (M₂ * V) by simp [Matrix.mul_assoc, hVU]]
    simp [Matrix.mul_assoc]
  map_add' M₁ M₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hUV]

/-- Definitional expansion of `Papers.«arxiv-2609.07281».conjAlgEquivOfMulEqOne`. -/
theorem conjAlgEquivOfMulEqOne_def {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    conjAlgEquivOfMulEqOne hUV hVU M = U * M * V := rfl

@[simp, grind =]
theorem conjAlgEquivOfMulEqOne_apply {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    conjAlgEquivOfMulEqOne hUV hVU M = U * M * V := rfl

@[simp, grind =]
theorem conjAlgEquivOfMulEqOne_symm_apply {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (N : Matrix κ κ ℝ) :
    (conjAlgEquivOfMulEqOne hUV hVU).symm N = V * N * U := rfl

/-- Real spectrum invariance under two-sided rectangular similarity `U * M * V`. -/
theorem spectrum_mul_mul_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    spectrum ℝ (U * M * V) = spectrum ℝ M :=
  AlgEquiv.spectrum_eq (conjAlgEquivOfMulEqOne hUV hVU) M

/-- `lambdaMax` invariance under two-sided rectangular similarity `U * M * V`. -/
theorem lambdaMax_mul_mul_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    lambdaMax (U * M * V) = lambdaMax M := by
  rw [lambdaMax_def, lambdaMax_def, spectrum_mul_mul_of_mul_eq_one hUV hVU M]

/-- Characteristic polynomial invariance under two-sided rectangular similarity `U * M * V`. -/
theorem charpoly_mul_mul_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    (U * M * V).charpoly = M.charpoly := by
  let e : κ ≃ n := Fintype.equivOfCardEq (card_eq_of_mul_eq_one hUV hVU)
  let S : Matrix n n ℝ := U.submatrix e.symm id; let S_inv : Matrix n n ℝ := V.submatrix id e.symm
  have hSS : S_inv * S = 1 := by
    ext i j; rw [Matrix.mul_apply]
    have hsum : (∑ k : n, V i (e.symm k) * U (e.symm k) j) = ∑ p : κ, V i p * U p j :=
      Equiv.sum_comp e.symm fun p ↦ V i p * U p j
    simpa [S, S_inv, hsum, Matrix.mul_apply] using congrFun (congrFun hVU i) j
  have hre : Matrix.reindex e e (U * M * V) = S * M * S_inv := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, S, S_inv, id_eq]
  rw [← Matrix.charpoly_reindex e (U * M * V), hre, Matrix.charpoly_mul_comm (S * M) S_inv,
    ← Matrix.mul_assoc, hSS, Matrix.one_mul]

/-- Complex eigenvalue multiset invariance under two-sided rectangular similarity `U * M * V`. -/
theorem eigenvalueMultiset_mul_mul_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix n n ℝ) :
    eigenvalueMultiset (U * M * V) = eigenvalueMultiset M := by
  rw [eigenvalueMultiset_def, eigenvalueMultiset_def, Matrix.charpoly_map,
    charpoly_mul_mul_of_mul_eq_one hUV hVU M, ← Matrix.charpoly_map]

/-- Kalman controllability invariance under `(U * A * V, U * B)`. -/
theorem isControllable_mul_mul_of_mul_eq_one [Fintype m] {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix.IsControllable (U * A * V) (U * B) ↔ Matrix.IsControllable A B := by
  have hpow : ∀ k : ℕ, (U * A * V) ^ k = U * A ^ k * V := fun k ↦ by
    induction k with
    | zero => simp [hUV]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, show (U * A ^ k * V) * (U * A * V) =
        U * A ^ k * (V * U) * A * V by simp [Matrix.mul_assoc]]
      simp [hVU, Matrix.mul_assoc]
  have hreach : Matrix.reachableSubmodule (U * A * V) (U * B) =
      Submodule.map U.mulVecLin (Matrix.reachableSubmodule A B) := by
    rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine iSup_congr fun k ↦ ?_
    have hmul : (U * A * V) ^ k * (U * B) = U * (A ^ k * B) := by
      rw [hpow k, show (U * A ^ k * V) * (U * B) = U * A ^ k * (V * U) * B by
        simp [Matrix.mul_assoc]]
      simp [hVU, Matrix.mul_assoc]
    rw [hmul, Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff, hreach]
  refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · rw [Submodule.eq_top_iff'] at htop ⊢; intro x
    obtain ⟨y, hy, hyx⟩ := htop (U *ᵥ x); change U *ᵥ y = U *ᵥ x at hyx
    have hxy : y = x := by
      rw [← Matrix.one_mulVec y, ← hVU, ← Matrix.mulVec_mulVec, hyx, Matrix.mulVec_mulVec, hVU,
        Matrix.one_mulVec]
    exact hxy ▸ hy
  · rw [htop, Submodule.eq_top_iff']; intro z
    exact ⟨V *ᵥ z, trivial,
      by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]⟩

/-- `IsControllableClosedLHP` invariance under two-sided rectangular state transformation. -/
theorem isControllableClosedLHP_mul_mul_of_mul_eq_one [Fintype m]
    {U : Matrix κ n ℝ} {V : Matrix n κ ℝ} (hUV : U * V = 1) (hVU : V * U = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsControllableClosedLHP (U * A * V) (U * B) ↔ IsControllableClosedLHP A B := by
  rw [isControllableClosedLHP_iff, isControllableClosedLHP_iff,
    isControllable_mul_mul_of_mul_eq_one hUV hVU A B,
    eigenvalueMultiset_mul_mul_of_mul_eq_one hUV hVU A]

/-- Nonsingular inverse of `Vᵀ * M * V` when `U * V = 1`, `V * U = 1`, and `IsUnit M.det`. -/
theorem inv_transpose_mul_mul_of_mul_eq_one {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsUnit (Vᵀ * M * V).det ∧ (Vᵀ * M * V)⁻¹ = U * M⁻¹ * Uᵀ := by
  have hmul : (Vᵀ * M * V) * (U * M⁻¹ * Uᵀ) = 1 := by
    rw [show (Vᵀ * M * V) * (U * M⁻¹ * Uᵀ) = Vᵀ * M * (V * U) * M⁻¹ * Uᵀ by
      simp [Matrix.mul_assoc], hVU, Matrix.mul_one, Matrix.mul_assoc Vᵀ M M⁻¹,
      Matrix.mul_nonsing_inv M hM, Matrix.mul_one, ← Matrix.transpose_mul, hUV,
      Matrix.transpose_one]
  have hdet : IsUnit (Vᵀ * M * V).det := by
    have hd := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hd
    exact IsUnit.of_mul_eq_one (U * M⁻¹ * Uᵀ).det hd
  exact ⟨hdet, Matrix.inv_eq_right_inv hmul⟩

/-- Congruence invariance of `lambdaMax ((Y + X) * (Y - X)⁻¹)` under `X_L = Vᵀ * X * V`,
`Y_L = Vᵀ * Y * V` when `U * V = 1`, `V * U = 1`, and `IsUnit (Y - X).det`. -/
theorem lambdaMax_add_mul_sub_inv_congruence {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) {X Y : Matrix n n ℝ} (hYX : IsUnit (Y - X).det) :
    lambdaMax ((Vᵀ * Y * V + Vᵀ * X * V) * (Vᵀ * Y * V - Vᵀ * X * V)⁻¹) =
      lambdaMax ((Y + X) * (Y - X)⁻¹) := by
  have hadd : Vᵀ * Y * V + Vᵀ * X * V = Vᵀ * (Y + X) * V := by simp [Matrix.mul_add, Matrix.add_mul]
  have hsub : Vᵀ * Y * V - Vᵀ * X * V = Vᵀ * (Y - X) * V := by simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hadd, hsub, (inv_transpose_mul_mul_of_mul_eq_one hUV hVU hYX).2]
  have hprod : (Vᵀ * (Y + X) * V) * (U * (Y - X)⁻¹ * Uᵀ) = Vᵀ * ((Y + X) * (Y - X)⁻¹) * Uᵀ := by
    rw [show (Vᵀ * (Y + X) * V) * (U * (Y - X)⁻¹ * Uᵀ) =
      Vᵀ * (Y + X) * (V * U) * (Y - X)⁻¹ * Uᵀ by simp [Matrix.mul_assoc]]
    simp [hVU, Matrix.mul_assoc]
  have hVtUt : Vᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hUtVt : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  rw [hprod, lambdaMax_mul_mul_of_mul_eq_one hVtUt hUtVt]

end TwoSidedSimilarity

/-- Congruence `Vᵀ * M * V` preserves positive definiteness when `U * V = 1`. -/
theorem posDef_transpose_mul_mul_of_mul_eq_one {κ n : Type*} [Finite κ] [DecidableEq κ] [Fintype n]
    {U : Matrix κ n ℝ} {V : Matrix n κ ℝ} (hUV : U * V = 1) {M : Matrix n n ℝ} (hM : M.PosDef) :
    (Vᵀ * M * V).PosDef := by
  have := Fintype.ofFinite κ
  have hinj : Function.Injective V.mulVec := fun x y hxy ↦ by
    rw [← Matrix.one_mulVec x, ← hUV, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec, hUV,
      Matrix.one_mulVec]
  simpa using hM.conjTranspose_mul_mul_same hinj

/-- Nonnegative scalar homogeneity `lambdaMax (c • M) = c * lambdaMax M` for symmetric `M`. -/
theorem lambdaMax_smul_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    lambdaMax (c • M) = c * lambdaMax M := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, zero_mul]
    have h0 : IsGreatest (spectrum ℝ (0 : Matrix n n ℝ)) 0 := by
      rw [spectrum.zero_eq]
      exact ⟨Set.mem_singleton 0, fun _ hx ↦ le_of_eq (Set.mem_singleton_iff.mp hx)⟩
    rw [lambdaMax_def, h0.csSup_eq]
  · obtain ⟨hmem, hub⟩ := isGreatest_lambdaMax_of_isSymm hM
    let u : ℝˣ := Units.mk0 c hc_pos.ne'
    have hspec : spectrum ℝ (c • M) = (fun x ↦ c * x) '' spectrum ℝ M := by
      change spectrum ℝ ((u : ℝ) • M) = _; rw [← Units.smul_def, spectrum.unit_smul_eq_smul]
      ext z; simp only [Set.mem_smul_set, Set.mem_image, u, Units.smul_def, smul_eq_mul]; rfl
    rw [lambdaMax_def]; apply IsGreatest.csSup_eq; rw [hspec]
    refine ⟨⟨lambdaMax M, hmem, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hub hx) hc

/-- Positive semidefiniteness of `Uᵀ * (E * P_inf * E) * U` for `E.IsSymm` and `P_inf.PosDef`. -/
theorem posSemidef_mul_congruence_of_posDef {κ n : Type*} [Fintype κ] [Finite n]
    (U : Matrix κ n ℝ) {E P_inf : Matrix κ κ ℝ} (hEsymm : E.IsSymm) (hP : P_inf.PosDef) :
    (Uᵀ * (E * P_inf * E) * U).PosSemidef := by
  have := Fintype.ofFinite n
  have hmid : (E * P_inf * E).PosSemidef := by
    have h1 := hP.posSemidef.conjTranspose_mul_mul_same E
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hEsymm.eq] at h1
  simpa using hmid.conjTranspose_mul_mul_same U

/-- **Congruence Positivity of `lambdaMax`** (rectangular two-sided inverse form): if `U * V = 1`,
`E` is symmetric and nonzero, and `P_inf` is positive definite, then
`0 < lambdaMax (Uᵀ * (E * P_inf * E) * U)`. -/
theorem pos_lambdaMax_mul_congruence_of_posDef {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] [Nonempty n] {U : Matrix κ n ℝ} {V : Matrix n κ ℝ}
    (hUV : U * V = 1) {E P_inf : Matrix κ κ ℝ} (hEsymm : E.IsSymm) (hEne : E ≠ 0)
    (hP : P_inf.PosDef) : 0 < lambdaMax (Uᵀ * (E * P_inf * E) * U) := by
  let Q : Matrix n n ℝ := Uᵀ * (E * P_inf * E) * U
  have hQ_symm : Q.IsSymm := (posSemidef_mul_congruence_of_posDef U hEsymm hP).isHermitian.isSymm
  have hex_col : ∃ q : κ, E *ᵥ Pi.single q (1 : ℝ) ≠ 0 := by
    by_contra h_all; push Not at h_all; apply hEne
    ext i q; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h_all q) i
  obtain ⟨q₀, hq₀⟩ := hex_col
  let y : κ → ℝ := E *ᵥ Pi.single q₀ (1 : ℝ)
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (V *ᵥ Pi.single q₀ (1 : ℝ))
  have hUx : U *ᵥ x.ofLp = Pi.single q₀ (1 : ℝ) := by
    change U *ᵥ (V *ᵥ Pi.single q₀ (1 : ℝ)) = Pi.single q₀ (1 : ℝ)
    rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  have hquad_eq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = star y ⬝ᵥ (P_inf *ᵥ y) := by
    have hQx : Q *ᵥ x.ofLp = Uᵀ *ᵥ (E *ᵥ (P_inf *ᵥ y)) := by
      dsimp only [Q, y]; rw [← Matrix.mulVec_mulVec, hUx, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hQx, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hUx, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hEsymm.eq, star_trivial]
  have hquad_pos : 0 < x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := hquad_eq.symm ▸ hP.dotProduct_mulVec_pos hq₀
  have hprod_pos := lt_of_lt_of_le hquad_pos (quadForm_le_lambdaMax_mul_norm_sq hQ_symm x)
  have hx_ne : x ≠ 0 := by
    intro hx0; have h0 : U *ᵥ x.ofLp = 0 := by simp [hx0]
    rw [hUx] at h0; exact one_ne_zero (by simpa using congrFun h0 q₀ : (1 : ℝ) = 0)
  exact pos_of_mul_pos_left hprod_pos (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)).le

private lemma posSemidef_congruence_of_posDef {n : Type*} [Fintype n]
    (T : Matrix n n ℝ) {E P_inf : Matrix n n ℝ} (hEsymm : E.IsSymm) (hP : P_inf.PosDef) :
    (Tᵀ * E * P_inf * E * T).PosSemidef := by
  simpa only [Matrix.mul_assoc] using posSemidef_mul_congruence_of_posDef T hEsymm hP

/-- **Congruence Positivity of `lambdaMax`** (square nonsingular form): if `IsUnit T.det`, `E` is
symmetric and nonzero, and `P_inf` is positive definite on a nonempty index type `n`, then
`0 < lambdaMax (Tᵀ * E * P_inf * E * T)`. -/
theorem pos_lambdaMax_congruence_of_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {T E P_inf : Matrix n n ℝ} (hT : IsUnit T.det) (hEsymm : E.IsSymm) (hEne : E ≠ 0)
    (hP : P_inf.PosDef) : 0 < lambdaMax (Tᵀ * E * P_inf * E * T) := by
  simpa only [Matrix.mul_assoc] using
    pos_lambdaMax_mul_congruence_of_posDef (Matrix.mul_nonsing_inv T hT) hEsymm hEne hP

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_mul {α β δ : Type*} [Fintype β] {l : Filter ℝ}
    {M : ℝ → Matrix α β ℝ} {N : ℝ → Matrix β δ ℝ} {M₀ : Matrix α β ℝ} {N₀ : Matrix β δ ℝ}
    (hM : Filter.Tendsto M l (nhds M₀)) (hN : Filter.Tendsto N l (nhds N₀)) :
    Filter.Tendsto (fun γ ↦ M γ * N γ) l (nhds (M₀ * N₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_sum_finset _ fun j _ ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN j) k)

/-- **High-Gain `lambdaMax` Scaling Limit**: if `(U, V)` is a two-sided invertible transformation
between `n` and `Σ i : ι, Fin (μ i)` (`∃ i, 1 ≤ μ i`), `P γ` is eventually symmetric, and
`γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * (Vᵀ * P γ * V) * (luenbergerScale μ γ)⁻¹) → P_inf` with
`P_inf.PosDef`, then `lambdaMax (P γ) / γ ^ (2 * μ_max - 1)` converges as `γ → ∞` to the strictly
positive constant `lambdaMax (Uᵀ * (luenbergerTopProj μ * P_inf * luenbergerTopProj μ) * U)`. -/
theorem tendsto_lambdaMax_div_pow_atTop_of_luenbergerScale {ι n : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {μ : ι → ℕ} {U : Matrix (Σ i : ι, Fin (μ i)) n ℝ} {V : Matrix n (Σ i : ι, Fin (μ i)) ℝ}
    (hUV : U * V = 1) (hVU : V * U = 1) (hμ : ∃ i : ι, 1 ≤ μ i) {P : ℝ → Matrix n n ℝ}
    {P_inf : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ} (hP : P_inf.PosDef)
    (hPsymm : ∀ᶠ γ : ℝ in Filter.atTop, (P γ).IsSymm)
    (hlim : Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * (Vᵀ * P γ * V) * (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds P_inf)) :
    let μ_max := Finset.univ.sup' Finset.univ_nonempty μ
    let c₁ := lambdaMax (Uᵀ * (luenbergerTopProj μ * P_inf * luenbergerTopProj μ) * U)
    0 < c₁ ∧
      Filter.Tendsto (fun γ : ℝ ↦ lambdaMax (P γ) / γ ^ (2 * μ_max - 1))
        Filter.atTop (nhds c₁) := by
  dsimp only
  let μ_max := Finset.univ.sup' Finset.univ_nonempty μ
  let E := luenbergerTopProj μ; let Q_inf : Matrix n n ℝ := Uᵀ * (E * P_inf * E) * U
  refine ⟨pos_lambdaMax_mul_congruence_of_posDef hUV (isSymm_luenbergerTopProj μ)
    (luenbergerTopProj_ne_zero hμ) hP, ?_⟩
  have hμmax_pos : 1 ≤ μ_max := by
    obtain ⟨i, hi⟩ := hμ; exact hi.trans (Finset.le_sup' μ (Finset.mem_univ i))
  have hL_lim := tendsto_luenbergerScale_div_sup_atTop μ
  have hmid_lim := tendsto_matrix_mul (tendsto_matrix_mul hL_lim hlim) hL_lim
  have hQ_lim : Filter.Tendsto
      (fun γ : ℝ ↦ ((γ ^ (2 * μ_max - 1))⁻¹) • P γ) Filter.atTop (nhds Q_inf) := by
    refine (tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := Uᵀ)) hmid_lim)
      (tendsto_const_nhds (x := U))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hLinv := luenbergerScale_mul_inv μ hγ.ne'
    have hinvL := inv_mul_luenbergerScale μ hγ.ne'
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : luenbergerScale μ γ * ((luenbergerScale μ γ)⁻¹ * (Vᵀ * P γ * V) *
        (luenbergerScale μ γ)⁻¹) * luenbergerScale μ γ = Vᵀ * P γ * V := by
      rw [show luenbergerScale μ γ * ((luenbergerScale μ γ)⁻¹ * (Vᵀ * P γ * V) *
          (luenbergerScale μ γ)⁻¹) * luenbergerScale μ γ =
        (luenbergerScale μ γ * (luenbergerScale μ γ)⁻¹) * (Vᵀ * P γ * V) *
          ((luenbergerScale μ γ)⁻¹ * luenbergerScale μ γ) by simp [Matrix.mul_assoc],
        hLinv, hinvL, Matrix.one_mul, Matrix.mul_one]
    have hmat : Uᵀ * (Vᵀ * P γ * V) * U = P γ := by
      rw [show Uᵀ * (Vᵀ * P γ * V) * U = (V * U)ᵀ * P γ * (V * U) by
        rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc],
        hVU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hpow : (γ ^ (μ_max - 1))⁻¹ * (γ⁻¹ * (γ ^ (μ_max - 1))⁻¹) = (γ ^ (2 * μ_max - 1))⁻¹ := by
      rw [← mul_assoc, ← mul_inv, ← mul_inv, ← pow_succ, ← pow_add,
        show μ_max - 1 + 1 + (μ_max - 1) = 2 * μ_max - 1 by omega]
    rw [h1, hmat]; exact congrArg (· • P γ) hpow
  have hQ_symm : Q_inf.IsSymm :=
    (posSemidef_mul_congruence_of_posDef U (isSymm_luenbergerTopProj μ) hP).isHermitian.isSymm
  have hdiff_zero : Filter.Tendsto
      (fun γ : ℝ ↦ (lambdaMax (P γ) / γ ^ (2 * μ_max - 1)) - lambdaMax Q_inf)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hQ_lim)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hPsymm] with γ hγ hPs
    have hc_nonneg : 0 ≤ (γ ^ (2 * μ_max - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hγ.le _)
    have hsmul_symm : (((γ ^ (2 * μ_max - 1))⁻¹) • P γ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, hPs.eq]
    rw [div_eq_inv_mul, ← lambdaMax_smul_of_nonneg hPs hc_nonneg, Real.norm_eq_abs]
    exact abs_lambdaMax_sub_le_norm hsmul_symm hQ_symm
  simpa using hdiff_zero.add_const (lambdaMax Q_inf)

end TransformationAndCongruence

/-! ### 5. Concrete Multi-Block MIMO Luenberger Witness (`μ = ![2, 1]`) -/

section ConcreteWitness

/-- Explicit coupled two-block (`3 × 3` state, `2` inputs) system in Luenberger canonical form with
unequal block controllability indices `μ 0 = 2` and `μ 1 = 1` (`controllabilityIndex = 2`). -/
theorem exists_unequal_block_isInLuenbergerForm_witness :
    let μ : Fin 2 → ℕ := ![2, 1]
    ∃ (A_L : Matrix (Σ i : Fin 2, Fin (μ i)) (Σ i : Fin 2, Fin (μ i)) ℝ)
      (B_L : Matrix (Σ i : Fin 2, Fin (μ i)) (Fin 2) ℝ),
      IsInLuenbergerForm μ A_L B_L ∧
      Matrix.IsControllable A_L B_L ∧
      Finset.univ.sup' Finset.univ_nonempty μ = 2 := by
  dsimp only; let μ : Fin 2 → ℕ := ![2, 1]
  let p₀ : Σ i : Fin 2, Fin (μ i) := ⟨0, ⟨1, by decide⟩⟩
  let p₁ : Σ i : Fin 2, Fin (μ i) := ⟨1, ⟨0, by decide⟩⟩
  let A_L : Matrix (Σ i : Fin 2, Fin (μ i)) (Σ i : Fin 2, Fin (μ i)) ℝ :=
    Matrix.of fun p q ↦
      if 0 < (q.2 : ℕ) then if p.1 = q.1 ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ) then 1 else 0
      else if p = p₀ ∧ q = p₁ then 1 else 0
  let B_L : Matrix (Σ i : Fin 2, Fin (μ i)) (Fin 2) ℝ :=
    Matrix.of fun p col ↦ if col = 0 ∧ p = p₀ then 1 else if col = 1 ∧ p = p₁ then 1 else 0
  have hμ : ∀ i : Fin 2, 1 ≤ μ i := fun i ↦ by fin_cases i <;> decide
  have hL : IsInLuenbergerForm μ A_L B_L := by
    refine ⟨hμ, fun p q hq ↦ by simp [A_L, hq], ?_, ?_, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
    · intro p q hq0 hne
      simp only [A_L, Matrix.of_apply, show ¬(0 < (q.2 : ℕ)) by omega, ↓reduceIte] at hne
      by_cases hpair : p = p₀ ∧ q = p₁
      · rcases hpair with ⟨rfl, rfl⟩; decide
      · simp [hpair] at hne
    · intro p col hp_lt; fin_cases col
      · simp [B_L, show p ≠ p₀ by rintro rfl; dsimp [p₀, μ] at hp_lt; omega]
      · simp [B_L, show p ≠ p₁ by rintro rfl; dsimp [p₁, μ] at hp_lt; omega]
    · rintro y ⟨u, rfl⟩
      have hy : B_L *ᵥ u =
          u 0 • Pi.single (⟨0, ⟨μ 0 - 1, Nat.sub_lt (hμ 0) Nat.one_pos⟩⟩ : Σ j, Fin (μ j)) 1 +
          u 1 • Pi.single (⟨1, ⟨μ 1 - 1, Nat.sub_lt (hμ 1) Nat.one_pos⟩⟩ : Σ j, Fin (μ j)) 1 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [B_L, p₀, p₁, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      rw [Matrix.mulVecLin_apply, hy]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩; fin_cases i <;>
        [refine ⟨Pi.single 0 1, ?_⟩; refine ⟨Pi.single 1 1, ?_⟩] <;>
        (ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;>
          simp [B_L, p₀, p₁, μ, Matrix.mulVec, dotProduct, Pi.single_apply])
  exact ⟨A_L, B_L, hL, hL.isControllable, by decide⟩

end ConcreteWitness

end Papers.arxiv_2609_07281
