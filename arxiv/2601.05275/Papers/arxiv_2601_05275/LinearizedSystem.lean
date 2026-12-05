module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier A. Almonacid, Nilima Nigam, James M.
   Wakeling, "On the dynamical stability of skeletal muscle", arXiv:2601.05275 (v1),
   https://arxiv.org/abs/2601.05275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2601_05275.MultiBodyModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order State-Space System and Linearization of the Multi-Body Hill Model

Formalizes the first-order state-space formulation, exact ODE equivalence, second-difference
operator `D₀`, and Fréchet derivatives from Appendix A (,
`stability-paper.tex:517–602`) of Almonacid, Nigam, and Wakeling (`arXiv:2601.05275v1`):

- **First-order system and ODE equivalence**: `MuscleState`, `firstOrderRhs`, `quasiStaticRhs`,
  `IsFirstOrderHillSolution`, and `isFirstOrderHillSolution_iff_isIsometricHillSolution`
  establishing exact equivalence between the momentum-scaled first-order system `(A.1)`–`(A.3)`
  and the second-order system `(2.5)`.
- **Second-difference matrix `D₀`**: `secondDiffMatrix`,
  `secondDiffMatrix_eq_neg_poissonTridiag`, `secondDiffMatrix_apply`,
  `secondDiffMatrix_mulVec_apply`, and `segmentStretch_sub_segmentStretch_eq_mulVec` (`(A.8)`).
- **Off-equilibrium and equilibrium Jacobians**: `spatialForceJacobian`, `quasiStaticJacobian`,
  `equilibriumJacobian`, `equilibriumStiffness`, `hasFDerivAt_quasiStaticRhs`, and
  `hasFDerivAt_quasiStaticRhs_zero` (equations `(A.5)`–`(A.7)`).
- **Full damped equilibrium Jacobian**: `fullEquilibriumJacobian`,
  `hasFDerivAt_firstOrderRhs_zero_general`, and `hasFDerivAt_firstOrderRhs_zero`.

## Source correspondence

Corresponds to `stability-paper.tex`, Appendix A,
equations `(A.1)`–`(A.8)`.

## Formalization notes

Equation `(A.6)` (`stability-paper.tex:570–578`) lists the superdiagonal entry `(i, i + 1)` of
`∂F/∂u` with `λ_i` instead of `λ_{i+1}` and omits the symmetric subdiagonal entry `(i, i - 1)`
with `λ_i`; `spatialForceJacobian` and `hasFDerivAt_quasiStaticRhs` state and prove the exact
tridiagonal Jacobian, which coincides with equation `(A.7)` at uniform equilibrium `u = 0`.
-/

public section

namespace Papers.arxiv_2601_05275

/-! ### 1. First-Order State-Space System and ODE Equivalence -/

/-- State space `ℝ^{N - 1} ⊕ ℝ^{N - 1}` of interior displacements `u` and momentum-scaled
velocity variables `v = mᵢ u̇`. -/
abbrev MuscleState (N : ℕ) :=
  Fin (N - 1) ⊕ Fin (N - 1) → ℝ

/-- First-order ODE right-hand side on `MuscleState p.numSegments` with `u̇ = ((N - 1) / m) v`
and `v̇ = F(u, ((N - 1) / m) v)`. -/
noncomputable def firstOrderRhs (p : HillMuscleParams) (x : MuscleState p.numSegments) :
    MuscleState p.numSegments
  | Sum.inl i => ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr i)
  | Sum.inr i =>
      let vel : Fin (p.numSegments - 1) → ℝ :=
        fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j)
      hillForce p
          (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1 + 1, by omega⟩)
          (segmentStrainRate p vel ⟨i.1 + 1, by omega⟩) -
        hillForce p
          (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1, by omega⟩)
          (segmentStrainRate p vel ⟨i.1, by omega⟩)

@[simp]
theorem firstOrderRhs_inl (p : HillMuscleParams) (x : MuscleState p.numSegments)
    (i : Fin (p.numSegments - 1)) :
    firstOrderRhs p x (Sum.inl i) =
      ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr i) := by rfl

@[simp]
theorem firstOrderRhs_inr (p : HillMuscleParams) (x : MuscleState p.numSegments)
    (i : Fin (p.numSegments - 1)) :
    firstOrderRhs p x (Sum.inr i) =
      hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1 + 1, by omega⟩)
          (segmentStrainRate p
            (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j))
            ⟨i.1 + 1, by omega⟩) -
        hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1, by omega⟩)
          (segmentStrainRate p
            (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j))
            ⟨i.1, by omega⟩) := by rfl

/-- Quasi-static strain-rate first-order right-hand side obtained by setting `ε̇ᵢ = 0` in the
force evaluation. -/
noncomputable def quasiStaticRhs (p : HillMuscleParams) (x : MuscleState p.numSegments) :
    MuscleState p.numSegments
  | Sum.inl i => ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr i)
  | Sum.inr i =>
      hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1 + 1, by omega⟩) 0 -
        hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1, by omega⟩) 0

@[simp]
theorem quasiStaticRhs_inl (p : HillMuscleParams) (x : MuscleState p.numSegments)
    (i : Fin (p.numSegments - 1)) :
    quasiStaticRhs p x (Sum.inl i) =
      ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr i) := by rfl

@[simp]
theorem quasiStaticRhs_inr (p : HillMuscleParams) (x : MuscleState p.numSegments)
    (i : Fin (p.numSegments - 1)) :
    quasiStaticRhs p x (Sum.inr i) =
      hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1 + 1, by omega⟩) 0 -
        hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) ⟨i.1, by omega⟩) 0 := by rfl

/-- The origin `x = 0` is an equilibrium point of `firstOrderRhs`. -/
@[simp]
theorem firstOrderRhs_zero (p : HillMuscleParams) : firstOrderRhs p 0 = 0 := by
  ext s; cases s with
  | inl i => simp
  | inr i =>
    simp only [firstOrderRhs_inr, Pi.zero_apply, mul_zero]
    have hz : (fun _ : Fin (p.numSegments - 1) ↦ (0 : ℝ)) = 0 := rfl
    rw [hz, segmentStretch_zero_disp, segmentStretch_zero_disp,
      segmentStrainRate_zero_vel, segmentStrainRate_zero_vel, sub_self]

/-- The origin `x = 0` is an equilibrium point of `quasiStaticRhs`. -/
@[simp]
theorem quasiStaticRhs_zero (p : HillMuscleParams) : quasiStaticRhs p 0 = 0 := by
  ext s; cases s with
  | inl i => simp
  | inr i =>
    simp only [quasiStaticRhs_inr, Pi.zero_apply]
    have hz : (fun _ : Fin (p.numSegments - 1) ↦ (0 : ℝ)) = 0 := rfl
    rw [hz, segmentStretch_zero_disp, segmentStretch_zero_disp, sub_self]

/-- Predicate that a state-space trajectory `x : ℝ → MuscleState p.numSegments` solves the
first-order Hill ODE system `ẋ(t) = firstOrderRhs p (x t)`. -/
def IsFirstOrderHillSolution (p : HillMuscleParams) (x : ℝ → MuscleState p.numSegments) : Prop :=
  ∀ t : ℝ, ∀ s : Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1),
    HasDerivAt (fun τ ↦ x τ s) (firstOrderRhs p (x t) s) t

theorem isFirstOrderHillSolution_iff (p : HillMuscleParams) (x : ℝ → MuscleState p.numSegments) :
    IsFirstOrderHillSolution p x ↔
      ∀ t : ℝ, ∀ s : Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1),
        HasDerivAt (fun τ ↦ x τ s) (firstOrderRhs p (x t) s) t := by rfl

/-- Exact equivalence between the first-order momentum-scaled ODE system and the second-order
isometric Hill ODE system `IsIsometricHillSolution`. -/
theorem isFirstOrderHillSolution_iff_isIsometricHillSolution (p : HillMuscleParams)
    (x : ℝ → MuscleState p.numSegments) :
    IsFirstOrderHillSolution p x ↔
      IsIsometricHillSolution p (fun t i ↦ x t (Sum.inl i))
        (fun t i ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x t (Sum.inr i)) := by
  have hm_ne : p.totalMass ≠ 0 := ne_of_gt p.totalMass_pos
  have hN_ne : ((p.numSegments - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by have := p.two_le_numSegments; omega : p.numSegments - 1 ≠ 0)
  have hinv : p.segmentMass * (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) = 1 := by
    rw [HillMuscleParams.segmentMass_def]; field_simp
  constructor
  · intro hx t i
    refine ⟨hx t (Sum.inl i), ?_⟩
    have hv := (hx t (Sum.inr i)).const_mul (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass)
    have hval : ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * firstOrderRhs p (x t) (Sum.inr i) =
        isometricHillAcc p (fun j ↦ x t (Sum.inl j))
          (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x t (Sum.inr j)) i := by
      rw [firstOrderRhs_inr, isometricHillAcc_def, HillMuscleParams.segmentMass_def]; field_simp
    rwa [hval] at hv
  · intro h t s; cases s with
    | inl i => simpa only [firstOrderRhs_inl] using (h t i).1
    | inr i =>
      have hv := (h t i).2.const_mul p.segmentMass
      have hfn : (fun τ ↦ p.segmentMass *
          (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x τ (Sum.inr i))) =
          fun τ ↦ x τ (Sum.inr i) := by ext τ; rw [← mul_assoc, hinv, one_mul]
      have hval : p.segmentMass *
          isometricHillAcc p (fun j ↦ x t (Sum.inl j))
            (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x t (Sum.inr j)) i =
          firstOrderRhs p (x t) (Sum.inr i) := by
        rw [isometricHillAcc_def, firstOrderRhs_inr, mul_div_cancel₀ _ p.segmentMass_ne_zero]
      rwa [hfn, hval] at hv

/-! ### 2. Second-Difference Matrix `D₀` and Discrete Laplacian Action -/

/-- The `n × n` symmetric tridiagonal second-difference matrix `D₀ = tridiag(1, -2, 1)`. -/
def secondDiffMatrix (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] [OfNat R 2] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.tridiagToeplitz n 1 (-2) 1

theorem secondDiffMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] [OfNat R 2] :
    secondDiffMatrix n R = Matrix.tridiagToeplitz n 1 (-2) 1 := by rfl

/-- Relation `D₀ = -T_n` with the 1D Dirichlet Laplacian matrix `Matrix.poissonTridiag`. -/
theorem secondDiffMatrix_eq_neg_poissonTridiag (n : ℕ) :
    secondDiffMatrix n ℝ = -Matrix.poissonTridiag n := by
  rw [secondDiffMatrix_def, Matrix.tridiagToeplitz_symm_eq_smul_one_sub_smul_poissonTridiag]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]; ring

/-- Explicit entry formula for `secondDiffMatrix n ℝ`. -/
theorem secondDiffMatrix_apply (n : ℕ) (i j : Fin n) :
    secondDiffMatrix n ℝ i j =
      if i = j then -2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  rw [secondDiffMatrix_def]
  by_cases hij : i = j
  · subst hij; rw [Matrix.tridiagToeplitz_apply_self]; simp
  · by_cases hup : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ hup]; simp [hij, hup]
    · by_cases hlo : j.1 + 1 = i.1
      · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ hlo]; simp [hij, hup, hlo]
      · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij; omega
        rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt]; simp [hij, hup, hlo]

private lemma sum_tridiag_row {n : ℕ} (i : Fin n) (a b c : ℝ) (u : Fin n → ℝ) :
    (∑ j : Fin n,
        (if j = i then b else if j.1 = i.1 + 1 then c else if i.1 = j.1 + 1 then a else 0) *
          u j) =
      b * u i + (if h : i.1 + 1 < n then c * u ⟨i.1 + 1, h⟩ else 0) +
        (if h : 0 < i.1 then a * u ⟨i.1 - 1, by omega⟩ else 0) := by
  have hsplit : ∀ j : Fin n,
      (if j = i then b else if j.1 = i.1 + 1 then c else if i.1 = j.1 + 1 then a else 0) * u j =
      (if j = i then b * u j else 0) + (if j.1 = i.1 + 1 then c * u j else 0) +
        (if i.1 = j.1 + 1 then a * u j else 0) := by
    intro j; split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs0 : (∑ j : Fin n, if j = i then b * u j else 0) = b * u i := by simp
  have hs1 : (∑ j : Fin n, if j.1 = i.1 + 1 then c * u j else 0) =
      if h : i.1 + 1 < n then c * u ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · simp_rw [show ∀ j : Fin n, (j.1 = i.1 + 1) ↔ j = ⟨i.1 + 1, h⟩ from
        fun j ↦ by simp [Fin.ext_iff]]; simp
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | rfl | omega
  have hs2 : (∑ j : Fin n, if i.1 = j.1 + 1 then a * u j else 0) =
      if h : 0 < i.1 then a * u ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · simp_rw [show ∀ j : Fin n, (i.1 = j.1 + 1) ↔ j = ⟨i.1 - 1, by omega⟩ from
        fun j ↦ ⟨fun hj ↦ Fin.ext (by dsimp; omega), fun hj ↦ by rw [hj]; dsimp; omega⟩]; simp
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | rfl | omega
  rw [hs0, hs1, hs2]

/-- Matrix-vector action of `secondDiffMatrix n ℝ` on `u : Fin n → ℝ`. -/
theorem secondDiffMatrix_mulVec_apply (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (secondDiffMatrix n ℝ).mulVec u i =
      (if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) - 2 * u i +
        (if h : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) := by
  have hrow : (secondDiffMatrix n ℝ).mulVec u i =
      ∑ j : Fin n,
        (if j = i then (-2 : ℝ) else if j.1 = i.1 + 1 then 1
          else if i.1 = j.1 + 1 then 1 else 0) * u j := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [secondDiffMatrix_apply]
    split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | rfl
  rw [hrow, sum_tridiag_row]
  split_ifs <;> ring

private lemma paddedDisplacement_add_two (N : ℕ) (u : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    paddedDisplacement N u ⟨i.1 + 2, by omega⟩ =
      if h : i.1 + 1 < N - 1 then u ⟨i.1 + 1, h⟩ else 0 := by
  simp only [paddedDisplacement_def, show 0 < i.1 + 2 by omega, ↓reduceDIte]
  by_cases hlt : i.1 + 1 < N - 1
  · simp only [hlt, show i.1 + 2 - 1 < N - 1 by omega, ↓reduceDIte]; congr 1
  · simp [hlt]

private lemma paddedDisplacement_self_lt (N : ℕ) (u : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    paddedDisplacement N u ⟨i.1, by omega⟩ =
      if h : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0 := by
  simp only [paddedDisplacement_def]
  by_cases hpos : 0 < i.1
  · simp [hpos, show i.1 - 1 < N - 1 by omega]
  · simp [hpos]

private lemma paddedDisplacement_second_diff (N : ℕ) (u : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    (paddedDisplacement N u (⟨i.1 + 1, by omega⟩ : Fin N).succ -
        paddedDisplacement N u (⟨i.1 + 1, by omega⟩ : Fin N).castSucc) -
      (paddedDisplacement N u (⟨i.1, by omega⟩ : Fin N).succ -
        paddedDisplacement N u (⟨i.1, by omega⟩ : Fin N).castSucc) =
      (secondDiffMatrix (N - 1) ℝ).mulVec u i := by
  change (paddedDisplacement N u ⟨i.1 + 2, by omega⟩ -
      paddedDisplacement N u ⟨i.1 + 1, by omega⟩) -
    (paddedDisplacement N u ⟨i.1 + 1, by omega⟩ - paddedDisplacement N u ⟨i.1, by omega⟩) = _
  rw [paddedDisplacement_interior u i, paddedDisplacement_add_two, paddedDisplacement_self_lt,
    secondDiffMatrix_mulVec_apply]
  ring

/-- Difference of adjacent segment stretches expressed via the second-difference matrix `D₀`. -/
theorem segmentStretch_sub_segmentStretch_eq_mulVec (p : HillMuscleParams)
    (u : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) :
    segmentStretch p u ⟨i.1 + 1, by omega⟩ - segmentStretch p u ⟨i.1, by omega⟩ =
      ((1 / p.optSegmentLength) • (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec u) i := by
  rw [segmentStretch_def, segmentStretch_def, Pi.smul_apply, smul_eq_mul,
    ← paddedDisplacement_second_diff]
  field_simp [p.optSegmentLength_ne_zero]; ring

private lemma segmentStrainRate_sub_segmentStrainRate_eq_mulVec (p : HillMuscleParams)
    (v : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) :
    segmentStrainRate p v ⟨i.1 + 1, by omega⟩ - segmentStrainRate p v ⟨i.1, by omega⟩ =
      ((1 / (p.maxStrainRate * p.optSegmentLength)) •
        (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec v) i := by
  rw [segmentStrainRate_def, segmentStrainRate_def, Pi.smul_apply, smul_eq_mul,
    ← paddedDisplacement_second_diff]
  have hden := mul_ne_zero p.maxStrainRate_ne_zero p.optSegmentLength_ne_zero
  field_simp [hden]

/-! ### 3. Off-Equilibrium and Equilibrium Jacobians -/

/-- Exact tridiagonal spatial force Jacobian `∂F/∂u` at arbitrary segment stiffnesses
`segStiff k = ∂_λ F(λ_k, 0)`. -/
noncomputable def spatialForceJacobian (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) :
    Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ :=
  Matrix.of fun i j ↦
    if j = i then
      -(segStiff ⟨i.1 + 1, by omega⟩ + segStiff ⟨i.1, by omega⟩) / p.optSegmentLength
    else if j.1 = i.1 + 1 then segStiff ⟨i.1 + 1, by omega⟩ / p.optSegmentLength
    else if i.1 = j.1 + 1 then segStiff ⟨i.1, by omega⟩ / p.optSegmentLength
    else 0

@[simp]
theorem spatialForceJacobian_apply (p : HillMuscleParams) (segStiff : Fin p.numSegments → ℝ)
    (i j : Fin (p.numSegments - 1)) :
    spatialForceJacobian p segStiff i j =
      if j = i then
        -(segStiff ⟨i.1 + 1, by omega⟩ + segStiff ⟨i.1, by omega⟩) / p.optSegmentLength
      else if j.1 = i.1 + 1 then segStiff ⟨i.1 + 1, by omega⟩ / p.optSegmentLength
      else if i.1 = j.1 + 1 then segStiff ⟨i.1, by omega⟩ / p.optSegmentLength
      else 0 := by rfl

/-- Off-equilibrium block Jacobian `J(u, v)` of the quasi-static first-order muscle system. -/
noncomputable def quasiStaticJacobian (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) :
    Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
      (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℝ :=
  Matrix.fromBlocks 0
    ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
      (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
    (spatialForceJacobian p segStiff) 0

theorem quasiStaticJacobian_def (p : HillMuscleParams) (segStiff : Fin p.numSegments → ℝ) :
    quasiStaticJacobian p segStiff =
      Matrix.fromBlocks 0
        ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
          (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
        (spatialForceJacobian p segStiff) 0 := by rfl

/-- Equilibrium Jacobian `J(0, 0)` of the first-order muscle system in terms of `D₀`. -/
noncomputable def equilibriumJacobian (p : HillMuscleParams) (stiffness : ℝ) :
    Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
      (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℝ :=
  Matrix.fromBlocks 0
    ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
      (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
    ((stiffness / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ) 0

theorem equilibriumJacobian_def (p : HillMuscleParams) (stiffness : ℝ) :
    equilibriumJacobian p stiffness =
      Matrix.fromBlocks 0
        ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
          (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
        ((stiffness / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ) 0 := by rfl

/-- Isometric tangent stiffness `∂_λ F(λ, 0) = F₀ (F'_A(λ) + F'_P(λ))`. -/
def equilibriumStiffness (p : HillMuscleParams) (faDeriv fpDeriv : ℝ) : ℝ :=
  p.maxIsometricForce * (faDeriv + fpDeriv)

theorem equilibriumStiffness_def (p : HillMuscleParams) (faDeriv fpDeriv : ℝ) :
    equilibriumStiffness p faDeriv fpDeriv = p.maxIsometricForce * (faDeriv + fpDeriv) := by rfl

/-- At uniform segment stiffness, `spatialForceJacobian` equals `(stiffness / l_s^{opt}) • D₀`. -/
theorem spatialForceJacobian_const (p : HillMuscleParams) (stiffness : ℝ) :
    spatialForceJacobian p (fun _ ↦ stiffness) =
      (stiffness / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ := by
  ext i j
  rw [spatialForceJacobian_apply, Matrix.smul_apply, smul_eq_mul, secondDiffMatrix_apply]
  split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | ring

/-- At uniform segment stiffness, `quasiStaticJacobian` equals `equilibriumJacobian`. -/
theorem quasiStaticJacobian_const_eq_equilibriumJacobian (p : HillMuscleParams) (stiffness : ℝ) :
    quasiStaticJacobian p (fun _ ↦ stiffness) = equilibriumJacobian p stiffness := by
  rw [quasiStaticJacobian_def, equilibriumJacobian_def, spatialForceJacobian_const]

/-! ### 4. Fréchet Derivatives of the Quasi-Static and Full Systems -/

private lemma paddedDisplacement_add (N : ℕ) (u w : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    paddedDisplacement N (u + w) k = paddedDisplacement N u k + paddedDisplacement N w k := by
  simp only [paddedDisplacement_def, Pi.add_apply]; split_ifs <;> ring

private lemma paddedDisplacement_smul (N : ℕ) (c : ℝ) (u : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    paddedDisplacement N (c • u) k = c * paddedDisplacement N u k := by
  simp only [paddedDisplacement_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private noncomputable def stretchLinearPart (p : HillMuscleParams) (k : Fin p.numSegments) :
    MuscleState p.numSegments →ₗ[ℝ] ℝ where
  toFun x := segmentStretch p (fun j ↦ x (Sum.inl j)) k - p.overallStretch
  map_add' x y := by
    simp only [segmentStretch_def, add_sub_cancel_right]
    have hu : (fun j ↦ (x + y) (Sum.inl j)) =
        (fun j ↦ x (Sum.inl j)) + fun j ↦ y (Sum.inl j) := rfl
    rw [hu, paddedDisplacement_add, paddedDisplacement_add]; ring
  map_smul' c x := by
    simp only [segmentStretch_def, add_sub_cancel_right, RingHom.id_apply, smul_eq_mul]
    have hu : (fun j ↦ (c • x) (Sum.inl j)) = c • fun j ↦ x (Sum.inl j) := rfl
    rw [hu, paddedDisplacement_smul, paddedDisplacement_smul]; ring

private noncomputable def velStrainRateLinearMap (p : HillMuscleParams) (k : Fin p.numSegments) :
    MuscleState p.numSegments →ₗ[ℝ] ℝ where
  toFun x :=
    segmentStrainRate p
      (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j)) k
  map_add' x y := by
    simp only [segmentStrainRate_def]
    have hv : (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * (x + y) (Sum.inr j)) =
        (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j)) +
          fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * y (Sum.inr j) := by
      ext j; simp [Pi.add_apply, mul_add]
    rw [hv, paddedDisplacement_add, paddedDisplacement_add]; ring
  map_smul' c x := by
    simp only [segmentStrainRate_def, RingHom.id_apply, smul_eq_mul]
    have hv : (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * (c • x) (Sum.inr j)) =
        c • fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j) := by
      ext j; simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hv, paddedDisplacement_smul, paddedDisplacement_smul]; ring

private lemma hasFDerivAt_segmentStretch (p : HillMuscleParams) (k : Fin p.numSegments)
    (x : MuscleState p.numSegments) :
    HasFDerivAt (fun y : MuscleState p.numSegments ↦ segmentStretch p (fun j ↦ y (Sum.inl j)) k)
      (stretchLinearPart p k).toContinuousLinearMap x := by
  have hadd := ((stretchLinearPart p k).toContinuousLinearMap.hasFDerivAt (x := x)).add_const
    p.overallStretch
  have heq : (fun y : MuscleState p.numSegments ↦
      (stretchLinearPart p k).toContinuousLinearMap y + p.overallStretch) =
      fun y ↦ segmentStretch p (fun j ↦ y (Sum.inl j)) k := by
    ext y; simp [stretchLinearPart]
  rwa [heq] at hadd

private lemma hasDerivAt_hillForce_zero_strainRate (p : HillMuscleParams)
    {stretch faDeriv fpDeriv : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv stretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv stretch)
    (hFV0 : p.forceVelocity 0 = 1) :
    HasDerivAt (fun s ↦ hillForce p s 0) (equilibriumStiffness p faDeriv fpDeriv) stretch := by
  have h1 : HasDerivAt (fun s ↦ p.forceActive s * p.forceVelocity 0 + p.forcePassive s)
      (faDeriv * 1 + fpDeriv) stretch := by
    convert (hFA.mul_const (p.forceVelocity 0)).add hFP using 1; simp [hFV0]
  have h2 := h1.const_mul p.maxIsometricForce
  rwa [show p.maxIsometricForce * (faDeriv * 1 + fpDeriv) =
      equilibriumStiffness p faDeriv fpDeriv by rw [equilibriumStiffness_def]; ring] at h2

private lemma spatialForceJacobian_mulVec_apply (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) (y : MuscleState p.numSegments)
    (i : Fin (p.numSegments - 1)) :
    (spatialForceJacobian p segStiff).mulVec (fun j ↦ y (Sum.inl j)) i =
      segStiff ⟨i.1 + 1, by omega⟩ * stretchLinearPart p ⟨i.1 + 1, by omega⟩ y -
        segStiff ⟨i.1, by omega⟩ * stretchLinearPart p ⟨i.1, by omega⟩ y := by
  simp only [Matrix.mulVec, dotProduct, spatialForceJacobian_apply]
  rw [sum_tridiag_row i _ _ _ (fun j ↦ y (Sum.inl j))]
  simp only [stretchLinearPart, LinearMap.coe_mk, AddHom.coe_mk, segmentStretch_def,
    add_sub_cancel_right]
  change _ = segStiff ⟨i.1 + 1, by omega⟩ *
      ((paddedDisplacement p.numSegments (fun j ↦ y (Sum.inl j)) ⟨i.1 + 2, by omega⟩ -
        paddedDisplacement p.numSegments (fun j ↦ y (Sum.inl j)) ⟨i.1 + 1, by omega⟩) /
        p.optSegmentLength) -
    segStiff ⟨i.1, by omega⟩ *
      ((paddedDisplacement p.numSegments (fun j ↦ y (Sum.inl j)) ⟨i.1 + 1, by omega⟩ -
        paddedDisplacement p.numSegments (fun j ↦ y (Sum.inl j)) ⟨i.1, by omega⟩) /
        p.optSegmentLength)
  rw [paddedDisplacement_interior, paddedDisplacement_add_two, paddedDisplacement_self_lt]
  split_ifs <;> field_simp [p.optSegmentLength_ne_zero] <;> ring

/-- **Off-equilibrium linearization of the quasi-static system**: at any state
`x : MuscleState p.numSegments`, the Fréchet derivative of `quasiStaticRhs p` is
`(Matrix.toLin' (quasiStaticJacobian p ...)).toContinuousLinearMap`. -/
theorem hasFDerivAt_quasiStaticRhs (p : HillMuscleParams) (x : MuscleState p.numSegments)
    {faDeriv fpDeriv : Fin p.numSegments → ℝ}
    (hFA : ∀ k : Fin p.numSegments,
      HasDerivAt p.forceActive (faDeriv k) (segmentStretch p (fun j ↦ x (Sum.inl j)) k))
    (hFP : ∀ k : Fin p.numSegments,
      HasDerivAt p.forcePassive (fpDeriv k) (segmentStretch p (fun j ↦ x (Sum.inl j)) k))
    (hFV0 : p.forceVelocity 0 = 1) :
    HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (quasiStaticJacobian p
        (fun k ↦ equilibriumStiffness p (faDeriv k) (fpDeriv k)))).toContinuousLinearMap x := by
  let segStiff : Fin p.numSegments → ℝ := fun k ↦ equilibriumStiffness p (faDeriv k) (fpDeriv k)
  let J : MuscleState p.numSegments →L[ℝ] MuscleState p.numSegments :=
    ContinuousLinearMap.pi fun s ↦ match s with
      | Sum.inl i =>
          ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
            (LinearMap.proj (Sum.inr i) : MuscleState p.numSegments →ₗ[ℝ] ℝ)).toContinuousLinearMap
      | Sum.inr i =>
          segStiff ⟨i.1 + 1, by omega⟩ •
              (stretchLinearPart p ⟨i.1 + 1, by omega⟩).toContinuousLinearMap -
            segStiff ⟨i.1, by omega⟩ •
              (stretchLinearPart p ⟨i.1, by omega⟩).toContinuousLinearMap
  have hJ : (Matrix.toLin' (quasiStaticJacobian p segStiff)).toContinuousLinearMap = J := by
    ext y s
    simp only [J, ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, quasiStaticJacobian_def, Matrix.fromBlocks_mulVec]
    cases s with
    | inl i => simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    | inr i =>
      simp only [Matrix.zero_mulVec, add_zero, Sum.elim_inr, sub_apply, smul_apply,
        LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
      exact spatialForceJacobian_mulVec_apply p segStiff y i
  rw [hJ, hasFDerivAt_pi]
  intro s; cases s with
  | inl i =>
    exact ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
      (LinearMap.proj (Sum.inr i) :
        MuscleState p.numSegments →ₗ[ℝ] ℝ)).toContinuousLinearMap.hasFDerivAt
  | inr i =>
    have hc1 := (hasDerivAt_hillForce_zero_strainRate p
      (hFA ⟨i.1 + 1, by omega⟩) (hFP ⟨i.1 + 1, by omega⟩) hFV0).hasFDerivAt.comp x
      (hasFDerivAt_segmentStretch p ⟨i.1 + 1, by omega⟩ x)
    have hc0 := (hasDerivAt_hillForce_zero_strainRate p
      (hFA ⟨i.1, by omega⟩) (hFP ⟨i.1, by omega⟩) hFV0).hasFDerivAt.comp x
      (hasFDerivAt_segmentStretch p ⟨i.1, by omega⟩ x)
    have hder :
        segStiff ⟨i.1 + 1, by omega⟩ •
            (stretchLinearPart p ⟨i.1 + 1, by omega⟩).toContinuousLinearMap -
          segStiff ⟨i.1, by omega⟩ •
            (stretchLinearPart p ⟨i.1, by omega⟩).toContinuousLinearMap =
        (ContinuousLinearMap.toSpanSingleton ℝ (segStiff ⟨i.1 + 1, by omega⟩) ∘L
            (stretchLinearPart p ⟨i.1 + 1, by omega⟩).toContinuousLinearMap) -
          (ContinuousLinearMap.toSpanSingleton ℝ (segStiff ⟨i.1, by omega⟩) ∘L
            (stretchLinearPart p ⟨i.1, by omega⟩).toContinuousLinearMap) := by
      ext y; simp; ring
    dsimp only [J]; rw [hder]; exact hc1.sub hc0

/-- **Equilibrium linearization under quasi-static strain rate**: at `(0, 0)`, the Fréchet
derivative of `quasiStaticRhs p` is
`(Matrix.toLin' (equilibriumJacobian p ...)).toContinuousLinearMap`. -/
theorem hasFDerivAt_quasiStaticRhs_zero (p : HillMuscleParams) {faDeriv fpDeriv : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv p.overallStretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv p.overallStretch)
    (hFV0 : p.forceVelocity 0 = 1) :
    HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (equilibriumJacobian p
        (equilibriumStiffness p faDeriv fpDeriv))).toContinuousLinearMap 0 := by
  rw [← quasiStaticJacobian_const_eq_equilibriumJacobian]
  have hz : (fun j : Fin (p.numSegments - 1) ↦ (0 : MuscleState p.numSegments) (Sum.inl j)) = 0 :=
    rfl
  exact hasFDerivAt_quasiStaticRhs p 0 (faDeriv := fun _ ↦ faDeriv) (fpDeriv := fun _ ↦ fpDeriv)
    (fun k ↦ by rwa [hz, segmentStretch_zero_disp])
    (fun k ↦ by rwa [hz, segmentStretch_zero_disp]) hFV0

/-- Full equilibrium Jacobian at `(0, 0)` retaining the viscous damping block
`dampingCoeff • D₀` in the lower-right corner. -/
noncomputable def fullEquilibriumJacobian (p : HillMuscleParams) (stiffness dampingCoeff : ℝ) :
    Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
      (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℝ :=
  Matrix.fromBlocks 0
    ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
      (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
    ((stiffness / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ)
    (dampingCoeff • secondDiffMatrix (p.numSegments - 1) ℝ)

theorem fullEquilibriumJacobian_def (p : HillMuscleParams) (stiffness dampingCoeff : ℝ) :
    fullEquilibriumJacobian p stiffness dampingCoeff =
      Matrix.fromBlocks 0
        ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
          (1 : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ))
        ((stiffness / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ)
        (dampingCoeff • secondDiffMatrix (p.numSegments - 1) ℝ) := by rfl

/-- When the viscous damping coefficient vanishes, `fullEquilibriumJacobian` reduces to
`equilibriumJacobian`. -/
@[simp]
theorem fullEquilibriumJacobian_zero_damping (p : HillMuscleParams) (stiffness : ℝ) :
    fullEquilibriumJacobian p stiffness 0 = equilibriumJacobian p stiffness := by
  rw [fullEquilibriumJacobian_def, equilibriumJacobian_def, zero_smul]

/-- **General equilibrium linearization of the full first-order system**: at `(0, 0)`, given
derivatives `faDeriv`, `fpDeriv`, and `fvDeriv` of `F_A`, `F_P`, and `F_V`, the exact Fréchet
derivative of `firstOrderRhs p` is `fullEquilibriumJacobian` with stiffness
`equilibriumStiffness p faDeriv fpDeriv` and damping coefficient
`((N - 1) / m) * (F₀ F_A(λ_M) F'_V(0) / (ε̇₀ l_s^{opt}))`. -/
theorem hasFDerivAt_firstOrderRhs_zero_general (p : HillMuscleParams)
    {faDeriv fpDeriv fvDeriv : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv p.overallStretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv p.overallStretch)
    (hFV0 : p.forceVelocity 0 = 1)
    (hFVd : HasDerivAt p.forceVelocity fvDeriv 0) :
    HasFDerivAt (firstOrderRhs p)
      (Matrix.toLin' (fullEquilibriumJacobian p
        (equilibriumStiffness p faDeriv fpDeriv)
        (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass *
          (p.maxIsometricForce * p.forceActive p.overallStretch * fvDeriv /
            (p.maxStrainRate * p.optSegmentLength))))).toContinuousLinearMap 0 := by
  let stiff : ℝ := equilibriumStiffness p faDeriv fpDeriv
  let dampFactor : ℝ := p.maxIsometricForce * p.forceActive p.overallStretch * fvDeriv
  let dampCoeff : ℝ := ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass *
    (dampFactor / (p.maxStrainRate * p.optSegmentLength))
  have hcomp_k : ∀ k : Fin p.numSegments,
      HasFDerivAt
        (fun x : MuscleState p.numSegments ↦
          hillForce p (segmentStretch p (fun j ↦ x (Sum.inl j)) k)
            (segmentStrainRate p
              (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * x (Sum.inr j)) k))
        (stiff • (stretchLinearPart p k).toContinuousLinearMap +
          dampFactor • (velStrainRateLinearMap p k).toContinuousLinearMap) 0 := by
    intro k
    have hst0 : segmentStretch p (fun j ↦ (0 : MuscleState p.numSegments) (Sum.inl j)) k =
        p.overallStretch := segmentStretch_zero_disp p k
    have hfa := (by rwa [hst0] : HasDerivAt p.forceActive faDeriv _).hasFDerivAt.comp
      (0 : MuscleState p.numSegments) (hasFDerivAt_segmentStretch p k 0)
    have hfv := (by simpa only [map_zero] using hFVd : HasDerivAt p.forceVelocity fvDeriv
      ((velStrainRateLinearMap p k).toContinuousLinearMap 0)).hasFDerivAt.comp
      (0 : MuscleState p.numSegments)
      ((velStrainRateLinearMap p k).toContinuousLinearMap.hasFDerivAt (x := 0))
    have hfp := (by rwa [hst0] : HasDerivAt p.forcePassive fpDeriv _).hasFDerivAt.comp
      (0 : MuscleState p.numSegments) (hasFDerivAt_segmentStretch p k 0)
    have hprod := hfa.mul hfv
    dsimp only [Function.comp_apply] at hprod; rw [hst0, map_zero, hFV0] at hprod
    have hsum := (hprod.add hfp).const_mul p.maxIsometricForce
    rw [show stiff • (stretchLinearPart p k).toContinuousLinearMap +
        dampFactor • (velStrainRateLinearMap p k).toContinuousLinearMap =
      p.maxIsometricForce •
        (p.forceActive p.overallStretch • (ContinuousLinearMap.toSpanSingleton ℝ fvDeriv ∘L
            (velStrainRateLinearMap p k).toContinuousLinearMap) +
          (1 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ faDeriv ∘L
            (stretchLinearPart p k).toContinuousLinearMap) +
          (ContinuousLinearMap.toSpanSingleton ℝ fpDeriv ∘L
            (stretchLinearPart p k).toContinuousLinearMap)) by
      ext x; simp [stiff, dampFactor, equilibriumStiffness_def]; ring]
    exact hsum
  let J : MuscleState p.numSegments →L[ℝ] MuscleState p.numSegments :=
    ContinuousLinearMap.pi fun s ↦ match s with
      | Sum.inl i => ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
          (LinearMap.proj (Sum.inr i) : MuscleState p.numSegments →ₗ[ℝ] ℝ)).toContinuousLinearMap
      | Sum.inr i =>
          (stiff • (stretchLinearPart p ⟨i.1 + 1, by omega⟩).toContinuousLinearMap +
            dampFactor • (velStrainRateLinearMap p ⟨i.1 + 1, by omega⟩).toContinuousLinearMap) -
          (stiff • (stretchLinearPart p ⟨i.1, by omega⟩).toContinuousLinearMap +
            dampFactor • (velStrainRateLinearMap p ⟨i.1, by omega⟩).toContinuousLinearMap)
  have hJ : (Matrix.toLin' (fullEquilibriumJacobian p stiff dampCoeff)).toContinuousLinearMap =
      J := by
    ext y s
    simp only [J, ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, fullEquilibriumJacobian_def, Matrix.fromBlocks_mulVec]
    cases s with
    | inl i => simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    | inr i =>
      simp only [Sum.elim_inr, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        sub_apply, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap']
      have hst : stretchLinearPart p ⟨i.1 + 1, by omega⟩ y - stretchLinearPart p ⟨i.1, by omega⟩ y =
          (1 / p.optSegmentLength) *
            (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec (fun j ↦ y (Sum.inl j)) i := by
        simp only [stretchLinearPart, LinearMap.coe_mk, AddHom.coe_mk, sub_sub_sub_cancel_right]
        simpa only [Pi.smul_apply, smul_eq_mul] using
          segmentStretch_sub_segmentStretch_eq_mulVec p (fun j ↦ y (Sum.inl j)) i
      have hsr : velStrainRateLinearMap p ⟨i.1 + 1, by omega⟩ y -
            velStrainRateLinearMap p ⟨i.1, by omega⟩ y =
          (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) / (p.maxStrainRate * p.optSegmentLength) *
            (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec (fun j ↦ y (Sum.inr j)) i := by
        simp only [velStrainRateLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have hvel : (fun j ↦ ((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass * y (Sum.inr j)) =
            (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) • (fun j ↦ y (Sum.inr j)) := rfl
        rw [segmentStrainRate_sub_segmentStrainRate_eq_mulVec, hvel, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      change (stiff / p.optSegmentLength) *
          (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec (fun j ↦ y (Sum.inl j)) i +
        dampCoeff * (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec (fun j ↦ y (Sum.inr j)) i = _
      linear_combination -stiff * hst - dampFactor * hsr
  change HasFDerivAt (firstOrderRhs p)
    (Matrix.toLin' (fullEquilibriumJacobian p stiff dampCoeff)).toContinuousLinearMap 0
  rw [hJ, hasFDerivAt_pi]
  intro s; cases s with
  | inl i => exact ((((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) •
      (LinearMap.proj (Sum.inr i) :
        MuscleState p.numSegments →ₗ[ℝ] ℝ)).toContinuousLinearMap.hasFDerivAt
  | inr i => dsimp only [J]; exact (hcomp_k ⟨i.1 + 1, by omega⟩).sub (hcomp_k ⟨i.1, by omega⟩)

/-- **Full state-space linearization at `(0, 0)`**: when `F_V(0) = 1` and `F'_V(0) = 0`, the
Fréchet derivative of `firstOrderRhs p` at `(0, 0)` equals `equilibriumJacobian`. -/
theorem hasFDerivAt_firstOrderRhs_zero (p : HillMuscleParams) {faDeriv fpDeriv : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv p.overallStretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv p.overallStretch)
    (hFV0 : p.forceVelocity 0 = 1)
    (hFVd : HasDerivAt p.forceVelocity 0 0) :
    HasFDerivAt (firstOrderRhs p)
      (Matrix.toLin' (equilibriumJacobian p
        (equilibriumStiffness p faDeriv fpDeriv))).toContinuousLinearMap 0 := by
  have h := hasFDerivAt_firstOrderRhs_zero_general p hFA hFP hFV0 hFVd
  simpa only [mul_zero, zero_div, fullEquilibriumJacobian_zero_damping] using h

end Papers.arxiv_2601_05275
