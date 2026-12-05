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

public import Papers.arxiv_2601_05275.LinearizedStability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Lyapunov Stability, Dip-Region Instability, and Stabilization

Formalizes Appendix A (`stability-paper.tex:617, 622`) and Section 3
(`stability-paper.tex:373-397`) of Almonacid, Nigam, and Wakeling (`arXiv:2601.05275v1`):

- `IsLinearizedSolution`, `linearizedEnergy`, `linearizedEnergy_const_of_isLinearizedSolution`,
  `ascendingLimb_linearized_lyapunov_stable`: discrete summation by parts for `D₀`, Lyapunov
  energy conservation, and Lyapunov stability for `∂_λ F(λ_M, 0) > 0`.
- `sineMode`, `secondDiffMatrix_mulVec_sineMode`, `unstableModeSolution`,
  `isLinearizedSolution_unstableModeSolution`, `dipRegion_linearized_lyapunov_unstable`: exact
  discrete sine eigenmodes of `D₀` and Lyapunov instability for `∂_λ F(λ_M, 0) < 0`.
- `neoHookean_dip_linearized_lyapunov_stable`: Fréchet linearization and Lyapunov stability of
  the Neo-Hookean stabilized equilibrium on the dip region.
- `witness_ascendingLimb_and_dipRegion_stability`, `witness_neoHookean_dip_stabilization`,
  `witness_firstOrder_full_linearization`, `witness_postDip_stretch_stability`: unconditional
  `N = 17` physiological witnesses across all three stretches `λ_M ∈ {0.85, 1.15, 1.45}`.

## Main declarations

- `Papers.arxiv_2601_05275.IsLinearizedSolution`,
  `Papers.arxiv_2601_05275.linearizedEnergy`,
  `Papers.arxiv_2601_05275.linearizedEnergy_const_of_isLinearizedSolution`,
  `Papers.arxiv_2601_05275.ascendingLimb_linearized_lyapunov_stable`: linearized trajectories,
  conserved quadratic energy, and Lyapunov stability on the ascending limb.
- `Papers.arxiv_2601_05275.sineMode`,
  `Papers.arxiv_2601_05275.secondDiffMatrix_mulVec_sineMode`,
  `Papers.arxiv_2601_05275.unstableModeSolution`,
  `Papers.arxiv_2601_05275.isLinearizedSolution_unstableModeSolution`,
  `Papers.arxiv_2601_05275.dipRegion_linearized_lyapunov_unstable`: exact discrete sine
  eigenmodes of `D₀` and Lyapunov instability on the dip region.
- `Papers.arxiv_2601_05275.neoHookean_dip_linearized_lyapunov_stable`: Lyapunov stability of the
  Neo-Hookean stabilized equilibrium on the dip region.
- `Papers.arxiv_2601_05275.witness_ascendingLimb_and_dipRegion_stability`,
  `Papers.arxiv_2601_05275.witness_neoHookean_dip_stabilization`,
  `Papers.arxiv_2601_05275.witness_firstOrder_full_linearization`,
  `Papers.arxiv_2601_05275.witness_postDip_stretch_stability`: unconditional `N = 17`
  physiological witnesses.

## Source correspondence

Corresponds to `stability-paper.tex`, Appendix A (,
lines 617 and 622) and Section 3 (`Stabilization`, lines 373–397).

## Formalization notes

Equations `(A.10)` and `(A.11)` (`stability-paper.tex:615, 620`) omit the square root around
`((N - 1) / (l_s^{opt} m)) |∂_λ F(λ_M, 0)|`; `unstableModeSolution` uses the exact rooted
eigenvalue branch `unstableJacobianEig`.
-/

public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Linearized ODE Solutions and Lyapunov Energy Conservation -/

/-- Predicate that a trajectory `x : ℝ → MuscleState p.numSegments` solves the linearized
first-order ODE system `ẋ(t) = J(0, 0) x(t)`. -/
def IsLinearizedSolution (p : HillMuscleParams) (stiffness : ℝ)
    (x : ℝ → MuscleState p.numSegments) : Prop :=
  ∀ t : ℝ, ∀ s : Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1),
    HasDerivAt (fun τ ↦ x τ s) (Matrix.toLin' (equilibriumJacobian p stiffness) (x t) s) t

/-- Defining characterization of `IsLinearizedSolution`. -/
theorem isLinearizedSolution_def (p : HillMuscleParams) (stiffness : ℝ)
    (x : ℝ → MuscleState p.numSegments) :
    IsLinearizedSolution p stiffness x ↔
      ∀ t : ℝ, ∀ s : Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1),
        HasDerivAt (fun τ ↦ x τ s)
          (Matrix.toLin' (equilibriumJacobian p stiffness) (x t) s) t := by
  rfl

/-- Quadratic Lyapunov energy functional
`E(u, v) = ((N - 1) / (2 m)) ∑ᵢ vᵢ² + (∂_λ F / (2 l_s^{opt})) ∑_k (ũ_k - ũ_{k-1})²`
for the linearized muscle system. -/
noncomputable def linearizedEnergy (p : HillMuscleParams) (stiffness : ℝ)
    (x : MuscleState p.numSegments) : ℝ :=
  (((p.numSegments - 1 : ℕ) : ℝ) / (2 * p.totalMass)) *
      (∑ i : Fin (p.numSegments - 1), x (Sum.inr i) ^ 2) +
    (stiffness / (2 * p.optSegmentLength)) *
      (∑ k : Fin p.numSegments,
        (paddedDisplacement p.numSegments (fun j ↦ x (Sum.inl j)) k.succ -
          paddedDisplacement p.numSegments (fun j ↦ x (Sum.inl j)) k.castSucc) ^ 2)

/-- Defining equality for `linearizedEnergy`. -/
theorem linearizedEnergy_def (p : HillMuscleParams) (stiffness : ℝ)
    (x : MuscleState p.numSegments) :
    linearizedEnergy p stiffness x =
      (((p.numSegments - 1 : ℕ) : ℝ) / (2 * p.totalMass)) *
          (∑ i : Fin (p.numSegments - 1), x (Sum.inr i) ^ 2) +
        (stiffness / (2 * p.optSegmentLength)) *
          (∑ k : Fin p.numSegments,
            (paddedDisplacement p.numSegments (fun j ↦ x (Sum.inl j)) k.succ -
              paddedDisplacement p.numSegments (fun j ↦ x (Sum.inl j)) k.castSucc) ^ 2) := by
  rfl

private lemma equilibriumJacobian_mulVec_inl (p : HillMuscleParams) (stiffness : ℝ)
    (y : MuscleState p.numSegments) (i : Fin (p.numSegments - 1)) :
    Matrix.toLin' (equilibriumJacobian p stiffness) y (Sum.inl i) =
      (((p.numSegments - 1 : ℕ) : ℝ) / p.totalMass) * y (Sum.inr i) := by
  simp only [Matrix.toLin'_apply, equilibriumJacobian_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]; rfl

private lemma equilibriumJacobian_mulVec_inr (p : HillMuscleParams) (stiffness : ℝ)
    (y : MuscleState p.numSegments) (i : Fin (p.numSegments - 1)) :
    Matrix.toLin' (equilibriumJacobian p stiffness) y (Sum.inr i) =
      (stiffness / p.optSegmentLength) *
        (secondDiffMatrix (p.numSegments - 1) ℝ).mulVec (fun j ↦ y (Sum.inl j)) i := by
  simp only [Matrix.toLin'_apply, equilibriumJacobian_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, Sum.elim_inr, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; rfl

private lemma paddedDisplacement_second_diff_eq (N : ℕ) (u : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    (paddedDisplacement N u (⟨i.1 + 1, by omega⟩ : Fin N).succ -
        paddedDisplacement N u (⟨i.1 + 1, by omega⟩ : Fin N).castSucc) -
      (paddedDisplacement N u (⟨i.1, by omega⟩ : Fin N).succ -
        paddedDisplacement N u (⟨i.1, by omega⟩ : Fin N).castSucc) =
      (secondDiffMatrix (N - 1) ℝ).mulVec u i := by
  have hp2 : paddedDisplacement N u ⟨i.1 + 2, by omega⟩ =
      if h : i.1 + 1 < N - 1 then u ⟨i.1 + 1, h⟩ else 0 := by
    simp only [paddedDisplacement_def, show 0 < i.1 + 2 by omega, ↓reduceDIte]
    by_cases hlt : i.1 + 1 < N - 1
    · simp only [hlt, show i.1 + 2 - 1 < N - 1 by omega, ↓reduceDIte]; congr 1
    · simp [hlt]
  have hp0 : paddedDisplacement N u ⟨i.1, by omega⟩ =
      if h : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0 := by
    simp only [paddedDisplacement_def]
    by_cases hpos : 0 < i.1 <;> simp [hpos, show i.1 - 1 < N - 1 by omega]
  change (paddedDisplacement N u ⟨i.1 + 2, by omega⟩ -
      paddedDisplacement N u ⟨i.1 + 1, by omega⟩) -
    (paddedDisplacement N u ⟨i.1 + 1, by omega⟩ - paddedDisplacement N u ⟨i.1, by omega⟩) = _
  rw [paddedDisplacement_interior u i, hp2, hp0, secondDiffMatrix_mulVec_apply]; ring

private lemma sum_paddedDisplacement_diff_mul (N : ℕ) (u w : Fin (N - 1) → ℝ) :
    (∑ k : Fin N,
      (paddedDisplacement N u k.succ - paddedDisplacement N u k.castSucc) *
        (paddedDisplacement N w k.succ - paddedDisplacement N w k.castSucc)) =
      - ∑ i : Fin (N - 1), (secondDiffMatrix (N - 1) ℝ).mulVec u i * w i := by
  cases N with
  | zero => simp
  | succ M =>
    let d : Fin (M + 1) → ℝ := fun k ↦
      paddedDisplacement (M + 1) u k.succ - paddedDisplacement (M + 1) u k.castSucc
    have hsplit : (∑ k : Fin (M + 1),
        d k * (paddedDisplacement (M + 1) w k.succ - paddedDisplacement (M + 1) w k.castSucc)) =
        (∑ k : Fin (M + 1), d k * paddedDisplacement (M + 1) w k.succ) -
          (∑ k : Fin (M + 1), d k * paddedDisplacement (M + 1) w k.castSucc) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsucc : (∑ k : Fin (M + 1), d k * paddedDisplacement (M + 1) w k.succ) =
        ∑ i : Fin M, d i.castSucc * w i := by
      rw [Fin.sum_univ_castSucc, show (Fin.last M : Fin (M + 1)).succ = Fin.last (M + 1) from rfl,
        paddedDisplacement_last, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (i.castSucc : Fin (M + 1)).succ = ⟨i.1 + 1, by omega⟩ from rfl,
          paddedDisplacement_interior]
    have hcast : (∑ k : Fin (M + 1), d k * paddedDisplacement (M + 1) w k.castSucc) =
        ∑ i : Fin M, d i.succ * w i := by
      rw [Fin.sum_univ_succ, show (0 : Fin (M + 1)).castSucc = 0 from rfl,
        paddedDisplacement_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (i.succ : Fin (M + 1)).castSucc = ⟨i.1 + 1, by omega⟩ from rfl,
          paddedDisplacement_interior]
    rw [hsplit, hsucc, hcast, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : d i.succ - d i.castSucc = (secondDiffMatrix M ℝ).mulVec u i :=
      paddedDisplacement_second_diff_eq (M + 1) u i
    change d i.castSucc * w i - d i.succ * w i = -((secondDiffMatrix M ℝ).mulVec u i * w i)
    rw [← hd]; ring

private lemma hasDerivAt_paddedDisplacement_traj {N : ℕ}
    {u : ℝ → Fin (N - 1) → ℝ} {v : Fin (N - 1) → ℝ} {t : ℝ}
    (hu : ∀ i : Fin (N - 1), HasDerivAt (fun τ ↦ u τ i) (v i) t) (k : Fin (N + 1)) :
    HasDerivAt (fun τ ↦ paddedDisplacement N (u τ) k) (paddedDisplacement N v k) t := by
  by_cases h1 : 0 < k.1
  · by_cases h2 : k.1 - 1 < N - 1
    · simpa [paddedDisplacement_def, h1, h2] using hu ⟨k.1 - 1, h2⟩
    · simpa [paddedDisplacement_def, h1, h2] using hasDerivAt_const t (0 : ℝ)
  · simpa [paddedDisplacement_def, h1] using hasDerivAt_const t (0 : ℝ)

/-- **Lyapunov energy conservation**: along any trajectory solving the linearized system
`ẋ = J(0, 0) x`, `linearizedEnergy p stiffness (x t)` is constant in time. -/
theorem linearizedEnergy_const_of_isLinearizedSolution (p : HillMuscleParams) (stiffness : ℝ)
    {x : ℝ → MuscleState p.numSegments} (hx : IsLinearizedSolution p stiffness x) :
    ∀ t : ℝ, linearizedEnergy p stiffness (x t) = linearizedEnergy p stiffness (x 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ ↦ linearizedEnergy p stiffness (x τ)) 0 t := by
    intro t
    let N := p.numSegments
    let u : ℝ → Fin (N - 1) → ℝ := fun τ j ↦ x τ (Sum.inl j)
    let w : Fin (N - 1) → ℝ := fun j ↦ (((N - 1 : ℕ) : ℝ) / p.totalMass) * x t (Sum.inr j)
    have hu : ∀ i : Fin (N - 1), HasDerivAt (fun τ ↦ u τ i) (w i) t := fun i ↦ by
      simpa [u, w, equilibriumJacobian_mulVec_inl] using hx t (Sum.inl i)
    have hv : ∀ i : Fin (N - 1), HasDerivAt (fun τ ↦ x τ (Sum.inr i))
        ((stiffness / p.optSegmentLength) * (secondDiffMatrix (N - 1) ℝ).mulVec (u t) i) t :=
      fun i ↦ by simpa [u, equilibriumJacobian_mulVec_inr] using hx t (Sum.inr i)
    have hkin := (HasDerivAt.sum (u := (Finset.univ : Finset (Fin (N - 1)))) fun i _ ↦
      (hv i).pow 2).const_mul (((N - 1 : ℕ) : ℝ) / (2 * p.totalMass))
    have hpot := (HasDerivAt.sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
      ((hasDerivAt_paddedDisplacement_traj hu k.succ).sub
        (hasDerivAt_paddedDisplacement_traj hu k.castSucc)).pow 2).const_mul
      (stiffness / (2 * p.optSegmentLength))
    have h1 : (((N - 1 : ℕ) : ℝ) / (2 * p.totalMass)) *
        (∑ i : Fin (N - 1), (2 : ℝ) * x t (Sum.inr i) ^ (2 - 1) *
          ((stiffness / p.optSegmentLength) * (secondDiffMatrix (N - 1) ℝ).mulVec (u t) i)) =
        (stiffness / p.optSegmentLength) *
          ∑ i : Fin (N - 1), (secondDiffMatrix (N - 1) ℝ).mulVec (u t) i * w i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; field_simp [ne_of_gt p.totalMass_pos]
    have h2 : (∑ i : Fin N, (2 : ℝ) * ((fun τ ↦ paddedDisplacement N (u τ) i.succ) -
          fun τ ↦ paddedDisplacement N (u τ) i.castSucc) t ^ (2 - 1) *
        (paddedDisplacement N w i.succ - paddedDisplacement N w i.castSucc)) =
        2 * ∑ k : Fin N,
          (paddedDisplacement N (u t) k.succ - paddedDisplacement N (u t) k.castSucc) *
            (paddedDisplacement N w k.succ - paddedDisplacement N w k.castSucc) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
    convert hkin.add hpot using 1
    · ext τ; simp [linearizedEnergy_def, N, u]
    · simp only [Nat.cast_ofNat]; rw [h1, h2, sum_paddedDisplacement_diff_mul N (u t) w]
      field_simp [p.optSegmentLength_ne_zero]; ring
  exact fun t ↦ is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) t 0

private lemma paddedDisplacement_eq_sum_diff (N : ℕ) (u : Fin (N - 1) → ℝ) :
    ∀ m : ℕ, ∀ hm : m ≤ N,
      paddedDisplacement N u ⟨m, by omega⟩ =
        ∑ k : Fin N,
          if k.1 < m then paddedDisplacement N u k.succ - paddedDisplacement N u k.castSucc else 0
  | 0, _ => by
    rw [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, paddedDisplacement_zero]; simp
  | m + 1, hm => by
    have ih := paddedDisplacement_eq_sum_diff N u m (by omega)
    let km : Fin N := ⟨m, by omega⟩
    let d : Fin N → ℝ := fun k ↦ paddedDisplacement N u k.succ - paddedDisplacement N u k.castSucc
    have hsum : (∑ k : Fin N, if k.1 < m + 1 then d k else 0) =
        (∑ k : Fin N, if k.1 < m then d k else 0) + ∑ k : Fin N, if k = km then d k else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hlt : k.1 < m
      · simp [hlt, show k.1 < m + 1 by omega, show k ≠ km from fun h ↦ by subst h; simp [km] at hlt]
      · by_cases heq : k = km
        · subst heq; simp [km]
        · have hne : k.1 ≠ m := fun h ↦ heq (Fin.ext h)
          simp [hlt, show ¬ (k.1 < m + 1) by omega, heq]
    change _ = ∑ k : Fin N, if k.1 < m + 1 then d k else 0
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ km) h), ← ih]
    dsimp [d]
    rw [show km.succ = ⟨m + 1, by omega⟩ from rfl, show km.castSucc = ⟨m, by omega⟩ from rfl]; ring

private noncomputable def lyapunovUpper (p : HillMuscleParams) (stiffness : ℝ) : ℝ :=
  (((p.numSegments - 1 : ℕ) : ℝ) / (2 * p.totalMass)) * ((p.numSegments - 1 : ℕ) : ℝ) +
    (stiffness / (2 * p.optSegmentLength)) * (4 * (p.numSegments : ℝ))

private noncomputable def lyapunovLower (p : HillMuscleParams) (stiffness : ℝ) : ℝ :=
  max (1 / (((p.numSegments - 1 : ℕ) : ℝ) / (2 * p.totalMass)))
    ((p.numSegments : ℝ) / (stiffness / (2 * p.optSegmentLength)))

private lemma linearizedEnergy_bounds (p : HillMuscleParams) {stiffness : ℝ}
    (hst : 0 < stiffness) (y : MuscleState p.numSegments) :
    linearizedEnergy p stiffness y ≤ lyapunovUpper p stiffness * ‖y‖ ^ 2 ∧
      ∀ s : Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1),
        y s ^ 2 ≤ lyapunovLower p stiffness * linearizedEnergy p stiffness y := by
  have hN2 := p.two_le_numSegments
  let N := p.numSegments
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let cv : ℝ := ((N - 1 : ℕ) : ℝ) / (2 * p.totalMass)
  let cu : ℝ := stiffness / (2 * p.optSegmentLength)
  have hcv_pos : 0 < cv := div_pos hNm1_pos (mul_pos (by norm_num) p.totalMass_pos)
  have hcu_pos : 0 < cu := div_pos hst (mul_pos (by norm_num) p.optSegmentLength_pos)
  let u : Fin (N - 1) → ℝ := fun j ↦ y (Sum.inl j)
  let d : Fin N → ℝ := fun k ↦ paddedDisplacement N u k.succ - paddedDisplacement N u k.castSucc
  have hkin_nn : 0 ≤ cv * (∑ i : Fin (N - 1), y (Sum.inr i) ^ 2) :=
    mul_nonneg (le_of_lt hcv_pos) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpot_nn : 0 ≤ cu * (∑ k : Fin N, d k ^ 2) :=
    mul_nonneg (le_of_lt hcu_pos) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hE_nn : 0 ≤ linearizedEnergy p stiffness y := by
    rw [linearizedEnergy_def]; dsimp [cv, cu, N, u, d] at hkin_nn hpot_nn; linarith
  refine ⟨?_, fun s ↦ ?_⟩
  · have hkin : (∑ i : Fin (N - 1), y (Sum.inr i) ^ 2) ≤ ((N - 1 : ℕ) : ℝ) * ‖y‖ ^ 2 := calc
      _ ≤ ∑ _ : Fin (N - 1), ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hle : |y (Sum.inr i)| ≤ ‖y‖ := norm_le_pi_norm y (Sum.inr i)
          nlinarith [sq_abs (y (Sum.inr i)), abs_nonneg (y (Sum.inr i))]
      _ = ((N - 1 : ℕ) : ℝ) * ‖y‖ ^ 2 := by simp
    have habs_pad : ∀ k : Fin (N + 1), |paddedDisplacement N u k| ≤ ‖y‖ := fun k ↦ by
      simp only [paddedDisplacement_def]
      split_ifs with h1 h2 <;> [exact norm_le_pi_norm y (Sum.inl ⟨k.1 - 1, h2⟩); simp; simp]
    have hpot : (∑ k : Fin N, d k ^ 2) ≤ 4 * (N : ℝ) * ‖y‖ ^ 2 := calc
      _ ≤ ∑ _ : Fin N, 4 * ‖y‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          have hab : |d k| ≤ 2 * ‖y‖ :=
            le_trans (abs_sub _ _) (by linarith [habs_pad k.succ, habs_pad k.castSucc])
          nlinarith [sq_abs (d k), abs_nonneg (d k)]
      _ = 4 * (N : ℝ) * ‖y‖ ^ 2 := by simp; ring
    rw [linearizedEnergy_def, lyapunovUpper]
    have ht1 := mul_le_mul_of_nonneg_left hkin (le_of_lt hcv_pos)
    have ht2 := mul_le_mul_of_nonneg_left hpot (le_of_lt hcu_pos)
    dsimp [cv, cu, N, u, d] at ht1 ht2 ⊢; linarith
  · cases s with
    | inr i =>
      have hleE : cv * y (Sum.inr i) ^ 2 ≤ linearizedEnergy p stiffness y := by
        rw [linearizedEnergy_def]
        have hmul := mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (fun j : Fin (N - 1) ↦ fun _ ↦ sq_nonneg (y (Sum.inr j))) (Finset.mem_univ i))
          (le_of_lt hcv_pos)
        dsimp [cv, cu, N, u, d] at hmul hpot_nn ⊢; linarith
      have h1 : y (Sum.inr i) ^ 2 = (1 / cv) * (cv * y (Sum.inr i) ^ 2) := by
        field_simp [ne_of_gt hcv_pos]
      have hle_inr : y (Sum.inr i) ^ 2 ≤ (1 / cv) * linearizedEnergy p stiffness y := by
        rw [h1]; exact mul_le_mul_of_nonneg_left hleE (one_div_nonneg.mpr (le_of_lt hcv_pos))
      exact le_trans hle_inr (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn)
    | inl i =>
      have htel : u i = ∑ k : Fin N, (if k.1 < i.1 + 1 then (1 : ℝ) else 0) * d k := by
        have hp := paddedDisplacement_eq_sum_diff N u (i.1 + 1) (by omega)
        rw [paddedDisplacement_interior u i] at hp; rw [hp]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : Fin N ↦ if k.1 < i.1 + 1 then (1 : ℝ) else 0) d
      rw [← htel] at hcs
      have hind_le : (∑ k : Fin N, (if k.1 < i.1 + 1 then (1 : ℝ) else 0) ^ 2) ≤ (N : ℝ) := calc
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp
      have hui_sq : u i ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, d k ^ 2 := le_trans hcs
        (mul_le_mul_of_nonneg_right hind_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hleE : cu * (∑ k : Fin N, d k ^ 2) ≤ linearizedEnergy p stiffness y := by
        rw [linearizedEnergy_def]; dsimp [cv, cu, N, u, d] at hkin_nn ⊢; linarith
      have hle_inl : (N : ℝ) * ∑ k : Fin N, d k ^ 2 ≤
          ((N : ℝ) / cu) * linearizedEnergy p stiffness y := by
        rw [show (N : ℝ) * ∑ k : Fin N, d k ^ 2 = ((N : ℝ) / cu) * (cu * ∑ k : Fin N, d k ^ 2) by
          field_simp [ne_of_gt hcu_pos]]
        exact mul_le_mul_of_nonneg_left hleE (div_nonneg (le_of_lt hN_pos) (le_of_lt hcu_pos))
      exact le_trans hui_sq (le_trans hle_inl (mul_le_mul_of_nonneg_right (le_max_right _ _) hE_nn))

/-- **Ascending-limb / stabilized Lyapunov stability (Appendix A)**: whenever the isometric
stiffness `∂_λ F(λ_M, 0)` is strictly positive, the zero equilibrium of `ẋ = J(0, 0) x` is
Lyapunov stable. -/
theorem ascendingLimb_linearized_lyapunov_stable (p : HillMuscleParams) {stiffness : ℝ}
    (hst : 0 < stiffness) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState p.numSegments,
      IsLinearizedSolution p stiffness x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε := by
  have hN2 := p.two_le_numSegments
  have hNm1_pos : (0 : ℝ) < ((p.numSegments - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < p.numSegments - 1)
  have hcLower_pos : 0 < lyapunovLower p stiffness := by
    rw [lyapunovLower]; have := p.totalMass_pos; positivity
  have hcUpper_nn : 0 ≤ lyapunovUpper p stiffness := by
    rw [lyapunovUpper]; have := p.totalMass_pos; have := p.optSegmentLength_pos; positivity
  let K : ℝ := Real.sqrt (lyapunovLower p stiffness * lyapunovUpper p stiffness)
  let Mconst : ℝ := K + 1
  have hMconst_pos : 0 < Mconst := by positivity
  intro ε hε
  refine ⟨ε / Mconst, div_pos hε hMconst_pos, fun x hx hx0 t ↦ ?_⟩
  rw [pi_norm_lt_iff hε]; intro s
  have hcons := linearizedEnergy_const_of_isLinearizedSolution p stiffness hx t
  have hsq : x t s ^ 2 ≤ (Mconst * ‖x 0‖) ^ 2 := calc
    x t s ^ 2 ≤ lyapunovLower p stiffness * linearizedEnergy p stiffness (x t) :=
      (linearizedEnergy_bounds p hst (x t)).2 s
    _ = lyapunovLower p stiffness * linearizedEnergy p stiffness (x 0) := by rw [hcons]
    _ ≤ lyapunovLower p stiffness * (lyapunovUpper p stiffness * ‖x 0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (linearizedEnergy_bounds p hst (x 0)).1 (le_of_lt hcLower_pos)
    _ = (K * ‖x 0‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hcLower_pos) hcUpper_nn)]; ring
    _ ≤ (Mconst * ‖x 0‖) ^ 2 := by
        have hle1 : K * ‖x 0‖ ≤ Mconst * ‖x 0‖ := by dsimp [Mconst]; nlinarith [norm_nonneg (x 0)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg
          (lyapunovLower p stiffness * lyapunovUpper p stiffness)) (norm_nonneg (x 0))]
  have habs : |x t s| ≤ Mconst * ‖x 0‖ := by
    nlinarith [abs_nonneg (x t s), sq_abs (x t s),
      mul_nonneg (le_of_lt hMconst_pos) (norm_nonneg (x 0))]
  exact lt_of_le_of_lt habs (by
    calc Mconst * ‖x 0‖ < Mconst * (ε / Mconst) := mul_lt_mul_of_pos_left hx0 hMconst_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hMconst_pos))

/-! ### 2. Discrete Sine Eigenvectors and Dip-Region Lyapunov Instability -/

/-- Discrete Dirichlet sine mode `φ_j(r) = sin((j + 1)(r + 1) π / N)` on `Fin (N - 1)`. -/
noncomputable def sineMode (N : ℕ) (j r : Fin (N - 1)) : ℝ :=
  Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))

/-- Defining equality for `sineMode`. -/
theorem sineMode_def (N : ℕ) (j r : Fin (N - 1)) :
    sineMode N j r =
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
  rfl

private noncomputable def sineModeExt (N : ℕ) (j : Fin (N - 1)) (k : ℕ) : ℝ :=
  Real.sin (((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) * Real.pi / (N : ℝ))

/-- **Exact eigenvector identity for `D₀`**: `sineMode N j` is an eigenvector of
`secondDiffMatrix (N - 1) ℝ` with eigenvalue `secondDiffEig N j = -4 sin²((j + 1) π / (2 N))`. -/
theorem secondDiffMatrix_mulVec_sineMode {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (secondDiffMatrix (N - 1) ℝ).mulVec (sineMode N j) = secondDiffEig N j • sineMode N j := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  ext r; rw [secondDiffMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hsucc : (if h : r.1 + 1 < N - 1 then sineMode N j ⟨r.1 + 1, h⟩ else 0) =
      sineModeExt N j (r.1 + 2) := by
    split_ifs with h
    · simp [sineMode_def, sineModeExt, Nat.add_assoc]
    · rw [show r.1 + 2 = N by omega, sineModeExt, show ((j.1 + 1 : ℕ) : ℝ) * (N : ℝ) *
        Real.pi / (N : ℝ) = ((j.1 + 1 : ℕ) : ℝ) * Real.pi by field_simp, Real.sin_nat_mul_pi]
  have hpred : (if h : 0 < r.1 then sineMode N j ⟨r.1 - 1, by omega⟩ else 0) =
      sineModeExt N j r.1 := by
    split_ifs with h
    · simp [sineMode_def, sineModeExt, show r.1 - 1 + 1 = r.1 by omega]
    · rw [show r.1 = 0 by omega]; simp [sineModeExt]
  rw [hsucc, hpred, show sineMode N j r = sineModeExt N j (r.1 + 1) from rfl]
  let a : ℝ := ((j.1 + 1 : ℕ) : ℝ) * ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)
  let b : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)
  let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))
  dsimp [sineModeExt]
  rw [show ((j.1 + 1 : ℕ) : ℝ) * ((r.1 + 2 : ℕ) : ℝ) * Real.pi / (N : ℝ) = a + b by
      dsimp [a, b]; push_cast; ring,
    show ((j.1 + 1 : ℕ) : ℝ) * (r.1 : ℝ) * Real.pi / (N : ℝ) = a - b by
      dsimp [a, b]; push_cast; ring,
    Real.sin_add, Real.sin_sub,
    show Real.cos b = 1 - 2 * Real.sin θ ^ 2 by
      rw [show b = 2 * θ by dsimp [b, θ]; ring, Real.cos_two_mul, Real.cos_sq']; ring,
    secondDiffEig_def]
  ring

/-- Exponentially growing eigenmode trajectory `x_j(t)` associated with the positive real
eigenvalue `ω_j^+ > 0` of `J(0, 0)` when `∂_λ F(λ_M, 0) < 0`. -/
noncomputable def unstableModeSolution (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) (amp t : ℝ) : MuscleState p.numSegments
  | Sum.inl r =>
      amp * Real.exp (unstableJacobianEig p stiffness true j * t) * sineMode p.numSegments j r
  | Sum.inr r =>
      amp * (p.totalMass / ((p.numSegments - 1 : ℕ) : ℝ)) *
        unstableJacobianEig p stiffness true j *
        Real.exp (unstableJacobianEig p stiffness true j * t) * sineMode p.numSegments j r

/-- Defining characterization of `unstableModeSolution`. -/
theorem unstableModeSolution_def (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) (amp t : ℝ) :
    unstableModeSolution p stiffness j amp t = fun s ↦ match s with
      | Sum.inl r =>
          amp * Real.exp (unstableJacobianEig p stiffness true j * t) * sineMode p.numSegments j r
      | Sum.inr r =>
          amp * (p.totalMass / ((p.numSegments - 1 : ℕ) : ℝ)) *
            unstableJacobianEig p stiffness true j *
            Real.exp (unstableJacobianEig p stiffness true j * t) *
            sineMode p.numSegments j r := by
  ext s; cases s <;> rfl

@[simp]
theorem unstableModeSolution_inl (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) (amp t : ℝ) (r : Fin (p.numSegments - 1)) :
    unstableModeSolution p stiffness j amp t (Sum.inl r) =
      amp * Real.exp (unstableJacobianEig p stiffness true j * t) *
        sineMode p.numSegments j r := by
  rfl

@[simp]
theorem unstableModeSolution_inr (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) (amp t : ℝ) (r : Fin (p.numSegments - 1)) :
    unstableModeSolution p stiffness j amp t (Sum.inr r) =
      amp * (p.totalMass / ((p.numSegments - 1 : ℕ) : ℝ)) *
        unstableJacobianEig p stiffness true j *
        Real.exp (unstableJacobianEig p stiffness true j * t) * sineMode p.numSegments j r := by
  rfl

/-- Exact verification that `unstableModeSolution` solves `ẋ = J(0, 0) x` on the dip region
(`∂_λ F(λ_M, 0) < 0`). -/
theorem isLinearizedSolution_unstableModeSolution (p : HillMuscleParams) {stiffness : ℝ}
    (hst : stiffness < 0) (j : Fin (p.numSegments - 1)) (amp : ℝ) :
    IsLinearizedSolution p stiffness (unstableModeSolution p stiffness j amp) := by
  have hN2 := p.two_le_numSegments
  let N := p.numSegments
  let ω := unstableJacobianEig p stiffness true j
  have hNm1_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
  have hω_sq : ω ^ 2 = ((N - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness *
      secondDiffEig N j := by
    let α : ℝ := ((N - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness
    let θ : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))
    have hneg : 0 ≤ -α := by
      have := p.optSegmentLength_pos; have := p.totalMass_pos; have := neg_pos.mpr hst
      rw [show -α = ((N - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * (-stiffness) by
        dsimp [α]; ring]
      positivity
    rw [show ω = 2 * Real.sqrt (-α) * Real.sin θ by simp [ω, unstableJacobianEig_def, α, θ, N],
      secondDiffEig_def]
    linear_combination (4 * Real.sin θ ^ 2) * (Real.sq_sqrt hneg)
  intro t s
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (ω * τ)) (ω * Real.exp (ω * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).exp
  cases s with
  | inl r =>
    rw [show (fun τ ↦ unstableModeSolution p stiffness j amp τ (Sum.inl r)) =
        fun τ ↦ (amp * sineMode N j r) * Real.exp (ω * τ) by
          ext τ; simp [unstableModeSolution_inl, ω, N]; ring,
      equilibriumJacobian_mulVec_inl, unstableModeSolution_inr]
    refine (hexp.const_mul (amp * sineMode N j r)).congr_deriv ?_
    dsimp [ω, N] at hNm1_ne ⊢; field_simp [hNm1_ne, ne_of_gt p.totalMass_pos]
  | inr r =>
    rw [show (fun τ ↦ unstableModeSolution p stiffness j amp τ (Sum.inr r)) =
        fun τ ↦ (amp * (p.totalMass / ((N - 1 : ℕ) : ℝ)) * ω * sineMode N j r) *
          Real.exp (ω * τ) by ext τ; simp [unstableModeSolution_inr, ω, N]; ring,
      equilibriumJacobian_mulVec_inr,
      show (fun q : Fin (N - 1) ↦ unstableModeSolution p stiffness j amp t (Sum.inl q)) =
        (amp * Real.exp (ω * t)) • sineMode N j by ext q; simp [unstableModeSolution_inl, ω, N],
      Matrix.mulVec_smul, secondDiffMatrix_mulVec_sineMode hN2 j, Pi.smul_apply, smul_eq_mul]
    refine (hexp.const_mul
      (amp * (p.totalMass / ((N - 1 : ℕ) : ℝ)) * ω * sineMode N j r)).congr_deriv ?_
    rw [show (amp * (p.totalMass / ((N - 1 : ℕ) : ℝ)) * ω * sineMode N j r) *
        (ω * Real.exp (ω * t)) = (p.totalMass / ((N - 1 : ℕ) : ℝ)) * ω ^ 2 *
        (amp * Real.exp (ω * t) * sineMode N j r) by ring, hω_sq]
    dsimp [N] at hNm1_ne ⊢
    field_simp [hNm1_ne, ne_of_gt p.totalMass_pos, p.optSegmentLength_ne_zero]

/-- **Dip-region Lyapunov instability (Appendix A)**: whenever the isometric stiffness
`∂_λ F(λ_M, 0)` is strictly negative, the zero equilibrium of `ẋ = J(0, 0) x` is Lyapunov
unstable. -/
theorem dipRegion_linearized_lyapunov_unstable (p : HillMuscleParams) {stiffness : ℝ}
    (hst : stiffness < 0) :
    ∀ δ > 0, ∀ M : ℝ, ∃ x : ℝ → MuscleState p.numSegments,
      IsLinearizedSolution p stiffness x ∧ ‖x 0‖ < δ ∧ ∃ t : ℝ, 0 < t ∧ M < ‖x t‖ := by
  have hN2 := p.two_le_numSegments
  let N := p.numSegments
  let j₀ : Fin (N - 1) := ⟨0, by omega⟩
  let ω := unstableJacobianEig p stiffness true j₀
  have hω_pos : 0 < ω := (dipRegion_spectral_instability p hst).2.1 j₀
  have hs₀_pos : 0 < sineMode N j₀ j₀ := by
    rw [sineMode_def]
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hNp, show ((j₀.1 + 1 : ℕ) : ℝ) * ((j₀.1 + 1 : ℕ) : ℝ) = 1 by simp [j₀],
        one_mul]
      exact lt_mul_of_one_lt_right Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
  intro δ hδ M
  let xUnit := unstableModeSolution p stiffness j₀ 1
  let cNorm : ℝ := ‖xUnit 0‖ + 1
  have hcNorm_pos : 0 < cNorm := by positivity
  let amp : ℝ := δ / (2 * cNorm)
  have hamp_pos : 0 < amp := div_pos hδ (by positivity)
  refine ⟨unstableModeSolution p stiffness j₀ amp,
    isLinearizedSolution_unstableModeSolution p hst j₀ amp, ?_, ?_⟩
  · have hscale : unstableModeSolution p stiffness j₀ amp 0 = amp • xUnit 0 := by
      ext s
      cases s with
      | inl r => simp [xUnit]
      | inr r => simp [xUnit]; ring
    rw [hscale, norm_smul, Real.norm_of_nonneg (le_of_lt hamp_pos)]
    calc amp * ‖xUnit 0‖ < amp * cNorm :=
          mul_lt_mul_of_pos_left (by dsimp [cNorm]; linarith) hamp_pos
      _ = δ / 2 := by dsimp [amp]; field_simp
      _ < δ := by linarith
  · let c : ℝ := amp * sineMode N j₀ j₀
    have hc_pos : 0 < c := mul_pos hamp_pos hs₀_pos
    let B : ℝ := max M 0 + 1
    let t : ℝ := (B / c + 1) / ω
    refine ⟨t, div_pos (by positivity) hω_pos, ?_⟩
    have hexp_ge : B / c + 1 ≤ Real.exp (ω * t) := by
      rw [show ω * t = B / c + 1 by dsimp [t]; field_simp [ne_of_gt hω_pos]]
      linarith [Real.add_one_le_exp (B / c + 1)]
    have hcomp_gt : M < unstableModeSolution p stiffness j₀ amp t (Sum.inl j₀) := by
      rw [unstableModeSolution_inl]
      have hle1 : B + c ≤ c * Real.exp (ω * t) := calc
        B + c = c * (B / c + 1) := by field_simp [ne_of_gt hc_pos]
        _ ≤ c * Real.exp (ω * t) := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hc_pos)
      rw [show amp * Real.exp (ω * t) * sineMode N j₀ j₀ = c * Real.exp (ω * t) by dsimp [c]; ring]
      linarith [lt_of_le_of_lt (le_max_left M 0) (by linarith : max M 0 < B)]
    exact lt_of_lt_of_le hcomp_gt (le_trans (le_abs_self _)
      (norm_le_pi_norm (unstableModeSolution p stiffness j₀ amp t) (Sum.inl j₀)))

/-! ### 3. Neo-Hookean Dip-Region Dynamical Stabilization -/

/-- **Section 3 + Appendix A Lyapunov stabilization theorem**: under tension (`1 < λ_M`), when
`F_A` and `F_P` are differentiable at `λ_M` with `F_V(0) = 1`, `∂_λ F_{Hill}(λ_M, 0) ≥ -S`
(`S ≥ 0`), `F'_{NH}(λ_M) ≥ K > 0`, and `χ_{BM} ∈ (S / (S + K), 1)`, the stabilized system
`pStab = stabilizedHillMuscleParams ...` is Fréchet differentiable at `(0, 0)` with Jacobian
`equilibriumJacobian pStab stabStiff`, and its zero equilibrium is Lyapunov stable. -/
theorem neoHookean_dip_linearized_lyapunov_stable (p : HillMuscleParams)
    {bulkModulus maxStress nu baseFraction faDeriv fpDeriv dipSlope nhLower : ℝ}
    (hstretch : 1 < p.overallStretch)
    (hFA : HasDerivAt p.forceActive faDeriv p.overallStretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv p.overallStretch)
    (hFV0 : p.forceVelocity 0 = 1)
    (hS : 0 ≤ dipSlope) (hK : 0 < nhLower)
    (hHill : -dipSlope ≤ equilibriumStiffness p faDeriv fpDeriv)
    (hNH : nhLower ≤ neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu
      p.overallStretch)
    (hfrac_lo : dipSlope / (dipSlope + nhLower) < baseFraction)
    (hfrac_hi : baseFraction < 1) :
    let pStab := stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction
    let stabStiff := stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction
      (equilibriumStiffness p faDeriv fpDeriv) p.overallStretch
    HasFDerivAt (quasiStaticRhs pStab)
      (Matrix.toLin' (equilibriumJacobian pStab stabStiff)).toContinuousLinearMap 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState pStab.numSegments,
      IsLinearizedSolution pStab stabStiff x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε) := by
  dsimp only
  exact ⟨(neoHookean_dip_spectral_stabilization p hstretch hFA hFP hFV0 hS hK hHill hNH
      hfrac_lo hfrac_hi).1,
    ascendingLimb_linearized_lyapunov_stable _
      (stabilizedIsometricStiffness_pos_of_fraction_gt p hS hK hHill hNH hfrac_lo hfrac_hi)⟩

/-! ### 4. Unconditional Non-Degenerate Physiological Witnesses (`N = 17`) -/

/-- **Unconditional witness 1 (`N = 17`, physiological parameters)**: certifies Fréchet
linearization, spectral stability, and Lyapunov stability on the ascending limb (`λ_M = 0.85`),
together with Fréchet linearization, spectral instability, and Lyapunov instability on the
descending-limb dip region (`λ_M = 1.15`). -/
theorem witness_ascendingLimb_and_dipRegion_stability :
    let pAsc : HillMuscleParams :=
      { benchmarkHillMuscleParams with
        overallStretch := 0.85
        overallStretch_pos := by norm_num }
    let faDerivAsc :=
      -2 * (((0.85 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((0.85 : ℝ) - 1) / 0.35) ^ 2)
    let fpDerivAsc := 0.08 * Real.exp (4 * ((0.85 : ℝ) - 1))
    let stiffAsc := equilibriumStiffness pAsc faDerivAsc fpDerivAsc
    let pDip := benchmarkHillMuscleParams
    let faDerivDip :=
      -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
    let fpDerivDip := 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))
    let stiffDip := equilibriumStiffness pDip faDerivDip fpDerivDip
    (HasFDerivAt (quasiStaticRhs pAsc)
        (Matrix.toLin' (equilibriumJacobian pAsc stiffAsc)).toContinuousLinearMap 0 ∧
      ((equilibriumJacobian pAsc stiffAsc).map (algebraMap ℝ ℂ)).charpoly =
        ∏ s : Bool, ∏ j : Fin (pAsc.numSegments - 1),
          (Polynomial.X - Polynomial.C (stableJacobianEig pAsc stiffAsc s j)) ∧
      (∀ s : Bool, ∀ j : Fin (pAsc.numSegments - 1),
        (stableJacobianEig pAsc stiffAsc s j).re = 0 ∧
          (stableJacobianEig pAsc stiffAsc s j).im ≠ 0) ∧
      Function.Injective (fun pair : Bool × Fin (pAsc.numSegments - 1) ↦
        stableJacobianEig pAsc stiffAsc pair.1 pair.2) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState pAsc.numSegments,
        IsLinearizedSolution pAsc stiffAsc x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε)) ∧
    (HasFDerivAt (quasiStaticRhs pDip)
        (Matrix.toLin' (equilibriumJacobian pDip stiffDip)).toContinuousLinearMap 0 ∧
      ((equilibriumJacobian pDip stiffDip).map (algebraMap ℝ ℂ)).charpoly =
        ∏ s : Bool, ∏ j : Fin (pDip.numSegments - 1),
          (Polynomial.X - Polynomial.C ((unstableJacobianEig pDip stiffDip s j : ℝ) : ℂ)) ∧
      (∀ j : Fin (pDip.numSegments - 1), 0 < unstableJacobianEig pDip stiffDip true j) ∧
      (∀ j : Fin (pDip.numSegments - 1), unstableJacobianEig pDip stiffDip false j < 0) ∧
      (∀ δ > 0, ∀ M : ℝ, ∃ x : ℝ → MuscleState pDip.numSegments,
        IsLinearizedSolution pDip stiffDip x ∧ ‖x 0‖ < δ ∧ ∃ t : ℝ, 0 < t ∧ M < ‖x t‖)) := by
  intro pAsc faDerivAsc fpDerivAsc stiffAsc pDip faDerivDip fpDerivDip stiffDip
  have hstiffAsc_pos : 0 < stiffAsc := by
    dsimp [stiffAsc]
    rw [equilibriumStiffness_def]
    exact benchmarkHillMuscleParams_ascending_stiffness_pos.2
  have hstiffDip_neg : stiffDip < 0 := by
    dsimp [stiffDip]
    rw [equilibriumStiffness_def]
    exact benchmarkHillMuscleParams_dip_stiffness_neg.2
  have hspecAsc := ascendingLimb_spectral_stability pAsc hstiffAsc_pos
  have hspecDip := dipRegion_spectral_instability pDip hstiffDip_neg
  exact ⟨⟨hasFDerivAt_quasiStaticRhs_zero pAsc (hasDerivAt_benchmarkActiveFL 0.85)
      (hasDerivAt_benchmarkPassiveFL 0.85) benchmarkForceVelocity_zero,
    hspecAsc.1, hspecAsc.2.1, hspecAsc.2.2,
      ascendingLimb_linearized_lyapunov_stable pAsc hstiffAsc_pos⟩,
    ⟨hasFDerivAt_quasiStaticRhs_zero pDip (hasDerivAt_benchmarkActiveFL 1.15)
      (hasDerivAt_benchmarkPassiveFL 1.15) benchmarkForceVelocity_zero,
    hspecDip.1, hspecDip.2.1, hspecDip.2.2,
      dipRegion_linearized_lyapunov_unstable pDip hstiffDip_neg⟩⟩

/-- **Unconditional witness 2 (`N = 17`, Neo-Hookean stabilization on the dip region)**:
on `benchmarkHillMuscleParams` (`λ_M = 1.15`, `κ = 10⁶` Pa, `σ₀ = 200` kPa, `ν = 0.499`,
`χ_{BM} = 0.0015`), certifies both unstabilized dip-region Lyapunov instability and stabilized
Fréchet linearization, spectral stability, and Lyapunov stability. -/
theorem witness_neoHookean_dip_stabilization :
    let p := benchmarkHillMuscleParams
    let faDeriv :=
      -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
    let fpDeriv := 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))
    let stiff := equilibriumStiffness p faDeriv fpDeriv
    let pStab := stabilizedHillMuscleParams p 1000000 200000 0.499 0.0015
    let stabStiff := stabilizedIsometricStiffness p 1000000 200000 0.499 0.0015 stiff
      p.overallStretch
    (∀ δ > 0, ∀ M : ℝ, ∃ x : ℝ → MuscleState p.numSegments,
      IsLinearizedSolution p stiff x ∧ ‖x 0‖ < δ ∧ ∃ t : ℝ, 0 < t ∧ M < ‖x t‖) ∧
    (HasFDerivAt (quasiStaticRhs pStab)
        (Matrix.toLin' (equilibriumJacobian pStab stabStiff)).toContinuousLinearMap 0 ∧
      ((equilibriumJacobian pStab stabStiff).map (algebraMap ℝ ℂ)).charpoly =
        ∏ s : Bool, ∏ j : Fin (pStab.numSegments - 1),
          (Polynomial.X - Polynomial.C (stableJacobianEig pStab stabStiff s j)) ∧
      (∀ s : Bool, ∀ j : Fin (pStab.numSegments - 1),
        (stableJacobianEig pStab stabStiff s j).re = 0 ∧
          (stableJacobianEig pStab stabStiff s j).im ≠ 0) ∧
      Function.Injective (fun pair : Bool × Fin (pStab.numSegments - 1) ↦
        stableJacobianEig pStab stabStiff pair.1 pair.2) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState pStab.numSegments,
        IsLinearizedSolution pStab stabStiff x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε)) := by
  intro p faDeriv fpDeriv stiff pStab stabStiff
  have hstiff_neg : stiff < 0 := by
    dsimp [stiff]
    rw [equilibriumStiffness_def]
    exact benchmarkHillMuscleParams_dip_stiffness_neg.2
  have hstab_pos : 0 < stabStiff := by
    dsimp [stabStiff, stiff]
    rw [equilibriumStiffness_def]
    exact benchmarkHillMuscleParams_stabilized_stiffness_pos.2
  have hspec := benchmarkHillMuscleParams_dip_spectral_stabilization
  exact ⟨dipRegion_linearized_lyapunov_unstable p hstiff_neg,
    hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2,
    ascendingLimb_linearized_lyapunov_stable pStab hstab_pos⟩

/-- **Unconditional witness 3 (`N = 17`, full first-order state-space linearization)**:
on a concrete `N = 17` model with smooth even force-velocity curve `F_V(r) = 1 / (1 + r²)`
(`F_V(0) = 1`, `F'_V(0) = 0`), certifies exact Fréchet differentiability of `firstOrderRhs` at
`(0, 0)` with Jacobian `equilibriumJacobian`. -/
theorem witness_firstOrder_full_linearization :
    let pFull : HillMuscleParams :=
      { benchmarkHillMuscleParams with forceVelocity := fun r ↦ 1 / (1 + r ^ 2) }
    let faDeriv :=
      -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
    let fpDeriv := 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))
    HasFDerivAt (firstOrderRhs pFull)
      (Matrix.toLin' (equilibriumJacobian pFull
        (equilibriumStiffness pFull faDeriv fpDeriv))).toContinuousLinearMap 0 := by
  intro pFull faDeriv fpDeriv
  have hFV0 : pFull.forceVelocity 0 = 1 := by norm_num [pFull]
  have hFVd : HasDerivAt pFull.forceVelocity 0 0 := by
    have hden : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).congr_deriv
        (by norm_num)
    exact (hden.inv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [pFull]) |>.congr_deriv (by norm_num)
  exact hasFDerivAt_firstOrderRhs_zero pFull
    (hasDerivAt_benchmarkActiveFL 1.15) (hasDerivAt_benchmarkPassiveFL 1.15) hFV0 hFVd

/-- **Unconditional witness 4 (`N = 17`, post-dip high-stretch regime `λ_M = 1.45`)**:
certifies that past the descending-limb dip region (`λ_M = 1.45`, Section 2.1, Fig. 3 right
and Fig. 6 right), where passive tension rises steeply (`F_P(λ) = 0.02 exp(7.5 (λ - 1))`), both
the Hill-only model `pPost` and the Hill + Neo-Hookean model `pPostStab` (`κ = 10⁶` Pa,
`σ₀ = 200` kPa, `ν = 0.499`, `χ_{BM} = 0.0015`) have strictly positive isometric tangent
stiffness, exact Fréchet derivatives at `(0, 0)`, purely imaginary distinct spectra, and Lyapunov
stability. -/
theorem witness_postDip_stretch_stability :
    let pPost : HillMuscleParams :=
      { benchmarkHillMuscleParams with
        overallStretch := 1.45
        overallStretch_pos := by norm_num
        forcePassive := fun s ↦ 0.02 * Real.exp (7.5 * (s - 1)) }
    let faDerivPost :=
      -2 * (((1.45 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.45 : ℝ) - 1) / 0.35) ^ 2)
    let fpDerivPost := 0.15 * Real.exp (7.5 * ((1.45 : ℝ) - 1))
    let stiffPost := equilibriumStiffness pPost faDerivPost fpDerivPost
    let pPostStab := stabilizedHillMuscleParams pPost 1000000 200000 0.499 0.0015
    let stabStiffPost := stabilizedIsometricStiffness pPost 1000000 200000 0.499 0.0015
      stiffPost pPost.overallStretch
    0 < stiffPost ∧
    0 < stabStiffPost ∧
    (HasFDerivAt (quasiStaticRhs pPost)
        (Matrix.toLin' (equilibriumJacobian pPost stiffPost)).toContinuousLinearMap 0 ∧
      ((equilibriumJacobian pPost stiffPost).map (algebraMap ℝ ℂ)).charpoly =
        ∏ s : Bool, ∏ j : Fin (pPost.numSegments - 1),
          (Polynomial.X - Polynomial.C (stableJacobianEig pPost stiffPost s j)) ∧
      (∀ s : Bool, ∀ j : Fin (pPost.numSegments - 1),
        (stableJacobianEig pPost stiffPost s j).re = 0 ∧
          (stableJacobianEig pPost stiffPost s j).im ≠ 0) ∧
      Function.Injective (fun pair : Bool × Fin (pPost.numSegments - 1) ↦
        stableJacobianEig pPost stiffPost pair.1 pair.2) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState pPost.numSegments,
        IsLinearizedSolution pPost stiffPost x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε)) ∧
    (HasFDerivAt (quasiStaticRhs pPostStab)
        (Matrix.toLin' (equilibriumJacobian pPostStab stabStiffPost)).toContinuousLinearMap 0 ∧
      ((equilibriumJacobian pPostStab stabStiffPost).map (algebraMap ℝ ℂ)).charpoly =
        ∏ s : Bool, ∏ j : Fin (pPostStab.numSegments - 1),
          (Polynomial.X - Polynomial.C (stableJacobianEig pPostStab stabStiffPost s j)) ∧
      (∀ s : Bool, ∀ j : Fin (pPostStab.numSegments - 1),
        (stableJacobianEig pPostStab stabStiffPost s j).re = 0 ∧
          (stableJacobianEig pPostStab stabStiffPost s j).im ≠ 0) ∧
      Function.Injective (fun pair : Bool × Fin (pPostStab.numSegments - 1) ↦
        stableJacobianEig pPostStab stabStiffPost pair.1 pair.2) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → MuscleState pPostStab.numSegments,
        IsLinearizedSolution pPostStab stabStiffPost x → ‖x 0‖ < δ → ∀ t : ℝ, ‖x t‖ < ε)) := by
  intro pPost faDerivPost fpDerivPost stiffPost pPostStab stabStiffPost
  have hstretch : 1 < pPost.overallStretch := by change (1 : ℝ) < 1.45; norm_num
  have hFA : HasDerivAt pPost.forceActive faDerivPost pPost.overallStretch := by
    change HasDerivAt benchmarkActiveFL faDerivPost 1.45
    exact hasDerivAt_benchmarkActiveFL 1.45
  have hFP : HasDerivAt pPost.forcePassive fpDerivPost pPost.overallStretch := by
    change HasDerivAt (fun s : ℝ ↦ 0.02 * Real.exp (7.5 * (s - 1))) fpDerivPost 1.45
    have hlin : HasDerivAt (fun s : ℝ ↦ 7.5 * (s - 1)) (7.5 * 1) (1.45 : ℝ) :=
      ((hasDerivAt_id (1.45 : ℝ)).sub_const 1).const_mul 7.5
    refine (hlin.exp.const_mul 0.02).congr_deriv ?_
    dsimp [fpDerivPost]; ring
  have hFV0 : pPost.forceVelocity 0 = 1 := benchmarkForceVelocity_zero
  have hexp_fa_le : Real.exp (-(((1.45 : ℝ) - 1) / 0.35) ^ 2) ≤ 49 / 130 := by
    have hpos_arg : (130 / 49 : ℝ) ≤ Real.exp ((((1.45 : ℝ) - 1) / 0.35) ^ 2) := by
      linarith [Real.add_one_le_exp ((((1.45 : ℝ) - 1) / 0.35) ^ 2),
        show ((((1.45 : ℝ) - 1) / 0.35) ^ 2) + 1 = (130 / 49 : ℝ) by norm_num]
    have hprod : Real.exp ((((1.45 : ℝ) - 1) / 0.35) ^ 2) *
        Real.exp (-(((1.45 : ℝ) - 1) / 0.35) ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(((1.45 : ℝ) - 1) / 0.35) ^ 2)]
  have hfa_ge : -(36 / 13 : ℝ) ≤ faDerivPost := by
    dsimp [faDerivPost]
    rw [show -2 * (((1.45 : ℝ) - 1) / 0.35 ^ 2) = -(360 / 49 : ℝ) by norm_num]
    nlinarith
  have hexp_fp_ge : ((9 / 8 : ℝ) ^ 27) ≤ Real.exp (7.5 * ((1.45 : ℝ) - 1)) := by
    have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) h1 27
    rwa [← Real.exp_nat_mul, show (27 : ℕ) * (1 / 8 : ℝ) = 7.5 * ((1.45 : ℝ) - 1) by norm_num]
      at hpow
  have hfp_ge : (36 / 13 : ℝ) < fpDerivPost := by
    dsimp [fpDerivPost]
    nlinarith [show (36 / 13 : ℝ) < 0.15 * (9 / 8 : ℝ) ^ 27 by norm_num]
  have hstiffPost_pos : 0 < stiffPost := by
    dsimp [stiffPost]
    rw [equilibriumStiffness_def]
    change 0 < (525 : ℝ) * (faDerivPost + fpDerivPost)
    linarith
  have hNH_pos :
      0 < neoHookeanForceDeriv pPost.maxIsometricForce 1000000 200000 0.499
        pPost.overallStretch := by
    change 0 < neoHookeanForceDeriv 525 1000000 200000 0.499 1.45
    exact neoHookeanForceDeriv_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (le_trans (by norm_num : (1.45 : ℝ) ≤ 2) (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hstabStiffPost_pos : 0 < stabStiffPost := by
    dsimp [stabStiffPost]
    rw [stabilizedIsometricStiffness_def]
    nlinarith
  have hspecPost := ascendingLimb_spectral_stability pPost hstiffPost_pos
  have hstab := neoHookean_dip_spectral_stabilization pPost
    (bulkModulus := 1000000) (maxStress := 200000) (nu := 0.499) (baseFraction := 0.0015)
    (dipSlope := 0) hstretch hFA hFP hFV0
    le_rfl hNH_pos (by linarith) le_rfl (by norm_num) (by norm_num)
  exact ⟨hstiffPost_pos, hstabStiffPost_pos,
    ⟨hasFDerivAt_quasiStaticRhs_zero pPost hFA hFP hFV0,
      hspecPost.1, hspecPost.2.1, hspecPost.2.2,
      ascendingLimb_linearized_lyapunov_stable pPost hstiffPost_pos⟩,
    ⟨hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2,
      ascendingLimb_linearized_lyapunov_stable pPostStab hstabStiffPost_pos⟩⟩

end Papers.arxiv_2601_05275
