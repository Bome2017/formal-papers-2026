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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass-Enhanced Multi-Body Hill-Type Skeletal Muscle Model

Formalizes the one-dimensional in-series multi-body skeletal muscle model of Section 2 of
Almonacid, Nigam, and Wakeling (`arXiv:2601.05275v1`):

- **Model parameters (`HillMuscleParams`)**: `N` contractile units connected in series via
  `N - 1` interior point masses `mᵢ = m / (N - 1)`, optimal segment length
  `l_s^{opt} = L_M^{opt} / N`, isometric muscle length `L_M = λ_M L_M^{opt}`, maximum isometric
  force `F₀`, maximum strain rate `ε̇₀`, and constitutive curves `F_A`, `F_P`, `F_V`.
- **Segment kinematics (`paddedDisplacement`, `segmentStretch`, `segmentLength`,
  `segmentStrainRate`)**: discrete stretches and strain rates for isometric contractions
  (equations `(2.1)`–`(2.4)`), isometric length conservation `∑ᵢ λᵢ(u) = N λ_M`, and time-derivative
  consistency `ε̇ᵢ = (1 / ε̇₀) dλᵢ/dt`.
- **Hill constitutive force and second-order ODE dynamics (`hillForce`,
  `isometricHillAcc`, `IsIsometricHillSolution`)**: equation `(2.7)` and the coupled second-order
  system `(2.5)`, together with exact equilibrium verification at `(u, u̇) = (0, 0)` and a
  concrete physiological instantiation matching Section 2.1.

## Main declarations

- `Papers.arxiv_2601_05275.HillMuscleParams`: parameters and constitutive curves of the
  `N`-segment Hill-type muscle model.
- `Papers.arxiv_2601_05275.paddedDisplacement`, `Papers.arxiv_2601_05275.segmentStretch`,
  `Papers.arxiv_2601_05275.segmentLength`, `Papers.arxiv_2601_05275.segmentStrainRate`:
  boundary-padded displacements, segment stretches, lengths, and strain rates.
- `Papers.arxiv_2601_05275.sum_segmentStretch_eq`,
  `Papers.arxiv_2601_05275.sum_segmentLength_eq`,
  `Papers.arxiv_2601_05275.hasDerivAt_segmentStretch`: isometric length conservation and
  time-derivative identity for segment stretches.
- `Papers.arxiv_2601_05275.hillForce`, `Papers.arxiv_2601_05275.isometricHillAcc`,
  `Papers.arxiv_2601_05275.IsIsometricHillSolution`,
  `Papers.arxiv_2601_05275.zero_isIsometricHillSolution`: Hill force law, multi-body ODE
  system, and equilibrium verification at zero displacement and velocity.
- `Papers.arxiv_2601_05275.benchmarkHillMuscleParams`: concrete non-degenerate physiological
  parameter set (`N = 17`, `L_M^{opt} = 0.3`, `F₀ = 525`, `ε̇₀ = 5`, `λ_M = 1.15`).

## Source correspondence

Corresponds to `stability-paper.tex`, Section 2, equations `(2.1)`–`(2.7)`, and Section 2.1.

## Formalization notes

None in the equations formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Multi-Body Hill Muscle Parameters -/

/-- Parameters and constitutive force curves for an `N`-segment mass-enhanced 1D Hill-type
skeletal muscle model undergoing isometric contraction. -/
structure HillMuscleParams where
  /-- Number of contractile units `N`. -/
  numSegments : ℕ
  /-- Total muscle mass `m > 0`. -/
  totalMass : ℝ
  /-- Optimal whole-muscle length `L_M^{opt} > 0`. -/
  optLength : ℝ
  /-- Maximum isometric force `F₀ > 0`. -/
  maxIsometricForce : ℝ
  /-- Maximum unloaded strain rate `ε̇₀ > 0`. -/
  maxStrainRate : ℝ
  /-- Prescribed whole-muscle stretch `λ_M > 0`. -/
  overallStretch : ℝ
  /-- Active force-length curve `F_A(λ)`. -/
  forceActive : ℝ → ℝ
  /-- Passive force-length curve `F_P(λ)`. -/
  forcePassive : ℝ → ℝ
  /-- Force-velocity curve `F_V(ε̇)`. -/
  forceVelocity : ℝ → ℝ
  /-- At least two contractile units (`2 ≤ N`) so interior point masses exist. -/
  two_le_numSegments : 2 ≤ numSegments
  /-- Total muscle mass is positive. -/
  totalMass_pos : 0 < totalMass
  /-- Optimal muscle length is positive. -/
  optLength_pos : 0 < optLength
  /-- Maximum isometric force is positive. -/
  maxIsometricForce_pos : 0 < maxIsometricForce
  /-- Maximum strain rate is positive. -/
  maxStrainRate_pos : 0 < maxStrainRate
  /-- Prescribed muscle stretch is positive. -/
  overallStretch_pos : 0 < overallStretch

namespace HillMuscleParams

/-- Interior point mass `mᵢ = m / (N - 1)` between adjacent contractile units. -/
noncomputable def segmentMass (p : HillMuscleParams) : ℝ :=
  p.totalMass / ((p.numSegments - 1 : ℕ) : ℝ)

/-- Optimal length `l_s^{opt} = L_M^{opt} / N` of a single contractile unit. -/
noncomputable def optSegmentLength (p : HillMuscleParams) : ℝ :=
  p.optLength / (p.numSegments : ℝ)

/-- Fixed total muscle length `L_M = λ_M L_M^{opt}` during an isometric contraction. -/
def muscleLength (p : HillMuscleParams) : ℝ :=
  p.overallStretch * p.optLength

/-- Initial equilibrium length `lᵢ(0) = λ_M l_s^{opt}` of each contractile unit. -/
noncomputable def initialSegmentLength (p : HillMuscleParams) : ℝ :=
  p.overallStretch * p.optSegmentLength

theorem segmentMass_def (p : HillMuscleParams) :
    p.segmentMass = p.totalMass / ((p.numSegments - 1 : ℕ) : ℝ) := rfl

theorem optSegmentLength_def (p : HillMuscleParams) :
    p.optSegmentLength = p.optLength / (p.numSegments : ℝ) := rfl

theorem muscleLength_def (p : HillMuscleParams) :
    p.muscleLength = p.overallStretch * p.optLength := rfl

theorem initialSegmentLength_def (p : HillMuscleParams) :
    p.initialSegmentLength = p.overallStretch * p.optSegmentLength := rfl

theorem segmentMass_pos (p : HillMuscleParams) : 0 < p.segmentMass := by
  have hN : 0 < ((p.numSegments - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := p.two_le_numSegments; omega : 0 < p.numSegments - 1)
  exact div_pos p.totalMass_pos hN

theorem optSegmentLength_pos (p : HillMuscleParams) : 0 < p.optSegmentLength := by
  have hN : 0 < (p.numSegments : ℝ) := by
    exact_mod_cast (by have := p.two_le_numSegments; omega : 0 < p.numSegments)
  exact div_pos p.optLength_pos hN

theorem optSegmentLength_ne_zero (p : HillMuscleParams) : p.optSegmentLength ≠ 0 :=
  ne_of_gt p.optSegmentLength_pos

theorem maxStrainRate_ne_zero (p : HillMuscleParams) : p.maxStrainRate ≠ 0 :=
  ne_of_gt p.maxStrainRate_pos

theorem segmentMass_ne_zero (p : HillMuscleParams) : p.segmentMass ≠ 0 :=
  ne_of_gt p.segmentMass_pos

/-- Sum of initial equilibrium segment lengths equals `L_M = λ_M L_M^{opt}`. -/
theorem sum_initialSegmentLength (p : HillMuscleParams) :
    (∑ _ : Fin p.numSegments, p.initialSegmentLength) = p.muscleLength := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    initialSegmentLength_def, optSegmentLength_def, muscleLength_def]
  have hN : (p.numSegments : ℝ) ≠ 0 := by
    exact_mod_cast (by have := p.two_le_numSegments; omega : p.numSegments ≠ 0)
  field_simp

end HillMuscleParams

/-! ### 2. Boundary-Padded Displacements, Stretches, and Strain Rates -/

/-- Boundary-padded nodal displacement `ũ : Fin (N + 1) → ℝ` with fixed ends `ũ(0) = 0` and
`ũ(N) = 0`, agreeing with interior mass displacements `u(i)` at nodes `1 ≤ i ≤ N - 1`. -/
def paddedDisplacement (N : ℕ) (u : Fin (N - 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  if _ : 0 < k.1 then
    if h2 : k.1 - 1 < N - 1 then u ⟨k.1 - 1, h2⟩ else 0
  else 0

theorem paddedDisplacement_def (N : ℕ) (u : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    paddedDisplacement N u k =
      if _ : 0 < k.1 then
        if h2 : k.1 - 1 < N - 1 then u ⟨k.1 - 1, h2⟩ else 0
      else 0 := rfl

@[simp]
theorem paddedDisplacement_zero (N : ℕ) (u : Fin (N - 1) → ℝ) :
    paddedDisplacement N u 0 = 0 := by
  simp [paddedDisplacement]

@[simp]
theorem paddedDisplacement_last (N : ℕ) (u : Fin (N - 1) → ℝ) :
    paddedDisplacement N u (Fin.last N) = 0 := by
  simp [paddedDisplacement]

@[simp]
theorem paddedDisplacement_interior {N : ℕ} (u : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    paddedDisplacement N u ⟨i.1 + 1, by omega⟩ = u i := by
  have hi : i.1 < N - 1 := i.isLt
  simp [paddedDisplacement, hi]

@[simp]
theorem paddedDisplacement_map_zero (N : ℕ) (k : Fin (N + 1)) :
    paddedDisplacement N 0 k = 0 := by
  simp only [paddedDisplacement, Pi.zero_apply]
  split_ifs <;> rfl

/-- Segment stretch `λᵢ(u) = (ũᵢ - ũ_{i-1}) / l_s^{opt} + λ_M` for `i = 1, ..., N`
(equation `(2.3)`). -/
noncomputable def segmentStretch (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) : ℝ :=
  (paddedDisplacement p.numSegments u k.succ - paddedDisplacement p.numSegments u k.castSucc) /
    p.optSegmentLength + p.overallStretch

theorem segmentStretch_def (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) :
    segmentStretch p u k =
      (paddedDisplacement p.numSegments u k.succ - paddedDisplacement p.numSegments u k.castSucc) /
        p.optSegmentLength + p.overallStretch := rfl

/-- First segment stretch `λ₁(u) = u₁ / l_s^{opt} + λ_M` (equation `(2.3a)`). -/
theorem segmentStretch_zero (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ) :
    segmentStretch p u ⟨0, by have := p.two_le_numSegments; omega⟩ =
      u ⟨0, by have := p.two_le_numSegments; omega⟩ / p.optSegmentLength + p.overallStretch := by
  have h0 : (⟨0, by have := p.two_le_numSegments; omega⟩ : Fin p.numSegments).castSucc = 0 := rfl
  have h1 : (⟨0, by have := p.two_le_numSegments; omega⟩ : Fin p.numSegments).succ =
      ⟨(⟨0, by have := p.two_le_numSegments; omega⟩ : Fin (p.numSegments - 1)).1 + 1,
        by have := p.two_le_numSegments; omega⟩ := rfl
  rw [segmentStretch_def, h0, h1, paddedDisplacement_zero, paddedDisplacement_interior, sub_zero]

/-- Interior segment stretch `λᵢ(u) = (uᵢ - u_{i-1}) / l_s^{opt} + λ_M` (equation `(2.3b)`). -/
theorem segmentStretch_interior (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < p.numSegments - 1) :
    segmentStretch p u ⟨i, by omega⟩ =
      (u ⟨i, hi2⟩ - u ⟨i - 1, by omega⟩) / p.optSegmentLength + p.overallStretch := by
  have hsucc : (⟨i, by omega⟩ : Fin p.numSegments).succ =
      ⟨(⟨i, hi2⟩ : Fin (p.numSegments - 1)).1 + 1, by omega⟩ := rfl
  have hcast : (⟨i, by omega⟩ : Fin p.numSegments).castSucc =
      ⟨(⟨i - 1, by omega⟩ : Fin (p.numSegments - 1)).1 + 1, by omega⟩ := by
    ext; dsimp; omega
  rw [segmentStretch_def, hsucc, hcast, paddedDisplacement_interior, paddedDisplacement_interior]

/-- Last segment stretch `λ_N(u) = (-u_{N-1}) / l_s^{opt} + λ_M` (equation `(2.3c)`). -/
theorem segmentStretch_last (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ) :
    segmentStretch p u ⟨p.numSegments - 1, by have := p.two_le_numSegments; omega⟩ =
      (-u ⟨p.numSegments - 2, by have := p.two_le_numSegments; omega⟩) / p.optSegmentLength +
        p.overallStretch := by
  have hN := p.two_le_numSegments
  have hsucc : (⟨p.numSegments - 1, by omega⟩ : Fin p.numSegments).succ =
      Fin.last p.numSegments := by
    ext; dsimp [Fin.last]; omega
  have hcast : (⟨p.numSegments - 1, by omega⟩ : Fin p.numSegments).castSucc =
      ⟨(⟨p.numSegments - 2, by omega⟩ : Fin (p.numSegments - 1)).1 + 1, by omega⟩ := by
    ext; dsimp; omega
  rw [segmentStretch_def, hsucc, hcast, paddedDisplacement_last, paddedDisplacement_interior,
    zero_sub]

/-- At zero displacement `u = 0`, every segment stretch equals `λ_M`. -/
@[simp]
theorem segmentStretch_zero_disp (p : HillMuscleParams) (k : Fin p.numSegments) :
    segmentStretch p 0 k = p.overallStretch := by
  simp [segmentStretch_def]

private lemma sum_fin_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ k : Fin n, (f k.succ.castSucc - f k.castSucc.castSucc) := rfl
    rw [hsum, ih (fun j ↦ f j.castSucc)]
    simp [Fin.last]

/-- Total segment stretch is conserved during isometric contractions: `∑ᵢ λᵢ(u) = N λ_M`. -/
theorem sum_segmentStretch_eq (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ) :
    (∑ k : Fin p.numSegments, segmentStretch p u k) =
      (p.numSegments : ℝ) * p.overallStretch := by
  simp_rw [segmentStretch_def, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  have htel : (∑ k : Fin p.numSegments,
      (paddedDisplacement p.numSegments u k.succ -
        paddedDisplacement p.numSegments u k.castSucc)) = 0 := by
    rw [sum_fin_succ_sub_castSucc (paddedDisplacement p.numSegments u),
      paddedDisplacement_last, paddedDisplacement_zero, sub_self]
  rw [htel, zero_mul, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Deformed length `lᵢ(u) = λᵢ(u) l_s^{opt}` of each contractile unit
(equations `(2.1)`–`(2.2)`). -/
noncomputable def segmentLength (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) : ℝ :=
  segmentStretch p u k * p.optSegmentLength

theorem segmentLength_def (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) :
    segmentLength p u k = segmentStretch p u k * p.optSegmentLength := rfl

theorem segmentLength_eq_initial_add_diff (p : HillMuscleParams)
    (u : Fin (p.numSegments - 1) → ℝ) (k : Fin p.numSegments) :
    segmentLength p u k = p.initialSegmentLength +
      (paddedDisplacement p.numSegments u k.succ -
        paddedDisplacement p.numSegments u k.castSucc) := by
  rw [segmentLength_def, segmentStretch_def, add_mul,
    div_mul_cancel₀ _ p.optSegmentLength_ne_zero, HillMuscleParams.initialSegmentLength_def,
    add_comm]

/-- Sum of all deformed segment lengths equals the fixed isometric muscle length `L_M`. -/
theorem sum_segmentLength_eq (p : HillMuscleParams) (u : Fin (p.numSegments - 1) → ℝ) :
    (∑ k : Fin p.numSegments, segmentLength p u k) = p.muscleLength := by
  simp_rw [segmentLength_def]
  rw [← Finset.sum_mul, sum_segmentStretch_eq, HillMuscleParams.optSegmentLength_def,
    HillMuscleParams.muscleLength_def]
  have hN : (p.numSegments : ℝ) ≠ 0 := by
    exact_mod_cast (by have := p.two_le_numSegments; omega : p.numSegments ≠ 0)
  field_simp

/-- Normalized segment strain rate `ε̇ᵢ(v) = (ṽᵢ - ṽ_{i-1}) / (ε̇₀ l_s^{opt})`
(equation `(2.4)`). -/
noncomputable def segmentStrainRate (p : HillMuscleParams) (v : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) : ℝ :=
  (paddedDisplacement p.numSegments v k.succ - paddedDisplacement p.numSegments v k.castSucc) /
    (p.maxStrainRate * p.optSegmentLength)

theorem segmentStrainRate_def (p : HillMuscleParams) (v : Fin (p.numSegments - 1) → ℝ)
    (k : Fin p.numSegments) :
    segmentStrainRate p v k =
      (paddedDisplacement p.numSegments v k.succ - paddedDisplacement p.numSegments v k.castSucc) /
        (p.maxStrainRate * p.optSegmentLength) := rfl

@[simp]
theorem segmentStrainRate_zero_vel (p : HillMuscleParams) (k : Fin p.numSegments) :
    segmentStrainRate p 0 k = 0 := by
  simp [segmentStrainRate_def]

private lemma hasDerivAt_paddedDisplacement {N : ℕ}
    {u : ℝ → Fin (N - 1) → ℝ} {v : Fin (N - 1) → ℝ} {t : ℝ}
    (hu : ∀ i : Fin (N - 1), HasDerivAt (fun s ↦ u s i) (v i) t) (k : Fin (N + 1)) :
    HasDerivAt (fun s ↦ paddedDisplacement N (u s) k) (paddedDisplacement N v k) t := by
  by_cases h1 : 0 < k.1
  · by_cases h2 : k.1 - 1 < N - 1
    · have hfun : (fun s ↦ paddedDisplacement N (u s) k) = fun s ↦ u s ⟨k.1 - 1, h2⟩ := by
        ext s; simp [paddedDisplacement, h1, h2]
      have hval : paddedDisplacement N v k = v ⟨k.1 - 1, h2⟩ := by
        simp [paddedDisplacement, h1, h2]
      rw [hfun, hval]
      exact hu ⟨k.1 - 1, h2⟩
    · have hfun : (fun s ↦ paddedDisplacement N (u s) k) = fun _ ↦ 0 := by
        ext s; simp [paddedDisplacement, h1, h2]
      have hval : paddedDisplacement N v k = 0 := by
        simp [paddedDisplacement, h1, h2]
      rw [hfun, hval]
      exact hasDerivAt_const t 0
  · have hfun : (fun s ↦ paddedDisplacement N (u s) k) = fun _ ↦ 0 := by
      ext s; simp [paddedDisplacement, h1]
    have hval : paddedDisplacement N v k = 0 := by
      simp [paddedDisplacement, h1]
    rw [hfun, hval]
    exact hasDerivAt_const t 0

/-- Time derivative identity `ε̇ᵢ(t) = (1 / ε̇₀) dλᵢ/dt` connecting `segmentStretch` and
`segmentStrainRate` (equation `(2.4)`). -/
theorem hasDerivAt_segmentStretch (p : HillMuscleParams)
    {u : ℝ → Fin (p.numSegments - 1) → ℝ} {v : Fin (p.numSegments - 1) → ℝ} {t : ℝ}
    (hu : ∀ i : Fin (p.numSegments - 1), HasDerivAt (fun s ↦ u s i) (v i) t)
    (k : Fin p.numSegments) :
    HasDerivAt (fun s ↦ (1 / p.maxStrainRate) * segmentStretch p (u s) k)
      (segmentStrainRate p v k) t := by
  have hd_diff := (hasDerivAt_paddedDisplacement hu k.succ).sub
    (hasDerivAt_paddedDisplacement hu k.castSucc)
  have hd_stretch : HasDerivAt (fun s ↦ segmentStretch p (u s) k)
      ((paddedDisplacement p.numSegments v k.succ -
        paddedDisplacement p.numSegments v k.castSucc) / p.optSegmentLength) t := by
    simpa [segmentStretch_def] using
      (hd_diff.div_const p.optSegmentLength).add_const p.overallStretch
  have hd_scaled := hd_stretch.const_mul (1 / p.maxStrainRate)
  have hval : (1 / p.maxStrainRate) *
      ((paddedDisplacement p.numSegments v k.succ -
        paddedDisplacement p.numSegments v k.castSucc) / p.optSegmentLength) =
      segmentStrainRate p v k := by
    rw [segmentStrainRate_def]
    ring
  rwa [hval] at hd_scaled

/-! ### 3. Hill Force Law and Multi-Body ODE Dynamics -/

/-- Total Hill-type muscle force `F(λ, ε̇) = F₀ { F_A(λ) F_V(ε̇) + F_P(λ) }`
(equation `(2.7)`). -/
def hillForce (p : HillMuscleParams) (stretch strainRate : ℝ) : ℝ :=
  p.maxIsometricForce * (p.forceActive stretch * p.forceVelocity strainRate +
    p.forcePassive stretch)

theorem hillForce_def (p : HillMuscleParams) (stretch strainRate : ℝ) :
    hillForce p stretch strainRate =
      p.maxIsometricForce * (p.forceActive stretch * p.forceVelocity strainRate +
        p.forcePassive stretch) := rfl

/-- Dimensionless Hill force `F̂(λ, ε̇) = F(λ, ε̇) / F₀ = F_A(λ) F_V(ε̇) + F_P(λ)`
(equation `(2.17)`). -/
def normalizedHillForce (p : HillMuscleParams) (stretch strainRate : ℝ) : ℝ :=
  p.forceActive stretch * p.forceVelocity strainRate + p.forcePassive stretch

theorem normalizedHillForce_def (p : HillMuscleParams) (stretch strainRate : ℝ) :
    normalizedHillForce p stretch strainRate =
      p.forceActive stretch * p.forceVelocity strainRate + p.forcePassive stretch := rfl

theorem hillForce_eq_mul_normalized (p : HillMuscleParams) (stretch strainRate : ℝ) :
    hillForce p stretch strainRate =
      p.maxIsometricForce * normalizedHillForce p stretch strainRate := rfl

/-- Isometric acceleration `(F(λ_{i+1}, ε̇_{i+1}) - F(λᵢ, ε̇ᵢ)) / mᵢ` of interior mass `i`
in the multi-body Hill model (equation `(2.5)`). -/
noncomputable def isometricHillAcc (p : HillMuscleParams)
    (u v : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) : ℝ :=
  let k₀ : Fin p.numSegments := ⟨i.1, by omega⟩
  let k₁ : Fin p.numSegments := ⟨i.1 + 1, by omega⟩
  (hillForce p (segmentStretch p u k₁) (segmentStrainRate p v k₁) -
    hillForce p (segmentStretch p u k₀) (segmentStrainRate p v k₀)) / p.segmentMass

theorem isometricHillAcc_def (p : HillMuscleParams)
    (u v : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) :
    isometricHillAcc p u v i =
      (hillForce p (segmentStretch p u ⟨i.1 + 1, by omega⟩)
          (segmentStrainRate p v ⟨i.1 + 1, by omega⟩) -
        hillForce p (segmentStretch p u ⟨i.1, by omega⟩)
          (segmentStrainRate p v ⟨i.1, by omega⟩)) / p.segmentMass := rfl

/-- At uniform equilibrium `(u, v) = (0, 0)`, every interior mass acceleration vanishes. -/
@[simp]
theorem isometricHillAcc_zero (p : HillMuscleParams) (i : Fin (p.numSegments - 1)) :
    isometricHillAcc p 0 0 i = 0 := by
  simp [isometricHillAcc_def]

/-- Predicate that a twice-differentiable trajectory `u : ℝ → Fin (N - 1) → ℝ` solves the
mass-enhanced Hill-type ODE system `(2.5)` for isometric contractions. -/
def IsIsometricHillSolution (p : HillMuscleParams)
    (u v : ℝ → Fin (p.numSegments - 1) → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin (p.numSegments - 1),
    HasDerivAt (fun s ↦ u s i) (v t i) t ∧
      HasDerivAt (fun s ↦ v s i) (isometricHillAcc p (u t) (v t) i) t

/-- The homogeneous equilibrium `(u(t), u̇(t)) = (0, 0)` is an exact solution of the
multi-body Hill ODE system `(2.5)` for any constitutive curves `F_A, F_P, F_V`. -/
theorem zero_isIsometricHillSolution (p : HillMuscleParams) :
    IsIsometricHillSolution p (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro t i
  refine ⟨hasDerivAt_const t 0, ?_⟩
  have hacc : isometricHillAcc p (fun _ ↦ 0) (fun _ ↦ 0) i = 0 := isometricHillAcc_zero p i
  rw [hacc]
  exact hasDerivAt_const t 0

/-! ### 4. Concrete Physiological Benchmark Instantiation -/

/-- Smooth Gaussian-like active force-length curve `F_A(λ) = exp(-((λ - 1) / 0.35)^2)` peaking at
`λ = 1` with negative slope for `λ > 1`. -/
noncomputable def benchmarkActiveFL (stretch : ℝ) : ℝ :=
  Real.exp (-((stretch - 1) / 0.35) ^ 2)

theorem benchmarkActiveFL_def (stretch : ℝ) :
    benchmarkActiveFL stretch = Real.exp (-((stretch - 1) / 0.35) ^ 2) := rfl

/-- Smooth convex passive force-length curve `F_P(λ) = 0.02 * exp(4 * (λ - 1))`. -/
noncomputable def benchmarkPassiveFL (stretch : ℝ) : ℝ :=
  0.02 * Real.exp (4 * (stretch - 1))

theorem benchmarkPassiveFL_def (stretch : ℝ) :
    benchmarkPassiveFL stretch = 0.02 * Real.exp (4 * (stretch - 1)) := rfl

/-- Smooth Hill force-velocity curve `F_V(ε̇) = (1 + ε̇) / (1 + 4 ε̇^2)` with `F_V(0) = 1`. -/
noncomputable def benchmarkForceVelocity (strainRate : ℝ) : ℝ :=
  (1 + strainRate) / (1 + 4 * strainRate ^ 2)

theorem benchmarkForceVelocity_def (strainRate : ℝ) :
    benchmarkForceVelocity strainRate = (1 + strainRate) / (1 + 4 * strainRate ^ 2) := rfl

/-- Concrete non-degenerate parameter instance matching Section 2.1 (`N = 17`, `L_M^{opt} = 0.3` m,
`F₀ = 525` N, `ε̇₀ = 5` s⁻¹, `λ_M = 1.15`). -/
noncomputable def benchmarkHillMuscleParams : HillMuscleParams where
  numSegments := 17
  totalMass := 0.1
  optLength := 0.3
  maxIsometricForce := 525
  maxStrainRate := 5
  overallStretch := 1.15
  forceActive := benchmarkActiveFL
  forcePassive := benchmarkPassiveFL
  forceVelocity := benchmarkForceVelocity
  two_le_numSegments := by norm_num
  totalMass_pos := by norm_num
  optLength_pos := by norm_num
  maxIsometricForce_pos := by norm_num
  maxStrainRate_pos := by norm_num
  overallStretch_pos := by norm_num

@[simp]
theorem benchmarkHillMuscleParams_numSegments : benchmarkHillMuscleParams.numSegments = 17 := rfl

@[simp]
theorem benchmarkHillMuscleParams_totalMass : benchmarkHillMuscleParams.totalMass = 0.1 := rfl

@[simp]
theorem benchmarkHillMuscleParams_optLength : benchmarkHillMuscleParams.optLength = 0.3 := rfl

@[simp]
theorem benchmarkHillMuscleParams_maxIsometricForce :
    benchmarkHillMuscleParams.maxIsometricForce = 525 := rfl

@[simp]
theorem benchmarkHillMuscleParams_maxStrainRate : benchmarkHillMuscleParams.maxStrainRate = 5 := rfl

@[simp]
theorem benchmarkHillMuscleParams_overallStretch :
    benchmarkHillMuscleParams.overallStretch = 1.15 := rfl

@[simp]
theorem benchmarkHillMuscleParams_forceActive :
    benchmarkHillMuscleParams.forceActive = benchmarkActiveFL := rfl

@[simp]
theorem benchmarkHillMuscleParams_forcePassive :
    benchmarkHillMuscleParams.forcePassive = benchmarkPassiveFL := rfl

@[simp]
theorem benchmarkHillMuscleParams_forceVelocity :
    benchmarkHillMuscleParams.forceVelocity = benchmarkForceVelocity := rfl

end Papers.arxiv_2601_05275
