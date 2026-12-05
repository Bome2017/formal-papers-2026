module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei
   Chen, "Revealing dynamics of non-autonomous complex systems from data", arXiv:2605.13878
   (v1), https://arxiv.org/abs/2605.13878. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sign-Driven Parameter Evolution and Affine Reparameterization

Discrete-time sign-driven parameter trajectories and exact affine reparameterization formulas
from Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, and Wei Chen, *"Revealing dynamics of non-autonomous
complex systems from data"* (`arXiv:2605.13878v1`), Section "Overview of optimal basis inference
framework" and Section "Equivalence theorem for basis functions" (Equations (1)--(3)).

## Main definitions and results

* `Papers.«arxiv-2605.13878».IsBinarySignSequence`: binary step-sign sequences $s_i \in \{+1, -1\}$.
* `Papers.«arxiv-2605.13878».cumSignSum`: cumulative sign sum $S_m = \sum_{i < m} s_i$.
* `Papers.«arxiv-2605.13878».stepTrajectory`, `forcingTrajectory`, `auxDrivingTrajectory`:
  step-driven parameter evolutions $\phi_{j,i+1} = \phi_{j,i} + s_i \Delta\phi_j$ and
  $\nu_{i+1} = \nu_i + s_i \Delta\nu$.
* `Papers.«arxiv-2605.13878».affineReparam`: the affine map
  $\nu \mapsto \frac{\Delta\phi}{\Delta\nu}(\nu - \nu_1) + \phi_1$.
* `Papers.«arxiv-2605.13878».stepRatio_eq`: step-ratio identity (Equation (1)).
* `Papers.«arxiv-2605.13878».cumRatio_eq`: cumulative-ratio identity (Equation (2)).
* `Papers.«arxiv-2605.13878».forcing_eq_affineReparam_auxDriving`: exact affine recovery of
  every forcing parameter from the single auxiliary driving variable $\nu$ (Equation (3)).
* `Papers.«arxiv-2605.13878».auxDriving_eq_affineReparam_forcing`: inverse affine recovery of
  $\nu$ from any non-constant forcing component $\phi_{j_0}$.
-/

public section

namespace Papers.arxiv_2605_13878

/-! ### Binary sign sequences and cumulative step sums -/

/-- A step-sign sequence `s : Fin (T - 1) → ℝ` is binary if every step takes values in
`{+1, -1}` (`3paper.tex`, Section "Overview of optimal basis inference framework"). -/
def IsBinarySignSequence {T : ℕ} (s : Fin (T - 1) → ℝ) : Prop :=
  ∀ i : Fin (T - 1), s i = 1 ∨ s i = -1

theorem isBinarySignSequence_def {T : ℕ} (s : Fin (T - 1) → ℝ) :
    IsBinarySignSequence s ↔ ∀ i : Fin (T - 1), s i = 1 ∨ s i = -1 := by
  unfold IsBinarySignSequence
  rfl

@[simp]
theorem isBinarySignSequence_iff {T : ℕ} {s : Fin (T - 1) → ℝ} :
    IsBinarySignSequence s ↔ ∀ i : Fin (T - 1), s i = 1 ∨ s i = -1 :=
  isBinarySignSequence_def s

/-- Every binary sign sequence satisfies `s i ^ 2 = 1` at each step. -/
theorem IsBinarySignSequence.sq_eq_one {T : ℕ} {s : Fin (T - 1) → ℝ}
    (hs : IsBinarySignSequence s) (i : Fin (T - 1)) : s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

/-- Cumulative sign sum $S_m = \sum_{r < m} s_r$ at discrete sample index `m : Fin T`. -/
def cumSignSum {T : ℕ} (s : Fin (T - 1) → ℝ) (m : Fin T) : ℝ :=
  ∑ r : Fin m.1, s ⟨r.1, by omega⟩

theorem cumSignSum_def {T : ℕ} (s : Fin (T - 1) → ℝ) (m : Fin T) :
    cumSignSum s m = ∑ r : Fin m.1, s ⟨r.1, by omega⟩ := by
  unfold cumSignSum
  rfl

@[simp]
theorem cumSignSum_zero {T : ℕ} [NeZero T] (s : Fin (T - 1) → ℝ) :
    cumSignSum s 0 = 0 := by
  rw [cumSignSum_def]
  exact Finset.sum_eq_zero fun r _ => absurd r.2 (by simp)

theorem cumSignSum_succ {T : ℕ} (s : Fin (T - 1) → ℝ) (i : ℕ) (hi : i + 1 < T) :
    cumSignSum s ⟨i + 1, hi⟩ = cumSignSum s ⟨i, by omega⟩ + s ⟨i, by omega⟩ := by
  simp only [cumSignSum_def, Fin.sum_univ_castSucc]
  rfl

/-! ### Step-driven parameter trajectories -/

/-- A scalar parameter sequence governed by `u_{i+1} = u_i + s_i * step` from initial value
`init` (`3paper.tex`, Section "Overview of optimal basis inference framework"). -/
def stepTrajectory {T : ℕ} (init step : ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T) : ℝ :=
  init + cumSignSum s m * step

theorem stepTrajectory_def {T : ℕ} (init step : ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T) :
    stepTrajectory init step s m = init + cumSignSum s m * step := by
  unfold stepTrajectory
  rfl

@[simp]
theorem stepTrajectory_zero {T : ℕ} [NeZero T] (init step : ℝ) (s : Fin (T - 1) → ℝ) :
    stepTrajectory init step s 0 = init := by
  rw [stepTrajectory_def, cumSignSum_zero]
  ring

theorem stepTrajectory_succ {T : ℕ} (init step : ℝ) (s : Fin (T - 1) → ℝ) (i : ℕ)
    (hi : i + 1 < T) :
    stepTrajectory init step s ⟨i + 1, hi⟩ =
      stepTrajectory init step s ⟨i, by omega⟩ + s ⟨i, by omega⟩ * step := by
  simp only [stepTrajectory_def, cumSignSum_succ]
  ring

/-- Multi-parameter forcing sequence $\bm{\Phi}_i = (\phi_{1,i}, \dots, \phi_{n,i})$ evolving by
$\phi_{j,i+1} = \phi_{j,i} + s_i \Delta\phi_j$ (`3paper.tex`, Equation (1)). -/
def forcingTrajectory {T n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T)
    (j : Fin n) : ℝ :=
  stepTrajectory (Φ₁ j) (ΔΦ j) s m

theorem forcingTrajectory_def {T n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T)
    (j : Fin n) :
    forcingTrajectory Φ₁ ΔΦ s m j = Φ₁ j + cumSignSum s m * ΔΦ j := by
  unfold forcingTrajectory
  exact stepTrajectory_def (Φ₁ j) (ΔΦ j) s m

@[simp]
theorem forcingTrajectory_zero {T n : ℕ} [NeZero T] (Φ₁ ΔΦ : Fin n → ℝ) (s : Fin (T - 1) → ℝ)
    (j : Fin n) :
    forcingTrajectory Φ₁ ΔΦ s 0 j = Φ₁ j := by
  rw [forcingTrajectory_def, cumSignSum_zero]
  ring

theorem forcingTrajectory_succ {T n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (s : Fin (T - 1) → ℝ) (i : ℕ)
    (hi : i + 1 < T) (j : Fin n) :
    forcingTrajectory Φ₁ ΔΦ s ⟨i + 1, hi⟩ j =
      forcingTrajectory Φ₁ ΔΦ s ⟨i, by omega⟩ j + s ⟨i, by omega⟩ * ΔΦ j := by
  unfold forcingTrajectory
  exact stepTrajectory_succ (Φ₁ j) (ΔΦ j) s i hi

/-- Auxiliary single driving variable sequence $\nu_i$ evolving by
$\nu_{i+1} = \nu_i + s_i \Delta\nu$ (`3paper.tex`, Equation (1)). -/
def auxDrivingTrajectory {T : ℕ} (ν₁ Δν : ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T) : ℝ :=
  stepTrajectory ν₁ Δν s m

theorem auxDrivingTrajectory_def {T : ℕ} (ν₁ Δν : ℝ) (s : Fin (T - 1) → ℝ) (m : Fin T) :
    auxDrivingTrajectory ν₁ Δν s m = ν₁ + cumSignSum s m * Δν := by
  unfold auxDrivingTrajectory
  exact stepTrajectory_def ν₁ Δν s m

@[simp]
theorem auxDrivingTrajectory_zero {T : ℕ} [NeZero T] (ν₁ Δν : ℝ) (s : Fin (T - 1) → ℝ) :
    auxDrivingTrajectory ν₁ Δν s 0 = ν₁ := by
  rw [auxDrivingTrajectory_def, cumSignSum_zero]
  ring

theorem auxDrivingTrajectory_succ {T : ℕ} (ν₁ Δν : ℝ) (s : Fin (T - 1) → ℝ) (i : ℕ)
    (hi : i + 1 < T) :
    auxDrivingTrajectory ν₁ Δν s ⟨i + 1, hi⟩ =
      auxDrivingTrajectory ν₁ Δν s ⟨i, by omega⟩ + s ⟨i, by omega⟩ * Δν := by
  unfold auxDrivingTrajectory
  exact stepTrajectory_succ ν₁ Δν s i hi

/-! ### Affine reparameterization and Equations (1)--(3) -/

/-- Affine reparameterization map $\nu \mapsto \frac{\Delta\phi}{\Delta\nu}(\nu - \nu_1) + \phi_1$
expressing a forcing component in terms of the auxiliary driving variable $\nu$
(`3paper.tex`, Equation (3)). -/
noncomputable def affineReparam (φ₁ Δφ ν₁ Δν ν : ℝ) : ℝ :=
  (Δφ / Δν) * (ν - ν₁) + φ₁

theorem affineReparam_def (φ₁ Δφ ν₁ Δν ν : ℝ) :
    affineReparam φ₁ Δφ ν₁ Δν ν = (Δφ / Δν) * (ν - ν₁) + φ₁ := by
  unfold affineReparam
  rfl

@[simp]
theorem affineReparam_apply (φ₁ Δφ ν₁ Δν ν : ℝ) :
    affineReparam φ₁ Δφ ν₁ Δν ν = (Δφ / Δν) * (ν - ν₁) + φ₁ :=
  affineReparam_def φ₁ Δφ ν₁ Δν ν

/-- **Equation (1)** (`3paper.tex:185`): at every discrete step `i`, the normalized increments of
`Φ_j` and `ν` both equal the step sign `s_i`, provided `ΔΦ j ≠ 0` and `Δν ≠ 0`. -/
theorem stepRatio_eq {T n : ℕ} {Φ₁ ΔΦ : Fin n → ℝ} {ν₁ Δν : ℝ} {s : Fin (T - 1) → ℝ}
    {j : Fin n} (hΔφ : ΔΦ j ≠ 0) (hΔν : Δν ≠ 0) (i : ℕ) (hi : i + 1 < T) :
    (forcingTrajectory Φ₁ ΔΦ s ⟨i + 1, hi⟩ j - forcingTrajectory Φ₁ ΔΦ s ⟨i, by omega⟩ j) /
        ΔΦ j =
      (auxDrivingTrajectory ν₁ Δν s ⟨i + 1, hi⟩ - auxDrivingTrajectory ν₁ Δν s ⟨i, by omega⟩) /
        Δν := by
  rw [forcingTrajectory_succ, auxDrivingTrajectory_succ]
  have h1 :
      forcingTrajectory Φ₁ ΔΦ s ⟨i, by omega⟩ j + s ⟨i, by omega⟩ * ΔΦ j -
        forcingTrajectory Φ₁ ΔΦ s ⟨i, by omega⟩ j = s ⟨i, by omega⟩ * ΔΦ j := by ring
  have h2 :
      auxDrivingTrajectory ν₁ Δν s ⟨i, by omega⟩ + s ⟨i, by omega⟩ * Δν -
        auxDrivingTrajectory ν₁ Δν s ⟨i, by omega⟩ = s ⟨i, by omega⟩ * Δν := by ring
  rw [h1, h2, mul_div_cancel_right₀ _ hΔφ, mul_div_cancel_right₀ _ hΔν]

/-- **Equation (2)** (`3paper.tex:190`): summing Equation (1) from the initial point yields the
cumulative normalized increment identity for every sample index `m : Fin T`. -/
theorem cumRatio_eq {T n : ℕ} [NeZero T] {Φ₁ ΔΦ : Fin n → ℝ} {ν₁ Δν : ℝ} {s : Fin (T - 1) → ℝ}
    {j : Fin n} (hΔφ : ΔΦ j ≠ 0) (hΔν : Δν ≠ 0) (m : Fin T) :
    (forcingTrajectory Φ₁ ΔΦ s m j - forcingTrajectory Φ₁ ΔΦ s 0 j) / ΔΦ j =
      (auxDrivingTrajectory ν₁ Δν s m - auxDrivingTrajectory ν₁ Δν s 0) / Δν := by
  rw [forcingTrajectory_zero, auxDrivingTrajectory_zero, forcingTrajectory_def,
    auxDrivingTrajectory_def]
  have h1 : Φ₁ j + cumSignSum s m * ΔΦ j - Φ₁ j = cumSignSum s m * ΔΦ j := by ring
  have h2 : ν₁ + cumSignSum s m * Δν - ν₁ = cumSignSum s m * Δν := by ring
  rw [h1, h2, mul_div_cancel_right₀ _ hΔφ, mul_div_cancel_right₀ _ hΔν]

/-- **Equation (3), continuous parameter form** (`3paper.tex:195`): along any cumulative step
coordinate `S : ℝ`, every forcing coordinate `Φ₁ j + S * ΔΦ j` equals the affine image of
`ν₁ + S * Δν` whenever `Δν ≠ 0` (including degenerate constant components `ΔΦ j = 0`). -/
theorem forcingCoord_eq_affineReparam_auxCoord {φ₁ Δφ ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) (S : ℝ) :
    φ₁ + S * Δφ = affineReparam φ₁ Δφ ν₁ Δν (ν₁ + S * Δν) := by
  simp only [affineReparam_def]
  have hsub : ν₁ + S * Δν - ν₁ = S * Δν := by ring
  rw [hsub]
  field_simp [hΔν]
  ring

/-- **Equation (3), discrete time-series form** (`3paper.tex:195`): at every discrete sample point
`m : Fin T`, every forcing parameter `Φ_{j,m}` is recovered affinely from `ν_m` whenever
`Δν ≠ 0`. -/
theorem forcing_eq_affineReparam_auxDriving {T n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) {ν₁ Δν : ℝ}
    (hΔν : Δν ≠ 0) (s : Fin (T - 1) → ℝ) (m : Fin T) (j : Fin n) :
    forcingTrajectory Φ₁ ΔΦ s m j =
      affineReparam (Φ₁ j) (ΔΦ j) ν₁ Δν (auxDrivingTrajectory ν₁ Δν s m) := by
  simp only [forcingTrajectory_def, auxDrivingTrajectory_def]
  exact forcingCoord_eq_affineReparam_auxCoord hΔν (cumSignSum s m)

/-- **Inverse affine reparameterization** (`3paper.tex:207`): if a forcing component `j₀` is
non-constant (`ΔΦ j₀ ≠ 0`), then `ν` is conversely an affine function of `φ_{j₀}` along any
cumulative step coordinate `S : ℝ`. -/
theorem auxCoord_eq_affineReparam_forcingCoord {φ₁ Δφ ν₁ Δν : ℝ} (hΔφ : Δφ ≠ 0) (S : ℝ) :
    ν₁ + S * Δν = affineReparam ν₁ Δν φ₁ Δφ (φ₁ + S * Δφ) :=
  forcingCoord_eq_affineReparam_auxCoord hΔφ S

/-- **Inverse affine reparameterization, discrete form** (`3paper.tex:207`): at every discrete
sample point `m : Fin T`, `ν_m` is recovered affinely from `Φ_{j₀,m}` whenever `ΔΦ j₀ ≠ 0`. -/
theorem auxDriving_eq_affineReparam_forcing {T n : ℕ} {Φ₁ ΔΦ : Fin n → ℝ} (ν₁ Δν : ℝ)
    {j₀ : Fin n} (hΔφ : ΔΦ j₀ ≠ 0) (s : Fin (T - 1) → ℝ) (m : Fin T) :
    auxDrivingTrajectory ν₁ Δν s m =
      affineReparam ν₁ Δν (Φ₁ j₀) (ΔΦ j₀) (forcingTrajectory Φ₁ ΔΦ s m j₀) :=
  forcing_eq_affineReparam_auxDriving (fun _ => ν₁) (fun _ => Δν) hΔφ s m j₀

end Papers.arxiv_2605_13878
