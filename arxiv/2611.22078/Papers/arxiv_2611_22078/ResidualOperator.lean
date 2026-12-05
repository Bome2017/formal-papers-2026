module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Residual-Driven LBE Operator, Streaming, Stopping Criteria, and Benchmark Metrics

Formalization of the residual-driven lattice Boltzmann equation (LBE) collision-streaming
operators, scaled and unscaled residuals, nonlinear stopping criterion with stability bound, and
Section 4 benchmark metrics and flow parameters from Xingzhou Ji and Li-Shi Luo,
*Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods*
(`arXiv:2611.22078v1`).

## Main declarations

- **Grid fields and collision-streaming maps**:
  - `Papers.arxiv_2611_22078.LatticeField`, `Papers.arxiv_2611_22078.PeriodicField`,
    `Papers.arxiv_2611_22078.localCollision`, `Papers.arxiv_2611_22078.latticeStreamPull`,
    `Papers.arxiv_2611_22078.latticeCollisionStream`,
    `Papers.arxiv_2611_22078.latticeCollisionStream_push_eq_localCollision`,
    `Papers.arxiv_2611_22078.latticeCollisionStream_const_eq_self_iff`.
  - `Papers.arxiv_2611_22078.periodicStreamPull`,
    `Papers.arxiv_2611_22078.periodicCollisionStream`,
    `Papers.arxiv_2611_22078.periodicCollisionStream_push_eq_localCollision`,
    `Papers.arxiv_2611_22078.periodicCollisionStream_sum_eq_localCollision_sum`,
    `Papers.arxiv_2611_22078.periodicCollisionStream_sum_eq_sum_of_coll_sum_zero`,
    `Papers.arxiv_2611_22078.periodicCollisionStream_const_eq_self_iff`.
- **Distribution-function residual operators**:
  - `Papers.arxiv_2611_22078.scaledResidual`, `Papers.arxiv_2611_22078.unscaledResidual`,
    `Papers.arxiv_2611_22078.smul_scaledResidual_eq_unscaledResidual`,
    `Papers.arxiv_2611_22078.fixedPoint_iff_unscaledResidual_eq_zero`,
    `Papers.arxiv_2611_22078.fixedPoint_iff_scaledResidual_eq_zero`.
- **Nonlinear stopping criterion and residual-to-solution stability**:
  - `Papers.arxiv_2611_22078.normalizedResidualRatio`,
    `Papers.arxiv_2611_22078.SatisfiesNonlinearTol`,
    `Papers.arxiv_2611_22078.normalizedResidualRatio_nonneg`,
    `Papers.arxiv_2611_22078.normalizedResidualRatio_eq_zero_iff`,
    `Papers.arxiv_2611_22078.norm_sub_le_of_residualStability`.
- **Benchmark metrics and nondimensional flow parameters**:
  - `Papers.arxiv_2611_22078.relativeL2Diff`,
    `Papers.arxiv_2611_22078.relativeL2Diff_nonneg`,
    `Papers.arxiv_2611_22078.relativeL2Diff_self`,
    `Papers.arxiv_2611_22078.relativeL2Diff_eq_zero_iff`.
  - `Papers.arxiv_2611_22078.parabolicInletProfile`,
    `Papers.arxiv_2611_22078.parabolicInletProfile_zero`,
    `Papers.arxiv_2611_22078.parabolicInletProfile_height`,
    `Papers.arxiv_2611_22078.parabolicInletProfile_midpoint`,
    `Papers.arxiv_2611_22078.mean_parabolicInletProfile`.
  - `Papers.arxiv_2611_22078.reynoldsNumber`, `Papers.arxiv_2611_22078.machNumber`,
    `Papers.arxiv_2611_22078.dragCoeff`, `Papers.arxiv_2611_22078.liftCoeff`,
    `Papers.arxiv_2611_22078.pressureDiff`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2611.22078v1`):
- Section 2.1 (`\label{eq:lbe-collision-streaming}`,
  lines 291–359): `LatticeField`, `PeriodicField`, `localCollision`, `latticeStreamPull`,
  `latticeCollisionStream`, `periodicStreamPull`, `periodicCollisionStream`, push-pull
  equivalences, total-mass conservation, and constant-field fixed-point characterization.
- Section 2.2 (`\label{eq:A-operator}`, lines 445–496):
  `scaledResidual`, `unscaledResidual`, `smul_scaledResidual_eq_unscaledResidual`, and fixed-point
  equivalences.
- Section 2.4 (`\label{eq:error-decomposition}`, lines 853–899):
  `normalizedResidualRatio`, `SatisfiesNonlinearTol`, and `norm_sub_le_of_residualStability`.
- Section 4.1 (lines 1285–1296): `relativeL2Diff` and basic metric properties.
- Section 4.2 (lines 1760–1813): `parabolicInletProfile`, `mean_parabolicInletProfile`,
  `reynoldsNumber`, `machNumber`, `dragCoeff`, `liftCoeff`, `pressureDiff`.
- Section 4.3 (lines 1926–1949): airfoil Reynolds number, Mach number, and force coefficients.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

/-! ### Grid fields and collision-streaming operators -/

/-- Velocity distribution function on the infinite 2D uniform Cartesian lattice `ℤ × ℤ`
with `q` discrete velocities. -/
abbrev LatticeField (q : ℕ) : Type := (ℤ × ℤ) → Fin q → ℝ

/-- Velocity distribution function on a periodic `Nx × Ny` 2D lattice with `q` discrete
velocities. -/
abbrev PeriodicField (Nx Ny q : ℕ) : Type := (ZMod Nx × ZMod Ny) → Fin q → ℝ

/-- Local collision step `f*(x, α) = f(x, α) + coll(f(x), α)`, where `coll` represents the
scaled collision increment `δt * Ω`. -/
def localCollision {G : Type*} {q : ℕ} (coll : (Fin q → ℝ) → Fin q → ℝ)
    (f : G → Fin q → ℝ) (x : G) (α : Fin q) : ℝ :=
  f x α + coll (f x) α

theorem localCollision_def {G : Type*} {q : ℕ} (coll : (Fin q → ℝ) → Fin q → ℝ)
    (f : G → Fin q → ℝ) (x : G) :
    localCollision coll f x = fun α ↦ f x α + coll (f x) α :=
  rfl

@[simp, grind =]
theorem localCollision_apply {G : Type*} {q : ℕ} (coll : (Fin q → ℝ) → Fin q → ℝ)
    (f : G → Fin q → ℝ) (x : G) (α : Fin q) :
    localCollision coll f x α = f x α + coll (f x) α :=
  rfl

/-- Pull-form exact streaming on `ℤ × ℤ` along discrete lattice velocity shifts `shift`. -/
def latticeStreamPull {q : ℕ} (shift : Fin q → ℤ × ℤ) (fStar : LatticeField q)
    (j : ℤ × ℤ) (α : Fin q) : ℝ :=
  fStar (j.1 - (shift α).1, j.2 - (shift α).2) α

theorem latticeStreamPull_def {q : ℕ} (shift : Fin q → ℤ × ℤ) (fStar : LatticeField q) :
    latticeStreamPull shift fStar =
      fun j α ↦ fStar (j.1 - (shift α).1, j.2 - (shift α).2) α :=
  rfl

@[simp, grind =]
theorem latticeStreamPull_apply {q : ℕ} (shift : Fin q → ℤ × ℤ) (fStar : LatticeField q)
    (j : ℤ × ℤ) (α : Fin q) :
    latticeStreamPull shift fStar j α = fStar (j.1 - (shift α).1, j.2 - (shift α).2) α :=
  rfl

/-- One complete collision-streaming update `T_δ` on the 2D integer lattice `ℤ × ℤ`. -/
def latticeCollisionStream {q : ℕ} (shift : Fin q → ℤ × ℤ) (coll : (Fin q → ℝ) → Fin q → ℝ)
    (f : LatticeField q) : LatticeField q :=
  latticeStreamPull shift (localCollision coll f)

theorem latticeCollisionStream_def {q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : LatticeField q) :
    latticeCollisionStream shift coll f = latticeStreamPull shift (localCollision coll f) :=
  rfl

@[simp, grind =]
theorem latticeCollisionStream_apply {q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : LatticeField q) (j : ℤ × ℤ) (α : Fin q) :
    latticeCollisionStream shift coll f j α =
      f (j.1 - (shift α).1, j.2 - (shift α).2) α +
        coll (f (j.1 - (shift α).1, j.2 - (shift α).2)) α :=
  rfl

/-- Push-pull equivalence on `ℤ × ℤ`: the post-streaming value at `j + shift α` equals the
post-collision value at `j`. -/
theorem latticeCollisionStream_push_eq_localCollision {q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : LatticeField q) (j : ℤ × ℤ) (α : Fin q) :
    latticeCollisionStream shift coll f (j.1 + (shift α).1, j.2 + (shift α).2) α =
      localCollision coll f j α := by
  simp [add_sub_cancel_right]

/-- A spatially constant distribution field on `ℤ × ℤ` is a fixed point of
`latticeCollisionStream` if and only if its collision increment vanishes. -/
theorem latticeCollisionStream_const_eq_self_iff {q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f₀ : Fin q → ℝ) :
    latticeCollisionStream shift coll (fun _ ↦ f₀) = (fun _ ↦ f₀) ↔ coll f₀ = 0 := by
  constructor
  · intro h
    ext α
    have hpt := congrFun (congrFun h (0, 0)) α
    simpa [latticeCollisionStream_apply] using hpt
  · intro h
    ext j α
    simp [h]

/-- Pull-form exact streaming on the periodic grid `ZMod Nx × ZMod Ny`. -/
def periodicStreamPull {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (fStar : PeriodicField Nx Ny q) (j : ZMod Nx × ZMod Ny) (α : Fin q) : ℝ :=
  fStar (j.1 - ((shift α).1 : ZMod Nx), j.2 - ((shift α).2 : ZMod Ny)) α

theorem periodicStreamPull_def {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (fStar : PeriodicField Nx Ny q) :
    periodicStreamPull shift fStar =
      fun j α ↦ fStar (j.1 - ((shift α).1 : ZMod Nx), j.2 - ((shift α).2 : ZMod Ny)) α :=
  rfl

@[simp, grind =]
theorem periodicStreamPull_apply {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (fStar : PeriodicField Nx Ny q) (j : ZMod Nx × ZMod Ny) (α : Fin q) :
    periodicStreamPull shift fStar j α =
      fStar (j.1 - ((shift α).1 : ZMod Nx), j.2 - ((shift α).2 : ZMod Ny)) α :=
  rfl

/-- One complete collision-streaming update `T_δ` on the periodic grid `ZMod Nx × ZMod Ny`. -/
def periodicCollisionStream {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : PeriodicField Nx Ny q) : PeriodicField Nx Ny q :=
  periodicStreamPull shift (localCollision coll f)

theorem periodicCollisionStream_def {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : PeriodicField Nx Ny q) :
    periodicCollisionStream shift coll f = periodicStreamPull shift (localCollision coll f) :=
  rfl

@[simp, grind =]
theorem periodicCollisionStream_apply {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : PeriodicField Nx Ny q)
    (j : ZMod Nx × ZMod Ny) (α : Fin q) :
    periodicCollisionStream shift coll f j α =
      f (j.1 - ((shift α).1 : ZMod Nx), j.2 - ((shift α).2 : ZMod Ny)) α +
        coll (f (j.1 - ((shift α).1 : ZMod Nx), j.2 - ((shift α).2 : ZMod Ny))) α :=
  rfl

/-- Push-pull equivalence on `ZMod Nx × ZMod Ny`: the post-streaming value at `j + shift α`
equals the post-collision value at `j`. -/
theorem periodicCollisionStream_push_eq_localCollision {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f : PeriodicField Nx Ny q)
    (j : ZMod Nx × ZMod Ny) (α : Fin q) :
    periodicCollisionStream shift coll f
        (j.1 + ((shift α).1 : ZMod Nx), j.2 + ((shift α).2 : ZMod Ny)) α =
      localCollision coll f j α := by
  simp [add_sub_cancel_right]

/-- Periodic streaming preserves the total sum of distribution values across the entire grid. -/
theorem periodicCollisionStream_sum_eq_localCollision_sum {Nx Ny q : ℕ} [NeZero Nx] [NeZero Ny]
    (shift : Fin q → ℤ × ℤ) (coll : (Fin q → ℝ) → Fin q → ℝ) (f : PeriodicField Nx Ny q) :
    ∑ j : ZMod Nx × ZMod Ny, ∑ α : Fin q, periodicCollisionStream shift coll f j α =
      ∑ j : ZMod Nx × ZMod Ny, ∑ α : Fin q, localCollision coll f j α := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j α ↦ localCollision coll f j α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let e : (ZMod Nx × ZMod Ny) ≃ (ZMod Nx × ZMod Ny) :=
    Equiv.prodCongr (Equiv.subRight ((shift α).1 : ZMod Nx))
      (Equiv.subRight ((shift α).2 : ZMod Ny))
  refine Fintype.sum_equiv e _ (fun j ↦ localCollision coll f j α) fun j ↦ ?_
  rfl

/-- If the local collision increment conserves mass (`∑ α, coll x α = 0`), then
`periodicCollisionStream` conserves the total grid mass. -/
theorem periodicCollisionStream_sum_eq_sum_of_coll_sum_zero {Nx Ny q : ℕ} [NeZero Nx] [NeZero Ny]
    (shift : Fin q → ℤ × ℤ) (coll : (Fin q → ℝ) → Fin q → ℝ)
    (hcoll : ∀ x : Fin q → ℝ, ∑ α : Fin q, coll x α = 0) (f : PeriodicField Nx Ny q) :
    ∑ j : ZMod Nx × ZMod Ny, ∑ α : Fin q, periodicCollisionStream shift coll f j α =
      ∑ j : ZMod Nx × ZMod Ny, ∑ α : Fin q, f j α := by
  rw [periodicCollisionStream_sum_eq_localCollision_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Finset.sum_add_distrib, hcoll]

/-- A spatially constant distribution field on `ZMod Nx × ZMod Ny` is a fixed point of
`periodicCollisionStream` if and only if its collision increment vanishes. -/
theorem periodicCollisionStream_const_eq_self_iff {Nx Ny q : ℕ} (shift : Fin q → ℤ × ℤ)
    (coll : (Fin q → ℝ) → Fin q → ℝ) (f₀ : Fin q → ℝ) :
    periodicCollisionStream shift coll (fun _ : ZMod Nx × ZMod Ny ↦ f₀) =
      (fun _ : ZMod Nx × ZMod Ny ↦ f₀) ↔ coll f₀ = 0 := by
  constructor
  · intro h
    ext α
    have hpt := congrFun (congrFun h (0, 0)) α
    simpa [periodicCollisionStream_apply] using hpt
  · intro h
    ext j α
    simp [h]

/-! ### Distribution-function residual operators -/

section UnscaledResidual

variable {E : Type*} [AddCommGroup E]

/-- Unscaled distribution-function residual `R(f) := f - T f`. -/
def unscaledResidual (T : E → E) (f : E) : E :=
  f - T f

theorem unscaledResidual_def (T : E → E) :
    unscaledResidual T = fun f ↦ f - T f :=
  rfl

@[simp, grind =]
theorem unscaledResidual_apply (T : E → E) (f : E) :
    unscaledResidual T f = f - T f :=
  rfl

/-- A state `f` is a fixed point of `T` if and only if its unscaled residual vanishes. -/
theorem fixedPoint_iff_unscaledResidual_eq_zero (T : E → E) (f : E) :
    T f = f ↔ unscaledResidual T f = 0 := by
  rw [unscaledResidual_apply, sub_eq_zero, eq_comm]

end UnscaledResidual

section ScaledResidual

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scaled distribution-function residual `A_δ(f) := (1 / δt) • (f - T f)`. -/
noncomputable def scaledResidual (T : E → E) (δt : ℝ) (f : E) : E :=
  (1 / δt) • (f - T f)

theorem scaledResidual_def (T : E → E) (δt : ℝ) :
    scaledResidual T δt = fun f ↦ (1 / δt) • (f - T f) :=
  rfl

@[simp, grind =]
theorem scaledResidual_apply (T : E → E) (δt : ℝ) (f : E) :
    scaledResidual T δt f = δt⁻¹ • (f - T f) := by
  simp [scaledResidual]

/-- Multiplying the scaled residual by a nonzero lattice time step `δt` recovers the unscaled
residual `R(f) = δt • A_δ(f)`. -/
theorem smul_scaledResidual_eq_unscaledResidual (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (f : E) :
    δt • scaledResidual T δt f = unscaledResidual T f := by
  rw [scaledResidual_apply, unscaledResidual_apply, smul_smul, mul_inv_cancel₀ hδ, one_smul]

/-- A state `f` is a fixed point of `T` if and only if its scaled residual vanishes (for
`δt ≠ 0`). -/
theorem fixedPoint_iff_scaledResidual_eq_zero (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (f : E) :
    T f = f ↔ scaledResidual T δt f = 0 := by
  rw [fixedPoint_iff_unscaledResidual_eq_zero]
  constructor
  · intro h
    rw [scaledResidual_apply, ← unscaledResidual_apply T f, h, smul_zero]
  · intro h
    rw [← smul_scaledResidual_eq_unscaledResidual T hδ f, h, smul_zero]

end ScaledResidual

/-! ### Nonlinear stopping criterion and residual-to-solution stability -/

section StoppingCriterion

variable {E : Type*} [NormedAddCommGroup E]

/-- Normalized nonlinear residual ratio `‖G(fk)‖ / max ‖G(f₀)‖ 1`. -/
noncomputable def normalizedResidualRatio (G : E → E) (f₀ fk : E) : ℝ :=
  ‖G fk‖ / max ‖G f₀‖ 1

theorem normalizedResidualRatio_def (G : E → E) (f₀ : E) :
    normalizedResidualRatio G f₀ = fun fk ↦ ‖G fk‖ / max ‖G f₀‖ 1 :=
  rfl

@[simp, grind =]
theorem normalizedResidualRatio_apply (G : E → E) (f₀ fk : E) :
    normalizedResidualRatio G f₀ fk = ‖G fk‖ / max ‖G f₀‖ 1 :=
  rfl

/-- Nonlinear stopping criterion `normalizedResidualRatio G f₀ fk ≤ εNL`. -/
def SatisfiesNonlinearTol (G : E → E) (f₀ fk : E) (εNL : ℝ) : Prop :=
  normalizedResidualRatio G f₀ fk ≤ εNL

theorem satisfiesNonlinearTol_def (G : E → E) (f₀ fk : E) (εNL : ℝ) :
    SatisfiesNonlinearTol G f₀ fk εNL ↔ normalizedResidualRatio G f₀ fk ≤ εNL :=
  Iff.rfl

/-- The normalized nonlinear residual ratio is always nonnegative. -/
theorem normalizedResidualRatio_nonneg (G : E → E) (f₀ fk : E) :
    0 ≤ normalizedResidualRatio G f₀ fk :=
  div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))

/-- The normalized nonlinear residual ratio vanishes if and only if `G fk = 0`. -/
theorem normalizedResidualRatio_eq_zero_iff (G : E → E) (f₀ fk : E) :
    normalizedResidualRatio G f₀ fk = 0 ↔ G fk = 0 := by
  have hden : 0 < max ‖G f₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [normalizedResidualRatio_apply, div_eq_zero_iff, or_iff_left hden.ne', norm_eq_zero]

/-- Residual-to-solution stability bound: if `G fStar = 0`, `‖fk - fStar‖ ≤ C * ‖G fk - G fStar‖`
with `0 ≤ C`, and `fk` satisfies the nonlinear tolerance `εNL`, then
`‖fk - fStar‖ ≤ C * max ‖G f₀‖ 1 * εNL`. -/
theorem norm_sub_le_of_residualStability {G : E → E} {fStar f₀ fk : E} {C εNL : ℝ}
    (hC : 0 ≤ C) (hroot : G fStar = 0) (hstab : ‖fk - fStar‖ ≤ C * ‖G fk - G fStar‖)
    (htol : SatisfiesNonlinearTol G f₀ fk εNL) :
    ‖fk - fStar‖ ≤ C * max ‖G f₀‖ 1 * εNL := by
  have hden : 0 < max ‖G f₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hres : ‖G fk‖ ≤ max ‖G f₀‖ 1 * εNL := by
    rw [SatisfiesNonlinearTol, normalizedResidualRatio_apply, div_le_iff₀ hden] at htol
    linarith
  calc
    ‖fk - fStar‖ ≤ C * ‖G fk - G fStar‖ := hstab
    _ = C * ‖G fk‖ := by rw [hroot, sub_zero]
    _ ≤ C * (max ‖G f₀‖ 1 * εNL) := mul_le_mul_of_nonneg_left hres hC
    _ = C * max ‖G f₀‖ 1 * εNL := by ring

end StoppingCriterion

/-! ### Section 4 benchmark metrics and flow parameters -/

/-- Relative global `L₂` difference `(∑ j, ‖f j - fRef j‖₂) / (∑ j, ‖fRef j‖₂)` on a finite
lattice domain `ι` with `q` velocity components. -/
noncomputable def relativeL2Diff {ι : Type*} [Fintype ι] {q : ℕ}
    (f fRef : ι → Fin q → ℝ) : ℝ :=
  (∑ j : ι, ‖WithLp.toLp 2 (f j - fRef j)‖) / (∑ j : ι, ‖WithLp.toLp 2 (fRef j)‖)

theorem relativeL2Diff_def {ι : Type*} [Fintype ι] {q : ℕ} (f fRef : ι → Fin q → ℝ) :
    relativeL2Diff f fRef =
      (∑ j : ι, ‖WithLp.toLp 2 (f j - fRef j)‖) / (∑ j : ι, ‖WithLp.toLp 2 (fRef j)‖) :=
  rfl

@[simp, grind =]
theorem relativeL2Diff_apply {ι : Type*} [Fintype ι] {q : ℕ} (f fRef : ι → Fin q → ℝ) :
    relativeL2Diff f fRef =
      (∑ j : ι, ‖WithLp.toLp 2 (f j - fRef j)‖) / (∑ j : ι, ‖WithLp.toLp 2 (fRef j)‖) :=
  rfl

private theorem sum_l2_norm_eq_zero_iff {ι : Type*} [Fintype ι] {q : ℕ} (g : ι → Fin q → ℝ) :
    (∑ j : ι, ‖WithLp.toLp 2 (g j)‖) = 0 ↔ g = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp [funext_iff]

/-- For a nonzero reference field `fRef ≠ 0`, `relativeL2Diff f fRef = 0` if and only if
`f = fRef`. -/
theorem relativeL2Diff_eq_zero_iff {ι : Type*} [Fintype ι] {q : ℕ} {f fRef : ι → Fin q → ℝ}
    (href : fRef ≠ 0) :
    relativeL2Diff f fRef = 0 ↔ f = fRef := by
  have hden : (∑ j : ι, ‖WithLp.toLp 2 (fRef j)‖) ≠ 0 := by
    rwa [ne_eq, sum_l2_norm_eq_zero_iff]
  rw [relativeL2Diff_apply, div_eq_zero_iff, or_iff_left hden]
  change (∑ j : ι, ‖WithLp.toLp 2 ((f - fRef) j)‖) = 0 ↔ f = fRef
  rw [sum_l2_norm_eq_zero_iff (f - fRef), sub_eq_zero]

/-- For a nonzero reference field `fRef ≠ 0`, the relative global `L₂` difference is
nonnegative. -/
theorem relativeL2Diff_nonneg {ι : Type*} [Fintype ι] {q : ℕ} {f fRef : ι → Fin q → ℝ}
    (href : fRef ≠ 0) :
    0 ≤ relativeL2Diff f fRef := by
  have hden : 0 < ∑ j : ι, ‖WithLp.toLp 2 (fRef j)‖ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Ne.symm ((sum_l2_norm_eq_zero_iff fRef).not.mpr href))
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hden.le

/-- For a nonzero field `f ≠ 0`, the relative global `L₂` difference of `f` with itself is
zero. -/
theorem relativeL2Diff_self {ι : Type*} [Fintype ι] {q : ℕ} {f : ι → Fin q → ℝ} (hf : f ≠ 0) :
    relativeL2Diff f f = 0 :=
  (relativeL2Diff_eq_zero_iff hf).mpr rfl

/-- Parabolic Poiseuille inlet velocity profile `u(0, y) = 4 * Um * (y * (H - y) / H^2)`. -/
noncomputable def parabolicInletProfile (Um H y : ℝ) : ℝ :=
  4 * Um * (y * (H - y) / H ^ 2)

theorem parabolicInletProfile_def (Um H : ℝ) :
    parabolicInletProfile Um H = fun y ↦ 4 * Um * (y * (H - y) / H ^ 2) :=
  rfl

@[simp, grind =]
theorem parabolicInletProfile_apply (Um H y : ℝ) :
    parabolicInletProfile Um H y = 4 * Um * (y * (H - y) / H ^ 2) :=
  rfl

/-- The parabolic inlet profile vanishes at the bottom wall `y = 0` for any nonzero channel
height `H ≠ 0`. -/
theorem parabolicInletProfile_zero (Um : ℝ) {H : ℝ} (hH : H ≠ 0) :
    parabolicInletProfile Um H 0 = 0 := by
  rw [parabolicInletProfile_apply]
  have hdiv : 0 * (H - 0) / H ^ 2 = 0 := (div_eq_iff (pow_ne_zero 2 hH)).mpr (by ring)
  rw [hdiv, mul_zero]

/-- The parabolic inlet profile vanishes at the top wall `y = H` for any nonzero channel
height `H ≠ 0`. -/
theorem parabolicInletProfile_height (Um : ℝ) {H : ℝ} (hH : H ≠ 0) :
    parabolicInletProfile Um H H = 0 := by
  rw [parabolicInletProfile_apply]
  have hdiv : H * (H - H) / H ^ 2 = 0 := (div_eq_iff (pow_ne_zero 2 hH)).mpr (by ring)
  rw [hdiv, mul_zero]

/-- The parabolic inlet profile attains its maximum velocity `Um` at the channel centerline
`y = H / 2`. -/
theorem parabolicInletProfile_midpoint (Um : ℝ) {H : ℝ} (hH : H ≠ 0) :
    parabolicInletProfile Um H (H / 2) = Um := by
  rw [parabolicInletProfile_apply]
  field_simp [hH]
  ring

/-- The cross-channel average of the parabolic inlet profile on `[0, H]` is `(2 / 3) * Um`. -/
theorem mean_parabolicInletProfile (Um : ℝ) {H : ℝ} (hH : 0 < H) :
    (1 / H) * ∫ y in (0 : ℝ)..H, parabolicInletProfile Um H y = (2 / 3) * Um := by
  have heq : (fun y ↦ parabolicInletProfile Um H y) =
      fun y ↦ (4 * Um / H ^ 2) * (H * y - y ^ 2) := by
    ext y
    rw [parabolicInletProfile_apply]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, integral_id, integral_pow]
    have hHne : H ≠ 0 := hH.ne'
    field_simp [hHne]
    ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_pow 2).intervalIntegrable _ _

/-- Reynolds number `Re = U * L / ν` based on characteristic velocity `U`, length `L`, and
kinematic viscosity `ν`. -/
noncomputable def reynoldsNumber (U L ν : ℝ) : ℝ :=
  U * L / ν

theorem reynoldsNumber_def (U L : ℝ) :
    reynoldsNumber U L = fun ν ↦ U * L / ν :=
  rfl

@[simp, grind =]
theorem reynoldsNumber_apply (U L ν : ℝ) :
    reynoldsNumber U L ν = U * L / ν :=
  rfl

/-- Positivity of the Reynolds number when velocity, length, and viscosity are positive. -/
theorem reynoldsNumber_pos {U L ν : ℝ} (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν) :
    0 < reynoldsNumber U L ν :=
  div_pos (mul_pos hU hL) hν

/-- Multiplying the Reynolds number by a nonzero kinematic viscosity `ν` recovers `U * L`. -/
theorem reynoldsNumber_mul_viscosity (U L : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    reynoldsNumber U L ν * ν = U * L :=
  div_mul_cancel₀ (U * L) hν

/-- Mach number `Ma = U / cs` based on characteristic speed `U` and speed of sound `cs`. -/
noncomputable def machNumber (U cs : ℝ) : ℝ :=
  U / cs

theorem machNumber_def (U : ℝ) :
    machNumber U = fun cs ↦ U / cs :=
  rfl

@[simp, grind =]
theorem machNumber_apply (U cs : ℝ) :
    machNumber U cs = U / cs :=
  rfl

/-- Positivity of the Mach number when speed and speed of sound are positive. -/
theorem machNumber_pos {U cs : ℝ} (hU : 0 < U) (hcs : 0 < cs) :
    0 < machNumber U cs :=
  div_pos hU hcs

/-- At the standard lattice speed of sound `cs = 1 / √3`, `machNumber U (1 / √3) = √3 * U`. -/
theorem machNumber_latticeSoundSpeed (U : ℝ) :
    machNumber U (1 / Real.sqrt 3) = Real.sqrt 3 * U := by
  simp [machNumber_apply, div_eq_mul_inv, mul_comm]

/-- Drag coefficient `C_D = F_D / ((1 / 2) * ρ₀ * U^2 * L)`. -/
noncomputable def dragCoeff (FD ρ₀ U L : ℝ) : ℝ :=
  FD / ((1 / 2) * ρ₀ * U ^ 2 * L)

theorem dragCoeff_def (FD ρ₀ U : ℝ) :
    dragCoeff FD ρ₀ U = fun L ↦ FD / ((1 / 2) * ρ₀ * U ^ 2 * L) :=
  rfl

@[simp, grind =]
theorem dragCoeff_apply (FD ρ₀ U L : ℝ) :
    dragCoeff FD ρ₀ U L = FD / ((1 / 2) * ρ₀ * U ^ 2 * L) :=
  rfl

/-- Nonnegativity of the drag coefficient for nonnegative force, positive density and reference
length, and nonzero speed. -/
theorem dragCoeff_nonneg {FD ρ₀ U L : ℝ} (hF : 0 ≤ FD) (hρ : 0 < ρ₀) (hU : U ≠ 0) (hL : 0 < L) :
    0 ≤ dragCoeff FD ρ₀ U L :=
  div_nonneg hF (mul_pos (mul_pos (mul_pos (by norm_num) hρ) (sq_pos_of_ne_zero hU)) hL).le

/-- Positivity of the drag coefficient for positive force, density, length, and nonzero speed. -/
theorem dragCoeff_pos {FD ρ₀ U L : ℝ} (hF : 0 < FD) (hρ : 0 < ρ₀) (hU : U ≠ 0) (hL : 0 < L) :
    0 < dragCoeff FD ρ₀ U L :=
  div_pos hF (mul_pos (mul_pos (mul_pos (by norm_num) hρ) (sq_pos_of_ne_zero hU)) hL)

/-- Lift coefficient `C_L = F_L / ((1 / 2) * ρ₀ * U^2 * L)`. -/
noncomputable def liftCoeff (FL ρ₀ U L : ℝ) : ℝ :=
  FL / ((1 / 2) * ρ₀ * U ^ 2 * L)

theorem liftCoeff_def (FL ρ₀ U : ℝ) :
    liftCoeff FL ρ₀ U = fun L ↦ FL / ((1 / 2) * ρ₀ * U ^ 2 * L) :=
  rfl

@[simp, grind =]
theorem liftCoeff_apply (FL ρ₀ U L : ℝ) :
    liftCoeff FL ρ₀ U L = FL / ((1 / 2) * ρ₀ * U ^ 2 * L) :=
  rfl

/-- Nonnegativity of the lift coefficient for nonnegative force, positive density and reference
length, and nonzero speed. -/
theorem liftCoeff_nonneg {FL ρ₀ U L : ℝ} (hF : 0 ≤ FL) (hρ : 0 < ρ₀) (hU : U ≠ 0) (hL : 0 < L) :
    0 ≤ liftCoeff FL ρ₀ U L :=
  div_nonneg hF (mul_pos (mul_pos (mul_pos (by norm_num) hρ) (sq_pos_of_ne_zero hU)) hL).le

/-- Positivity of the lift coefficient for positive force, density, length, and nonzero speed. -/
theorem liftCoeff_pos {FL ρ₀ U L : ℝ} (hF : 0 < FL) (hρ : 0 < ρ₀) (hU : U ≠ 0) (hL : 0 < L) :
    0 < liftCoeff FL ρ₀ U L :=
  div_pos hF (mul_pos (mul_pos (mul_pos (by norm_num) hρ) (sq_pos_of_ne_zero hU)) hL)

/-- Centerline pressure difference `Δp = p(x_c - D/2, y_c) - p(x_c + D/2, y_c)` between the
front and rear stagnation points of a cylinder of diameter `D` centered at `(x_c, y_c)`. -/
noncomputable def pressureDiff (p : ℝ × ℝ → ℝ) (xc yc D : ℝ) : ℝ :=
  p (xc - D / 2, yc) - p (xc + D / 2, yc)

theorem pressureDiff_def (p : ℝ × ℝ → ℝ) (xc yc : ℝ) :
    pressureDiff p xc yc = fun D ↦ p (xc - D / 2, yc) - p (xc + D / 2, yc) :=
  rfl

@[simp, grind =]
theorem pressureDiff_apply (p : ℝ × ℝ → ℝ) (xc yc D : ℝ) :
    pressureDiff p xc yc D = p (xc - D / 2, yc) - p (xc + D / 2, yc) :=
  rfl

/-- A spatially constant pressure field produces zero pressure difference. -/
theorem pressureDiff_const (c xc yc D : ℝ) :
    pressureDiff (fun _ ↦ c) xc yc D = 0 := by
  simp

/-- At zero diameter `D = 0`, the front-to-rear pressure difference vanishes. -/
theorem pressureDiff_zero_diam (p : ℝ × ℝ → ℝ) (xc yc : ℝ) :
    pressureDiff p xc yc 0 = 0 := by
  simp

end Papers.arxiv_2611_22078
