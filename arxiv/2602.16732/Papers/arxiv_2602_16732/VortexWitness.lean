module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16732.SingleElementDGSEM
public import PaperLib.Analysis.PDE.CompressibleEuler

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark Configurations, Isentropic Vortex, and Entropy Stability Witnesses

Formalization of Section 5 (`\eqref{eq:cfl}`–Section 5.5, L2188–3415) of Jielin Yang and
Guosheng Fu, *An Entropy-Stable Oscillation-Eliminating DGSEM for the Euler Equations on
Curvilinear Meshes* (`arXiv:2602.16732v1`), proved under standard Lean axioms:

1. **CFL Time-Step Restriction & Reference Parameters (`\eqref{eq:cfl}`, `\eqref{eq:sC}`)**:
   `cflTimeStep`, `paperCFLConst`, `paperOEScaleFactor`, `paperOEIndicatorThreshold`, and
   positivity `cflTimeStep_pos`, `paperCFLConst_pos`.
2. **Isentropic Euler Vortex (`\eqref{eq:isentropic_vortex}`)**:
   `isentropicVortexTemp`, `isentropicVortexVelX`, `isentropicVortexVelY`,
   `isentropicVortexDensity`, `isentropicVortexPressure`, `isentropicVortexCons`, exact equivalence
   with `TauCeti.PDE.CompressibleEuler.shuVortex`, global admissibility, zero specific/mathematical
   entropy, and classical 2D/3D Euler PDE satisfaction (`\eqref{euler-c}`).
3. **Curvilinear Mesh Transformation (`\eqref{eq:curve_mesh}`) & Total Entropy
   (`\eqref{eq:vortex_entropy_integral}`)**:
   `vortexCurvedX`, `vortexCurvedY`, `vortexCurvedMap`, `vortexCurvedDet`, global Jacobian
   positivity `vortexCurvedDet_pos_of_abs_alpha_le` and `vortexCurvedDet_paper_pos` at
   $\alpha = 1.5$, boundary/periodicity identities on $[-10, 10]^2$, `totalDiscreteEntropy`,
   vanishing entropy on the exact vortex, and non-increasing entropy evolution under single-element
   and multi-element ES-DGSEM.
4. **Sections 5.2–5.5 Benchmark Initial Conditions & Geometric Disjointness**:
   2D Riemann periodic reflection extension (`\eqref{eq:riemann_ic}`), Cases 12 and 13
   (`\eqref{eq:riemann12_ic}`), Double Mach Reflection (`\eqref{eq:dmr_ic}`), supersonic cylinder
   inflow ($\mathrm{Ma} > 3$) and domain containment, and multi-cylinder explosion geometry and
   state admissibility.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16732

/-! ### 1. CFL Time-Step Restriction and Reference Parameters -/

/-- CFL time step $\Delta t = K \min_{e} (h_e / (\|\mathbf{u}_e\| + c_e))$ (`\eqref{eq:cfl}`). -/
def cflTimeStep {ι : Type*} [Fintype ι] [Nonempty ι] (K : ℝ) (hElem : ι → ℝ)
    (waveSpeed : ι → ℝ) : ℝ :=
  K * Finset.inf' Finset.univ Finset.univ_nonempty (fun e ↦ hElem e / waveSpeed e)

theorem cflTimeStep_def {ι : Type*} [Fintype ι] [Nonempty ι] (K : ℝ) (hElem : ι → ℝ) :
    cflTimeStep K hElem = fun waveSpeed ↦
      K * Finset.inf' Finset.univ Finset.univ_nonempty (fun e ↦ hElem e / waveSpeed e) := by rfl

@[simp, grind =]
theorem cflTimeStep_apply {ι : Type*} [Fintype ι] [Nonempty ι] (K : ℝ) (hElem : ι → ℝ)
    (waveSpeed : ι → ℝ) :
    cflTimeStep K hElem waveSpeed =
      K * Finset.inf' Finset.univ Finset.univ_nonempty (fun e ↦ hElem e / waveSpeed e) := by rfl

/-- Reference CFL constant $K = 0.5 / (2N + 1)$ for polynomial degree $N$. -/
def paperCFLConst (N : ℕ) : ℝ := (1 / 2 : ℝ) / (2 * (N : ℝ) + 1)

theorem paperCFLConst_def :
    paperCFLConst = fun N : ℕ ↦ (1 / 2 : ℝ) / (2 * (N : ℝ) + 1) := by rfl

@[simp, grind =]
theorem paperCFLConst_apply (N : ℕ) :
    paperCFLConst N = (1 / 2 : ℝ) / (2 * (N : ℝ) + 1) := by rfl

/-- Default OE scale factor $s = 0.2 = 1/5$ (`\eqref{eq:sC}`). -/
def paperOEScaleFactor : ℝ := 1 / 5

theorem paperOEScaleFactor_def : paperOEScaleFactor = (1 / 5 : ℝ) := by rfl

@[simp, grind =]
theorem paperOEScaleFactor_apply : paperOEScaleFactor = (1 / 5 : ℝ) := by rfl

/-- Default shock-indicator threshold $C = 0.02 = 1/50$ (`\eqref{eq:sC}`). -/
def paperOEIndicatorThreshold : ℝ := 1 / 50

theorem paperOEIndicatorThreshold_def : paperOEIndicatorThreshold = (1 / 50 : ℝ) := by rfl

@[simp, grind =]
theorem paperOEIndicatorThreshold_apply : paperOEIndicatorThreshold = (1 / 50 : ℝ) := by rfl

theorem cflTimeStep_pos {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℝ} (hK : 0 < K)
    {hElem waveSpeed : ι → ℝ} (hh : ∀ e, 0 < hElem e) (hw : ∀ e, 0 < waveSpeed e) :
    0 < cflTimeStep K hElem waveSpeed :=
  mul_pos hK ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ div_pos (hh e) (hw e))

theorem paperCFLConst_pos (N : ℕ) : 0 < paperCFLConst N := by
  rw [paperCFLConst_apply]; positivity

/-! ### 2. Isentropic Euler Vortex and Exact Bridge to `shuVortex` -/

/-- Exact temperature $T(x,y,t)$ of the 2D isentropic Euler vortex (`\eqref{eq:isentropic_vortex}`).
-/
def isentropicVortexTemp (γ β ub vb x y t : ℝ) : ℝ :=
  1 - ((γ - 1) * β ^ 2) / (8 * γ * Real.pi ^ 2) *
    Real.exp (1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2)

theorem isentropicVortexTemp_def (γ β ub vb : ℝ) :
    isentropicVortexTemp γ β ub vb = fun x y t ↦
      1 - ((γ - 1) * β ^ 2) / (8 * γ * Real.pi ^ 2) *
        Real.exp (1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) := by rfl

@[simp, grind =]
theorem isentropicVortexTemp_apply (γ β ub vb x y t : ℝ) :
    isentropicVortexTemp γ β ub vb x y t =
      1 - ((γ - 1) * β ^ 2) / (8 * γ * Real.pi ^ 2) *
        Real.exp (1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) := by rfl

/-- Exact horizontal velocity $u(x,y,t)$ of the 2D isentropic Euler vortex. -/
def isentropicVortexVelX (β ub vb x y t : ℝ) : ℝ :=
  ub - β / (2 * Real.pi) * (y - vb * t) *
    Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2)

theorem isentropicVortexVelX_def (β ub vb : ℝ) :
    isentropicVortexVelX β ub vb = fun x y t ↦
      ub - β / (2 * Real.pi) * (y - vb * t) *
        Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2) := by rfl

@[simp, grind =]
theorem isentropicVortexVelX_apply (β ub vb x y t : ℝ) :
    isentropicVortexVelX β ub vb x y t =
      ub - β / (2 * Real.pi) * (y - vb * t) *
        Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2) := by rfl

/-- Exact vertical velocity $v(x,y,t)$ of the 2D isentropic Euler vortex. -/
def isentropicVortexVelY (β ub vb x y t : ℝ) : ℝ :=
  vb + β / (2 * Real.pi) * (x - ub * t) *
    Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2)

theorem isentropicVortexVelY_def (β ub vb : ℝ) :
    isentropicVortexVelY β ub vb = fun x y t ↦
      vb + β / (2 * Real.pi) * (x - ub * t) *
        Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2) := by rfl

@[simp, grind =]
theorem isentropicVortexVelY_apply (β ub vb x y t : ℝ) :
    isentropicVortexVelY β ub vb x y t =
      vb + β / (2 * Real.pi) * (x - ub * t) *
        Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2) := by rfl

/-- Exact density $\rho(x,y,t) = T(x,y,t)^{1/(\gamma-1)}$ of the isentropic Euler vortex. -/
def isentropicVortexDensity (γ β ub vb x y t : ℝ) : ℝ :=
  isentropicVortexTemp γ β ub vb x y t ^ (1 / (γ - 1))

theorem isentropicVortexDensity_def (γ β ub vb : ℝ) :
    isentropicVortexDensity γ β ub vb = fun x y t ↦
      isentropicVortexTemp γ β ub vb x y t ^ (1 / (γ - 1)) := by rfl

@[simp, grind =]
theorem isentropicVortexDensity_apply (γ β ub vb x y t : ℝ) :
    isentropicVortexDensity γ β ub vb x y t =
      isentropicVortexTemp γ β ub vb x y t ^ (1 / (γ - 1)) := by rfl

/-- Exact pressure $p(x,y,t) = T(x,y,t)^{\gamma/(\gamma-1)}$ of the isentropic Euler vortex. -/
def isentropicVortexPressure (γ β ub vb x y t : ℝ) : ℝ :=
  isentropicVortexTemp γ β ub vb x y t ^ (γ / (γ - 1))

theorem isentropicVortexPressure_def (γ β ub vb : ℝ) :
    isentropicVortexPressure γ β ub vb = fun x y t ↦
      isentropicVortexTemp γ β ub vb x y t ^ (γ / (γ - 1)) := by rfl

@[simp, grind =]
theorem isentropicVortexPressure_apply (γ β ub vb x y t : ℝ) :
    isentropicVortexPressure γ β ub vb x y t =
      isentropicVortexTemp γ β ub vb x y t ^ (γ / (γ - 1)) := by rfl

/-- Conservative state vector $\mathbf{U}(x,y,t) = (\rho, \rho u, \rho v, E)^\top$ of the 2D
isentropic Euler vortex (`\eqref{eq:isentropic_vortex}`). -/
def isentropicVortexCons (γ β ub vb x y t : ℝ) : Fin 4 → ℝ :=
  let ρ := isentropicVortexDensity γ β ub vb x y t
  let u := isentropicVortexVelX β ub vb x y t
  let v := isentropicVortexVelY β ub vb x y t
  let p := isentropicVortexPressure γ β ub vb x y t
  ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)]

theorem isentropicVortexCons_def (γ β ub vb : ℝ) :
    isentropicVortexCons γ β ub vb = fun x y t ↦
      let ρ := isentropicVortexDensity γ β ub vb x y t
      let u := isentropicVortexVelX β ub vb x y t
      let v := isentropicVortexVelY β ub vb x y t
      let p := isentropicVortexPressure γ β ub vb x y t
      ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)] := by rfl

@[simp, grind =]
theorem isentropicVortexCons_apply (γ β ub vb x y t : ℝ) :
    isentropicVortexCons γ β ub vb x y t =
      let ρ := isentropicVortexDensity γ β ub vb x y t
      let u := isentropicVortexVelX β ub vb x y t
      let v := isentropicVortexVelY β ub vb x y t
      let p := isentropicVortexPressure γ β ub vb x y t
      ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)] := by rfl

theorem isentropicVortexTemp_eq_shuVortexTemp (γ β ub vb x y t : ℝ) :
    isentropicVortexTemp γ β ub vb x y t =
      TauCeti.PDE.CompressibleEuler.shuVortexTemp γ β ![ub, vb, 0] 0 0 ![x, y, 0] t := by
  rw [isentropicVortexTemp_apply, TauCeti.PDE.CompressibleEuler.shuVortexTemp_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hexp : Real.exp (1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) =
      Real.exp (1 - ((x - ub * t) ^ 2 + (y - vb * t) ^ 2)) := by congr 1; ring
  rw [hexp]; ring

theorem isentropicVortexCons_eq_shuVortex (γ β ub vb x y t : ℝ) :
    isentropicVortexCons γ β ub vb x y t =
      let Q := TauCeti.PDE.CompressibleEuler.shuVortex γ β ![ub, vb, 0] 0 0 ![x, y, 0] t
      ![Q 0, Q 1, Q 2, Q 4] := by
  have hT : TauCeti.PDE.CompressibleEuler.shuVortexTemp γ β ![ub, vb, 0] 0 0 ![x, y, 0] t =
      isentropicVortexTemp γ β ub vb x y t :=
    (isentropicVortexTemp_eq_shuVortexTemp γ β ub vb x y t).symm
  have hexp : Real.exp ((1 - ((x - 0 - ub * t) ^ 2 + (y - 0 - vb * t) ^ 2)) / 2) =
      Real.exp ((1 - (x - ub * t) ^ 2 - (y - vb * t) ^ 2) / 2) := by congr 1; ring
  ext k; fin_cases k
  · rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl]
    simp only [isentropicVortexCons_apply, isentropicVortexDensity_apply,
      TauCeti.PDE.CompressibleEuler.shuVortex_def, TauCeti.PDE.CompressibleEuler.primToCons_zero,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def, Matrix.cons_val_zero, hT]
  · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl]
    simp only [isentropicVortexCons_apply, isentropicVortexDensity_apply,
      isentropicVortexVelX_apply, TauCeti.PDE.CompressibleEuler.shuVortex_def,
      TauCeti.PDE.CompressibleEuler.primToCons_one,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, hT, hexp]; ring
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
    simp only [isentropicVortexCons_apply, isentropicVortexDensity_apply,
      isentropicVortexVelY_apply, TauCeti.PDE.CompressibleEuler.shuVortex_def,
      TauCeti.PDE.CompressibleEuler.primToCons_two,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hT, hexp]; ring
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
    simp only [isentropicVortexCons_apply, isentropicVortexPressure_apply,
      isentropicVortexDensity_apply, isentropicVortexVelX_apply, isentropicVortexVelY_apply,
      TauCeti.PDE.CompressibleEuler.shuVortex_def, TauCeti.PDE.CompressibleEuler.primToCons_four,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, hT, hexp]; ring

theorem isentropicVortexTemp_pos {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    0 < isentropicVortexTemp γ β ub vb x y t := by
  rw [isentropicVortexTemp_eq_shuVortexTemp]
  exact TauCeti.PDE.CompressibleEuler.shuVortexTemp_pos hγ hβ ![x, y, 0] t

theorem isentropicVortexCons_mem_eulerAdmissible2D {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    isentropicVortexCons γ β ub vb x y t ∈ eulerAdmissible2D := by
  have hT := isentropicVortexTemp_pos hγ hβ ub vb x y t
  have hρ : 0 < isentropicVortexDensity γ β ub vb x y t := Real.rpow_pos_of_pos hT _
  have hp : 0 < isentropicVortexPressure γ β ub vb x y t := Real.rpow_pos_of_pos hT _
  rw [mem_eulerAdmissible2D_iff, isentropicVortexCons_apply]
  simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨hρ, ?_⟩
  have hkin : ((isentropicVortexDensity γ β ub vb x y t * isentropicVortexVelX β ub vb x y t) ^ 2 +
      (isentropicVortexDensity γ β ub vb x y t * isentropicVortexVelY β ub vb x y t) ^ 2) /
      (2 * isentropicVortexDensity γ β ub vb x y t) =
      (1 / 2) * isentropicVortexDensity γ β ub vb x y t *
        (isentropicVortexVelX β ub vb x y t ^ 2 + isentropicVortexVelY β ub vb x y t ^ 2) := by
    field_simp [hρ.ne']
  rw [hkin, add_sub_cancel_right]; exact div_pos hp (sub_pos.mpr hγ)

theorem isentropicVortex_paper_admissible (x y t : ℝ) :
    isentropicVortexCons (7 / 5) 5 1 1 x y t ∈ eulerAdmissible2D :=
  isentropicVortexCons_mem_eulerAdmissible2D (by norm_num)
    (by nlinarith [Real.exp_one_lt_d9, Real.pi_gt_three]) 1 1 x y t

theorem isentropicVortex_pressure_eq {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    eulerPressure2D γ (isentropicVortexCons γ β ub vb x y t) =
      isentropicVortexPressure γ β ub vb x y t := by
  have hT := isentropicVortexTemp_pos hγ hβ ub vb x y t
  have hρ : isentropicVortexDensity γ β ub vb x y t ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [eulerPressure2D_eq, isentropicVortexCons_apply]
  simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  have hkin : ((isentropicVortexDensity γ β ub vb x y t * isentropicVortexVelX β ub vb x y t) ^ 2 +
      (isentropicVortexDensity γ β ub vb x y t * isentropicVortexVelY β ub vb x y t) ^ 2) /
      (2 * isentropicVortexDensity γ β ub vb x y t) =
      (1 / 2) * isentropicVortexDensity γ β ub vb x y t *
        (isentropicVortexVelX β ub vb x y t ^ 2 + isentropicVortexVelY β ub vb x y t ^ 2) := by
    field_simp [hρ]
  rw [hkin, add_sub_cancel_right, mul_div_cancel₀ _ hγ1]

/-- The isentropic Euler vortex has identically zero specific entropy
$s = \log p - \gamma \log \rho$. -/
theorem isentropicVortex_specificEntropy_zero {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    specificEntropy2D γ (isentropicVortexCons γ β ub vb x y t) = 0 := by
  have hT := isentropicVortexTemp_pos hγ hβ ub vb x y t
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [specificEntropy2D_eq, isentropicVortex_pressure_eq hγ hβ, isentropicVortexCons_apply]
  simp only [Matrix.cons_val_zero, isentropicVortexPressure_apply, isentropicVortexDensity_apply]
  rw [Real.log_rpow hT, Real.log_rpow hT]; field_simp [hγ1]; ring

/-- The isentropic Euler vortex has identically zero mathematical entropy $\eta(\mathbf{U}) = 0$.
-/
theorem isentropicVortex_eulerEntropy_zero {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    eulerEntropy2D γ (isentropicVortexCons γ β ub vb x y t) = 0 := by
  rw [eulerEntropy2D_eq, isentropicVortex_specificEntropy_zero hγ hβ, mul_zero, zero_div]

/-- Exact 3D classical Euler solution theorem for the paper's translating air vortex
($\gamma = 7/5, \beta = 5, (u_b, v_b) = (1, 1)$). -/
theorem isentropicVortex_shuVortex_isClassicalEulerSolution :
    TauCeti.PDE.CompressibleEuler.IsClassicalEulerSolution (7 / 5)
      (TauCeti.PDE.CompressibleEuler.shuVortex (7 / 5) 5 ![1, 1, 0] 0 0) Set.univ :=
  TauCeti.PDE.CompressibleEuler.shuVortex_air_translating_isClassicalEulerSolution

private def idx2To3 : Fin 4 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4

private lemma eulerFlux2DX_comp_eq_3D {γ : ℝ} {Q : Fin 5 → ℝ} (hQ3 : Q 3 = 0) (k : Fin 4) :
    eulerFlux2DX γ ![Q 0, Q 1, Q 2, Q 4] k =
      TauCeti.PDE.CompressibleEuler.eulerFlux γ Q 0 (idx2To3 k) := by
  have hp : eulerPressure2D γ ![Q 0, Q 1, Q 2, Q 4] =
      TauCeti.PDE.CompressibleEuler.pressure γ Q := by
    rw [eulerPressure2D_eq, TauCeti.PDE.CompressibleEuler.pressure_def,
      TauCeti.PDE.CompressibleEuler.kineticEnergy_def, hQ3]
    simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  fin_cases k <;>
    simp [eulerFlux2DX_apply, TauCeti.PDE.CompressibleEuler.eulerFlux_zero, idx2To3, hp,
      mul_div_assoc]

private lemma eulerFlux2DY_comp_eq_3D {γ : ℝ} {Q : Fin 5 → ℝ} (hQ3 : Q 3 = 0) (k : Fin 4) :
    eulerFlux2DY γ ![Q 0, Q 1, Q 2, Q 4] k =
      TauCeti.PDE.CompressibleEuler.eulerFlux γ Q 1 (idx2To3 k) := by
  have hp : eulerPressure2D γ ![Q 0, Q 1, Q 2, Q 4] =
      TauCeti.PDE.CompressibleEuler.pressure γ Q := by
    rw [eulerPressure2D_eq, TauCeti.PDE.CompressibleEuler.pressure_def,
      TauCeti.PDE.CompressibleEuler.kineticEnergy_def, hQ3]
    simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  fin_cases k <;>
    simp [eulerFlux2DY_apply, TauCeti.PDE.CompressibleEuler.eulerFlux_one, idx2To3, hp,
      mul_div_assoc]

private lemma differentiableAt_isentropicVortexCons {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) :
    DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexCons γ β ub vb (z 0) (z 1) t) ![x, y] := by
  have hT_pos : 0 < isentropicVortexTemp γ β ub vb (![x, y] 0) (![x, y] 1) t :=
    isentropicVortexTemp_pos hγ hβ ub vb x y t
  have hT_diff : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexTemp γ β ub vb (z 0) (z 1) t) ![x, y] := by
    simp only [isentropicVortexTemp_apply]; fun_prop
  have hρ_diff : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexDensity γ β ub vb (z 0) (z 1) t) ![x, y] := by
    simpa only [isentropicVortexDensity_apply] using
      hT_diff.rpow (differentiableAt_const _) hT_pos.ne'
  have hp_diff : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexPressure γ β ub vb (z 0) (z 1) t) ![x, y] := by
    simpa only [isentropicVortexPressure_apply] using
      hT_diff.rpow (differentiableAt_const _) hT_pos.ne'
  have hu_diff : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexVelX β ub vb (z 0) (z 1) t) ![x, y] := by
    simp only [isentropicVortexVelX_apply]; fun_prop
  have hv_diff : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ isentropicVortexVelY β ub vb (z 0) (z 1) t) ![x, y] := by
    simp only [isentropicVortexVelY_apply]; fun_prop
  rw [differentiableAt_pi]; intro i; fin_cases i
  · simpa [isentropicVortexCons_apply] using hρ_diff
  · simpa [isentropicVortexCons_apply] using hρ_diff.fun_mul hu_diff
  · simpa [isentropicVortexCons_apply] using hρ_diff.fun_mul hv_diff
  · have hp1 := hp_diff.fun_mul (differentiableAt_const (γ - 1)⁻¹)
    have hke := ((differentiableAt_const (1 / 2)).fun_mul hρ_diff).fun_mul
      ((hu_diff.fun_pow 2).fun_add (hv_diff.fun_pow 2))
    simpa [isentropicVortexCons_apply, div_eq_mul_inv] using hp1.fun_add hke

private lemma deriv_pi_comp_apply {n : ℕ} {g : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (m : Fin n) :
    deriv (fun τ ↦ g τ m) s = deriv g s m := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    m).hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt).deriv
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using h

/-- Componentwise 2D Euler PDE (`\eqref{euler-c}`) satisfied everywhere by `isentropicVortexCons`.
-/
theorem isentropicVortex_satisfies_2d_euler_pde {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ub vb x y t : ℝ) (k : Fin 4) :
    deriv (fun τ ↦ isentropicVortexCons γ β ub vb x y τ k) t +
      coordPartial 0 (fun z ↦ eulerFlux2DX γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k)
        ![x, y] +
      coordPartial 1 (fun z ↦ eulerFlux2DY γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k)
        ![x, y] = 0 := by
  let Q3 := TauCeti.PDE.CompressibleEuler.shuVortex γ β ![ub, vb, 0] 0 0
  have hsol := TauCeti.PDE.CompressibleEuler.shuVortex_isClassicalEulerSolution
    (uInf := ![ub, vb, 0]) (x₀ := 0) (y₀ := 0) hγ hβ ![x, y, 0] t (Set.mem_univ _)
  rcases hsol with ⟨_, hdt, hdx, hpde⟩
  have hQ3_z : ∀ X : Fin 3 → ℝ, ∀ τ : ℝ, Q3 X τ 3 = 0 := fun X τ ↦ by
    simp [Q3, TauCeti.PDE.CompressibleEuler.shuVortex_def,
      TauCeti.PDE.CompressibleEuler.shuVortexPrim_def]
  have hAdm := isentropicVortexCons_mem_eulerAdmissible2D hγ hβ ub vb x y t
  have hU_diff := differentiableAt_isentropicVortexCons hγ hβ ub vb x y t
  have hpk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).differentiable
  have hDiffFX : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ eulerFlux2DX γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k)
      ![x, y] :=
    (hpk _).comp _ ((hasFDerivAt_eulerEntropyFlux2DX hγ hAdm).choose_spec.1.differentiableAt.comp
      ![x, y] hU_diff)
  have hDiffFY : DifferentiableAt ℝ
      (fun z : Fin 2 → ℝ ↦ eulerFlux2DY γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k)
      ![x, y] :=
    (hpk _).comp _ ((hasFDerivAt_eulerEntropyFlux2DY hγ hAdm).choose_spec.1.differentiableAt.comp
      ![x, y] hU_diff)
  have hdt_eq : deriv (fun τ ↦ isentropicVortexCons γ β ub vb x y τ k) t =
      deriv (fun τ ↦ Q3 ![x, y, 0] τ) t (idx2To3 k) := by
    have hfn : (fun τ ↦ isentropicVortexCons γ β ub vb x y τ k) =
        fun τ ↦ Q3 ![x, y, 0] τ (idx2To3 k) := funext fun τ ↦ by
      rw [isentropicVortexCons_eq_shuVortex]; fin_cases k <;> rfl
    rw [hfn, deriv_pi_comp_apply hdt (idx2To3 k)]
  have hfx_eq : coordPartial 0
      (fun z ↦ eulerFlux2DX γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k) ![x, y] =
      deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (Q3 (Function.update ![x, y, 0] 0 s) t) 0) (![x, y, 0] 0) (idx2To3 k) := by
    rw [coordPartial_zero_eq_deriv hDiffFX,
      show (fun s ↦ eulerFlux2DX γ (isentropicVortexCons γ β ub vb (![s, y] 0) (![s, y] 1) t) k) =
        fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
          (Q3 (Function.update ![x, y, 0] 0 s) t) 0 (idx2To3 k) from funext fun s ↦ by
        rw [isentropicVortexCons_eq_shuVortex, eulerFlux2DX_comp_eq_3D (hQ3_z _ t)]
        congr 2; ext i; fin_cases i <;> simp]
    simpa using deriv_pi_comp_apply (hdx 0) (idx2To3 k)
  have hfy_eq : coordPartial 1
      (fun z ↦ eulerFlux2DY γ (isentropicVortexCons γ β ub vb (z 0) (z 1) t) k) ![x, y] =
      deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (Q3 (Function.update ![x, y, 0] 1 s) t) 1) (![x, y, 0] 1) (idx2To3 k) := by
    rw [coordPartial_one_eq_deriv hDiffFY,
      show (fun s ↦ eulerFlux2DY γ (isentropicVortexCons γ β ub vb (![x, s] 0) (![x, s] 1) t) k) =
        fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
          (Q3 (Function.update ![x, y, 0] 1 s) t) 1 (idx2To3 k) from funext fun s ↦ by
        rw [isentropicVortexCons_eq_shuVortex, eulerFlux2DY_comp_eq_3D (hQ3_z _ t)]
        congr 2; ext i; fin_cases i <;> simp]
    simpa using deriv_pi_comp_apply (hdx 1) (idx2To3 k)
  have hfz_zero : deriv (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
      (Q3 (Function.update ![x, y, 0] 2 s) t) 2) (![x, y, 0] 2) = 0 := by
    have hfn : (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (Q3 (Function.update ![x, y, 0] 2 s) t) 2) =
        fun _ ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ (Q3 ![x, y, 0] t) 2 := funext fun s ↦ by
      simp [Q3, TauCeti.PDE.CompressibleEuler.shuVortex_def,
        TauCeti.PDE.CompressibleEuler.shuVortexPrim_def,
        TauCeti.PDE.CompressibleEuler.shuVortexTemp_def]
    rw [hfn, deriv_const]
  have hpde_k := congr_fun hpde (idx2To3 k)
  rw [Fin.sum_univ_three, Pi.add_apply, Pi.add_apply, Pi.add_apply, hfz_zero, Pi.zero_apply,
    add_zero, ← add_assoc] at hpde_k
  rw [hdt_eq, hfx_eq, hfy_eq]; exact hpde_k

/-! ### 3. Curvilinear Mesh Transformation (`\eqref{eq:curve_mesh}`) and Total Entropy -/

/-- Curvilinear $x'$-coordinate map
$x' = x + \frac{1}{20}\sin(\alpha\pi x)\cos(\alpha\pi y)$ (`\eqref{eq:curve_mesh}`). -/
def vortexCurvedX (α x y : ℝ) : ℝ :=
  x + (1 / 20) * Real.sin (α * Real.pi * x) * Real.cos (α * Real.pi * y)
theorem vortexCurvedX_def (α : ℝ) : vortexCurvedX α = fun x y ↦
    x + (1 / 20) * Real.sin (α * Real.pi * x) * Real.cos (α * Real.pi * y) := by rfl
@[simp, grind =] theorem vortexCurvedX_apply (α x y : ℝ) : vortexCurvedX α x y =
    x + (1 / 20) * Real.sin (α * Real.pi * x) * Real.cos (α * Real.pi * y) := by rfl

/-- Curvilinear $y'$-coordinate map
$y' = y + \frac{1}{10}\cos(\alpha\pi x)\sin(\alpha\pi y)$ (`\eqref{eq:curve_mesh}`). -/
def vortexCurvedY (α x y : ℝ) : ℝ :=
  y + (1 / 10) * Real.cos (α * Real.pi * x) * Real.sin (α * Real.pi * y)
theorem vortexCurvedY_def (α : ℝ) : vortexCurvedY α = fun x y ↦
    y + (1 / 10) * Real.cos (α * Real.pi * x) * Real.sin (α * Real.pi * y) := by rfl
@[simp, grind =] theorem vortexCurvedY_apply (α x y : ℝ) : vortexCurvedY α x y =
    y + (1 / 10) * Real.cos (α * Real.pi * x) * Real.sin (α * Real.pi * y) := by rfl

/-- Smooth curvilinear coordinate map $\Phi_\alpha : \mathbb{R}^2 \to \mathbb{R}^2$
(`\eqref{eq:curve_mesh}`). -/
def vortexCurvedMap (α : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![vortexCurvedX α (z 0) (z 1), vortexCurvedY α (z 0) (z 1)]
theorem vortexCurvedMap_def (α : ℝ) : vortexCurvedMap α = fun z ↦
    ![vortexCurvedX α (z 0) (z 1), vortexCurvedY α (z 0) (z 1)] := by rfl
@[simp, grind =] theorem vortexCurvedMap_apply (α : ℝ) (z : Fin 2 → ℝ) :
    vortexCurvedMap α z = ![vortexCurvedX α (z 0) (z 1), vortexCurvedY α (z 0) (z 1)] := by rfl

theorem contDiff_vortexCurvedMap (α : ℝ) (n : ℕ∞) : ContDiff ℝ n (vortexCurvedMap α) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · change ContDiff ℝ n (fun x : Fin 2 → ℝ ↦ vortexCurvedX α (x 0) (x 1))
    simp only [vortexCurvedX_apply]; fun_prop
  · change ContDiff ℝ n (fun x : Fin 2 → ℝ ↦ vortexCurvedY α (x 0) (x 1))
    simp only [vortexCurvedY_apply]; fun_prop

theorem vortexCurvedX_xi (α x y : ℝ) :
    coordPartial 0 (fun z ↦ vortexCurvedX α (z 0) (z 1)) ![x, y] =
      1 + (1 / 20) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y) := by
  have hDiff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ vortexCurvedX α (z 0) (z 1)) ![x, y] := by
    simp only [vortexCurvedX_apply]; fun_prop
  have hs : HasDerivAt (fun s : ℝ ↦ α * Real.pi * s) (α * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (α * Real.pi)
  have hd := (hasDerivAt_id x).add
    ((hs.sin.const_mul (1 / 20)).mul_const (Real.cos (α * Real.pi * y)))
  rw [coordPartial_zero_eq_deriv hDiff]
  have hder : deriv (fun s ↦ vortexCurvedX α s y) x = _ := hd.deriv
  simpa [vortexCurvedX_apply, mul_assoc, mul_comm, mul_left_comm] using hder

theorem vortexCurvedX_eta (α x y : ℝ) :
    coordPartial 1 (fun z ↦ vortexCurvedX α (z 0) (z 1)) ![x, y] =
      -(1 / 20) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y) := by
  have hDiff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ vortexCurvedX α (z 0) (z 1)) ![x, y] := by
    simp only [vortexCurvedX_apply]; fun_prop
  have hs : HasDerivAt (fun s : ℝ ↦ α * Real.pi * s) (α * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (α * Real.pi)
  have hd := (hasDerivAt_const y x).add (hs.cos.const_mul ((1 / 20) * Real.sin (α * Real.pi * x)))
  rw [coordPartial_one_eq_deriv hDiff]
  have hder : deriv (fun s ↦ vortexCurvedX α x s) y = _ := hd.deriv
  simpa [vortexCurvedX_apply, mul_assoc, mul_comm, mul_left_comm] using hder

theorem vortexCurvedY_xi (α x y : ℝ) :
    coordPartial 0 (fun z ↦ vortexCurvedY α (z 0) (z 1)) ![x, y] =
      -(1 / 10) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y) := by
  have hDiff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ vortexCurvedY α (z 0) (z 1)) ![x, y] := by
    simp only [vortexCurvedY_apply]; fun_prop
  have hs : HasDerivAt (fun s : ℝ ↦ α * Real.pi * s) (α * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (α * Real.pi)
  have hd := (hasDerivAt_const x y).add
    ((hs.cos.const_mul (1 / 10)).mul_const (Real.sin (α * Real.pi * y)))
  rw [coordPartial_zero_eq_deriv hDiff]
  have hder : deriv (fun s ↦ vortexCurvedY α s y) x = _ := hd.deriv
  simpa [vortexCurvedY_apply, mul_assoc, mul_comm, mul_left_comm] using hder

theorem vortexCurvedY_eta (α x y : ℝ) :
    coordPartial 1 (fun z ↦ vortexCurvedY α (z 0) (z 1)) ![x, y] =
      1 + (1 / 10) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y) := by
  have hDiff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ vortexCurvedY α (z 0) (z 1)) ![x, y] := by
    simp only [vortexCurvedY_apply]; fun_prop
  have hs : HasDerivAt (fun s : ℝ ↦ α * Real.pi * s) (α * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (α * Real.pi)
  have hd := (hasDerivAt_id y).add (hs.sin.const_mul ((1 / 10) * Real.cos (α * Real.pi * x)))
  rw [coordPartial_one_eq_deriv hDiff]
  have hder : deriv (fun s ↦ vortexCurvedY α x s) y = _ := hd.deriv
  simpa [vortexCurvedY_apply, mul_assoc, mul_comm, mul_left_comm] using hder

/-- Analytic Jacobian determinant $\mathcal{J}_\alpha(x, y) = x_\xi y_\eta - x_\eta y_\xi$
of the curvilinear mesh transformation (`\eqref{eq:curve_mesh}`). -/
def vortexCurvedDet (α x y : ℝ) : ℝ :=
  coordDet2D
    (1 + (1 / 20) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y))
    (-(1 / 20) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (-(1 / 10) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (1 + (1 / 10) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y))
theorem vortexCurvedDet_def (α : ℝ) : vortexCurvedDet α = fun x y ↦ coordDet2D
    (1 + (1 / 20) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y))
    (-(1 / 20) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (-(1 / 10) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (1 + (1 / 10) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y)) := by rfl
@[simp, grind =] theorem vortexCurvedDet_apply (α x y : ℝ) : vortexCurvedDet α x y = coordDet2D
    (1 + (1 / 20) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y))
    (-(1 / 20) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (-(1 / 10) * α * Real.pi * Real.sin (α * Real.pi * x) * Real.sin (α * Real.pi * y))
    (1 + (1 / 10) * α * Real.pi * Real.cos (α * Real.pi * x) * Real.cos (α * Real.pi * y)) := by rfl

theorem coordDet2D_vortexCurvedMap (α x y : ℝ) :
    let z : Fin 2 → ℝ := ![x, y]
    coordDet2D
      (coordPartial 0 (fun w ↦ vortexCurvedMap α w 0) z)
      (coordPartial 1 (fun w ↦ vortexCurvedMap α w 0) z)
      (coordPartial 0 (fun w ↦ vortexCurvedMap α w 1) z)
      (coordPartial 1 (fun w ↦ vortexCurvedMap α w 1) z) = vortexCurvedDet α x y := by
  dsimp only
  rw [show (fun w : Fin 2 → ℝ ↦ vortexCurvedMap α w 0) = fun w ↦ vortexCurvedX α (w 0) (w 1) from
      funext fun w ↦ rfl,
    show (fun w : Fin 2 → ℝ ↦ vortexCurvedMap α w 1) = fun w ↦ vortexCurvedY α (w 0) (w 1) from
      funext fun w ↦ rfl,
    vortexCurvedX_xi, vortexCurvedX_eta, vortexCurvedY_xi, vortexCurvedY_eta, vortexCurvedDet_apply]

/-- Global Jacobian positivity for `vortexCurvedDet α x y` whenever `|α| ≤ 3 / 2`. -/
theorem vortexCurvedDet_pos_of_abs_alpha_le {α : ℝ} (hα : |α| ≤ 3 / 2) (x y : ℝ) :
    0 < vortexCurvedDet α x y := by
  set cx := Real.cos (α * Real.pi * x)
  set cy := Real.cos (α * Real.pi * y)
  set sx := Real.sin (α * Real.pi * x)
  set sy := Real.sin (α * Real.pi * y)
  have hdet : vortexCurvedDet α x y =
      1 + (3 / 20) * (α * Real.pi * (cx * cy)) +
        (1 / 200) * (α * Real.pi) ^ 2 * (cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2) := by
    rw [vortexCurvedDet_apply, coordDet2D_apply]; ring
  have hpi : |α * Real.pi| ≤ (3 / 2) * 3.15 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul hα Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
  have hcx : |cx| ≤ 1 := Real.abs_cos_le_one _
  have hcy : |cy| ≤ 1 := Real.abs_cos_le_one _
  have hcc : |cx * cy| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul hcx hcy (abs_nonneg _) zero_le_one
  have hlin : -((3 / 20 : ℝ) * ((3 / 2) * 3.15)) ≤ (3 / 20) * (α * Real.pi * (cx * cy)) := by
    have habs : |(3 / 20 : ℝ) * (α * Real.pi * (cx * cy))| ≤ (3 / 20) * ((3 / 2) * 3.15) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)]
      have h1 : |α * Real.pi| * |cx * cy| ≤ (3 / 2) * 3.15 := by
        simpa using mul_le_mul hpi hcc (abs_nonneg _) (by positivity)
      linarith
    exact (abs_le.mp habs).1
  have htrig : cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2 = cx ^ 2 - sy ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (α * Real.pi * x)
    have h2 := Real.cos_sq_add_sin_sq (α * Real.pi * y)
    calc cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2
        = cx ^ 2 * (cy ^ 2 + sy ^ 2) - (cx ^ 2 + sx ^ 2) * sy ^ 2 := by ring
      _ = cx ^ 2 - sy ^ 2 := by rw [h2, h1]; ring
  have htrig_lb : (-1 : ℝ) ≤ cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2 := by
    rw [htrig]; linarith [sq_nonneg cx, Real.sin_sq_le_one (α * Real.pi * y)]
  have habs3 : |(3 / 2 : ℝ) * 3.15| = (3 / 2 : ℝ) * 3.15 := abs_of_pos (by norm_num)
  have hsq_ub : (α * Real.pi) ^ 2 ≤ ((3 / 2 : ℝ) * 3.15) ^ 2 :=
    sq_le_sq.mpr (habs3.symm ▸ hpi)
  have hquad : -((1 / 200 : ℝ) * ((3 / 2) * 3.15) ^ 2) ≤
      (1 / 200) * (α * Real.pi) ^ 2 * (cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2) := by
    have h1 : -((1 / 200 : ℝ) * (α * Real.pi) ^ 2) ≤
        (1 / 200) * (α * Real.pi) ^ 2 * (cx ^ 2 * cy ^ 2 - sx ^ 2 * sy ^ 2) := by
      nlinarith [sq_nonneg (α * Real.pi)]
    linarith
  rw [hdet]; linarith

/-- Global Jacobian positivity for the paper's curvilinear mesh parameter $\alpha = 3/2 = 1.5$. -/
theorem vortexCurvedDet_paper_pos (x y : ℝ) : 0 < vortexCurvedDet (3 / 2) x y :=
  vortexCurvedDet_pos_of_abs_alpha_le (by norm_num) x y

/-- Alias for `vortexCurvedDet_paper_pos` at $\alpha = 3/2$. -/
theorem vortexCurvedDet_pos (x y : ℝ) : 0 < vortexCurvedDet (3 / 2) x y :=
  vortexCurvedDet_paper_pos x y

theorem vortexCurvedX_neg_ten (y : ℝ) : vortexCurvedX (3 / 2) (-10) y = -10 := by
  rw [vortexCurvedX_apply,
    show (3 / 2 : ℝ) * Real.pi * (-10) = ((-15 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; ring

theorem vortexCurvedX_pos_ten (y : ℝ) : vortexCurvedX (3 / 2) 10 y = 10 := by
  rw [vortexCurvedX_apply,
    show (3 / 2 : ℝ) * Real.pi * 10 = ((15 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; ring

theorem vortexCurvedY_neg_ten (x : ℝ) : vortexCurvedY (3 / 2) x (-10) = -10 := by
  rw [vortexCurvedY_apply,
    show (3 / 2 : ℝ) * Real.pi * (-10) = ((-15 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; ring

theorem vortexCurvedY_pos_ten (x : ℝ) : vortexCurvedY (3 / 2) x 10 = 10 := by
  rw [vortexCurvedY_apply,
    show (3 / 2 : ℝ) * Real.pi * 10 = ((15 : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; ring

private lemma sin_three_halves_pi_add_twenty_mul (t : ℝ) (k : ℤ) :
    Real.sin ((3 / 2 : ℝ) * Real.pi * (t + 20 * (k : ℝ))) =
      Real.sin ((3 / 2 : ℝ) * Real.pi * t) := by
  rw [show (3 / 2 : ℝ) * Real.pi * (t + 20 * (k : ℝ)) =
      (3 / 2 : ℝ) * Real.pi * t + ((15 * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

private lemma cos_three_halves_pi_add_twenty_mul (t : ℝ) (k : ℤ) :
    Real.cos ((3 / 2 : ℝ) * Real.pi * (t + 20 * (k : ℝ))) =
      Real.cos ((3 / 2 : ℝ) * Real.pi * t) := by
  rw [show (3 / 2 : ℝ) * Real.pi * (t + 20 * (k : ℝ)) =
      (3 / 2 : ℝ) * Real.pi * t + ((15 * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

theorem vortexCurvedX_add_twenty (x y : ℝ) (m n : ℤ) :
    vortexCurvedX (3 / 2) (x + 20 * (m : ℝ)) (y + 20 * (n : ℝ)) =
      vortexCurvedX (3 / 2) x y + 20 * (m : ℝ) := by
  simp only [vortexCurvedX_apply, sin_three_halves_pi_add_twenty_mul,
    cos_three_halves_pi_add_twenty_mul]; ring

theorem vortexCurvedY_add_twenty (x y : ℝ) (m n : ℤ) :
    vortexCurvedY (3 / 2) (x + 20 * (m : ℝ)) (y + 20 * (n : ℝ)) =
      vortexCurvedY (3 / 2) x y + 20 * (n : ℝ) := by
  simp only [vortexCurvedY_apply, cos_three_halves_pi_add_twenty_mul,
    sin_three_halves_pi_add_twenty_mul]; ring

theorem vortexCurvedMap_add_period (z : Fin 2 → ℝ) (m n : ℤ) :
    vortexCurvedMap (3 / 2) (z + ![20 * (m : ℝ), 20 * (n : ℝ)]) =
      vortexCurvedMap (3 / 2) z + ![20 * (m : ℝ), 20 * (n : ℝ)] := by
  ext i; fin_cases i
  · change vortexCurvedX (3 / 2) (z 0 + 20 * m) (z 1 + 20 * n) =
      vortexCurvedX (3 / 2) (z 0) (z 1) + 20 * m
    exact vortexCurvedX_add_twenty _ _ _ _
  · change vortexCurvedY (3 / 2) (z 0 + 20 * m) (z 1 + 20 * n) =
      vortexCurvedY (3 / 2) (z 0) (z 1) + 20 * n
    exact vortexCurvedY_add_twenty _ _ _ _

private lemma abs_sin_three_halves_pi_le_sub {t : ℝ} (ht : t ≤ 10) :
    |Real.sin ((3 / 2 : ℝ) * Real.pi * t)| ≤ (3 / 2 : ℝ) * Real.pi * (10 - t) := by
  have hsin : Real.sin ((3 / 2 : ℝ) * Real.pi * t) =
      Real.sin ((3 / 2 : ℝ) * Real.pi * (10 - t)) := by
    rw [show (3 / 2 : ℝ) * Real.pi * (10 - t) =
        (Real.pi - (3 / 2 : ℝ) * Real.pi * t) + ((7 : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  rw [hsin]
  calc |Real.sin ((3 / 2 : ℝ) * Real.pi * (10 - t))|
      ≤ |(3 / 2 : ℝ) * Real.pi * (10 - t)| := Real.abs_sin_le_abs
    _ = (3 / 2 : ℝ) * Real.pi * (10 - t) :=
      abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht))

private lemma abs_sin_three_halves_pi_le_add {t : ℝ} (ht : -10 ≤ t) :
    |Real.sin ((3 / 2 : ℝ) * Real.pi * t)| ≤ (3 / 2 : ℝ) * Real.pi * (t + 10) := by
  have hsin : -Real.sin ((3 / 2 : ℝ) * Real.pi * t) =
      Real.sin ((3 / 2 : ℝ) * Real.pi * (t + 10)) := by
    rw [show (3 / 2 : ℝ) * Real.pi * (t + 10) =
        ((3 / 2 : ℝ) * Real.pi * t + Real.pi) + ((7 : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  rw [← abs_neg, hsin]
  calc |Real.sin ((3 / 2 : ℝ) * Real.pi * (t + 10))|
      ≤ |(3 / 2 : ℝ) * Real.pi * (t + 10)| := Real.abs_sin_le_abs
    _ = (3 / 2 : ℝ) * Real.pi * (t + 10) :=
      abs_of_nonneg (mul_nonneg (by positivity) (by linarith))

private lemma curved_pert_mem_Icc {u v c : ℝ} (hu : u ∈ Set.Icc (-10 : ℝ) 10)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) :
    u + c * Real.sin ((3 / 2 : ℝ) * Real.pi * u) * Real.cos ((3 / 2 : ℝ) * Real.pi * v) ∈
      Set.Icc (-10 : ℝ) 10 := by
  have hpi : (3 / 2 : ℝ) * Real.pi ≤ 6 := by linarith [Real.pi_lt_four]
  have hcos := Real.abs_cos_le_one ((3 / 2 : ℝ) * Real.pi * v)
  have hsub : c * |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| *
      |Real.cos ((3 / 2 : ℝ) * Real.pi * v)| ≤ 10 - u := by
    have hs1 : |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| ≤ 6 * (10 - u) := by
      nlinarith [abs_sin_three_halves_pi_le_sub hu.2, sub_nonneg.mpr hu.2]
    have h1 : |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| *
        |Real.cos ((3 / 2 : ℝ) * Real.pi * v)| ≤ 6 * (10 - u) := by
      nlinarith [abs_nonneg (Real.sin ((3 / 2 : ℝ) * Real.pi * u)), sub_nonneg.mpr hu.2]
    nlinarith [sub_nonneg.mpr hu.2]
  have hadd : c * |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| *
      |Real.cos ((3 / 2 : ℝ) * Real.pi * v)| ≤ u + 10 := by
    have hs1 : |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| ≤ 6 * (u + 10) := by
      nlinarith [abs_sin_three_halves_pi_le_add hu.1, hu.1]
    have h1 : |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| *
        |Real.cos ((3 / 2 : ℝ) * Real.pi * v)| ≤ 6 * (u + 10) := by
      nlinarith [abs_nonneg (Real.sin ((3 / 2 : ℝ) * Real.pi * u)), hu.1]
    nlinarith [hu.1]
  have habs_eq : |c * Real.sin ((3 / 2 : ℝ) * Real.pi * u) *
      Real.cos ((3 / 2 : ℝ) * Real.pi * v)| =
      c * |Real.sin ((3 / 2 : ℝ) * Real.pi * u)| *
        |Real.cos ((3 / 2 : ℝ) * Real.pi * v)| := by
    rw [abs_mul, abs_mul, abs_of_pos hc0]
  have hlo := (abs_le.mp (habs_eq.symm ▸ hadd)).1
  have hhi := (abs_le.mp (habs_eq.symm ▸ hsub)).2
  exact ⟨by linarith, by linarith⟩

/-- The curvilinear map `\eqref{eq:curve_mesh}` at $\alpha = 3/2$ maps $[-10, 10]^2$ into itself. -/
theorem vortexCurvedMap_mapsTo_square {x y : ℝ}
    (hx : x ∈ Set.Icc (-10 : ℝ) 10) (hy : y ∈ Set.Icc (-10 : ℝ) 10) :
    vortexCurvedX (3 / 2) x y ∈ Set.Icc (-10 : ℝ) 10 ∧
      vortexCurvedY (3 / 2) x y ∈ Set.Icc (-10 : ℝ) 10 :=
  ⟨curved_pert_mem_Icc hx (by norm_num) (by norm_num),
   by rw [vortexCurvedY_apply, mul_right_comm]
      exact curved_pert_mem_Icc hy (by norm_num) (by norm_num)⟩

/-- Discrete total mathematical entropy
$I_\eta = \sum_e \int_{\Omega_e} \eta(\mathbf{U}) \, d\mathbf{x}$
discretized via tensor-product Gauss–Lobatto–Legendre quadrature
(`\eqref{eq:vortex_entropy_integral}`). -/
def totalDiscreteEntropy {Elem : Type*} [Fintype Elem] (N : ℕ) (γ : ℝ)
    (J : Elem → Fin (N + 1) → Fin (N + 1) → ℝ)
    (U : Elem → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) : ℝ :=
  ∑ e : Elem, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
    gllWeights N p1 * gllWeights N p2 * J e p1 p2 * eulerEntropy2D γ (U e p1 p2)
theorem totalDiscreteEntropy_def {Elem : Type*} [Fintype Elem] (N : ℕ) (γ : ℝ)
    (J : Elem → Fin (N + 1) → Fin (N + 1) → ℝ) :
    totalDiscreteEntropy N γ J = fun U ↦ ∑ e : Elem, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J e p1 p2 * eulerEntropy2D γ (U e p1 p2) := by rfl
@[simp, grind =] theorem totalDiscreteEntropy_apply {Elem : Type*} [Fintype Elem] (N : ℕ) (γ : ℝ)
    (J : Elem → Fin (N + 1) → Fin (N + 1) → ℝ)
    (U : Elem → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) :
    totalDiscreteEntropy N γ J U = ∑ e : Elem, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J e p1 p2 * eulerEntropy2D γ (U e p1 p2) := by rfl

/-- Total discrete entropy vanishes identically on nodal evaluations of `isentropicVortexCons`. -/
theorem totalDiscreteEntropy_isentropicVortex_eq_zero {Elem : Type*} [Fintype Elem]
    (N : ℕ) {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2)
    (ub vb t : ℝ) (J : Elem → Fin (N + 1) → Fin (N + 1) → ℝ)
    (x y : Elem → Fin (N + 1) → Fin (N + 1) → ℝ) :
    totalDiscreteEntropy N γ J
      (fun e p1 p2 ↦ isentropicVortexCons γ β ub vb (x e p1 p2) (y e p1 p2) t) = 0 := by
  rw [totalDiscreteEntropy_apply]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun p1 _ ↦
    Finset.sum_eq_zero fun p2 _ ↦ ?_
  rw [isentropicVortex_eulerEntropy_zero hγ hβ, mul_zero]

/-- Single-element discrete entropy has non-positive time derivative under `lemma1_entropy_balance`
whenever the net outward boundary entropy flux is non-negative. -/
theorem totalDiscreteEntropy_element_deriv_nonpos {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ucurve : ℝ → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMetric : SatisfiesDiscreteMetric2D N xξ xη yξ yη)
    (hU : ∀ p1 p2, Ucurve t p1 p2 ∈ eulerAdmissible2D)
    (hd : ∀ p1 p2, HasDerivAt (fun τ ↦ Ucurve τ p1 p2) (Ut p1 p2) t)
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar (Ucurve t) Ut)
    (hFlux : 0 ≤ refBdryInner N
      (contraNormalTrace N
        (fun i j ↦ (fStar i j ⬝ᵥ eulerEntropyVar2D γ (Ucurve t i j)) -
          contraEntropyPotentialX (yη i j) (xη i j) (Ucurve t i j))
        (fun i j ↦ (gStar i j ⬝ᵥ eulerEntropyVar2D γ (Ucurve t i j)) -
          contraEntropyPotentialY (yξ i j) (xξ i j) (Ucurve t i j)))
      (fun _ _ ↦ 1)) :
    HasDerivAt
        (fun τ ↦ totalDiscreteEntropy N γ (fun _ : Unit ↦ J) (fun _ ↦ Ucurve τ))
        (trueEqSSRHS N γ xξ xη yξ yη fStar gStar (Ucurve t)) t ∧
      deriv (fun τ ↦ totalDiscreteEntropy N γ (fun _ : Unit ↦ J) (fun _ ↦ Ucurve τ)) t ≤ 0 := by
  have hfn : (fun τ ↦ totalDiscreteEntropy N γ (fun _ : Unit ↦ J) (fun _ ↦ Ucurve τ)) =
      fun τ ↦ ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 *
        eulerEntropy2D γ (Ucurve τ p1 p2) := funext fun τ ↦ by
    rw [totalDiscreteEntropy_apply, Fintype.sum_unique]
  have hder := hfn ▸ lemma1_entropy_balance_hasDerivAt hN hγ hMetric hU hd hES
  refine ⟨hder, ?_⟩
  rw [hder.deriv, trueEqSSRHS_apply]; linarith

/-- Multi-element discrete entropy has non-positive time derivative whenever the sum of element
net outward boundary entropy fluxes is non-negative. -/
theorem totalDiscreteEntropy_multi_deriv_nonpos {Elem : Type*} [Fintype Elem] {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : Elem → Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar : Elem → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ucurve : ℝ → Elem → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ut : Elem → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ)
    (hMetric : ∀ e, SatisfiesDiscreteMetric2D N (xξ e) (xη e) (yξ e) (yη e))
    (hU : ∀ e p1 p2, Ucurve t e p1 p2 ∈ eulerAdmissible2D)
    (hd : ∀ e p1 p2, HasDerivAt (fun τ ↦ Ucurve τ e p1 p2) (Ut e p1 p2) t)
    (hES : ∀ e, IsESDGSEMElement N γ (xξ e) (xη e) (yξ e) (yη e)
      (J e) (fStar e) (gStar e) (Ucurve t e) (Ut e))
    (hFlux : 0 ≤ ∑ e : Elem, refBdryInner N
      (contraNormalTrace N
        (fun i j ↦ (fStar e i j ⬝ᵥ eulerEntropyVar2D γ (Ucurve t e i j)) -
          contraEntropyPotentialX (yη e i j) (xη e i j) (Ucurve t e i j))
        (fun i j ↦ (gStar e i j ⬝ᵥ eulerEntropyVar2D γ (Ucurve t e i j)) -
          contraEntropyPotentialY (yξ e i j) (xξ e i j) (Ucurve t e i j)))
      (fun _ _ ↦ 1)) :
    deriv (fun τ ↦ totalDiscreteEntropy N γ J (Ucurve τ)) t ≤ 0 := by
  have hfn : (fun τ ↦ totalDiscreteEntropy N γ J (Ucurve τ)) =
      fun τ ↦ ∑ e : Elem, ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J e p1 p2 *
        eulerEntropy2D γ (Ucurve τ e p1 p2) := funext fun τ ↦ totalDiscreteEntropy_apply N γ J _
  have hder : HasDerivAt (fun τ ↦ totalDiscreteEntropy N γ J (Ucurve τ))
      (∑ e : Elem, trueEqSSRHS N γ (xξ e) (xη e) (yξ e) (yη e)
        (fStar e) (gStar e) (Ucurve t e)) t :=
    hfn ▸ HasDerivAt.fun_sum fun e _ ↦
      lemma1_entropy_balance_hasDerivAt hN hγ (hMetric e) (hU e) (hd e) (hES e)
  rw [hder.deriv]; simp only [trueEqSSRHS_apply, Finset.sum_neg_distrib]; linarith

/-! ### 4. Sections 5.2–5.5 Benchmark Initial Conditions and Geometric Disjointness -/

/-- Conservative state vector from 2D primitive variables $(\rho, u, v, p)$. -/
def primToCons2D (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)]
theorem primToCons2D_def (γ ρ u v p : ℝ) : primToCons2D γ ρ u v p =
    ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)] := by rfl
@[simp, grind =] theorem primToCons2D_apply (γ ρ u v p : ℝ) : primToCons2D γ ρ u v p =
    ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)] := by rfl

theorem primToCons2D_mem_eulerAdmissible2D {γ ρ u v p : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    primToCons2D γ ρ u v p ∈ eulerAdmissible2D := by
  rw [mem_eulerAdmissible2D_iff, primToCons2D_apply]
  simp only [Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨hρ, ?_⟩
  have hkin : ((ρ * u) ^ 2 + (ρ * v) ^ 2) / (2 * ρ) = (1 / 2) * ρ * (u ^ 2 + v ^ 2) := by
    field_simp [hρ.ne']
  rw [hkin, add_sub_cancel_right]; exact div_pos hp (sub_pos.mpr hγ)

/-! #### Section 5.2: 2D Riemann Problems (`\eqref{eq:riemann_ic}`, Case 12, Case 13) -/

/-- Periodic reflection extension on $[0, 2]^2$ of four quadrant states on $[0, 1]^2$
(`\eqref{eq:riemann_ic}`). -/
def riemannPeriodicExt2D (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) (x y : ℝ) : Fin 4 → ℝ :=
  let x' := if x ≤ 1 then x else 2 - x
  let y' := if y ≤ 1 then y else 2 - y
  if x' < 1 / 2 then (if y' < 1 / 2 then U₁ else U₂)
  else (if y' < 1 / 2 then U₃ else U₄)
theorem riemannPeriodicExt2D_def (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ = fun x y ↦
      let x' := if x ≤ 1 then x else 2 - x
      let y' := if y ≤ 1 then y else 2 - y
      if x' < 1 / 2 then (if y' < 1 / 2 then U₁ else U₂)
      else (if y' < 1 / 2 then U₃ else U₄) := by rfl
@[simp, grind =] theorem riemannPeriodicExt2D_apply (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) (x y : ℝ) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y =
      let x' := if x ≤ 1 then x else 2 - x
      let y' := if y ≤ 1 then y else 2 - y
      if x' < 1 / 2 then (if y' < 1 / 2 then U₁ else U₂)
      else (if y' < 1 / 2 then U₃ else U₄) := by rfl

theorem riemannPeriodicExt2D_quad1 (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x y : ℝ}
    (hx : x < 1 / 2) (hy : y < 1 / 2) : riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = U₁ := by
  rw [riemannPeriodicExt2D_apply]; dsimp only; split_ifs <;> first | rfl | linarith
theorem riemannPeriodicExt2D_quad2 (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x y : ℝ}
    (hx : x < 1 / 2) (hy1 : 1 / 2 < y) (hy2 : y ≤ 1) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = U₂ := by
  rw [riemannPeriodicExt2D_apply]; dsimp only; split_ifs <;> first | rfl | linarith
theorem riemannPeriodicExt2D_quad3 (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x y : ℝ}
    (hx1 : 1 / 2 < x) (hx2 : x ≤ 1) (hy : y < 1 / 2) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = U₃ := by
  rw [riemannPeriodicExt2D_apply]; dsimp only; split_ifs <;> first | rfl | linarith
theorem riemannPeriodicExt2D_quad4 (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x y : ℝ}
    (hx1 : 1 / 2 < x) (hx2 : x ≤ 1) (hy1 : 1 / 2 < y) (hy2 : y ≤ 1) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = U₄ := by
  rw [riemannPeriodicExt2D_apply]; dsimp only; split_ifs <;> first | rfl | linarith

theorem riemannPeriodicExt2D_reflect_y (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = riemannPeriodicExt2D U₁ U₂ U₃ U₄ x (2 - y) := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · norm_num
  · simp only [riemannPeriodicExt2D_apply, show ¬(y ≤ 1) by linarith, ↓reduceIte,
      show 2 - y ≤ 1 by linarith]

theorem riemannPeriodicExt2D_reflect_x (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x : ℝ} (y : ℝ) (hx : 1 ≤ x) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = riemannPeriodicExt2D U₁ U₂ U₃ U₄ (2 - x) y := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · norm_num
  · simp only [riemannPeriodicExt2D_apply, show ¬(x ≤ 1) by linarith, ↓reduceIte,
      show 2 - x ≤ 1 by linarith]

theorem riemannPeriodicExt2D_reflect_xy (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y = riemannPeriodicExt2D U₁ U₂ U₃ U₄ (2 - x) (2 - y) := by
  rw [riemannPeriodicExt2D_reflect_x U₁ U₂ U₃ U₄ y hx,
    riemannPeriodicExt2D_reflect_y U₁ U₂ U₃ U₄ (2 - x) hy]

theorem riemannPeriodicExt2D_periodic_x (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) (y : ℝ) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ 2 y = riemannPeriodicExt2D U₁ U₂ U₃ U₄ 0 y := by
  rw [riemannPeriodicExt2D_reflect_x U₁ U₂ U₃ U₄ y (by norm_num)]; norm_num

theorem riemannPeriodicExt2D_periodic_y (U₁ U₂ U₃ U₄ : Fin 4 → ℝ) (x : ℝ) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x 2 = riemannPeriodicExt2D U₁ U₂ U₃ U₄ x 0 := by
  rw [riemannPeriodicExt2D_reflect_y U₁ U₂ U₃ U₄ x (by norm_num)]; norm_num

theorem riemannPeriodicExt2D_mem_eulerAdmissible2D {U₁ U₂ U₃ U₄ : Fin 4 → ℝ}
    (h₁ : U₁ ∈ eulerAdmissible2D) (h₂ : U₂ ∈ eulerAdmissible2D)
    (h₃ : U₃ ∈ eulerAdmissible2D) (h₄ : U₄ ∈ eulerAdmissible2D) (x y : ℝ) :
    riemannPeriodicExt2D U₁ U₂ U₃ U₄ x y ∈ eulerAdmissible2D := by
  rw [riemannPeriodicExt2D_apply]; dsimp only; split_ifs <;> assumption

/-- Quadrant states for 2D Riemann Problem Case 12 (`\eqref{eq:riemann12_ic}`). -/
def riemann12State (γ : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => primToCons2D γ 0.8 0 0 1.0
  | 1 => primToCons2D γ 1.0 0.7276 0 1.0
  | 2 => primToCons2D γ 1.0 0 0.7276 1.0
  | 3 => primToCons2D γ 0.5313 0 0 0.4
theorem riemann12State_def (γ : ℝ) : riemann12State γ = fun q : Fin 4 ↦ match q with
    | 0 => primToCons2D γ 0.8 0 0 1.0 | 1 => primToCons2D γ 1.0 0.7276 0 1.0
    | 2 => primToCons2D γ 1.0 0 0.7276 1.0 | 3 => primToCons2D γ 0.5313 0 0 0.4 := by rfl
@[simp, grind =] theorem riemann12State_apply (γ : ℝ) (q : Fin 4) : riemann12State γ q =
    match q with
    | 0 => primToCons2D γ 0.8 0 0 1.0 | 1 => primToCons2D γ 1.0 0.7276 0 1.0
    | 2 => primToCons2D γ 1.0 0 0.7276 1.0 | 3 => primToCons2D γ 0.5313 0 0 0.4 := by rfl

/-- Periodic-reflection initial condition for 2D Riemann Problem Case 12
(`\eqref{eq:riemann12_ic}`). -/
def riemann12IC (γ x y : ℝ) : Fin 4 → ℝ :=
  riemannPeriodicExt2D
    (riemann12State γ 0) (riemann12State γ 1) (riemann12State γ 2) (riemann12State γ 3) x y
theorem riemann12IC_def (γ : ℝ) : riemann12IC γ = fun x y ↦ riemannPeriodicExt2D
    (riemann12State γ 0) (riemann12State γ 1) (riemann12State γ 2) (riemann12State γ 3) x y := by
      rfl
@[simp, grind =] theorem riemann12IC_apply (γ x y : ℝ) : riemann12IC γ x y = riemannPeriodicExt2D
    (riemann12State γ 0) (riemann12State γ 1) (riemann12State γ 2) (riemann12State γ 3) x y := by
      rfl

theorem riemann12State_mem_eulerAdmissible2D (q : Fin 4) :
    riemann12State (7 / 5) q ∈ eulerAdmissible2D := by
  fin_cases q <;> exact primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)

theorem riemann12IC_mem_eulerAdmissible2D (x y : ℝ) :
    riemann12IC (7 / 5) x y ∈ eulerAdmissible2D :=
  riemannPeriodicExt2D_mem_eulerAdmissible2D
    (riemann12State_mem_eulerAdmissible2D 0) (riemann12State_mem_eulerAdmissible2D 1)
    (riemann12State_mem_eulerAdmissible2D 2) (riemann12State_mem_eulerAdmissible2D 3) x y

/-- Quadrant states for 2D Riemann Problem Case 13 (Section 5.2.2). -/
def riemann13State (γ : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => primToCons2D γ 0.8 0.1 (-0.3) 0.4
  | 1 => primToCons2D γ 0.5197 (-0.6259) (-0.3) 0.4
  | 2 => primToCons2D γ 0.5313 0.1 0.4276 0.4
  | 3 => primToCons2D γ 1 0.1 (-0.3) 1
theorem riemann13State_def (γ : ℝ) : riemann13State γ = fun q : Fin 4 ↦ match q with
    | 0 => primToCons2D γ 0.8 0.1 (-0.3) 0.4 | 1 => primToCons2D γ 0.5197 (-0.6259) (-0.3) 0.4
    | 2 => primToCons2D γ 0.5313 0.1 0.4276 0.4 | 3 => primToCons2D γ 1 0.1 (-0.3) 1 := by rfl
@[simp, grind =] theorem riemann13State_apply (γ : ℝ) (q : Fin 4) : riemann13State γ q =
    match q with
    | 0 => primToCons2D γ 0.8 0.1 (-0.3) 0.4 | 1 => primToCons2D γ 0.5197 (-0.6259) (-0.3) 0.4
    | 2 => primToCons2D γ 0.5313 0.1 0.4276 0.4 | 3 => primToCons2D γ 1 0.1 (-0.3) 1 := by rfl

/-- Periodic-reflection initial condition for 2D Riemann Problem Case 13 (Section 5.2.2). -/
def riemann13IC (γ x y : ℝ) : Fin 4 → ℝ :=
  riemannPeriodicExt2D
    (riemann13State γ 0) (riemann13State γ 1) (riemann13State γ 2) (riemann13State γ 3) x y
theorem riemann13IC_def (γ : ℝ) : riemann13IC γ = fun x y ↦ riemannPeriodicExt2D
    (riemann13State γ 0) (riemann13State γ 1) (riemann13State γ 2) (riemann13State γ 3) x y := by
      rfl
@[simp, grind =] theorem riemann13IC_apply (γ x y : ℝ) : riemann13IC γ x y = riemannPeriodicExt2D
    (riemann13State γ 0) (riemann13State γ 1) (riemann13State γ 2) (riemann13State γ 3) x y := by
      rfl

theorem riemann13State_mem_eulerAdmissible2D (q : Fin 4) :
    riemann13State (7 / 5) q ∈ eulerAdmissible2D := by
  fin_cases q <;> exact primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)

theorem riemann13IC_mem_eulerAdmissible2D (x y : ℝ) :
    riemann13IC (7 / 5) x y ∈ eulerAdmissible2D :=
  riemannPeriodicExt2D_mem_eulerAdmissible2D
    (riemann13State_mem_eulerAdmissible2D 0) (riemann13State_mem_eulerAdmissible2D 1)
    (riemann13State_mem_eulerAdmissible2D 2) (riemann13State_mem_eulerAdmissible2D 3) x y

/-! #### Section 5.3: Double Mach Reflection (`\eqref{eq:dmr_ic}`) -/

/-- Post-shock conservative state for the Mach 10 Double Mach Reflection (`\eqref{eq:dmr_ic}`). -/
def dmrPostShockState (γ : ℝ) : Fin 4 → ℝ :=
  primToCons2D γ 8 (8.25 * Real.cos (Real.pi / 6)) (-8.25 * Real.sin (Real.pi / 6)) 116.5
theorem dmrPostShockState_def (γ : ℝ) : dmrPostShockState γ =
    primToCons2D γ 8 (8.25 * Real.cos (Real.pi / 6)) (-8.25 * Real.sin (Real.pi / 6)) 116.5 := by
      rfl
@[simp, grind =] theorem dmrPostShockState_apply (γ : ℝ) : dmrPostShockState γ =
    primToCons2D γ 8 (8.25 * Real.cos (Real.pi / 6)) (-8.25 * Real.sin (Real.pi / 6)) 116.5 := by
      rfl

/-- Pre-shock conservative state $(\rho, u, v, p) = (1.4, 0, 0, 1)$ for Double Mach Reflection
(`\eqref{eq:dmr_ic}`). -/
def dmrPreShockState (γ : ℝ) : Fin 4 → ℝ := primToCons2D γ 1.4 0 0 1
theorem dmrPreShockState_def (γ : ℝ) :
    dmrPreShockState γ = primToCons2D γ 1.4 0 0 1 := by rfl
@[simp, grind =] theorem dmrPreShockState_apply (γ : ℝ) :
    dmrPreShockState γ = primToCons2D γ 1.4 0 0 1 := by rfl

/-- Initial condition for the Mach 10 Double Mach Reflection (`\eqref{eq:dmr_ic}`), with oblique
shock at $60^\circ$ emanating from $(1/6, 0)$. -/
def doubleMachReflectionIC (γ x y : ℝ) : Fin 4 → ℝ :=
  if x < 1 / 6 + y / Real.sqrt 3 then dmrPostShockState γ else dmrPreShockState γ
theorem doubleMachReflectionIC_def (γ : ℝ) : doubleMachReflectionIC γ = fun x y ↦
    if x < 1 / 6 + y / Real.sqrt 3 then dmrPostShockState γ else dmrPreShockState γ := by rfl
@[simp, grind =] theorem doubleMachReflectionIC_apply (γ x y : ℝ) : doubleMachReflectionIC γ x y =
    if x < 1 / 6 + y / Real.sqrt 3 then dmrPostShockState γ else dmrPreShockState γ := by rfl

theorem dmrPostShockState_mem_eulerAdmissible2D : dmrPostShockState (7 / 5) ∈ eulerAdmissible2D :=
  primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)
theorem dmrPreShockState_mem_eulerAdmissible2D : dmrPreShockState (7 / 5) ∈ eulerAdmissible2D :=
  primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)
theorem doubleMachReflectionIC_mem_eulerAdmissible2D (x y : ℝ) :
    doubleMachReflectionIC (7 / 5) x y ∈ eulerAdmissible2D := by
  rw [doubleMachReflectionIC_apply]
  split_ifs <;> first | exact dmrPostShockState_mem_eulerAdmissible2D |
    exact dmrPreShockState_mem_eulerAdmissible2D
theorem dmrPreShock_soundSpeed_eq_one :
    eulerSoundSpeed2D (7 / 5) (dmrPreShockState (7 / 5)) = 1 := by
  rw [eulerSoundSpeed2D_eq, eulerSoundSpeedSq2D_eq, eulerPressure2D_eq,
    dmrPreShockState_apply, primToCons2D_apply]; norm_num

/-! #### Section 5.4: Supersonic Flow Around a Two-Dimensional Cylinder -/

/-- Uniform supersonic inflow state $(\rho, u, v, p) = (1, 3.55, 0, 1)$ in Section 5.4. -/
def supersonicCylinderInflow (γ : ℝ) : Fin 4 → ℝ := primToCons2D γ 1 3.55 0 1
theorem supersonicCylinderInflow_def (γ : ℝ) :
    supersonicCylinderInflow γ = primToCons2D γ 1 3.55 0 1 := by rfl
@[simp, grind =] theorem supersonicCylinderInflow_apply (γ : ℝ) :
    supersonicCylinderInflow γ = primToCons2D γ 1 3.55 0 1 := by rfl

theorem supersonicCylinderInflow_mem_eulerAdmissible2D :
    supersonicCylinderInflow (7 / 5) ∈ eulerAdmissible2D :=
  primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)

theorem supersonicCylinderInflow_soundSpeed_eq :
    eulerSoundSpeed2D (7 / 5) (supersonicCylinderInflow (7 / 5)) = Real.sqrt (7 / 5) := by
  rw [eulerSoundSpeed2D_eq, eulerSoundSpeedSq2D_eq, eulerPressure2D_eq,
    supersonicCylinderInflow_apply, primToCons2D_apply]; norm_num

/-- Supersonic inflow Mach number exceeds $3$: $3 < 3.55 / \sqrt{7/5}$ (Section 5.4). -/
theorem supersonicCylinderInflow_mach_gt_three : (3 : ℝ) < 3.55 / Real.sqrt (7 / 5) := by
  have hsq : (3 * Real.sqrt (7 / 5)) ^ 2 < (3.55 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 3 * Real.sqrt (7 / 5) < 3.55 := (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hlt

theorem supersonicCylinderInflow_soundSpeed_mach_gt_three :
    (3 : ℝ) < 3.55 / eulerSoundSpeed2D (7 / 5) (supersonicCylinderInflow (7 / 5)) := by
  rw [supersonicCylinderInflow_soundSpeed_eq]; exact supersonicCylinderInflow_mach_gt_three

/-- Outer rectangular computational domain $[-0.6, 3.4] \times [-1, 1]$ in Section 5.4. -/
def supersonicCylinderDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-0.6 : ℝ) 3.4 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
theorem supersonicCylinderDomain_def : supersonicCylinderDomain =
    {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-0.6 : ℝ) 3.4 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_supersonicCylinderDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ supersonicCylinderDomain ↔
      x 0 ∈ Set.Icc (-0.6 : ℝ) 3.4 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- The circular cylinder of diameter $D = 0.5$ (radius $1/4$) centered at $(0, 0)$ lies strictly
inside the rectangular computational domain $[-0.6, 3.4] \times [-1, 1]$. -/
theorem supersonicCylinderDisk_subset_domain :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ supersonicCylinderDomain := by
  intro x hx; rw [mem_closedBall_zero_iff] at hx
  have h0 : |x 0| ≤ 1 / 4 := (PiLp.norm_apply_le x 0).trans hx
  have h1 : |x 1| ≤ 1 / 4 := (PiLp.norm_apply_le x 1).trans hx
  rw [abs_le] at h0 h1; rw [mem_supersonicCylinderDomain_iff]
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

/-! #### Section 5.5: Explosion in a Domain with Multiple Cylinders -/

/-- High-pressure inner explosion state $(\rho, u, v, p) = (1, 0, 0, 1)$ in Section 5.5. -/
def explosionInnerState (γ : ℝ) : Fin 4 → ℝ := primToCons2D γ 1 0 0 1
theorem explosionInnerState_def (γ : ℝ) :
    explosionInnerState γ = primToCons2D γ 1 0 0 1 := by rfl
@[simp, grind =] theorem explosionInnerState_apply (γ : ℝ) :
    explosionInnerState γ = primToCons2D γ 1 0 0 1 := by rfl

/-- Ambient outer state $(\rho, u, v, p) = (0.125, 0, 0, 0.1)$ in Section 5.5. -/
def explosionOuterState (γ : ℝ) : Fin 4 → ℝ := primToCons2D γ (1 / 8) 0 0 (1 / 10)
theorem explosionOuterState_def (γ : ℝ) :
    explosionOuterState γ = primToCons2D γ (1 / 8) 0 0 (1 / 10) := by rfl
@[simp, grind =] theorem explosionOuterState_apply (γ : ℝ) :
    explosionOuterState γ = primToCons2D γ (1 / 8) 0 0 (1 / 10) := by rfl

/-- Circular explosion initial condition with inner disk of radius $\sqrt{0.4} = \sqrt{2/5}$
centered at the origin (Section 5.5). -/
def multiCylinderExplosionIC (γ x y : ℝ) : Fin 4 → ℝ :=
  if x ^ 2 + y ^ 2 < 2 / 5 then explosionInnerState γ else explosionOuterState γ
theorem multiCylinderExplosionIC_def (γ : ℝ) : multiCylinderExplosionIC γ = fun x y ↦
    if x ^ 2 + y ^ 2 < 2 / 5 then explosionInnerState γ else explosionOuterState γ := by rfl
@[simp, grind =] theorem multiCylinderExplosionIC_apply (γ x y : ℝ)
  : multiCylinderExplosionIC γ x y =
    if x ^ 2 + y ^ 2 < 2 / 5 then explosionInnerState γ else explosionOuterState γ := by rfl

theorem explosionInnerState_mem_eulerAdmissible2D :
    explosionInnerState (7 / 5) ∈ eulerAdmissible2D :=
  primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)
theorem explosionOuterState_mem_eulerAdmissible2D :
    explosionOuterState (7 / 5) ∈ eulerAdmissible2D :=
  primToCons2D_mem_eulerAdmissible2D (by norm_num) (by norm_num) (by norm_num)
theorem multiCylinderExplosionIC_mem_eulerAdmissible2D (x y : ℝ) :
    multiCylinderExplosionIC (7 / 5) x y ∈ eulerAdmissible2D := by
  rw [multiCylinderExplosionIC_apply]
  split_ifs <;> first | exact explosionInnerState_mem_eulerAdmissible2D |
    exact explosionOuterState_mem_eulerAdmissible2D

/-- Center of the $k$-th cylindrical obstacle ($k \in \mathrm{Fin}\, 8$) at radius $1.4 = 7/5$
and angle $\theta_k = k\pi/4$ in Section 5.5. -/
def explosionCylinderCenter (k : Fin 8) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(7 / 5 : ℝ) * Real.cos ((k : ℝ) * Real.pi / 4),
    (7 / 5 : ℝ) * Real.sin ((k : ℝ) * Real.pi / 4)]
theorem explosionCylinderCenter_def : explosionCylinderCenter = fun k : Fin 8 ↦
    WithLp.toLp 2 ![(7 / 5 : ℝ) * Real.cos ((k : ℝ) * Real.pi / 4),
      (7 / 5 : ℝ) * Real.sin ((k : ℝ) * Real.pi / 4)] := by rfl
@[simp, grind =] theorem explosionCylinderCenter_apply (k : Fin 8) : explosionCylinderCenter k =
    WithLp.toLp 2 ![(7 / 5 : ℝ) * Real.cos ((k : ℝ) * Real.pi / 4),
      (7 / 5 : ℝ) * Real.sin ((k : ℝ) * Real.pi / 4)] := by rfl

theorem explosionCylinderCenter_norm (k : Fin 8) : ‖explosionCylinderCenter k‖ = 7 / 5 := by
  have hsq : ‖explosionCylinderCenter k‖ ^ 2 = (7 / 5 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, explosionCylinderCenter_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ((7 / 5 : ℝ) * Real.cos ((k : ℝ) * Real.pi / 4)) *
            ((7 / 5 : ℝ) * Real.cos ((k : ℝ) * Real.pi / 4)) +
          ((7 / 5 : ℝ) * Real.sin ((k : ℝ) * Real.pi / 4)) *
            ((7 / 5 : ℝ) * Real.sin ((k : ℝ) * Real.pi / 4))
        = (7 / 5 : ℝ) ^ 2 * (Real.cos ((k : ℝ) * Real.pi / 4) ^ 2 +
            Real.sin ((k : ℝ) * Real.pi / 4) ^ 2) := by ring
      _ = (7 / 5 : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Each cylindrical obstacle of radius $0.3 = 3/10$ centered at `explosionCylinderCenter k` lies
strictly inside the outer circular domain of radius $2$ centered at the origin. -/
theorem explosionCylinder_subset_outerDisk (k : Fin 8) :
    Metric.closedBall (explosionCylinderCenter k) (3 / 10) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  rw [Metric.mem_ball, dist_zero_right, ← sub_add_cancel p (explosionCylinderCenter k)]
  calc ‖(p - explosionCylinderCenter k) + explosionCylinderCenter k‖
      ≤ ‖p - explosionCylinderCenter k‖ + ‖explosionCylinderCenter k‖ := norm_add_le _ _
    _ ≤ 3 / 10 + 7 / 5 := add_le_add hp (explosionCylinderCenter_norm k).le
    _ < 2 := by norm_num

/-- Each cylindrical obstacle of radius $0.3 = 3/10$ is disjoint from the inner explosion disk
of radius $\sqrt{0.4} = \sqrt{2/5}$. -/
theorem explosionCylinder_disjoint_innerDisk (k : Fin 8) :
    Disjoint (Metric.closedBall (explosionCylinderCenter k) (3 / 10))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 / 5))) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [dist_zero_right, explosionCylinderCenter_norm k]
  have hlt : Real.sqrt (2 / 5) < 11 / 10 :=
    (abs_lt_of_sq_lt_sq' (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
  linarith

private lemma cos_nat_mul_pi_div_four_le {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    Real.cos ((m : ℝ) * Real.pi / 4) ≤ Real.sqrt 2 / 2 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  interval_cases m
  · rw [Nat.cast_one, one_mul, Real.cos_pi_div_four]
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two]; exact h0
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; linarith
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by push_cast; ring, Real.cos_pi]; linarith
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_four]; linarith
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 2 by push_cast; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_two]; exact h0
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_four]

private lemma dist_circle_pts_sq (r θj θk : ℝ) :
    (r * Real.cos θk - r * Real.cos θj) * (r * Real.cos θk - r * Real.cos θj) +
      (r * Real.sin θk - r * Real.sin θj) * (r * Real.sin θk - r * Real.sin θj) =
      r ^ 2 * (2 - 2 * Real.cos (θk - θj)) := by
  rw [Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq θk
  have h2 := Real.cos_sq_add_sin_sq θj
  calc (r * Real.cos θk - r * Real.cos θj) * (r * Real.cos θk - r * Real.cos θj) +
        (r * Real.sin θk - r * Real.sin θj) * (r * Real.sin θk - r * Real.sin θj)
      = r ^ 2 * ((Real.cos θk ^ 2 + Real.sin θk ^ 2) + (Real.cos θj ^ 2 + Real.sin θj ^ 2) -
          2 * (Real.cos θk * Real.cos θj + Real.sin θk * Real.sin θj)) := by ring
    _ = r ^ 2 * (2 - 2 * (Real.cos θk * Real.cos θj + Real.sin θk * Real.sin θj)) := by
        rw [h1, h2]; ring

private lemma dist_explosionCylinderCenter_gt_of_lt {j k : Fin 8} (hjk : j.1 < k.1) :
    (3 / 5 : ℝ) < dist (explosionCylinderCenter j) (explosionCylinderCenter k) := by
  let m : ℕ := k.1 - j.1
  have hm1 : 1 ≤ m := Nat.sub_pos_of_lt hjk
  have hm7 : m ≤ 7 := by omega
  have hθ : (k : ℝ) * Real.pi / 4 - (j : ℝ) * Real.pi / 4 = (m : ℝ) * Real.pi / 4 := by
    dsimp only [m]; rw [Nat.cast_sub hjk.le]; ring
  have hcos : Real.cos ((k : ℝ) * Real.pi / 4 - (j : ℝ) * Real.pi / 4) ≤ Real.sqrt 2 / 2 :=
    hθ ▸ cos_nat_mul_pi_div_four_le hm1 hm7
  have hdist_sq : dist (explosionCylinderCenter j) (explosionCylinderCenter k) ^ 2 =
      (49 / 25 : ℝ) * (2 - 2 * Real.cos ((k : ℝ) * Real.pi / 4 - (j : ℝ) * Real.pi / 4)) := by
    rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, explosionCylinderCenter_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa [show (7 / 5 : ℝ) ^ 2 = 49 / 25 by norm_num] using
      dist_circle_pts_sq (7 / 5) ((j : ℝ) * Real.pi / 4) ((k : ℝ) * Real.pi / 4)
  have hsqrt2 : Real.sqrt 2 < 3 / 2 :=
    (abs_lt_of_sq_lt_sq' (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
  have hsq_gt : (3 / 5 : ℝ) ^ 2 <
      dist (explosionCylinderCenter j) (explosionCylinderCenter k) ^ 2 := by
    rw [hdist_sq]; nlinarith
  exact (abs_lt_of_sq_lt_sq' hsq_gt dist_nonneg).2

/-- Any two distinct cylindrical obstacles of radius $0.3 = 3/10$ in Section 5.5 are disjoint. -/
theorem explosionCylinder_disjoint_of_ne {j k : Fin 8} (hjk : j ≠ k) :
    Disjoint (Metric.closedBall (explosionCylinderCenter j) (3 / 10))
      (Metric.closedBall (explosionCylinderCenter k) (3 / 10)) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
  · linarith [dist_explosionCylinderCenter_gt_of_lt hlt]
  · exact absurd (Fin.ext heq) hjk
  · rw [dist_comm]; linarith [dist_explosionCylinderCenter_gt_of_lt hgt]

/-- Pairwise disjointness of all $8$ cylindrical obstacles of radius $0.3 = 3/10$ in Section 5.5. -/
theorem explosionCylinders_pairwise_disjoint :
    Pairwise fun j k : Fin 8 ↦
      Disjoint (Metric.closedBall (explosionCylinderCenter j) (3 / 10))
        (Metric.closedBall (explosionCylinderCenter k) (3 / 10)) :=
  fun _ _ hjk ↦ explosionCylinder_disjoint_of_ne hjk

end Papers.arxiv_2602_16732
