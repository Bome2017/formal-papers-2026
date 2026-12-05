module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic

/-!
# Ideal MHD State Variables and 2D Cartesian Grid Definitions (§2, §3)

Foundational state-variable, energy, and two-dimensional Cartesian grid definitions for the
formalization of Chen, Demattè, Boscheri, and Millmore (`arXiv:2608.15837`):

1. **Ideal MHD state variables and energies** (`§2`, `equ:defofU`): `kineticEnergy`,
   `kineticEnergy_of_momentum`, `magneticEnergy`, `totalEnergy`, `specificEnthalpy`, `MHDPrim`,
   `MHDConserved`, `MHDPrim.toConserved`, `MHDConserved.toVec`, `vecToMHDConserved`,
   `MHDPrim.toConservedVec`, `MHDConserved.toPrim`, and round-trip identities `toPrim_toConserved`,
   `toConserved_toPrim`.
2. **2D uniform Cartesian grid and boundary modes** (`§3`, lines 715–756): `BoundaryMode`,
   `Grid2D`, `Grid2D.CellIdx`, periodic index shifts `shiftSucc`/`shiftPred` with inverses and
   bijectivity, and boundary-aware neighbor indices `neighborXPred`, `neighborXSucc`,
   `neighborYPred`, `neighborYSucc`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

/-! ## 1. State Variables and Energies (§2) -/

section StateVariables

/-- Kinetic energy per unit volume `k = (1/2) * ρ * (u^2 + v^2 + w^2)` (`equ:defofU`). -/
noncomputable def kineticEnergy (ρ u v w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2 + w ^ 2)

/-- Definitional unfolding of `kineticEnergy`. -/
theorem kineticEnergy_def :
    kineticEnergy = fun ρ u v w ↦ (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2 + w ^ 2) :=
  (rfl)

/-- Evaluation formula for `kineticEnergy`. -/
@[simp, grind =]
theorem kineticEnergy_apply (ρ u v w : ℝ) :
    kineticEnergy ρ u v w = (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2 + w ^ 2) :=
  (rfl)

/-- Kinetic energy expressed in terms of density `ρ` and momentum `(mx, my, mz)`. -/
noncomputable def kineticEnergy_of_momentum (ρ mx my mz : ℝ) : ℝ :=
  (mx ^ 2 + my ^ 2 + mz ^ 2) / (2 * ρ)

/-- Definitional unfolding of `kineticEnergy_of_momentum`. -/
theorem kineticEnergy_of_momentum_def :
    kineticEnergy_of_momentum = fun ρ mx my mz ↦ (mx ^ 2 + my ^ 2 + mz ^ 2) / (2 * ρ) :=
  (rfl)

/-- Evaluation formula for `kineticEnergy_of_momentum`. -/
@[simp, grind =]
theorem kineticEnergy_of_momentum_apply (ρ mx my mz : ℝ) :
    kineticEnergy_of_momentum ρ mx my mz = (mx ^ 2 + my ^ 2 + mz ^ 2) / (2 * ρ) :=
  (rfl)

/-- Equivalence of velocity- and momentum-based kinetic energy formulas when `ρ ≠ 0`. -/
theorem kineticEnergy_of_momentum_eq {ρ u v w mx my mz : ℝ} (hρ : ρ ≠ 0)
    (hx : mx = ρ * u) (hy : my = ρ * v) (hz : mz = ρ * w) :
    kineticEnergy_of_momentum ρ mx my mz = kineticEnergy ρ u v w := by
  simp only [kineticEnergy_of_momentum_apply, kineticEnergy_apply, hx, hy, hz]
  field_simp

/-- Nonnegativity of `kineticEnergy` for nonnegative density `0 ≤ ρ`. -/
theorem kineticEnergy_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (u v w : ℝ) :
    0 ≤ kineticEnergy ρ u v w := by
  rw [kineticEnergy_apply]
  positivity

/-- Magnetic energy per unit volume `m = (1/2) * (Bx^2 + By^2 + Bz^2)` (`equ:defofU`). -/
noncomputable def magneticEnergy (Bx By Bz : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Bx ^ 2 + By ^ 2 + Bz ^ 2)

/-- Definitional unfolding of `magneticEnergy`. -/
theorem magneticEnergy_def :
    magneticEnergy = fun Bx By Bz ↦ (1 / 2 : ℝ) * (Bx ^ 2 + By ^ 2 + Bz ^ 2) :=
  (rfl)

/-- Evaluation formula for `magneticEnergy`. -/
@[simp, grind =]
theorem magneticEnergy_apply (Bx By Bz : ℝ) :
    magneticEnergy Bx By Bz = (1 / 2 : ℝ) * (Bx ^ 2 + By ^ 2 + Bz ^ 2) :=
  (rfl)

/-- Nonnegativity of `magneticEnergy`. -/
theorem magneticEnergy_nonneg (Bx By Bz : ℝ) : 0 ≤ magneticEnergy Bx By Bz := by
  rw [magneticEnergy_apply]
  positivity

/-- Total energy per unit volume `E = ρ * e + k + m` (`equ:defofU`). -/
noncomputable def totalEnergy (ρ u v w e Bx By Bz : ℝ) : ℝ :=
  ρ * e + kineticEnergy ρ u v w + magneticEnergy Bx By Bz

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def :
    totalEnergy = fun ρ u v w e Bx By Bz ↦
      ρ * e + kineticEnergy ρ u v w + magneticEnergy Bx By Bz :=
  (rfl)

/-- Evaluation formula for `totalEnergy`. -/
@[simp, grind =]
theorem totalEnergy_apply (ρ u v w e Bx By Bz : ℝ) :
    totalEnergy ρ u v w e Bx By Bz =
      ρ * e + kineticEnergy ρ u v w + magneticEnergy Bx By Bz :=
  (rfl)

/-- Specific enthalpy `h = e + p / ρ` (`sec:3-split`, line 593). -/
noncomputable def specificEnthalpy (ρ e p : ℝ) : ℝ :=
  e + p / ρ

/-- Definitional unfolding of `specificEnthalpy`. -/
theorem specificEnthalpy_def :
    specificEnthalpy = fun ρ e p ↦ e + p / ρ :=
  (rfl)

/-- Evaluation formula for `specificEnthalpy`. -/
@[simp, grind =]
theorem specificEnthalpy_apply (ρ e p : ℝ) :
    specificEnthalpy ρ e p = e + p / ρ :=
  (rfl)

/-- Primitive ideal MHD state `(ρ, u, v, w, p, e, Bx, By, Bz)`. -/
@[ext]
structure MHDPrim where
  /-- Fluid density `ρ`. -/
  ρ : ℝ
  /-- `x`-velocity `u`. -/
  u : ℝ
  /-- `y`-velocity `v`. -/
  v : ℝ
  /-- `z`-velocity `w`. -/
  w : ℝ
  /-- Thermodynamic gas pressure `p`. -/
  p : ℝ
  /-- Specific internal energy `e`. -/
  e : ℝ
  /-- `x`-magnetic field `Bx`. -/
  Bx : ℝ
  /-- `y`-magnetic field `By`. -/
  By : ℝ
  /-- `z`-magnetic field `Bz`. -/
  Bz : ℝ

/-- Conserved ideal MHD state `(ρ, mx, my, mz, E, Bx, By, Bz)`. -/
@[ext]
structure MHDConserved where
  /-- Fluid density `ρ`. -/
  ρ : ℝ
  /-- `x`-momentum `ρ * u`. -/
  mx : ℝ
  /-- `y`-momentum `ρ * v`. -/
  my : ℝ
  /-- `z`-momentum `ρ * w`. -/
  mz : ℝ
  /-- Total energy per unit volume `E`. -/
  E : ℝ
  /-- `x`-magnetic field `Bx`. -/
  Bx : ℝ
  /-- `y`-magnetic field `By`. -/
  By : ℝ
  /-- `z`-magnetic field `Bz`. -/
  Bz : ℝ

/-- Convert a primitive MHD state to conserved variables. -/
noncomputable def MHDPrim.toConserved (W : MHDPrim) : MHDConserved where
  ρ := W.ρ
  mx := W.ρ * W.u
  my := W.ρ * W.v
  mz := W.ρ * W.w
  E := totalEnergy W.ρ W.u W.v W.w W.e W.Bx W.By W.Bz
  Bx := W.Bx
  By := W.By
  Bz := W.Bz

/-- Definitional unfolding of `MHDPrim.toConserved`. -/
theorem MHDPrim.toConserved_def :
    MHDPrim.toConserved = fun W ↦
      { ρ := W.ρ, mx := W.ρ * W.u, my := W.ρ * W.v, mz := W.ρ * W.w,
        E := totalEnergy W.ρ W.u W.v W.w W.e W.Bx W.By W.Bz,
        Bx := W.Bx, By := W.By, Bz := W.Bz } :=
  (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_ρ (W : MHDPrim) : W.toConserved.ρ = W.ρ := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_mx (W : MHDPrim) : W.toConserved.mx = W.ρ * W.u := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_my (W : MHDPrim) : W.toConserved.my = W.ρ * W.v := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_mz (W : MHDPrim) : W.toConserved.mz = W.ρ * W.w := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_E (W : MHDPrim) :
    W.toConserved.E = totalEnergy W.ρ W.u W.v W.w W.e W.Bx W.By W.Bz := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_Bx (W : MHDPrim) : W.toConserved.Bx = W.Bx := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_By (W : MHDPrim) : W.toConserved.By = W.By := (rfl)

@[simp, grind =]
theorem MHDPrim.toConserved_Bz (W : MHDPrim) : W.toConserved.Bz = W.Bz := (rfl)

/-- Embed a conserved MHD state as a vector in `Fin 8 → ℝ`. -/
def MHDConserved.toVec (U : MHDConserved) : Fin 8 → ℝ :=
  ![U.ρ, U.mx, U.my, U.mz, U.E, U.Bx, U.By, U.Bz]

/-- Definitional unfolding of `MHDConserved.toVec`. -/
theorem MHDConserved.toVec_def :
    MHDConserved.toVec = fun U ↦ ![U.ρ, U.mx, U.my, U.mz, U.E, U.Bx, U.By, U.Bz] :=
  (rfl)

/-- Evaluation formula for `MHDConserved.toVec`. -/
@[simp, grind =]
theorem MHDConserved.toVec_apply (U : MHDConserved) :
    U.toVec = ![U.ρ, U.mx, U.my, U.mz, U.E, U.Bx, U.By, U.Bz] :=
  (rfl)

/-- Interpret a vector in `Fin 8 → ℝ` as a conserved MHD state. -/
def vecToMHDConserved (U : Fin 8 → ℝ) : MHDConserved where
  ρ := U 0
  mx := U 1
  my := U 2
  mz := U 3
  E := U 4
  Bx := U 5
  By := U 6
  Bz := U 7

/-- Definitional unfolding of `vecToMHDConserved`. -/
theorem vecToMHDConserved_def :
    vecToMHDConserved = fun U ↦
      { ρ := U 0, mx := U 1, my := U 2, mz := U 3, E := U 4,
        Bx := U 5, By := U 6, Bz := U 7 } :=
  (rfl)

/-- Evaluation formula for `vecToMHDConserved`. -/
@[simp, grind =]
theorem vecToMHDConserved_apply (U : Fin 8 → ℝ) :
    vecToMHDConserved U =
      { ρ := U 0, mx := U 1, my := U 2, mz := U 3, E := U 4,
        Bx := U 5, By := U 6, Bz := U 7 } :=
  (rfl)

/-- Left inverse for `MHDConserved.toVec ∘ vecToMHDConserved`. -/
theorem toVec_vecToMHDConserved (U : Fin 8 → ℝ) :
    (vecToMHDConserved U).toVec = U := by
  ext i
  fin_cases i <;> rfl

/-- Left inverse for `vecToMHDConserved ∘ MHDConserved.toVec`. -/
theorem vecToMHDConserved_toVec (U : MHDConserved) :
    vecToMHDConserved U.toVec = U := by
  ext <;> rfl

/-- Embed a primitive MHD state as a conserved vector in `Fin 8 → ℝ`. -/
noncomputable def MHDPrim.toConservedVec (W : MHDPrim) : Fin 8 → ℝ :=
  W.toConserved.toVec

/-- Definitional unfolding of `MHDPrim.toConservedVec`. -/
theorem MHDPrim.toConservedVec_def :
    MHDPrim.toConservedVec = fun W ↦ W.toConserved.toVec :=
  (rfl)

/-- Evaluation formula for `MHDPrim.toConservedVec`. -/
@[simp, grind =]
theorem MHDPrim.toConservedVec_apply (W : MHDPrim) :
    W.toConservedVec = W.toConserved.toVec :=
  (rfl)

/-- Recover primitive variables from conserved variables using a pressure law `p = pOfE ρ e`. -/
noncomputable def MHDConserved.toPrim (pOfE : ℝ → ℝ → ℝ) (U : MHDConserved) : MHDPrim :=
  let e := (U.E - kineticEnergy_of_momentum U.ρ U.mx U.my U.mz -
    magneticEnergy U.Bx U.By U.Bz) / U.ρ
  { ρ := U.ρ
    u := U.mx / U.ρ
    v := U.my / U.ρ
    w := U.mz / U.ρ
    p := pOfE U.ρ e
    e := e
    Bx := U.Bx
    By := U.By
    Bz := U.Bz }

/-- Definitional unfolding of `MHDConserved.toPrim`. -/
theorem MHDConserved.toPrim_def :
    MHDConserved.toPrim = fun pOfE U ↦
      let e := (U.E - kineticEnergy_of_momentum U.ρ U.mx U.my U.mz -
        magneticEnergy U.Bx U.By U.Bz) / U.ρ
      { ρ := U.ρ, u := U.mx / U.ρ, v := U.my / U.ρ, w := U.mz / U.ρ,
        p := pOfE U.ρ e, e := e, Bx := U.Bx, By := U.By, Bz := U.Bz } :=
  (rfl)

/-- Evaluation formula for `MHDConserved.toPrim`. -/
@[simp, grind =]
theorem MHDConserved.toPrim_apply (pOfE : ℝ → ℝ → ℝ) (U : MHDConserved) :
    U.toPrim pOfE =
      let e := (U.E - kineticEnergy_of_momentum U.ρ U.mx U.my U.mz -
        magneticEnergy U.Bx U.By U.Bz) / U.ρ
      { ρ := U.ρ, u := U.mx / U.ρ, v := U.my / U.ρ, w := U.mz / U.ρ,
        p := pOfE U.ρ e, e := e, Bx := U.Bx, By := U.By, Bz := U.Bz } :=
  (rfl)

/-- Primitive-to-conserved-to-primitive round trip when `ρ ≠ 0` and `pOfE W.ρ W.e = W.p`. -/
theorem toPrim_toConserved (pOfE : ℝ → ℝ → ℝ) (W : MHDPrim) (hρ : W.ρ ≠ 0)
    (hp : pOfE W.ρ W.e = W.p) :
    W.toConserved.toPrim pOfE = W := by
  have hk : kineticEnergy_of_momentum W.ρ (W.ρ * W.u) (W.ρ * W.v) (W.ρ * W.w) =
      kineticEnergy W.ρ W.u W.v W.w :=
    kineticEnergy_of_momentum_eq hρ rfl rfl rfl
  have he : (totalEnergy W.ρ W.u W.v W.w W.e W.Bx W.By W.Bz -
      kineticEnergy_of_momentum W.ρ (W.ρ * W.u) (W.ρ * W.v) (W.ρ * W.w) -
      magneticEnergy W.Bx W.By W.Bz) / W.ρ = W.e := by
    rw [hk, totalEnergy_apply]
    field_simp
    ring
  ext <;> simp only [MHDConserved.toPrim_apply, MHDPrim.toConserved_ρ, MHDPrim.toConserved_mx,
    MHDPrim.toConserved_my, MHDPrim.toConserved_mz, MHDPrim.toConserved_E, MHDPrim.toConserved_Bx,
    MHDPrim.toConserved_By, MHDPrim.toConserved_Bz]
  · exact mul_div_cancel_left₀ W.u hρ
  · exact mul_div_cancel_left₀ W.v hρ
  · exact mul_div_cancel_left₀ W.w hρ
  · rw [he, hp]
  · exact he

/-- Conserved-to-primitive-to-conserved round trip when `ρ ≠ 0`. -/
theorem toConserved_toPrim (pOfE : ℝ → ℝ → ℝ) (U : MHDConserved) (hρ : U.ρ ≠ 0) :
    (U.toPrim pOfE).toConserved = U := by
  ext <;> simp only [MHDConserved.toPrim_apply, MHDPrim.toConserved_ρ, MHDPrim.toConserved_mx,
    MHDPrim.toConserved_my, MHDPrim.toConserved_mz, MHDPrim.toConserved_E, MHDPrim.toConserved_Bx,
    MHDPrim.toConserved_By, MHDPrim.toConserved_Bz, totalEnergy_apply, kineticEnergy_apply,
    kineticEnergy_of_momentum_apply, magneticEnergy_apply]
  · exact mul_div_cancel₀ U.mx hρ
  · exact mul_div_cancel₀ U.my hρ
  · exact mul_div_cancel₀ U.mz hρ
  · field_simp
    ring

end StateVariables

/-! ## 2. 2D Uniform Cartesian Grid and Boundary Modes (§3) -/

section GridDefinitions

/-- Impermeable boundary condition mode on a 2D Cartesian mesh (`main.tex`, §3.5, §3.8). -/
inductive BoundaryMode where
  | periodic
  | reflective
  deriving DecidableEq

/-- Two-dimensional uniform Cartesian computational grid (`main.tex`, §3, lines 715–727). -/
@[ext]
structure Grid2D where
  /-- Number of cells in the `x`-direction. -/
  Nx : ℕ
  /-- Number of cells in the `y`-direction. -/
  Ny : ℕ
  /-- Positivity of `Nx`. -/
  nx_pos : 0 < Nx
  /-- Positivity of `Ny`. -/
  ny_pos : 0 < Ny
  /-- Cell spacing in `x`. -/
  dx : ℝ
  /-- Cell spacing in `y`. -/
  dy : ℝ
  /-- Time step size `Δt`. -/
  dt : ℝ
  /-- Positivity of `dx`. -/
  dx_pos : 0 < dx
  /-- Positivity of `dy`. -/
  dy_pos : 0 < dy
  /-- Positivity of `dt`. -/
  dt_pos : 0 < dt
  /-- Boundary condition mode. -/
  bc : BoundaryMode

namespace Grid2D

/-- Canonical cell index type `Fin G.Nx × Fin G.Ny` on a 2D uniform grid `G`. -/
abbrev CellIdx (G : Grid2D) : Type := Fin G.Nx × Fin G.Ny

/-- Nonemptiness of `G.CellIdx` from `G.nx_pos` and `G.ny_pos`. -/
theorem cellIdx_nonempty (G : Grid2D) : Nonempty G.CellIdx :=
  ⟨(⟨0, G.nx_pos⟩, ⟨0, G.ny_pos⟩)⟩

/-- `Finset.univ` on `G.CellIdx` is nonempty. -/
theorem univ_cellIdx_nonempty (G : Grid2D) : (Finset.univ : Finset G.CellIdx).Nonempty :=
  ⟨(⟨0, G.nx_pos⟩, ⟨0, G.ny_pos⟩), Finset.mem_univ _⟩

end Grid2D

/-- Periodic successor index `(i + 1) mod n` on `Fin n` when `0 < n`. -/
def shiftSucc {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Definitional unfolding of `shiftSucc`. -/
theorem shiftSucc_def {n : ℕ} (hn : 0 < n) :
    shiftSucc hn = fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := (rfl)

/-- Evaluation formula for `shiftSucc`. -/
@[simp, grind =]
theorem shiftSucc_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shiftSucc hn i = ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := (rfl)

/-- Periodic predecessor index `(i + n - 1) mod n` on `Fin n` when `0 < n`. -/
def shiftPred {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Definitional unfolding of `shiftPred`. -/
theorem shiftPred_def {n : ℕ} (hn : 0 < n) :
    shiftPred hn = fun i ↦ ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩ := (rfl)

/-- Evaluation formula for `shiftPred`. -/
@[simp, grind =]
theorem shiftPred_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shiftPred hn i = ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩ := (rfl)

/-- `shiftPred` is a left inverse to `shiftSucc`. -/
theorem shiftPred_shiftSucc {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shiftPred hn (shiftSucc hn i) = i := by
  ext
  simp only [shiftPred_apply, shiftSucc_apply]
  have hlt : i.1 < n := i.2
  have h1 : (i.1 + 1) % n + n - 1 = (i.1 + 1) % n + (n - 1) := by omega
  rw [h1]
  calc
    ((i.1 + 1) % n + (n - 1)) % n = (i.1 + 1 + (n - 1)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (i.1 + n) % n := by congr 1; omega
    _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- `shiftSucc` is a left inverse to `shiftPred`. -/
theorem shiftSucc_shiftPred {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shiftSucc hn (shiftPred hn i) = i := by
  ext
  simp only [shiftSucc_apply, shiftPred_apply]
  have hlt : i.1 < n := i.2
  have h1 : i.1 + n - 1 = i.1 + (n - 1) := by omega
  rw [h1]
  calc
    ((i.1 + (n - 1)) % n + 1) % n = (i.1 + (n - 1) + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (i.1 + n) % n := by congr 1; omega
    _ = i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- `shiftSucc` is bijective on `Fin n`. -/
theorem shiftSucc_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (shiftSucc hn) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shiftPred hn, shiftPred_shiftSucc hn, shiftSucc_shiftPred hn⟩

/-- `shiftPred` is bijective on `Fin n`. -/
theorem shiftPred_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (shiftPred hn) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shiftSucc hn, shiftSucc_shiftPred hn, shiftPred_shiftSucc hn⟩

/-- When `i.1 + 1 < n`, `(shiftSucc hn i).1 = i.1 + 1`. -/
theorem shiftSucc_val_of_lt {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i.1 + 1 < n) :
    (shiftSucc hn i).1 = i.1 + 1 := by
  simp [Nat.mod_eq_of_lt hi]

/-- When `0 < i.1`, `(shiftPred hn i).1 = i.1 - 1`. -/
theorem shiftPred_val_of_pos {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : 0 < i.1) :
    (shiftPred hn i).1 = i.1 - 1 := by
  have hlt : i.1 < n := i.2
  have heq : i.1 + n - 1 = (i.1 - 1) + n := by omega
  simp [heq, Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]

/-- `0 < (shiftSucc hn i).1` holds if and only if `i.1 + 1 < n`. -/
theorem shiftSucc_val_pos_iff {n : ℕ} (hn : 0 < n) (i : Fin n) :
    0 < (shiftSucc hn i).1 ↔ i.1 + 1 < n := by
  have hlt : i.1 < n := i.2
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h | h
  · simp [Nat.mod_eq_of_lt h, h]
  · have h' : i.1 + 1 = n := h
    simp [h']

/-- `(shiftPred hn i).1 + 1 < n` holds if and only if `0 < i.1`. -/
theorem shiftPred_val_succ_lt_iff {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (shiftPred hn i).1 + 1 < n ↔ 0 < i.1 := by
  have h := shiftSucc_val_pos_iff hn (shiftPred hn i)
  rw [shiftSucc_shiftPred] at h
  exact h.symm

/-- Boundary-aware left `x`-neighbor on `Fin G.Nx`. -/
def neighborXPred (G : Grid2D) (i : Fin G.Nx) : Fin G.Nx :=
  match G.bc with
  | .periodic => shiftPred G.nx_pos i
  | .reflective => if 0 < i.1 then shiftPred G.nx_pos i else i

/-- Definitional unfolding of `neighborXPred`. -/
theorem neighborXPred_def (G : Grid2D) :
    neighborXPred G = fun i ↦ match G.bc with
      | .periodic => shiftPred G.nx_pos i
      | .reflective => if 0 < i.1 then shiftPred G.nx_pos i else i := (rfl)

/-- Evaluation formula for `neighborXPred`. -/
@[simp, grind =]
theorem neighborXPred_apply (G : Grid2D) (i : Fin G.Nx) :
    neighborXPred G i = match G.bc with
      | .periodic => shiftPred G.nx_pos i
      | .reflective => if 0 < i.1 then shiftPred G.nx_pos i else i := (rfl)

/-- Boundary-aware right `x`-neighbor on `Fin G.Nx`. -/
def neighborXSucc (G : Grid2D) (i : Fin G.Nx) : Fin G.Nx :=
  match G.bc with
  | .periodic => shiftSucc G.nx_pos i
  | .reflective => if i.1 + 1 < G.Nx then shiftSucc G.nx_pos i else i

/-- Definitional unfolding of `neighborXSucc`. -/
theorem neighborXSucc_def (G : Grid2D) :
    neighborXSucc G = fun i ↦ match G.bc with
      | .periodic => shiftSucc G.nx_pos i
      | .reflective => if i.1 + 1 < G.Nx then shiftSucc G.nx_pos i else i := (rfl)

/-- Evaluation formula for `neighborXSucc`. -/
@[simp, grind =]
theorem neighborXSucc_apply (G : Grid2D) (i : Fin G.Nx) :
    neighborXSucc G i = match G.bc with
      | .periodic => shiftSucc G.nx_pos i
      | .reflective => if i.1 + 1 < G.Nx then shiftSucc G.nx_pos i else i := (rfl)

/-- Boundary-aware bottom `y`-neighbor on `Fin G.Ny`. -/
def neighborYPred (G : Grid2D) (j : Fin G.Ny) : Fin G.Ny :=
  match G.bc with
  | .periodic => shiftPred G.ny_pos j
  | .reflective => if 0 < j.1 then shiftPred G.ny_pos j else j

/-- Definitional unfolding of `neighborYPred`. -/
theorem neighborYPred_def (G : Grid2D) :
    neighborYPred G = fun j ↦ match G.bc with
      | .periodic => shiftPred G.ny_pos j
      | .reflective => if 0 < j.1 then shiftPred G.ny_pos j else j := (rfl)

/-- Evaluation formula for `neighborYPred`. -/
@[simp, grind =]
theorem neighborYPred_apply (G : Grid2D) (j : Fin G.Ny) :
    neighborYPred G j = match G.bc with
      | .periodic => shiftPred G.ny_pos j
      | .reflective => if 0 < j.1 then shiftPred G.ny_pos j else j := (rfl)

/-- Boundary-aware top `y`-neighbor on `Fin G.Ny`. -/
def neighborYSucc (G : Grid2D) (j : Fin G.Ny) : Fin G.Ny :=
  match G.bc with
  | .periodic => shiftSucc G.ny_pos j
  | .reflective => if j.1 + 1 < G.Ny then shiftSucc G.ny_pos j else j

/-- Definitional unfolding of `neighborYSucc`. -/
theorem neighborYSucc_def (G : Grid2D) :
    neighborYSucc G = fun j ↦ match G.bc with
      | .periodic => shiftSucc G.ny_pos j
      | .reflective => if j.1 + 1 < G.Ny then shiftSucc G.ny_pos j else j := (rfl)

/-- Evaluation formula for `neighborYSucc`. -/
@[simp, grind =]
theorem neighborYSucc_apply (G : Grid2D) (j : Fin G.Ny) :
    neighborYSucc G j = match G.bc with
      | .periodic => shiftSucc G.ny_pos j
      | .reflective => if j.1 + 1 < G.Ny then shiftSucc G.ny_pos j else j := (rfl)

end GridDefinitions

end Papers.arxiv_2608_15837
