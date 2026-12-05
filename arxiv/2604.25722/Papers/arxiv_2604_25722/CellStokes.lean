module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.ExponentialKernel
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Periodic Cell Stokes Homogenization and Modal Expansion

Formalizes Section 2 and the cell Stokes spectral expansion in Section 3.1 of P. N. Vabishchevich,
*"Computational homogenization of unsteady flows in a periodic porous medium"*
(`arXiv:2604.25722v1`).

## Main declarations

- **Geometry**: `isOpen_coordBox`, `unitPeriodCell`, `coe_unitPeriodCell`, `mem_unitPeriodCell`,
  `volume_unitPeriodCell`, `PeriodicPorousCell`, `PeriodicPorousCell.IsWellFormed`,
  `PeriodicPorousCell.isWellFormed_iff`, `volume_fluidPart_le_one`, `volume_fluidPart_lt_top`,
  `volume_fluidPart_pos`, `toReal_volume_fluidPart_le_one`, `isFiniteMeasure_restrict_fluidPart`,
  `centralPoreCell`, `isWellFormed_centralPoreCell`.
- **Microscale, macroscale, and unsteady cell PDEs**: `SatisfiesScaledUnsteadyStokes`,
  `darcyMemoryVelocity`, `SatisfiesMacroDarcyMemory`, `IsUnitPeriodic`,
  `SatisfiesCellUnsteadyStokes`, `dynamicPermeabilityFromCell`, `dynamicPermeabilityFromCell_zero`.
- **Cell Stokes spectrum & $L^2(Y_f; \mathbb{R}^d)$ modal expansion**: `IsCellStokesEigenpair`,
  `isCellStokesEigenpair_iff`, `timeHarmonic_of_isCellStokesEigenpair`, `CellL2`, `memLp_cellBasis`,
  `cellBasisL2`, `coeFn_cellBasisL2`, `inner_cellBasisL2_eq_setIntegral`,
  `inner_cellBasisL2_right_eq_setIntegral`, `norm_sq_cellBasisL2`, `cellModalCoeff`,
  `cellModalCoeff_eq_setIntegral`, `summable_sq_cellModalCoeff`, `tsum_sq_cellModalCoeff_le`,
  `tsum_sq_cellModalCoeff_le_one`, `cellSpectralVelocityL2`,
  `summable_cellSpectralVelocityL2_term`, `summable_cellSpectralVelocityL2_term_of_monotone`,
  `inner_cellSpectralVelocityL2_eq_expMemoryKernel`.

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §2: `\label{2.1}`–`\label{2.4}`
  (`SatisfiesScaledUnsteadyStokes`), `\label{2.5}`–`\label{2.6}` (`darcyMemoryVelocity`,
  `SatisfiesMacroDarcyMemory`), `\label{2.7}`–`\label{2.11}` (`SatisfiesCellUnsteadyStokes`,
  `dynamicPermeabilityFromCell`).
- §3.1: `\label{3.1}`–`\label{3.6}` (`IsCellStokesEigenpair`, `cellModalCoeff`,
  `cellSpectralVelocityL2`, `inner_cellSpectralVelocityL2_eq_expMemoryKernel`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_25722

open InnerProductSpace Laplacian Matrix MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace

/-! ### 1. Periodic Porous Cell Geometry -/

section CellGeometry

/-- Every open coordinate box $\prod_i (\mathrm{lo}_i, \mathrm{hi}_i)$ is open in $\mathbb{R}^d$. -/
theorem isOpen_coordBox {d : ℕ} (lo hi : Fin d → ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ioo (lo i) (hi i)} := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  have hpre : {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ioo (lo i) (hi i)} =
      e ⁻¹' (univ.pi fun i : Fin d ↦ Ioo (lo i) (hi i)) := by ext y; simp [e, Set.mem_pi]
  exact hpre ▸ (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous

/-- The open unit periodicity hypercube $Y = (0, 1)^d \subset \mathbb{R}^d$. -/
def unitPeriodCell (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ioo 0 1}, isOpen_coordBox (fun _ ↦ 0) (fun _ ↦ 1)⟩
theorem coe_unitPeriodCell (d : ℕ) :
    (unitPeriodCell d : Set (EuclideanSpace ℝ (Fin d))) = {y | ∀ i, y i ∈ Ioo 0 1} := rfl
@[simp, grind =] theorem mem_unitPeriodCell {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ unitPeriodCell d ↔ ∀ i, y i ∈ Ioo 0 1 := Iff.rfl

/-- Exact Lebesgue volume $|Y| = 1$ of the open unit periodicity cell $Y = (0, 1)^d$. -/
theorem volume_unitPeriodCell (d : ℕ) :
    volume (unitPeriodCell d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) =
      (unitPeriodCell d : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [coe_unitPeriodCell]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioo]

/-- Geometric decomposition $Y = Y_f \cup Y_s \cup \Gamma$ of the periodicity cell. -/
@[ext] structure PeriodicPorousCell (d : ℕ) where
  /-- Open fluid pore subdomain $Y_f \subseteq Y$. -/
  fluidPart : Opens (EuclideanSpace ℝ (Fin d))
  /-- Solid matrix region $Y_s \subseteq Y$. -/
  solidPart : Set (EuclideanSpace ℝ (Fin d))
  /-- Fluid–solid interface $\Gamma = \partial Y_f \cap \overline{Y_s}$. -/
  interface : Set (EuclideanSpace ℝ (Fin d))

/-- Geometric well-formedness predicate for a periodic porous cell decomposition. -/
structure PeriodicPorousCell.IsWellFormed {d : ℕ} (cell : PeriodicPorousCell d) : Prop where
  /-- Inclusion of the fluid pore region inside $Y = (0, 1)^d$. -/
  fluidPart_subset : (cell.fluidPart : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitPeriodCell d
  /-- Inclusion of the solid matrix region inside $Y = (0, 1)^d$. -/
  solidPart_subset : cell.solidPart ⊆ (unitPeriodCell d : Set (EuclideanSpace ℝ (Fin d)))
  /-- Covering of $Y = (0, 1)^d$ by the decomposition $Y_f \cup Y_s \cup \Gamma$. -/
  unitPeriodCell_subset : (unitPeriodCell d : Set (EuclideanSpace ℝ (Fin d))) ⊆
    (cell.fluidPart : Set (EuclideanSpace ℝ (Fin d))) ∪ cell.solidPart ∪ cell.interface
  /-- Nonemptiness of the open fluid pore region $Y_f$. -/
  fluidPart_nonempty : (cell.fluidPart : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  /-- Disjointness of $Y_f$ and $Y_s$. -/
  disjoint_fluidPart_solidPart :
    Disjoint (cell.fluidPart : Set (EuclideanSpace ℝ (Fin d))) cell.solidPart
  /-- Identification of $\Gamma$ with $\partial Y_f \cap \overline{Y_s}$. -/
  interface_eq : cell.interface =
    frontier (cell.fluidPart : Set (EuclideanSpace ℝ (Fin d))) ∩ closure cell.solidPart

section CellWellFormed
variable {d : ℕ} {cell : PeriodicPorousCell d}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
@[grind =] theorem PeriodicPorousCell.isWellFormed_iff : cell.IsWellFormed ↔
    (cell.fluidPart : Set Euc) ⊆ unitPeriodCell d ∧
    cell.solidPart ⊆ (unitPeriodCell d : Set Euc) ∧
    (unitPeriodCell d : Set Euc) ⊆ (cell.fluidPart : Set Euc) ∪ cell.solidPart ∪ cell.interface ∧
    (cell.fluidPart : Set Euc).Nonempty ∧
    Disjoint (cell.fluidPart : Set Euc) cell.solidPart ∧
    cell.interface = frontier (cell.fluidPart : Set Euc) ∩ closure cell.solidPart :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
/-- For any well-formed periodic porous cell, the Lebesgue volume of $Y_f$ is at most $1$. -/
theorem volume_fluidPart_le_one (hcell : cell.IsWellFormed) :
    volume (cell.fluidPart : Set Euc) ≤ 1 :=
  (measure_mono hcell.fluidPart_subset).trans_eq (volume_unitPeriodCell d)
/-- For any well-formed periodic porous cell, the Lebesgue volume of $Y_f$ is finite. -/
theorem volume_fluidPart_lt_top (hcell : cell.IsWellFormed) :
    volume (cell.fluidPart : Set Euc) < ⊤ :=
  (volume_fluidPart_le_one hcell).trans_lt ENNReal.one_lt_top
/-- For any well-formed periodic porous cell, $Y_f$ has strictly positive Lebesgue volume. -/
theorem volume_fluidPart_pos (hcell : cell.IsWellFormed) : 0 < volume (cell.fluidPart : Set Euc) :=
  cell.fluidPart.isOpen.measure_pos volume hcell.fluidPart_nonempty
/-- Real-valued porosity upper bound $|Y_f| \le 1$ on a well-formed periodic porous cell. -/
theorem toReal_volume_fluidPart_le_one (hcell : cell.IsWellFormed) :
    (volume (cell.fluidPart : Set Euc)).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (volume_fluidPart_le_one hcell)
/-- Restriction of Lebesgue measure to $Y_f$ of a well-formed cell is a finite measure. -/
theorem isFiniteMeasure_restrict_fluidPart (hcell : cell.IsWellFormed) :
    IsFiniteMeasure (volume.restrict (cell.fluidPart : Set Euc)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_fluidPart_lt_top hcell⟩
end CellWellFormed

/-- Concrete $d$-dimensional porous cell with central fluid pore $(1/4, 3/4)^d \subset Y$. -/
def centralPoreCell (d : ℕ) : PeriodicPorousCell d :=
  let Yf : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{y | ∀ i, y i ∈ Ioo (1 / 4 : ℝ) (3 / 4)}, isOpen_coordBox (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4)⟩
  let Ys : Set (EuclideanSpace ℝ (Fin d)) := (unitPeriodCell d : Set _) \ (Yf : Set _)
  ⟨Yf, Ys, frontier (Yf : Set _) ∩ closure Ys⟩
/-- `centralPoreCell d` satisfies `PeriodicPorousCell.IsWellFormed` for every $d$. -/
theorem isWellFormed_centralPoreCell (d : ℕ) : (centralPoreCell d).IsWellFormed where
  fluidPart_subset _ hy i := ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  solidPart_subset := sdiff_subset
  unitPeriodCell_subset y hy := by
    by_cases h : y ∈ ((centralPoreCell d).fluidPart : Set (EuclideanSpace ℝ (Fin d)))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hy, h⟩)
  fluidPart_nonempty := ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by simp; norm_num⟩
  disjoint_fluidPart_solidPart := disjoint_sdiff_self_right
  interface_eq := rfl
end CellGeometry

/-! ### 2. Microscale Stokes System, Macroscale Memory Darcy Law, and Unsteady Cell Problem -/

section MicroMacroAndCellStokes
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "VecT" => ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "ScaT" => ℝ → EuclideanSpace ℝ (Fin d) → ℝ

/-- Nondimensionalized unsteady Stokes system in $\Omega^\varepsilon$ with scale $\varepsilon$. -/
def SatisfiesScaledUnsteadyStokes (ε : ℝ) (OmegaEps : Set Euc) (u : VecT) (p : ScaT)
    (f : VecT) : Prop :=
  (∀ t > 0, ∀ x ∈ OmegaEps,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧ DifferentiableAt ℝ (p t) x ∧
    deriv (fun s ↦ u s x) t - ε ^ 2 • Δ (u t) x + ∇ (p t) x = f t x ∧ pointwiseDiv (u t) x = 0) ∧
  (∀ t > 0, ∀ x ∈ frontier OmegaEps, u t x = 0) ∧ (∀ x ∈ OmegaEps, u 0 x = 0)
@[grind =] theorem satisfiesScaledUnsteadyStokes_iff {ε : ℝ} {OmegaEps : Set Euc}
    {u f : VecT} {p : ScaT} : SatisfiesScaledUnsteadyStokes ε OmegaEps u p f ↔
      (∀ t > 0, ∀ x ∈ OmegaEps, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        DifferentiableAt ℝ (p t) x ∧
        deriv (fun s ↦ u s x) t - ε ^ 2 • Δ (u t) x + ∇ (p t) x = f t x ∧
        pointwiseDiv (u t) x = 0) ∧
      (∀ t > 0, ∀ x ∈ frontier OmegaEps, u t x = 0) ∧ (∀ x ∈ OmegaEps, u 0 x = 0) := Iff.rfl

/-- Macroscale Darcy filtration velocity $u(t, x) = -\int_0^t K(t - s)(\nabla p - f)\,ds$. -/
def darcyMemoryVelocity (K : ℝ → Mat) (p : ScaT) (f : VecT) (t : ℝ) (x : Euc) : Euc :=
  -∫ s in (0 : ℝ)..t, WithLp.toLp 2 (K (t - s) *ᵥ (∇ (p s) x - f s x).ofLp)
theorem darcyMemoryVelocity_def (K : ℝ → Mat) (p : ScaT) (f : VecT) (t : ℝ) (x : Euc) :
    darcyMemoryVelocity K p f t x =
      -∫ s in (0 : ℝ)..t, WithLp.toLp 2 (K (t - s) *ᵥ (∇ (p s) x - f s x).ofLp) := rfl
@[simp, grind =] theorem darcyMemoryVelocity_zero (K : ℝ → Mat) (p : ScaT) (f : VecT) (x : Euc) :
    darcyMemoryVelocity K p f 0 x = 0 := by simp [darcyMemoryVelocity_def]

/-- Homogenized macroscale Darcy system with memory on $\Omega \subseteq \mathbb{R}^d$. -/
def SatisfiesMacroDarcyMemory (Omega : Set Euc) (K : ℝ → Mat) (u : VecT) (p : ScaT)
    (f : VecT) : Prop := ∀ t > 0, ∀ x ∈ Omega, (∀ s ∈ Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
    IntervalIntegrable (fun s ↦ WithLp.toLp 2 (K (t - s) *ᵥ (∇ (p s) x - f s x).ofLp)) volume 0 t ∧
    DifferentiableAt ℝ (u t) x ∧ u t x = darcyMemoryVelocity K p f t x ∧ pointwiseDiv (u t) x = 0
@[grind =] theorem satisfiesMacroDarcyMemory_iff {Omega : Set Euc} {K : ℝ → Mat}
    {u f : VecT} {p : ScaT} : SatisfiesMacroDarcyMemory Omega K u p f ↔
      ∀ t > 0, ∀ x ∈ Omega, (∀ s ∈ Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
        IntervalIntegrable
          (fun s ↦ WithLp.toLp 2 (K (t - s) *ᵥ (∇ (p s) x - f s x).ofLp)) volume 0 t ∧
        DifferentiableAt ℝ (u t) x ∧
        u t x = darcyMemoryVelocity K p f t x ∧ pointwiseDiv (u t) x = 0 := Iff.rfl

/-- Unit lattice periodicity $w(y + e_i) = w(y)$ along every coordinate axis. -/
def IsUnitPeriodic {F : Type*} (w : Euc → F) : Prop :=
  ∀ i : Fin d, ∀ y : Euc, w (y + EuclideanSpace.single i 1) = w y
@[grind =] theorem isUnitPeriodic_iff {F : Type*} {w : Euc → F} :
    IsUnitPeriodic w ↔ ∀ i : Fin d, ∀ y : Euc, w (y + EuclideanSpace.single i 1) = w y := Iff.rfl
/-- Scalar multiplication preserves unit periodicity. -/
theorem IsUnitPeriodic.smul {F : Type*} [SMul ℝ F] {w : Euc → F} (hw : IsUnitPeriodic w) (c : ℝ) :
    IsUnitPeriodic (fun y ↦ c • w y) := fun i y ↦ congr_arg (c • ·) (hw i y)

/-- Auxiliary unsteady cell Stokes problem with unit initial velocity $w_j(0, y) = e_j$ on $Y_f$. -/
def SatisfiesCellUnsteadyStokes (cell : PeriodicPorousCell d) (j : Fin d)
    (w : VecT) (π : ScaT) : Prop :=
  (∀ t > 0, ∀ y ∈ cell.fluidPart,
    DifferentiableAt ℝ (fun s ↦ w s y) t ∧ ContDiffAt ℝ 2 (w t) y ∧ DifferentiableAt ℝ (π t) y ∧
    deriv (fun s ↦ w s y) t - Δ (w t) y + ∇ (π t) y = 0 ∧ pointwiseDiv (w t) y = 0) ∧
  (∀ t > 0, ∀ y ∈ cell.interface, w t y = 0) ∧ (∀ t > 0, IsUnitPeriodic (w t)) ∧
  (∀ y ∈ cell.fluidPart, w 0 y = EuclideanSpace.single j 1)
@[grind =] theorem satisfiesCellUnsteadyStokes_iff {cell : PeriodicPorousCell d} {j : Fin d}
    {w : VecT} {π : ScaT} : SatisfiesCellUnsteadyStokes cell j w π ↔
      (∀ t > 0, ∀ y ∈ cell.fluidPart, DifferentiableAt ℝ (fun s ↦ w s y) t ∧
        ContDiffAt ℝ 2 (w t) y ∧ DifferentiableAt ℝ (π t) y ∧
        deriv (fun s ↦ w s y) t - Δ (w t) y + ∇ (π t) y = 0 ∧ pointwiseDiv (w t) y = 0) ∧
      (∀ t > 0, ∀ y ∈ cell.interface, w t y = 0) ∧ (∀ t > 0, IsUnitPeriodic (w t)) ∧
      (∀ y ∈ cell.fluidPart, w 0 y = EuclideanSpace.single j 1) := Iff.rfl

/-- Dynamic permeability tensor $K_{ij}(t) = \int_{Y_f} \langle w_j(t, y), e_i \rangle \, dy$. -/
def dynamicPermeabilityFromCell (cell : PeriodicPorousCell d) (w : Fin d → VecT) (t : ℝ) : Mat :=
  Matrix.of fun i j ↦ ∫ y in (cell.fluidPart : Set Euc), ⟪w j t y, EuclideanSpace.single i 1⟫_ℝ
theorem dynamicPermeabilityFromCell_def (cell : PeriodicPorousCell d) (w : Fin d → VecT) (t : ℝ) :
    dynamicPermeabilityFromCell cell w t = Matrix.of fun i j ↦
      ∫ y in (cell.fluidPart : Set Euc), ⟪w j t y, EuclideanSpace.single i 1⟫_ℝ := rfl
@[simp, grind =] theorem dynamicPermeabilityFromCell_apply (cell : PeriodicPorousCell d)
    (w : Fin d → VecT) (t : ℝ) (i j : Fin d) : dynamicPermeabilityFromCell cell w t i j =
      ∫ y in (cell.fluidPart : Set Euc), ⟪w j t y, EuclideanSpace.single i 1⟫_ℝ := rfl
/-- At $t = 0$, cell velocities satisfying $w_j(0, y) = e_j$ on a well-formed $Y_f$ give
$K(0) = |Y_f| I_d$. -/
theorem dynamicPermeabilityFromCell_zero {cell : PeriodicPorousCell d} (hc : cell.IsWellFormed)
    {w : Fin d → VecT}
    (hw0 : ∀ j : Fin d, ∀ y ∈ cell.fluidPart, w j 0 y = EuclideanSpace.single j 1) :
    dynamicPermeabilityFromCell cell w 0 =
      (volume (cell.fluidPart : Set Euc)).toReal • (1 : Mat) := by
  ext i j; rw [dynamicPermeabilityFromCell_apply, Matrix.smul_apply, smul_eq_mul]
  have hfin : IsFiniteMeasure (volume.restrict (cell.fluidPart : Set Euc)) :=
    isFiniteMeasure_restrict_fluidPart hc
  have hcongr : ∫ y in (cell.fluidPart : Set Euc), ⟪w j 0 y, EuclideanSpace.single i 1⟫_ℝ =
      ∫ _ in (cell.fluidPart : Set Euc), ((1 : Mat) i j) := by
    refine setIntegral_congr_fun cell.fluidPart.isOpen.measurableSet fun y hy ↦ ?_
    rw [hw0 j y hy, PiLp.inner_apply]; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Ne.symm hij]
  rw [hcongr, setIntegral_const, Measure.real, smul_eq_mul]

end MicroMacroAndCellStokes

/-! ### 3. Cell Stokes Spectral Problem and $L^2(Y_f; \mathbb{R}^d)$ Modal Expansion -/

section CellStokesSpectrum

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ
local notation "Cell" => PeriodicPorousCell d

/-- Classical eigenpair $(\lambda, \varphi, \eta)$ of the periodic cell Stokes operator on $Y_f$. -/
def IsCellStokesEigenpair (cell : Cell) (lam : ℝ) (φ : Vec) (η : Sca) : Prop :=
  (∀ y ∈ cell.fluidPart, ContDiffAt ℝ 2 φ y ∧ DifferentiableAt ℝ η y ∧
    -Δ φ y + ∇ η y = lam • φ y ∧ pointwiseDiv φ y = 0) ∧
  (∀ y ∈ cell.interface, φ y = 0) ∧ IsUnitPeriodic φ

@[grind =] theorem isCellStokesEigenpair_iff {cell : Cell} {lam : ℝ} {φ : Vec} {η : Sca} :
    IsCellStokesEigenpair cell lam φ η ↔
      (∀ y ∈ cell.fluidPart, ContDiffAt ℝ 2 φ y ∧ DifferentiableAt ℝ η y ∧
        -Δ φ y + ∇ η y = lam • φ y ∧ pointwiseDiv φ y = 0) ∧
      (∀ y ∈ cell.interface, φ y = 0) ∧ IsUnitPeriodic φ := Iff.rfl

/-- Every classical cell Stokes eigenpair generates an exponentially decaying unsteady solution. -/
theorem timeHarmonic_of_isCellStokesEigenpair {cell : Cell} {lam : ℝ}
    {φ : Vec} {η : Sca} (heig : IsCellStokesEigenpair cell lam φ η) (t : ℝ) :
    (∀ y ∈ cell.fluidPart,
      HasDerivAt (fun s ↦ Real.exp (-lam * s) • φ y) ((-lam * Real.exp (-lam * t)) • φ y) t ∧
      deriv (fun s ↦ Real.exp (-lam * s) • φ y) t - Δ (fun z ↦ Real.exp (-lam * t) • φ z) y +
        ∇ (fun z ↦ Real.exp (-lam * t) * η z) y = 0 ∧
      pointwiseDiv (fun z ↦ Real.exp (-lam * t) • φ z) y = 0) ∧
    (∀ y ∈ cell.interface, Real.exp (-lam * t) • φ y = 0) ∧
    IsUnitPeriodic (fun z ↦ Real.exp (-lam * t) • φ z) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ by simp [heig.2.1 y hy], heig.2.2.smul _⟩
  obtain ⟨hφ2, _, hstokes, hdiv⟩ := heig.1 y hy
  have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    rw [mul_comm]; exact hlin.exp
  have hdt := hexp.smul_const (φ y)
  have hlap : Δ (fun z ↦ Real.exp (-lam * t) • φ z) y = Real.exp (-lam * t) • Δ φ y :=
    hφ2.laplacian_CLM_comp_left (l := Real.exp (-lam * t) • ContinuousLinearMap.id ℝ Euc)
  have hgrad : ∇ (fun z ↦ Real.exp (-lam * t) * η z) y = Real.exp (-lam * t) • ∇ η y := by
    change ∇ (Real.exp (-lam * t) • η) y = Real.exp (-lam * t) • ∇ η y
    simpa using TauCeti.gradient_const_smul (f := η) (x := y) (Real.exp (-lam * t))
  have hpdiv : pointwiseDiv (fun z ↦ Real.exp (-lam * t) • φ z) y = 0 := by
    rw [pointwiseDiv_apply]
    change LinearMap.trace ℝ Euc (fderiv ℝ (Real.exp (-lam * t) • φ) y : Euc →ₗ[ℝ] Euc) = 0
    rw [fderiv_const_smul (hφ2.differentiableAt (by norm_num))]
    simp [map_smul, ← pointwiseDiv_apply, hdiv]
  refine ⟨hdt, ?_, hpdiv⟩; rw [hdt.deriv, hlap, hgrad]
  calc (-lam * Real.exp (-lam * t)) • φ y - Real.exp (-lam * t) • Δ φ y +
        Real.exp (-lam * t) • ∇ η y
      = (-lam * Real.exp (-lam * t)) • φ y + Real.exp (-lam * t) • (-Δ φ y + ∇ η y) := by
          rw [smul_add, smul_neg]; abel
    _ = (-lam * Real.exp (-lam * t)) • φ y + Real.exp (-lam * t) • (lam • φ y) := by rw [hstokes]
    _ = 0 := by rw [smul_smul]; module

/-- Hilbert space $L^2(Y_f; \mathbb{R}^d)$ of square-integrable vector fields on $Y_f$. -/
abbrev CellL2 (cell : Cell) := Lp Euc 2 (volume.restrict (cell.fluidPart : Set Euc))

/-- Constant unit Cartesian vector field $e_j$ belongs to $L^2(Y_f; \mathbb{R}^d)$. -/
theorem memLp_cellBasis (cell : Cell) (hcell : cell.IsWellFormed) (j : Fin d) :
    MemLp (fun _ : Euc ↦ EuclideanSpace.single j (1 : ℝ)) 2
      (volume.restrict (cell.fluidPart : Set Euc)) := by
  have hfin : IsFiniteMeasure (volume.restrict (cell.fluidPart : Set Euc)) :=
    isFiniteMeasure_restrict_fluidPart hcell
  exact memLp_const (EuclideanSpace.single j (1 : ℝ))

/-- Canonical constant unit coordinate vector field $e_j \in L^2(Y_f; \mathbb{R}^d)$. -/
def cellBasisL2 (cell : Cell) (hcell : cell.IsWellFormed) (j : Fin d) : CellL2 cell :=
  (memLp_cellBasis cell hcell j).toLp fun _ ↦ EuclideanSpace.single j 1

/-- Almost-everywhere evaluation of `cellBasisL2` on $Y_f$. -/
theorem coeFn_cellBasisL2 (cell : Cell) (hcell : cell.IsWellFormed) (j : Fin d) :
    ∀ᵐ y ∂volume.restrict (cell.fluidPart : Set Euc),
      cellBasisL2 cell hcell j y = EuclideanSpace.single j 1 :=
  (memLp_cellBasis cell hcell j).coeFn_toLp

/-- Set-integral representation of $\langle e_i, u \rangle_{L^2(Y_f)}$. -/
theorem inner_cellBasisL2_eq_setIntegral (cell : Cell) (hcell : cell.IsWellFormed)
    (i : Fin d) (u : CellL2 cell) : ⟪cellBasisL2 cell hcell i, u⟫_ℝ =
      ∫ y in (cell.fluidPart : Set Euc), ⟪EuclideanSpace.single i 1, u y⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_cellBasisL2 cell hcell i] with y hy; rw [hy]

/-- Symmetric set-integral representation of $\langle u, e_i \rangle_{L^2(Y_f)}$. -/
theorem inner_cellBasisL2_right_eq_setIntegral (cell : Cell) (hcell : cell.IsWellFormed)
    (i : Fin d) (u : CellL2 cell) : ⟪u, cellBasisL2 cell hcell i⟫_ℝ =
      ∫ y in (cell.fluidPart : Set Euc), ⟪u y, EuclideanSpace.single i 1⟫_ℝ := by
  rw [real_inner_comm, inner_cellBasisL2_eq_setIntegral]
  exact setIntegral_congr_fun cell.fluidPart.isOpen.measurableSet fun _ _ ↦ real_inner_comm _ _

/-- Squared $L^2(Y_f; \mathbb{R}^d)$ norm $\|e_j\|_{L^2(Y_f)}^2 = |Y_f|$. -/
theorem norm_sq_cellBasisL2 (cell : Cell) (hcell : cell.IsWellFormed) (j : Fin d) :
    ‖cellBasisL2 cell hcell j‖ ^ 2 = (volume (cell.fluidPart : Set Euc)).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_cellBasisL2_eq_setIntegral]
  have hcongr : ∫ y in (cell.fluidPart : Set Euc),
      ⟪EuclideanSpace.single j (1 : ℝ), cellBasisL2 cell hcell j y⟫_ℝ =
      ∫ _ in (cell.fluidPart : Set Euc), (1 : ℝ) := by
    refine integral_congr_ae ?_; filter_upwards [coeFn_cellBasisL2 cell hcell j] with y hy
    rw [hy, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
  rw [hcongr, setIntegral_const, Measure.real, smul_eq_mul, mul_one]

/-- Modal projection amplitude $a_i^k = \langle e_i, \varphi_k \rangle_{L^2(Y_f)}$. -/
def cellModalCoeff (cell : Cell) (hcell : cell.IsWellFormed) (φ : ℕ → CellL2 cell)
    (k : ℕ) (i : Fin d) : ℝ := Matrix.modalProjection (cellBasisL2 cell hcell) φ k i

theorem cellModalCoeff_def (cell : Cell) (hcell : cell.IsWellFormed) (φ : ℕ → CellL2 cell) :
    cellModalCoeff cell hcell φ = Matrix.modalProjection (cellBasisL2 cell hcell) φ := rfl

@[simp, grind =] theorem cellModalCoeff_apply (cell : Cell) (hcell : cell.IsWellFormed)
    (φ : ℕ → CellL2 cell) (k : ℕ) (i : Fin d) :
    cellModalCoeff cell hcell φ k i = ⟪cellBasisL2 cell hcell i, φ k⟫_ℝ :=
  Matrix.modalProjection_apply _ _ _ _

/-- Set-integral representation $a_i^k = \int_{Y_f} \langle e_i, \varphi_k(y) \rangle \, dy$. -/
theorem cellModalCoeff_eq_setIntegral (cell : Cell) (hcell : cell.IsWellFormed)
    (φ : ℕ → CellL2 cell) (k : ℕ) (i : Fin d) : cellModalCoeff cell hcell φ k i =
      ∫ y in (cell.fluidPart : Set Euc), ⟪EuclideanSpace.single i 1, φ k y⟫_ℝ :=
  (cellModalCoeff_apply cell hcell φ k i).trans
    (inner_cellBasisL2_eq_setIntegral cell hcell i (φ k))

/-- Bessel square-summability $\sum_{k=0}^\infty (a_i^k)^2 < \infty$ for orthonormal $\varphi$. -/
theorem summable_sq_cellModalCoeff {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) (i : Fin d) :
    Summable fun k ↦ (cellModalCoeff cell hcell φ k i) ^ 2 :=
  Matrix.summable_sq_modalProjection hφ (cellBasisL2 cell hcell) i

/-- Bessel porosity bound $\sum_{k=0}^\infty (a_i^k)^2 \le |Y_f|$ for orthonormal $\varphi$. -/
theorem tsum_sq_cellModalCoeff_le {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) (i : Fin d) :
    (∑' k, (cellModalCoeff cell hcell φ k i) ^ 2) ≤ (volume (cell.fluidPart : Set Euc)).toReal :=
  (Matrix.tsum_sq_modalProjection_le hφ (cellBasisL2 cell hcell) i).trans_eq
    (norm_sq_cellBasisL2 cell hcell i)

/-- Universal unit Bessel bound $\sum_{k=0}^\infty (a_i^k)^2 \le 1$ on any well-formed cell. -/
theorem tsum_sq_cellModalCoeff_le_one {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) (i : Fin d) :
    (∑' k, (cellModalCoeff cell hcell φ k i) ^ 2) ≤ 1 :=
  (tsum_sq_cellModalCoeff_le hcell hφ i).trans (toReal_volume_fluidPart_le_one hcell)

private lemma summable_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : ℕ → H} (hφ : Orthonormal ℝ φ)
    {c : ℕ → ℝ} (hc : Summable fun k ↦ (c k) ^ 2) : Summable fun k ↦ c k • φ k := by
  have horth := hφ.orthogonalFamily.summable_iff_norm_sq_summable (f := c)
  simpa only [LinearIsometry.toSpanSingleton_apply] using
    horth.mpr (by simpa only [LinearIsometry.norm_map, Real.norm_eq_abs, sq_abs] using hc)

/-- Spectral expansion $w_j(t) = \sum_k a_j^k e^{-\lambda_k t} \varphi_k$ in $L^2(Y_f)$. -/
def cellSpectralVelocityL2 (cell : Cell) (hcell : cell.IsWellFormed) (φ : ℕ → CellL2 cell)
    (lam : ℕ → ℝ) (j : Fin d) (t : ℝ) : CellL2 cell :=
  ∑' k, (cellModalCoeff cell hcell φ k j * Real.exp (-lam k * t)) • φ k

theorem cellSpectralVelocityL2_def (cell : Cell) (hcell : cell.IsWellFormed) (φ : ℕ → CellL2 cell)
    (lam : ℕ → ℝ) (j : Fin d) (t : ℝ) : cellSpectralVelocityL2 cell hcell φ lam j t =
      ∑' k, (cellModalCoeff cell hcell φ k j * Real.exp (-lam k * t)) • φ k := rfl

/-- Hilbert-space summability of `cellSpectralVelocityL2` for $t \ge 0$ and $c \le \lambda_k$. -/
theorem summable_cellSpectralVelocityL2_term {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} {c : ℝ}
    (hlam : ∀ k, c ≤ lam k) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k ↦ (cellModalCoeff cell hcell φ k j * Real.exp (-lam k * t)) • φ k := by
  refine summable_smul_of_orthonormal hφ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((summable_sq_cellModalCoeff hcell hφ j).mul_right (Real.exp (-c * t) ^ 2))
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [hlam k])) 2)
    (sq_nonneg _)

/-- Specialization of `summable_cellSpectralVelocityL2_term` to monotone eigenvalues $\lambda$. -/
theorem summable_cellSpectralVelocityL2_term_of_monotone {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k ↦ (cellModalCoeff cell hcell φ k j * Real.exp (-lam k * t)) • φ k :=
  summable_cellSpectralVelocityL2_term hcell hφ (fun k ↦ hmono (Nat.zero_le k)) j ht

/-- Exact derivation of the exponential-sum dynamic permeability representation for $t \ge 0$. -/
theorem inner_cellSpectralVelocityL2_eq_expMemoryKernel {cell : Cell} (hcell : cell.IsWellFormed)
    {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (i j : Fin d) {t : ℝ} (ht : 0 ≤ t) : (∫ y in (cell.fluidPart : Set Euc),
      ⟪(cellSpectralVelocityL2 cell hcell φ lam j t) y, EuclideanSpace.single i 1⟫_ℝ) =
      Matrix.expMemoryKernel (cellModalCoeff cell hcell φ) lam t i j := by
  have hs := summable_cellSpectralVelocityL2_term_of_monotone hcell hφ hmono j ht
  rw [← inner_cellBasisL2_right_eq_setIntegral cell hcell i, real_inner_comm,
    cellSpectralVelocityL2_def, ← innerSL_apply_apply ℝ, (innerSL ℝ _).map_tsum hs,
    Matrix.expMemoryKernel_apply]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, ← cellModalCoeff_apply]; ring

end CellStokesSpectrum

end Papers.arxiv_2604_25722
