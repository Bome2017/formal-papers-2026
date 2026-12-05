module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cell-Centered Multigrid Transfer Operators and W-Cycle Work-Unit Complexity

This module formalizes the 2D cell-centered multigrid grid-transfer operators (piecewise-constant
state restriction, bilinear residual restriction with Dirichlet zero boundary extension, and the
adjoint prolongation operator) together with the theoretical W-cycle work-unit (WU) complexity
formula for the residual-driven lattice Boltzmann equation (`arXiv:2611.22078v1`).

## Main declarations

- `Papers.arxiv_2611_22078.CellGrid`, `Papers.arxiv_2611_22078.CellVecGrid`,
  `Papers.arxiv_2611_22078.liftCellOp`: scalar and vector-valued 2D cell-centered grids and
  componentwise lifting of linear grid operators.
- `Papers.arxiv_2611_22078.zeroExt`: Dirichlet zero boundary extension of a 2D cell grid to
  `ℤ × ℤ`.
- `Papers.arxiv_2611_22078.stateRestrict`: piecewise-constant state restriction `Φ_p` (`1/4`
  four-cell average), with constant preservation, nonnegativity, and `L^∞` contraction.
- `Papers.arxiv_2611_22078.bilinearWeight1D`, `Papers.arxiv_2611_22078.bilinearRestrict`:
  bilinear residual restriction `Φ_b` (`4 × 4` stencil with weights `[1, 3, 3, 1]` and prefactor
  `1/64`), with weight normalization, interior constant preservation, nonnegativity, and `L^∞`
  contraction.
- `Papers.arxiv_2611_22078.cellGridInner`, `Papers.arxiv_2611_22078.scaledGridInner`,
  `Papers.arxiv_2611_22078.bilinearRestrictAdjoint`,
  `Papers.arxiv_2611_22078.bilinearProlong`: discrete inner products, exact `ℓ^2` and
  `h^2`-scaled adjointness of `Φ_b` and `P_b = 4 Φ_b^*`, and interior constant preservation for
  `P_b`.
- `Papers.arxiv_2611_22078.wCycleWorkSum`, `Papers.arxiv_2611_22078.wCycleWorkSum_eq`,
  `Papers.arxiv_2611_22078.wCycleWorkSum_five_levels`,
  `Papers.arxiv_2611_22078.wCycleWorkSum_seven_levels`: closed-form evaluation of the
  theoretical W-cycle work-unit sum and its benchmark values.

## Source correspondence

- Section 3.2.3: cell-centered
  transfer stencils `Φ_p`, `Φ_b`, Dirichlet zero boundary extension, and adjoint prolongation
  `P_b`.
- Section 4.1: theoretical W-cycle work
  units `W^*` for general `(ν₁, ν₂, ν₃, L)` and the benchmark entries `12.5` and `20.3125`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

/-- Scalar field on a 2D cell-centered grid of dimensions `Nx × Ny`. -/
abbrev CellGrid (Nx Ny : ℕ) := Fin Nx × Fin Ny → ℝ

/-- Vector-valued field with `q` components on a 2D cell-centered grid of dimensions `Nx × Ny`. -/
abbrev CellVecGrid (Nx Ny q : ℕ) := Fin Nx × Fin Ny → Fin q → ℝ

/-- Lift a linear scalar grid transfer operator componentwise to `q`-component vector grids. -/
def liftCellOp {Nx₁ Ny₁ Nx₂ Ny₂ q : ℕ}
    (T : CellGrid Nx₁ Ny₁ →ₗ[ℝ] CellGrid Nx₂ Ny₂) :
    CellVecGrid Nx₁ Ny₁ q →ₗ[ℝ] CellVecGrid Nx₂ Ny₂ q where
  toFun u p a := T (fun x ↦ u x a) p
  map_add' u v := by
    ext p a
    change T ((fun x ↦ u x a) + (fun x ↦ v x a)) p =
      T (fun x ↦ u x a) p + T (fun x ↦ v x a) p
    rw [map_add]
    rfl
  map_smul' c u := by
    ext p a
    change T (c • fun x ↦ u x a) p = c • T (fun x ↦ u x a) p
    rw [map_smul]
    rfl

theorem liftCellOp_def {Nx₁ Ny₁ Nx₂ Ny₂ q : ℕ}
    (T : CellGrid Nx₁ Ny₁ →ₗ[ℝ] CellGrid Nx₂ Ny₂) :
    (liftCellOp (q := q) T : CellVecGrid Nx₁ Ny₁ q → CellVecGrid Nx₂ Ny₂ q) =
      fun u p a ↦ T (fun x ↦ u x a) p :=
  rfl

@[simp, grind =]
theorem liftCellOp_apply {Nx₁ Ny₁ Nx₂ Ny₂ q : ℕ}
    (T : CellGrid Nx₁ Ny₁ →ₗ[ℝ] CellGrid Nx₂ Ny₂)
    (u : CellVecGrid Nx₁ Ny₁ q) (p : Fin Nx₂ × Fin Ny₂) (a : Fin q) :
    liftCellOp T u p a = T (fun x ↦ u x a) p :=
  rfl

/-- Dirichlet zero boundary extension of a cell-centered grid function `u` from
`[0, Nx) × [0, Ny)` to `ℤ × ℤ`. -/
def zeroExt {Nx Ny : ℕ} (u : CellGrid Nx Ny) (i j : ℤ) : ℝ :=
  if hi : 0 ≤ i ∧ i < Nx then
    if hj : 0 ≤ j ∧ j < Ny then
      u (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
    else 0
  else 0

theorem zeroExt_def {Nx Ny : ℕ} (u : CellGrid Nx Ny) (i j : ℤ) :
    zeroExt u i j =
      if hi : 0 ≤ i ∧ i < Nx then
        if hj : 0 ≤ j ∧ j < Ny then
          u (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
        else 0
      else 0 :=
  rfl

/-- Inside `[0, Nx) × [0, Ny)`, `zeroExt u i j` evaluates to `u` at the corresponding cell. -/
theorem zeroExt_of_mem {Nx Ny : ℕ} (u : CellGrid Nx Ny) {i j : ℤ}
    (hi₀ : 0 ≤ i) (hi₁ : i < Nx) (hj₀ : 0 ≤ j) (hj₁ : j < Ny) :
    zeroExt u i j = u (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) := by
  simp [zeroExt, hi₀, hi₁, hj₀, hj₁]

@[simp, grind =]
theorem zeroExt_natCast {Nx Ny : ℕ} (u : CellGrid Nx Ny) (i : Fin Nx) (j : Fin Ny) :
    zeroExt u (i.1 : ℤ) (j.1 : ℤ) = u (i, j) := by
  rw [zeroExt_of_mem u (Int.natCast_nonneg i.1) (Int.ofNat_lt.mpr i.2)
    (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.2)]
  simp

/-- Outside `[0, Nx) × [0, Ny)`, `zeroExt u i j` vanishes. -/
theorem zeroExt_eq_zero_of_not_mem {Nx Ny : ℕ} (u : CellGrid Nx Ny) {i j : ℤ}
    (h : ¬ (0 ≤ i ∧ i < Nx ∧ 0 ≤ j ∧ j < Ny)) :
    zeroExt u i j = 0 := by
  unfold zeroExt
  split_ifs with hi hj
  · exact False.elim (h ⟨hi.1, hi.2, hj.1, hj.2⟩)
  · rfl
  · rfl

/-- Zero boundary extension preserves pointwise nonnegativity. -/
theorem zeroExt_nonneg {Nx Ny : ℕ} {u : CellGrid Nx Ny} (hu : ∀ p, 0 ≤ u p) (i j : ℤ) :
    0 ≤ zeroExt u i j := by
  unfold zeroExt
  split_ifs
  · exact hu _
  · exact le_rfl
  · exact le_rfl

/-- Zero boundary extension preserves uniform `L^∞` bounds `M ≥ 0`. -/
theorem abs_zeroExt_le {Nx Ny : ℕ} {u : CellGrid Nx Ny} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p, |u p| ≤ M) (i j : ℤ) :
    |zeroExt u i j| ≤ M := by
  unfold zeroExt
  split_ifs
  · exact hM _
  · simpa using hM₀
  · simpa using hM₀

private lemma zeroExt_add {Nx Ny : ℕ} (u v : CellGrid Nx Ny) (i j : ℤ) :
    zeroExt (u + v) i j = zeroExt u i j + zeroExt v i j := by
  unfold zeroExt
  split_ifs <;> simp

private lemma zeroExt_smul {Nx Ny : ℕ} (c : ℝ) (u : CellGrid Nx Ny) (i j : ℤ) :
    zeroExt (c • u) i j = c * zeroExt u i j := by
  unfold zeroExt
  split_ifs <;> simp

private lemma zeroExt_eq_sum {Nx Ny : ℕ} (u : CellGrid Nx Ny) (a b : ℤ) :
    zeroExt u a b =
      ∑ i : Fin Nx, ∑ j : Fin Ny,
        if a = (i.1 : ℤ) ∧ b = (j.1 : ℤ) then u (i, j) else 0 := by
  by_cases h : 0 ≤ a ∧ a < Nx ∧ 0 ≤ b ∧ b < Ny
  · rcases h with ⟨ha₀, ha₁, hb₀, hb₁⟩
    let i₀ : Fin Nx := ⟨a.toNat, by omega⟩
    let j₀ : Fin Ny := ⟨b.toNat, by omega⟩
    have ha_eq : (i₀.1 : ℤ) = a := Int.toNat_of_nonneg ha₀
    have hb_eq : (j₀.1 : ℤ) = b := Int.toNat_of_nonneg hb₀
    rw [zeroExt_of_mem u ha₀ ha₁ hb₀ hb₁]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [i₀, j₀, ha_eq, hb_eq]
      · intro j _ hj
        have hjb : b ≠ (j.1 : ℤ) := by
          intro hEq
          apply hj
          ext
          omega
        simp [hjb]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
    · intro i _ hi
      have hia : a ≠ (i.1 : ℤ) := by
        intro hEq
        apply hi
        ext
        omega
      simp [hia]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  · rw [zeroExt_eq_zero_of_not_mem u h]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : ¬ (a = (i.1 : ℤ) ∧ b = (j.1 : ℤ)) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.2,
        Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.2⟩
    simp [hne]

/-- Piecewise-constant cell-centered state restriction operator `Φ_p`, averaging the `2 × 2`
fine cells `(2I, 2J)`, `(2I+1, 2J)`,
`(2I, 2J+1)`, `(2I+1, 2J+1)` into coarse cell `(I, J)`. -/
noncomputable def stateRestrict (Nx Ny : ℕ) :
    CellGrid (2 * Nx) (2 * Ny) →ₗ[ℝ] CellGrid Nx Ny where
  toFun u p :=
    (1 / 4 : ℝ) *
      (u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
       u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
       u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) +
       u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩))
  map_add' u v := by
    ext p
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stateRestrict_def (Nx Ny : ℕ) (u : CellGrid (2 * Nx) (2 * Ny))
    (p : Fin Nx × Fin Ny) :
    stateRestrict Nx Ny u p =
      (1 / 4 : ℝ) *
        (u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
         u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
         u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) +
         u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) :=
  rfl

@[simp, grind =]
theorem stateRestrict_apply (Nx Ny : ℕ) (u : CellGrid (2 * Nx) (2 * Ny))
    (I : Fin Nx) (J : Fin Ny) :
    stateRestrict Nx Ny u (I, J) =
      (1 / 4 : ℝ) *
        (u (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩) +
         u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1, by omega⟩) +
         u (⟨2 * I.1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩) +
         u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)) :=
  rfl

/-- Piecewise-constant state restriction `Φ_p` preserves constant grid functions everywhere. -/
theorem stateRestrict_const (Nx Ny : ℕ) (c : ℝ) :
    stateRestrict Nx Ny (fun _ ↦ c) = fun _ ↦ c := by
  ext ⟨I, J⟩
  rw [stateRestrict_apply]
  ring

/-- Piecewise-constant state restriction `Φ_p` preserves pointwise nonnegativity. -/
theorem stateRestrict_nonneg {Nx Ny : ℕ} {u : CellGrid (2 * Nx) (2 * Ny)}
    (hu : ∀ p, 0 ≤ u p) (p : Fin Nx × Fin Ny) :
    0 ≤ stateRestrict Nx Ny u p := by
  rcases p with ⟨I, J⟩
  rw [stateRestrict_apply]
  have h1 := hu (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩)
  have h2 := hu (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1, by omega⟩)
  have h3 := hu (⟨2 * I.1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)
  have h4 := hu (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)
  linarith

/-- Piecewise-constant state restriction `Φ_p` is an `L^∞` contraction. -/
theorem abs_stateRestrict_le {Nx Ny : ℕ} (u : CellGrid (2 * Nx) (2 * Ny)) {M : ℝ}
    (hM : ∀ p, |u p| ≤ M) (p : Fin Nx × Fin Ny) :
    |stateRestrict Nx Ny u p| ≤ M := by
  rcases p with ⟨I, J⟩
  rw [stateRestrict_apply, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  have h1 := hM (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩)
  have h2 := hM (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1, by omega⟩)
  have h3 := hM (⟨2 * I.1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)
  have h4 := hM (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)
  have htri :
      |u (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩) +
       u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1, by omega⟩) +
       u (⟨2 * I.1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩) +
       u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)| ≤
      |u (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩)| +
      |u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1, by omega⟩)| +
      |u (⟨2 * I.1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)| +
      |u (⟨2 * I.1 + 1, by omega⟩, ⟨2 * J.1 + 1, by omega⟩)| := by
    grw [abs_add_le, abs_add_le, abs_add_le]
  linarith

/-- One-dimensional 4-point bilinear stencil weights `[1, 3, 3, 1]` whose tensor product
gives the `4 × 4` stencil of `Φ_b`. -/
def bilinearWeight1D : Fin 4 → ℝ := ![1, 3, 3, 1]

theorem bilinearWeight1D_def : bilinearWeight1D = ![1, 3, 3, 1] := rfl

private lemma bilinearWeight1D_nonneg (k : Fin 4) : 0 ≤ bilinearWeight1D k := by
  fin_cases k <;> norm_num [bilinearWeight1D]

/-- The `4 × 4` bilinear stencil weights scaled by `1 / 64` sum to `1`. -/
theorem sum_bilinearWeights_eq_one :
    (1 / 64 : ℝ) *
      ∑ k : Fin 4, ∑ l : Fin 4, bilinearWeight1D k * bilinearWeight1D l = 1 := by
  norm_num [Fin.sum_univ_four, bilinearWeight1D]

/-- Bilinear cell-centered residual restriction operator `Φ_b`,
evaluating the `4 × 4` tensor-product stencil `(1/64) · [1, 3, 3, 1] ⊗ [1, 3, 3, 1]` with
Dirichlet zero boundary extension outside `[0, 2 * Nx) × [0, 2 * Ny)`. -/
noncomputable def bilinearRestrict (Nx Ny : ℕ) :
    CellGrid (2 * Nx) (2 * Ny) →ₗ[ℝ] CellGrid Nx Ny where
  toFun u p :=
    (1 / 64 : ℝ) *
      ∑ k : Fin 4, ∑ l : Fin 4,
        bilinearWeight1D k * bilinearWeight1D l *
          zeroExt u (2 * (p.1.1 : ℤ) + (k.1 : ℤ) - 1)
            (2 * (p.2.1 : ℤ) + (l.1 : ℤ) - 1)
  map_add' u v := by
    ext p
    simp only [Pi.add_apply, zeroExt_add, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zeroExt_smul]
    simp only [← mul_assoc, mul_left_comm (bilinearWeight1D _ * bilinearWeight1D _) c]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

theorem bilinearRestrict_def (Nx Ny : ℕ) (u : CellGrid (2 * Nx) (2 * Ny))
    (p : Fin Nx × Fin Ny) :
    bilinearRestrict Nx Ny u p =
      (1 / 64 : ℝ) *
        ∑ k : Fin 4, ∑ l : Fin 4,
          bilinearWeight1D k * bilinearWeight1D l *
            zeroExt u (2 * (p.1.1 : ℤ) + (k.1 : ℤ) - 1)
              (2 * (p.2.1 : ℤ) + (l.1 : ℤ) - 1) :=
  rfl

@[simp, grind =]
theorem bilinearRestrict_apply (Nx Ny : ℕ) (u : CellGrid (2 * Nx) (2 * Ny))
    (I : Fin Nx) (J : Fin Ny) :
    bilinearRestrict Nx Ny u (I, J) =
      (1 / 64 : ℝ) *
        ∑ k : Fin 4, ∑ l : Fin 4,
          bilinearWeight1D k * bilinearWeight1D l *
            zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
              (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1) :=
  rfl

/-- At every interior coarse cell (`0 < I < Nx - 1`, `0 < J < Ny - 1`), all 16 stencil points
lie inside `[0, 2 * Nx) × [0, 2 * Ny)`, so `Φ_b` preserves constant grid functions. -/
theorem bilinearRestrict_interior_const {Nx Ny : ℕ} (c : ℝ)
    {I : Fin Nx} {J : Fin Ny}
    (hI₀ : 0 < I.1) (hI₁ : I.1 + 1 < Nx) (hJ₀ : 0 < J.1) (hJ₁ : J.1 + 1 < Ny) :
    bilinearRestrict Nx Ny (fun _ ↦ c) (I, J) = c := by
  rw [bilinearRestrict_apply]
  have hterm :
      ∀ k l : Fin 4,
        zeroExt (fun _ : Fin (2 * Nx) × Fin (2 * Ny) ↦ c)
          (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
          (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1) = c := by
    intro k l
    exact zeroExt_of_mem _ (by omega) (by omega) (by omega) (by omega)
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← mul_assoc, sum_bilinearWeights_eq_one, one_mul]

/-- Bilinear residual restriction `Φ_b` preserves pointwise nonnegativity. -/
theorem bilinearRestrict_nonneg {Nx Ny : ℕ} {u : CellGrid (2 * Nx) (2 * Ny)}
    (hu : ∀ p, 0 ≤ u p) (p : Fin Nx × Fin Ny) :
    0 ≤ bilinearRestrict Nx Ny u p := by
  rcases p with ⟨I, J⟩
  rw [bilinearRestrict_apply]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (bilinearWeight1D_nonneg k) (bilinearWeight1D_nonneg l))
    (zeroExt_nonneg hu _ _)

/-- Bilinear residual restriction `Φ_b` is an `L^∞` contraction. -/
theorem abs_bilinearRestrict_le {Nx Ny : ℕ} (u : CellGrid (2 * Nx) (2 * Ny)) {M : ℝ}
    (hM : ∀ p, |u p| ≤ M) (p : Fin Nx × Fin Ny) :
    |bilinearRestrict Nx Ny u p| ≤ M := by
  rcases p with ⟨I, J⟩
  have hM₀ : 0 ≤ M := le_trans (abs_nonneg _)
    (hM (⟨2 * I.1, by omega⟩, ⟨2 * J.1, by omega⟩))
  rw [bilinearRestrict_apply, abs_mul, show |(1 / 64 : ℝ)| = 1 / 64 by norm_num]
  have hsum :
      |∑ k : Fin 4, ∑ l : Fin 4,
        bilinearWeight1D k * bilinearWeight1D l *
          zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
            (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)| ≤
      ∑ k : Fin 4, ∑ l : Fin 4,
        bilinearWeight1D k * bilinearWeight1D l * M := by
    calc
      |∑ k : Fin 4, ∑ l : Fin 4,
          bilinearWeight1D k * bilinearWeight1D l *
            zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
              (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)|
        ≤ ∑ k : Fin 4, |∑ l : Fin 4,
            bilinearWeight1D k * bilinearWeight1D l *
              zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
                (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, ∑ l : Fin 4,
            |bilinearWeight1D k * bilinearWeight1D l *
              zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
                (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)| := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, bilinearWeight1D k * bilinearWeight1D l * M := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (bilinearWeight1D_nonneg k),
            abs_of_nonneg (bilinearWeight1D_nonneg l)]
          exact mul_le_mul_of_nonneg_left (abs_zeroExt_le hM₀ hM _ _)
            (mul_nonneg (bilinearWeight1D_nonneg k) (bilinearWeight1D_nonneg l))
  calc
    (1 / 64 : ℝ) *
        |∑ k : Fin 4, ∑ l : Fin 4,
          bilinearWeight1D k * bilinearWeight1D l *
            zeroExt u (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
              (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)|
      ≤ (1 / 64 : ℝ) *
          ∑ k : Fin 4, ∑ l : Fin 4, bilinearWeight1D k * bilinearWeight1D l * M := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ((1 / 64 : ℝ) *
          ∑ k : Fin 4, ∑ l : Fin 4, bilinearWeight1D k * bilinearWeight1D l) * M := by
        simp_rw [← Finset.sum_mul, ← mul_assoc]
    _ = M := by rw [sum_bilinearWeights_eq_one, one_mul]

/-- Unweighted discrete `ℓ^2` inner product on a 2D cell-centered grid. -/
def cellGridInner {Nx Ny : ℕ} (u v : CellGrid Nx Ny) : ℝ :=
  ∑ p : Fin Nx × Fin Ny, u p * v p

theorem cellGridInner_def {Nx Ny : ℕ} (u v : CellGrid Nx Ny) :
    cellGridInner u v = ∑ p : Fin Nx × Fin Ny, u p * v p :=
  rfl

/-- Area-weighted discrete `L^2` inner product `h^2 ∑_{p} u(p) v(p)` on a uniform grid of
cell width `h`. -/
def scaledGridInner {Nx Ny : ℕ} (h : ℝ) (u v : CellGrid Nx Ny) : ℝ :=
  h ^ 2 * cellGridInner u v

theorem scaledGridInner_def {Nx Ny : ℕ} (h : ℝ) (u v : CellGrid Nx Ny) :
    scaledGridInner h u v = h ^ 2 * cellGridInner u v :=
  rfl

/-- Exact `ℓ^2`-adjoint of the bilinear residual restriction `Φ_b`. -/
noncomputable def bilinearRestrictAdjoint (Nx Ny : ℕ) :
    CellGrid Nx Ny →ₗ[ℝ] CellGrid (2 * Nx) (2 * Ny) where
  toFun v p :=
    (1 / 64 : ℝ) *
      ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
        if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
           2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
        then bilinearWeight1D k * bilinearWeight1D l * v (I, J)
        else 0
  map_add' u v := by
    ext p
    simp only [Pi.add_apply]
    have hterm :
        ∀ (I : Fin Nx) (J : Fin Ny) (k l : Fin 4),
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
            then bilinearWeight1D k * bilinearWeight1D l * (u (I, J) + v (I, J))
            else 0) =
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
            then bilinearWeight1D k * bilinearWeight1D l * u (I, J)
            else 0) +
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
            then bilinearWeight1D k * bilinearWeight1D l * v (I, J)
            else 0) := by
      intro I J k l
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hterm :
        ∀ (I : Fin Nx) (J : Fin Ny) (k l : Fin 4),
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
            then bilinearWeight1D k * bilinearWeight1D l * (c * u (I, J))
            else 0) =
          c * (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
                  2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
                then bilinearWeight1D k * bilinearWeight1D l * u (I, J)
                else 0) := by
      intro I J k l
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

theorem bilinearRestrictAdjoint_def (Nx Ny : ℕ) (v : CellGrid Nx Ny)
    (p : Fin (2 * Nx) × Fin (2 * Ny)) :
    bilinearRestrictAdjoint Nx Ny v p =
      (1 / 64 : ℝ) *
        ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
          if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (p.1.1 : ℤ) ∧
             2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (p.2.1 : ℤ)
          then bilinearWeight1D k * bilinearWeight1D l * v (I, J)
          else 0 :=
  rfl

@[simp, grind =]
theorem bilinearRestrictAdjoint_apply (Nx Ny : ℕ) (v : CellGrid Nx Ny)
    (i : Fin (2 * Nx)) (j : Fin (2 * Ny)) :
    bilinearRestrictAdjoint Nx Ny v (i, j) =
      (1 / 64 : ℝ) *
        ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
          if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
             2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
          then bilinearWeight1D k * bilinearWeight1D l * v (I, J)
          else 0 :=
  rfl

/-- Area-scaled adjoint prolongation operator `P_b = 4 Φ_b^*`,
adjoint to `Φ_b` with respect to the `(2h)^2`-scaled coarse inner product and `h^2`-scaled
fine inner product. -/
noncomputable def bilinearProlong (Nx Ny : ℕ) :
    CellGrid Nx Ny →ₗ[ℝ] CellGrid (2 * Nx) (2 * Ny) :=
  (4 : ℝ) • bilinearRestrictAdjoint Nx Ny

theorem bilinearProlong_def (Nx Ny : ℕ) :
    bilinearProlong Nx Ny = (4 : ℝ) • bilinearRestrictAdjoint Nx Ny :=
  rfl

@[simp, grind =]
theorem bilinearProlong_apply (Nx Ny : ℕ) (v : CellGrid Nx Ny)
    (p : Fin (2 * Nx) × Fin (2 * Ny)) :
    bilinearProlong Nx Ny v p = 4 * bilinearRestrictAdjoint Nx Ny v p :=
  rfl

/-- Exact unweighted `ℓ^2` adjointness between `bilinearRestrict` and `bilinearRestrictAdjoint`:
`⟨Φ_b r, v⟩ = ⟨r, Φ_b^* v⟩`. -/
theorem cellGridInner_bilinearRestrict_eq {Nx Ny : ℕ}
    (r : CellGrid (2 * Nx) (2 * Ny)) (v : CellGrid Nx Ny) :
    cellGridInner (bilinearRestrict Nx Ny r) v =
      cellGridInner r (bilinearRestrictAdjoint Nx Ny v) := by
  unfold cellGridInner
  simp only [Fintype.sum_prod_type, bilinearRestrict_apply, bilinearRestrictAdjoint_apply]
  have hL :
      (∑ I : Fin Nx, ∑ J : Fin Ny,
        ((1 / 64 : ℝ) *
          ∑ k : Fin 4, ∑ l : Fin 4,
            bilinearWeight1D k * bilinearWeight1D l *
              zeroExt r (2 * (I.1 : ℤ) + (k.1 : ℤ) - 1)
                (2 * (J.1 : ℤ) + (l.1 : ℤ) - 1)) * v (I, J)) =
      (1 / 64 : ℝ) *
        ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
          ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
            if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
               2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
            then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J))
            else 0 := by
    simp_rw [zeroExt_eq_sum]
    have hmul :
        ∀ (I : Fin Nx) (J : Fin Ny) (k l : Fin 4),
          bilinearWeight1D k * bilinearWeight1D l *
            (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
              if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
              then r (i, j) else 0) * v (I, J) =
          ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
            if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
               2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
            then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J)) else 0 := by
      intro I J k l
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    calc
      (∑ I : Fin Nx, ∑ J : Fin Ny,
        ((1 / 64 : ℝ) *
          ∑ k : Fin 4, ∑ l : Fin 4,
            bilinearWeight1D k * bilinearWeight1D l *
              (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
                if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                   2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                then r (i, j) else 0)) * v (I, J))
        = ∑ I : Fin Nx, ∑ J : Fin Ny,
            (1 / 64 : ℝ) *
              ∑ k : Fin 4, ∑ l : Fin 4,
                (bilinearWeight1D k * bilinearWeight1D l *
                  (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
                    if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                       2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                    then r (i, j) else 0)) * v (I, J) := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
      _ = (1 / 64 : ℝ) *
            ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
              (bilinearWeight1D k * bilinearWeight1D l *
                (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
                  if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                     2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                  then r (i, j) else 0)) * v (I, J) := by
          simp_rw [← Finset.mul_sum]
      _ = (1 / 64 : ℝ) *
            ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
              ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
                if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                   2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J)) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hmul I J k l
  have hR :
      (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
        r (i, j) *
          ((1 / 64 : ℝ) *
            ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
              if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
              then bilinearWeight1D k * bilinearWeight1D l * v (I, J) else 0)) =
      (1 / 64 : ℝ) *
        ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
          ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
            if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
               2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
            then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J))
            else 0 := by
    have hmul :
        ∀ (i : Fin (2 * Nx)) (j : Fin (2 * Ny)) (I : Fin Nx) (J : Fin Ny) (k l : Fin 4),
          r (i, j) *
            (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
              then bilinearWeight1D k * bilinearWeight1D l * v (I, J) else 0) =
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
            then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J)) else 0) := by
      intro i j I J k l
      split_ifs <;> ring
    calc
      (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
        r (i, j) *
          ((1 / 64 : ℝ) *
            ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
              if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
              then bilinearWeight1D k * bilinearWeight1D l * v (I, J) else 0))
        = (1 / 64 : ℝ) *
            ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
              r (i, j) *
                ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
                  if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                     2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                  then bilinearWeight1D k * bilinearWeight1D l * v (I, J) else 0 := by
          simp_rw [mul_left_comm _ (1 / 64 : ℝ), ← Finset.mul_sum]
      _ = (1 / 64 : ℝ) *
            ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
              ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
                if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
                   2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
                then r (i, j) * (bilinearWeight1D k * bilinearWeight1D l * v (I, J))
                else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum, hmul]
  rw [hL, hR]
  congr 1
  have hswap4 :
      ∀ (f : Fin Nx → Fin Ny → Fin 4 → Fin 4 → Fin (2 * Nx) → Fin (2 * Ny) → ℝ),
        (∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
          ∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny), f I J k l i j) =
        (∑ i : Fin (2 * Nx), ∑ j : Fin (2 * Ny),
          ∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4, f I J k l i j) := by
    intro f
    calc
      (∑ I, ∑ J, ∑ k, ∑ l, ∑ i, ∑ j, f I J k l i j)
        = ∑ I, ∑ J, ∑ k, ∑ i, ∑ l, ∑ j, f I J k l i j := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ I, ∑ J, ∑ i, ∑ k, ∑ l, ∑ j, f I J k l i j := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm
      _ = ∑ I, ∑ i, ∑ J, ∑ k, ∑ l, ∑ j, f I J k l i j := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ I, ∑ J, ∑ k, ∑ l, ∑ j, f I J k l i j := Finset.sum_comm
      _ = ∑ i, ∑ I, ∑ J, ∑ k, ∑ j, ∑ l, f I J k l i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun I _ ↦
            Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ I, ∑ J, ∑ j, ∑ k, ∑ l, f I J k l i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun I _ ↦
            Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ I, ∑ j, ∑ J, ∑ k, ∑ l, f I J k l i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ I, ∑ J, ∑ k, ∑ l, f I J k l i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  exact hswap4 _

/-- Exact area-scaled adjointness between coarse-grid bilinear residual restriction `Φ_b`
(grid spacing `2h`) and fine-grid prolongation `P_b = 4 Φ_b^*` (grid spacing `h`):
`⟨Φ_b r, v⟩_{2h} = ⟨r, P_b v⟩_h`. -/
theorem scaledGridInner_bilinearRestrict_eq {Nx Ny : ℕ} (h : ℝ)
    (r : CellGrid (2 * Nx) (2 * Ny)) (v : CellGrid Nx Ny) :
    scaledGridInner (2 * h) (bilinearRestrict Nx Ny r) v =
      scaledGridInner h r (bilinearProlong Nx Ny v) := by
  unfold scaledGridInner
  rw [show bilinearProlong Nx Ny v = fun p ↦ 4 * bilinearRestrictAdjoint Nx Ny v p from rfl]
  have hinner :
      cellGridInner r (fun p ↦ 4 * bilinearRestrictAdjoint Nx Ny v p) =
        4 * cellGridInner r (bilinearRestrictAdjoint Nx Ny v) := by
    unfold cellGridInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hinner, ← cellGridInner_bilinearRestrict_eq]
  ring

private lemma sum_fin_eq_const_ite {N : ℕ} (m : ℤ) (hm₀ : 0 ≤ m) (hm₁ : m < N) (w : ℝ) :
    (∑ I : Fin N, if (I.1 : ℤ) = m then w else 0) = w := by
  let I₀ : Fin N := ⟨m.toNat, by omega⟩
  have hI₀ : (I₀.1 : ℤ) = m := Int.toNat_of_nonneg hm₀
  rw [Finset.sum_eq_single I₀]
  · simp [hI₀]
  · intro I _ hI
    have hne : (I.1 : ℤ) ≠ m := by
      intro hEq
      apply hI
      ext
      omega
    simp [hne]
  · intro hI
    exact False.elim (hI (Finset.mem_univ I₀))

private lemma sum_bilinearWeight1D_interior {N : ℕ} {i : Fin (2 * N)}
    (hi₀ : 1 ≤ i.1) (hi₁ : i.1 + 1 < 2 * N) :
    (∑ I : Fin N, ∑ k : Fin 4,
      if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0) = 4 := by
  have hexp :
      ∀ I : Fin N,
        (∑ k : Fin 4,
          if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0) =
        (if 2 * (I.1 : ℤ) - 1 = (i.1 : ℤ) then (1 : ℝ) else 0) +
        (if 2 * (I.1 : ℤ) = (i.1 : ℤ) then (3 : ℝ) else 0) +
        (if 2 * (I.1 : ℤ) + 1 = (i.1 : ℤ) then (3 : ℝ) else 0) +
        (if 2 * (I.1 : ℤ) + 2 = (i.1 : ℤ) then (1 : ℝ) else 0) := by
    intro I
    rw [Fin.sum_univ_four]
    have h0 : 2 * (I.1 : ℤ) + ((0 : Fin 4).1 : ℤ) - 1 = 2 * (I.1 : ℤ) - 1 := by simp
    have h1 : 2 * (I.1 : ℤ) + ((1 : Fin 4).1 : ℤ) - 1 = 2 * (I.1 : ℤ) := by simp
    have h2 : 2 * (I.1 : ℤ) + ((2 : Fin 4).1 : ℤ) - 1 = 2 * (I.1 : ℤ) + 1 := by simp; ring
    have h3 : 2 * (I.1 : ℤ) + ((3 : Fin 4).1 : ℤ) - 1 = 2 * (I.1 : ℤ) + 2 := by simp; ring
    rw [h0, h1, h2, h3]
    simp [bilinearWeight1D]
  simp_rw [hexp, Finset.sum_add_distrib]
  rcases Nat.even_or_odd i.1 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_ge : 1 ≤ m := by omega
    have hm_lt : m < N := by omega
    have h1 : (∑ I : Fin N, if 2 * (I.1 : ℤ) - 1 = (i.1 : ℤ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have : 2 * (I.1 : ℤ) - 1 ≠ (i.1 : ℤ) := by omega
      simp [this]
    have h2 : (∑ I : Fin N, if 2 * (I.1 : ℤ) = (i.1 : ℤ) then (3 : ℝ) else 0) = 3 := by
      have hrew :
          ∀ I : Fin N, (if 2 * (I.1 : ℤ) = (i.1 : ℤ) then (3 : ℝ) else 0) =
            if (I.1 : ℤ) = (m : ℤ) then 3 else 0 := by
        intro I
        have hiff : 2 * (I.1 : ℤ) = (i.1 : ℤ) ↔ (I.1 : ℤ) = (m : ℤ) := by omega
        simp [hiff]
      simp_rw [hrew]
      exact sum_fin_eq_const_ite (m : ℤ) (by omega) (by omega) 3
    have h3 : (∑ I : Fin N, if 2 * (I.1 : ℤ) + 1 = (i.1 : ℤ) then (3 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have : 2 * (I.1 : ℤ) + 1 ≠ (i.1 : ℤ) := by omega
      simp [this]
    have h4 : (∑ I : Fin N, if 2 * (I.1 : ℤ) + 2 = (i.1 : ℤ) then (1 : ℝ) else 0) = 1 := by
      have hrew :
          ∀ I : Fin N, (if 2 * (I.1 : ℤ) + 2 = (i.1 : ℤ) then (1 : ℝ) else 0) =
            if (I.1 : ℤ) = ((m : ℤ) - 1) then 1 else 0 := by
        intro I
        have hiff : 2 * (I.1 : ℤ) + 2 = (i.1 : ℤ) ↔ (I.1 : ℤ) = (m : ℤ) - 1 := by omega
        simp [hiff]
      simp_rw [hrew]
      exact sum_fin_eq_const_ite ((m : ℤ) - 1) (by omega) (by omega) 1
    rw [h1, h2, h3, h4]
    norm_num
  · have hm_lt : m + 1 < N := by omega
    have h1 : (∑ I : Fin N, if 2 * (I.1 : ℤ) - 1 = (i.1 : ℤ) then (1 : ℝ) else 0) = 1 := by
      have hrew :
          ∀ I : Fin N, (if 2 * (I.1 : ℤ) - 1 = (i.1 : ℤ) then (1 : ℝ) else 0) =
            if (I.1 : ℤ) = ((m : ℤ) + 1) then 1 else 0 := by
        intro I
        have hiff : 2 * (I.1 : ℤ) - 1 = (i.1 : ℤ) ↔ (I.1 : ℤ) = (m : ℤ) + 1 := by omega
        simp [hiff]
      simp_rw [hrew]
      exact sum_fin_eq_const_ite ((m : ℤ) + 1) (by omega) (by omega) 1
    have h2 : (∑ I : Fin N, if 2 * (I.1 : ℤ) = (i.1 : ℤ) then (3 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have : 2 * (I.1 : ℤ) ≠ (i.1 : ℤ) := by omega
      simp [this]
    have h3 : (∑ I : Fin N, if 2 * (I.1 : ℤ) + 1 = (i.1 : ℤ) then (3 : ℝ) else 0) = 3 := by
      have hrew :
          ∀ I : Fin N, (if 2 * (I.1 : ℤ) + 1 = (i.1 : ℤ) then (3 : ℝ) else 0) =
            if (I.1 : ℤ) = (m : ℤ) then 3 else 0 := by
        intro I
        have hiff : 2 * (I.1 : ℤ) + 1 = (i.1 : ℤ) ↔ (I.1 : ℤ) = (m : ℤ) := by omega
        simp [hiff]
      simp_rw [hrew]
      exact sum_fin_eq_const_ite (m : ℤ) (by omega) (by omega) 3
    have h4 : (∑ I : Fin N, if 2 * (I.1 : ℤ) + 2 = (i.1 : ℤ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have : 2 * (I.1 : ℤ) + 2 ≠ (i.1 : ℤ) := by omega
      simp [this]
    rw [h1, h2, h3, h4]
    norm_num

/-- At every interior fine cell (`1 ≤ i < 2 * Nx - 1`, `1 ≤ j < 2 * Ny - 1`), the adjoint
prolongation `P_b = 4 Φ_b^*` preserves constant grid functions. -/
theorem bilinearProlong_interior_const {Nx Ny : ℕ} (c : ℝ)
    {i : Fin (2 * Nx)} {j : Fin (2 * Ny)}
    (hi₀ : 1 ≤ i.1) (hi₁ : i.1 + 1 < 2 * Nx)
    (hj₀ : 1 ≤ j.1) (hj₁ : j.1 + 1 < 2 * Ny) :
    bilinearProlong Nx Ny (fun _ ↦ c) (i, j) = c := by
  rw [bilinearProlong_apply, bilinearRestrictAdjoint_apply]
  have hfactor :
      (∑ I : Fin Nx, ∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
        if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
           2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
        then bilinearWeight1D k * bilinearWeight1D l * c
        else 0) =
      c *
        (∑ I : Fin Nx, ∑ k : Fin 4,
          if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0) *
        (∑ J : Fin Ny, ∑ l : Fin 4,
          if 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ) then bilinearWeight1D l else 0) := by
    have hsplit :
        ∀ (I : Fin Nx) (J : Fin Ny) (k l : Fin 4),
          (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) ∧
              2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ)
            then bilinearWeight1D k * bilinearWeight1D l * c else 0) =
          c *
            (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0) *
            (if 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ) then
              bilinearWeight1D l else 0) := by
      intro I J k l
      by_cases h1 : 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) <;>
        by_cases h2 : 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ) <;>
        simp [h1, h2]
      ring
    simp_rw [hsplit]
    have hswap :
        ∀ (I : Fin Nx),
          (∑ J : Fin Ny, ∑ k : Fin 4, ∑ l : Fin 4,
            c *
              (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0) *
              (if 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ) then bilinearWeight1D l else 0)) =
          ∑ k : Fin 4,
            (c *
              (if 2 * (I.1 : ℤ) + (k.1 : ℤ) - 1 = (i.1 : ℤ) then bilinearWeight1D k else 0)) *
            (∑ J : Fin Ny, ∑ l : Fin 4,
              if 2 * (J.1 : ℤ) + (l.1 : ℤ) - 1 = (j.1 : ℤ) then
                bilinearWeight1D l else 0) := by
      intro I
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.mul_sum]
    simp_rw [hswap, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor, sum_bilinearWeight1D_interior hi₀ hi₁, sum_bilinearWeight1D_interior hj₀ hj₁]
  ring

/-- Theoretical work units (WU) per `L`-level W-cycle with `ν₁` pre-smoothing sweeps, `ν₂`
post-smoothing sweeps on each non-coarsest level, and `ν₃` iterations on the coarsest level. -/
noncomputable def wCycleWorkSum (ν₁ ν₂ ν₃ : ℝ) (L : ℕ) : ℝ :=
  (ν₁ + ν₂) * (∑ ℓ ∈ Finset.range (L - 1), (2 : ℝ)⁻¹ ^ ℓ) +
    ν₃ * (2 : ℝ)⁻¹ ^ (L - 1)

theorem wCycleWorkSum_def (ν₁ ν₂ ν₃ : ℝ) (L : ℕ) :
    wCycleWorkSum ν₁ ν₂ ν₃ L =
      (ν₁ + ν₂) * (∑ ℓ ∈ Finset.range (L - 1), (2 : ℝ)⁻¹ ^ ℓ) +
        ν₃ * (2 : ℝ)⁻¹ ^ (L - 1) :=
  rfl

/-- Closed-form evaluation of the theoretical W-cycle work-unit sum:
for `1 ≤ L`, `W^* = 2(ν₁ + ν₂) + (ν₃ - 2(ν₁ + ν₂)) / 2^{L - 1}`. -/
theorem wCycleWorkSum_eq {ν₁ ν₂ ν₃ : ℝ} {L : ℕ} (hL : 1 ≤ L) :
    wCycleWorkSum ν₁ ν₂ ν₃ L =
      2 * (ν₁ + ν₂) + (ν₃ - 2 * (ν₁ + ν₂)) / (2 : ℝ) ^ (L - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  unfold wCycleWorkSum
  simp only [Nat.add_sub_cancel]
  have hgeom :
      (∑ ℓ ∈ Finset.range k, (2 : ℝ)⁻¹ ^ ℓ) =
        ((2 : ℝ)⁻¹ ^ k - 1) / ((2 : ℝ)⁻¹ - 1) :=
    geom_sum_eq (by norm_num) k
  rw [hgeom, inv_pow]
  ring

/-- Benchmark entry: `5`-level W-cycle with
`(ν₁, ν₂, ν₃) = (3, 3, 20)` gives `W^* = 12.5`. -/
theorem wCycleWorkSum_five_levels : wCycleWorkSum 3 3 20 5 = 12.5 := by
  rw [wCycleWorkSum_eq (by omega)]
  norm_num

/-- Benchmark entry: `7`-level W-cycle with
`(ν₁, ν₂, ν₃) = (5, 5, 40)` gives `W^* = 20.3125`. -/
theorem wCycleWorkSum_seven_levels : wCycleWorkSum 5 5 40 7 = 20.3125 := by
  rw [wCycleWorkSum_eq (by omega)]
  norm_num

end Papers.arxiv_2611_22078
