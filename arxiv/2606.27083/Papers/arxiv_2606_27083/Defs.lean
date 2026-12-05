module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SpectralGraph.RegularTree
public import Mathlib.Algebra.Group.ForwardDiff
import PaperLib.Combinatorics.SimpleGraph.TreeBoundary

/-!
# Discrete Space-Time Wave Equation, Wave Operators, and Kernels on Regular Trees

Foundational definitions, spectral parameter conditions, discrete and radial space-time wave
equations, bounded $\ell^2$ wave operators with norm bounds, and closed-form discrete $I$-Bessel
wave kernels from Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave
kernels on regular trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `fwdDiff_one_apply`, `fwdDiff_one_sq_apply`, `fwdDiff_one_choose_succ`,
  `fwdDiff_one_sq_choose_add_two`, `fwdDiff_one_sq_choose_zero`, `fwdDiff_one_sq_choose_one`,
  `sum_range_choose_eq_real`, `discreteCos`.
* `paramD`, `paramC`, and the six `genCombLaplacian_*_spec_nonneg` bounds.
* `IsDiscreteWaveSolution`, `eq_of_isDiscreteWaveSolution`, `IsRadialWaveSolution`,
  `eq_of_isRadialWaveSolution`, `isDiscreteWaveSolution_comp_dist_iff_isRadialWaveSolution`.
* `waveOpW`, `waveOpV`, `isDiscreteWaveSolution_waveOp_add`, `norm_waveOpW_le_half`,
  `norm_waveOpW_le`, `norm_waveOpV_le_div`, `norm_waveOpV_le`.
* `treeWaveKernelW`, `treeWaveKernelV`, `treeWaveKernelV_eq_sum_range`.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`): Sections 1.2--1.4, Section 2.1,
and Section 4.1.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2606_27083
open Finset SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Forward-Difference Calculus and Discrete Cosine -/
/-- First-order unit-step forward difference of a sequence `f : ℕ → ℝ`. -/
theorem fwdDiff_one_apply (f : ℕ → ℝ) (t : ℕ) : fwdDiff 1 f t = f (t + 1) - f t := rfl
/-- Second-order unit-step forward difference of a sequence `f : ℕ → ℝ`. -/
theorem fwdDiff_one_sq_apply (f : ℕ → ℝ) (t : ℕ) :
    (fwdDiff 1)^[2] f t = f (t + 2) - 2 * f (t + 1) + f t := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff_one_apply]; ring
/-- First unit-step forward difference of `t ↦ (t.choose (k + 1) : ℝ)`. -/
theorem fwdDiff_one_choose_succ (k t : ℕ) :
    fwdDiff 1 (fun m : ℕ ↦ (m.choose (k + 1) : ℝ)) t = (t.choose k : ℝ) := by
  rw [fwdDiff_one_apply, Nat.choose_succ_succ' t k, Nat.cast_add, add_sub_cancel_right]
/-- Second unit-step forward difference of `t ↦ (t.choose (k + 2) : ℝ)`. -/
theorem fwdDiff_one_sq_choose_add_two (k t : ℕ) :
    (fwdDiff 1)^[2] (fun m : ℕ ↦ (m.choose (k + 2) : ℝ)) t = (t.choose k : ℝ) := by
  rw [Function.iterate_succ_apply, Function.iterate_one,
    funext (fwdDiff_one_choose_succ (k + 1)), fwdDiff_one_choose_succ]
/-- Second unit-step forward difference of `t ↦ (t.choose 0 : ℝ)`. -/
theorem fwdDiff_one_sq_choose_zero (t : ℕ) :
    (fwdDiff 1)^[2] (fun m : ℕ ↦ (m.choose 0 : ℝ)) t = 0 := by simp [fwdDiff_one_sq_apply]; ring
/-- Second unit-step forward difference of `t ↦ (t.choose 1 : ℝ)`. -/
theorem fwdDiff_one_sq_choose_one (t : ℕ) :
    (fwdDiff 1)^[2] (fun m : ℕ ↦ (m.choose 1 : ℝ)) t = 0 := by
  simp only [fwdDiff_one_sq_apply, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]; ring
/-- Hockey-stick summation identity $\sum_{m=0}^{t-1} \binom{m}{r} = \binom{t}{r+1}$ over `ℝ`. -/
theorem sum_range_choose_eq_real (r t : ℕ) :
    ∑ m ∈ Finset.range t, (m.choose r : ℝ) = (t.choose (r + 1) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' t r, Nat.cast_add, add_comm]
/-- Discrete cosine polynomial $\cos_\alpha(t, 0)$ on $\mathbb{N}_0$. -/
noncomputable def discreteCos (α : ℂ) (t : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * α ^ (2 * k)
/-- Explicit finite-sum representation of `discreteCos`. -/
theorem discreteCos_def (α : ℂ) (t : ℕ) : discreteCos α t =
    ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * α ^ (2 * k) := by rfl
/-- Evaluation of `discreteCos` at `t = 0`. -/
@[simp] theorem discreteCos_zero_right (α : ℂ) : discreteCos α 0 = 1 := by simp [discreteCos_def]
/-- Evaluation of `discreteCos` at `α = 0`. -/
@[simp] theorem discreteCos_zero_left (t : ℕ) : discreteCos 0 t = 1 := by
  rw [discreteCos_def, sum_eq_single 0
    (fun k _ hk ↦ by simp [zero_pow (mul_ne_zero two_ne_zero hk)]) (by simp)]; simp

/-! ### 2. Spectral Parameters and Generalized Laplacian Specializations -/
/-- Spectral center parameter $d_{a,b} = b(q + 1) - a$ of $\Delta_{q+1}^{a,b}$. -/
noncomputable def paramD (q : ℕ) (a b : ℝ) : ℝ := b * ((q : ℝ) + 1) - a
/-- Definitional formula for `paramD`. -/
theorem paramD_def (q : ℕ) (a b : ℝ) : paramD q a b = b * ((q : ℝ) + 1) - a := by rfl
/-- Normalized coupling ratio $c_{a,b} = \frac{2 b \sqrt{q}}{b(q + 1) - a}$. -/
noncomputable def paramC (q : ℕ) (a b : ℝ) : ℝ := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a)
/-- Definitional formula for `paramC`. -/
theorem paramC_def (q : ℕ) (a b : ℝ) :
    paramC q a b = 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a) := by rfl
/-- Positivity of `paramD q a b` under spectral nonnegativity with `1 ≤ q` and `b ≠ 0`. -/
theorem paramD_pos {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) : 0 < paramD q a b := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  rw [paramD_def]; linarith [mul_pos (mul_pos zero_lt_two (abs_pos.mpr hb)) hsq]
/-- Nonvanishing of `paramD q a b` under spectral nonnegativity with `1 ≤ q` and `b ≠ 0`. -/
theorem paramD_ne_zero {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) : paramD q a b ≠ 0 :=
  (paramD_pos hq hb hab).ne'
/-- Nonvanishing of `paramC q a b` under spectral nonnegativity with `1 ≤ q` and `b ≠ 0`. -/
theorem paramC_ne_zero {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) : paramC q a b ≠ 0 := by
  rw [paramC_def, ← paramD_def]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne') (paramD_ne_zero hq hb hab)
/-- Magnitude bound `|paramC q a b| ≤ 1` under spectral nonnegativity. -/
theorem abs_paramC_le_one {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) : |paramC q a b| ≤ 1 := by
  have hd := paramD_pos hq hb hab
  rw [paramC_def, ← paramD_def, abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_mul,
    abs_of_nonneg zero_le_two, abs_of_nonneg (Real.sqrt_nonneg q), paramD_def]; exact hab
/-- Boundary characterization `|paramC q a b| = 1` under spectral nonnegativity. -/
theorem abs_paramC_eq_one_iff {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : b ≠ 0)
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) :
    |paramC q a b| = 1 ↔ a = b * ((q : ℝ) + 1) - 2 * |b| * Real.sqrt q := by
  have hd := paramD_pos hq hb hab; rw [paramC_def, ← paramD_def, abs_div, abs_of_pos hd,
    div_eq_one_iff_eq hd.ne', abs_mul, abs_mul, abs_of_nonneg zero_le_two,
    abs_of_nonneg (Real.sqrt_nonneg q), paramD_def]; constructor <;> intro <;> linarith
/-- Evaluation `paramC = 1` in the positive boundary case $a = b(q + 1 - 2\sqrt{q})$, $b > 0$. -/
theorem paramC_boundary {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) :
    paramC q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b = 1 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  rw [paramC_def, show b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) =
    2 * b * Real.sqrt q by ring, div_self (by positivity)]
/-- Spectral nonnegativity for the normalized Laplacian (`a = 0`, `b = (q + 1)⁻¹`). -/
theorem genCombLaplacian_normalized_spec_nonneg (q : ℕ) :
    let a : ℝ := 0; let b : ℝ := ((q : ℝ) + 1)⁻¹
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  intro a b; dsimp only [a, b]; have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (by positivity), inv_mul_cancel₀ hq1.ne', sub_zero, show 2 * ((q : ℝ) + 1)⁻¹ *
    Real.sqrt q = 2 * Real.sqrt q / ((q : ℝ) + 1) by ring, div_le_one hq1]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), sq_nonneg (Real.sqrt q - 1)]
/-- Spectral nonnegativity for the signless Laplacian (`a = -2 * (q + 1)`, `b = -1`). -/
theorem genCombLaplacian_signless_spec_nonneg (q : ℕ) :
    let a : ℝ := -2 * ((q : ℝ) + 1); let b : ℝ := -1
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  intro a b; dsimp only [a, b]; norm_num
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), sq_nonneg (Real.sqrt q - 1)]
/-- Spectral nonnegativity for the Medolla--Setti modified Laplacian. -/
theorem genCombLaplacian_medollaSetti_spec_nonneg (q : ℕ) :
    let a : ℝ := (Real.sqrt q - 1) ^ 2 / ((q : ℝ) + 1); let b : ℝ := ((q : ℝ) + 1)⁻¹
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  intro a b; dsimp only [a, b]; have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (by positivity), inv_mul_cancel₀ hq1.ne']
  exact le_of_eq (by field_simp [hq1.ne']; linarith [Real.sq_sqrt (Nat.cast_nonneg q)])
/-- Spectral nonnegativity for the gapless Laplacian (`a = q + 1 - 2 * √q`, `b = 1`). -/
theorem genCombLaplacian_gapless_spec_nonneg (q : ℕ) :
    let a : ℝ := (q : ℝ) + 1 - 2 * Real.sqrt q; let b : ℝ := 1
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by intro a b; dsimp only [a, b]; norm_num
/-- Spectral nonnegativity for the Anker--Martinot--Pedon--Setti rescaled Laplacian (`1 ≤ q`). -/
theorem genCombLaplacian_amps_spec_nonneg {q : ℕ} (hq : 1 ≤ q) :
    let a : ℝ := -(Real.sqrt q - 1) ^ 2 / (2 * Real.sqrt q); let b : ℝ := 1 / (2 * Real.sqrt q)
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  intro a b; dsimp only [a, b]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  rw [abs_of_nonneg (by positivity)]; have h0 := div_nonneg (sq_nonneg (Real.sqrt q - 1)) hsq.le
  linarith [show 1 / (2 * Real.sqrt q) * ((q : ℝ) + 1) -
    -(Real.sqrt q - 1) ^ 2 / (2 * Real.sqrt q) - 2 * (1 / (2 * Real.sqrt q)) * Real.sqrt q =
      (Real.sqrt q - 1) ^ 2 / Real.sqrt q by
    field_simp [hsq.ne']; linarith [Real.sq_sqrt (Nat.cast_nonneg q)]]
/-- Spectral nonnegativity for the constant-potential Schrödinger operator $\Delta + \lambda I$. -/
theorem genCombLaplacian_schrodinger_spec_nonneg (q : ℕ) {lam : ℝ}
    (hlam : -(Real.sqrt q - 1) ^ 2 ≤ lam) :
    let a : ℝ := -lam; let b : ℝ := 1
    2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  intro a b; dsimp only [a, b]; norm_num; nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]

/-! ### 3. Discrete and Radial Space-Time Wave Equations -/
section DiscreteWaveEquation
variable {V : Type*}
/-- Predicate asserting that `u : V → ℕ → ℝ` solves $\Delta_G^{a,b} u + \partial_t^2 u = 0$. -/
def IsDiscreteWaveSolution (G : SimpleGraph V) [G.LocallyFinite] (a b : ℝ)
    (u : V → ℕ → ℝ) : Prop :=
  ∀ (x : V) (t : ℕ), G.genCombLaplacian a b (fun y ↦ u y t) x + (fwdDiff 1)^[2] (u x) t = 0
/-- Definitional characterization of `IsDiscreteWaveSolution`. -/
theorem isDiscreteWaveSolution_def (G : SimpleGraph V) [G.LocallyFinite] (a b : ℝ)
    (u : V → ℕ → ℝ) : IsDiscreteWaveSolution G a b u ↔ ∀ (x : V) (t : ℕ),
      G.genCombLaplacian a b (fun y ↦ u y t) x + (fwdDiff 1)^[2] (u x) t = 0 := by rfl
/-- Expanded characterization of `IsDiscreteWaveSolution` via second forward differences. -/
@[simp, grind =]
theorem isDiscreteWaveSolution_iff (G : SimpleGraph V) [G.LocallyFinite] (a b : ℝ)
    (u : V → ℕ → ℝ) : IsDiscreteWaveSolution G a b u ↔ ∀ (x : V) (t : ℕ),
      G.genCombLaplacian a b (fun y ↦ u y t) x + (u x (t + 2) - 2 * u x (t + 1) + u x t) = 0 := by
  simp only [isDiscreteWaveSolution_def, fwdDiff_one_sq_apply]
/-- The identically zero function solves `IsDiscreteWaveSolution G a b`. -/
theorem isDiscreteWaveSolution_zero (G : SimpleGraph V) [G.LocallyFinite] (a b : ℝ) :
    IsDiscreteWaveSolution G a b 0 :=
  (isDiscreteWaveSolution_iff G a b 0).mpr fun x _ ↦ by
    change G.genCombLaplacian a b 0 x + _ = 0; rw [G.genCombLaplacian_zero]; simp
/-- Sum of two solutions to `IsDiscreteWaveSolution G a b` is a solution. -/
theorem isDiscreteWaveSolution_add {G : SimpleGraph V} [G.LocallyFinite] {a b : ℝ}
    {u₁ u₂ : V → ℕ → ℝ} (hu₁ : IsDiscreteWaveSolution G a b u₁)
    (hu₂ : IsDiscreteWaveSolution G a b u₂) : IsDiscreteWaveSolution G a b (u₁ + u₂) := by
  rw [isDiscreteWaveSolution_iff] at hu₁ hu₂ ⊢; intro x t
  change G.genCombLaplacian a b ((fun y ↦ u₁ y t) + (fun y ↦ u₂ y t)) x + _ = 0
  rw [G.genCombLaplacian_add]; simp only [Pi.add_apply]; linarith [hu₁ x t, hu₂ x t]
/-- Scalar multiple of a solution to `IsDiscreteWaveSolution G a b` is a solution. -/
theorem isDiscreteWaveSolution_smul {G : SimpleGraph V} [G.LocallyFinite] {a b : ℝ} (c : ℝ)
    {u : V → ℕ → ℝ} (hu : IsDiscreteWaveSolution G a b u) :
    IsDiscreteWaveSolution G a b (c • u) := by
  rw [isDiscreteWaveSolution_iff] at hu ⊢; intro x t
  change G.genCombLaplacian a b (c • fun y ↦ u y t) x + _ = 0; rw [G.genCombLaplacian_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hu x t
/-- Finite linear combination (`Finset.sum`) of solutions to `IsDiscreteWaveSolution G a b`. -/
theorem isDiscreteWaveSolution_finset_sum (G : SimpleGraph V) [G.LocallyFinite] {ι : Type*}
    (s : Finset ι) {a b : ℝ} {u : ι → V → ℕ → ℝ}
    (hu : ∀ i ∈ s, IsDiscreteWaveSolution G a b (u i)) :
    IsDiscreteWaveSolution G a b (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiscreteWaveSolution_zero G a b
  | @insert i s hi ih =>
    rw [sum_insert hi]; exact isDiscreteWaveSolution_add (hu i (mem_insert_self i s))
      (ih fun j hj ↦ hu j (mem_insert_of_mem hj))
/-- Graph isomorphism invariance of `IsDiscreteWaveSolution`. -/
theorem isDiscreteWaveSolution_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (φ : G ≃g G') {a b : ℝ} {u : W → ℕ → ℝ}
    (hu : IsDiscreteWaveSolution G' a b u) :
    IsDiscreteWaveSolution G a b (fun x t ↦ u (φ x) t) := by
  rw [isDiscreteWaveSolution_iff] at hu ⊢
  exact fun x t ↦ (congrArg (· + _) (G.genCombLaplacian_comp_iso φ a b (fun w ↦ u w t) x)).trans
    (hu (φ x) t)
/-- Unconditional Cauchy uniqueness for the discrete space-time wave equation. -/
theorem eq_of_isDiscreteWaveSolution {G : SimpleGraph V} [G.LocallyFinite] {a b : ℝ}
    {u₁ u₂ : V → ℕ → ℝ} (hu₁ : IsDiscreteWaveSolution G a b u₁)
    (hu₂ : IsDiscreteWaveSolution G a b u₂) (h₀ : ∀ x, u₁ x 0 = u₂ x 0)
    (h₀' : ∀ x, fwdDiff 1 (u₁ x) 0 = fwdDiff 1 (u₂ x) 0) : u₁ = u₂ := by
  ext x t; induction t using Nat.strong_induction_on generalizing x with
  | ind t ih => match t with
    | 0 => exact h₀ x
    | 1 => have hd := h₀' x; simp only [fwdDiff_one_apply, zero_add, h₀ x] at hd; linarith
    | m + 2 =>
      have heq1 := (isDiscreteWaveSolution_iff G a b u₁).mp hu₁ x m
      rw [show (fun y ↦ u₁ y m) = (fun y ↦ u₂ y m) from funext fun y ↦ ih m (by omega) y,
        ih (m + 1) (by omega) x, ih m (by omega) x] at heq1
      linarith [(isDiscreteWaveSolution_iff G a b u₂).mp hu₂ x m]
/-- Time-summation bridge from even-type to odd-type discrete wave solutions. -/
theorem isDiscreteWaveSolution_sum_range {G : SimpleGraph V} [G.LocallyFinite] {a b : ℝ}
    {u : V → ℕ → ℝ} (hu : IsDiscreteWaveSolution G a b u) (h₀' : ∀ x, fwdDiff 1 (u x) 0 = 0) :
    let v : V → ℕ → ℝ := fun x t ↦ ∑ m ∈ Finset.range t, u x m
    IsDiscreteWaveSolution G a b v ∧ (∀ x, v x 0 = 0) ∧ (∀ x, fwdDiff 1 (v x) 0 = u x 0) := by
  intro v; refine ⟨(isDiscreteWaveSolution_iff G a b v).mpr fun x t ↦ ?_, fun x ↦ by simp [v],
    fun x ↦ by simp [v, fwdDiff_one_apply]⟩
  rw [show v x (t + 2) - 2 * v x (t + 1) + v x t = u x (t + 1) - u x t by
    dsimp only [v]; rw [sum_range_succ, sum_range_succ]; ring]
  induction t with
  | zero =>
    change G.genCombLaplacian a b 0 x + _ = 0
    rw [G.genCombLaplacian_zero, Pi.zero_apply, zero_add]; simpa [fwdDiff_one_apply] using h₀' x
  | succ t ih =>
    rw [show (fun y ↦ v y (t + 1)) = (fun y ↦ v y t) + (fun y ↦ u y t) by
      ext y; simp [v, sum_range_succ], G.genCombLaplacian_add, Pi.add_apply]
    linarith [(isDiscreteWaveSolution_iff G a b u).mp hu x t]
end DiscreteWaveEquation
/-- Radial discrete space-time wave equation on a $(q + 1)$-regular tree. -/
def IsRadialWaveSolution (q : ℕ) (a b : ℝ) (U : ℕ → ℕ → ℝ) : Prop :=
  (∀ t : ℕ, (fwdDiff 1)^[2] (U 0) t =
      -(b * ((q : ℝ) + 1) - a) * U 0 t + b * ((q : ℝ) + 1) * U 1 t) ∧
    (∀ (r t : ℕ), 1 ≤ r → (fwdDiff 1)^[2] (U r) t =
      -(b * ((q : ℝ) + 1) - a) * U r t + b * (q : ℝ) * U (r + 1) t + b * U (r - 1) t)
/-- Definitional characterization of `IsRadialWaveSolution`. -/
theorem isRadialWaveSolution_def (q : ℕ) (a b : ℝ) (U : ℕ → ℕ → ℝ) :
    IsRadialWaveSolution q a b U ↔
      (∀ t : ℕ, (fwdDiff 1)^[2] (U 0) t =
          -(b * ((q : ℝ) + 1) - a) * U 0 t + b * ((q : ℝ) + 1) * U 1 t) ∧
        (∀ (r t : ℕ), 1 ≤ r → (fwdDiff 1)^[2] (U r) t =
          -(b * ((q : ℝ) + 1) - a) * U r t +
            b * (q : ℝ) * U (r + 1) t + b * U (r - 1) t) := by rfl
/-- Expanded characterization of `IsRadialWaveSolution` via second forward differences. -/
@[simp, grind =]
theorem isRadialWaveSolution_iff (q : ℕ) (a b : ℝ) (U : ℕ → ℕ → ℝ) :
    IsRadialWaveSolution q a b U ↔
      (∀ t : ℕ, U 0 (t + 2) - 2 * U 0 (t + 1) + U 0 t =
          -(b * ((q : ℝ) + 1) - a) * U 0 t + b * ((q : ℝ) + 1) * U 1 t) ∧
        (∀ (r t : ℕ), 1 ≤ r → U r (t + 2) - 2 * U r (t + 1) + U r t =
          -(b * ((q : ℝ) + 1) - a) * U r t + b * (q : ℝ) * U (r + 1) t + b * U (r - 1) t) := by
  simp only [isRadialWaveSolution_def, fwdDiff_one_sq_apply]
/-- Unconditional Cauchy uniqueness for `IsRadialWaveSolution`. -/
theorem eq_of_isRadialWaveSolution {q : ℕ} {a b : ℝ} {U₁ U₂ : ℕ → ℕ → ℝ}
    (hU₁ : IsRadialWaveSolution q a b U₁) (hU₂ : IsRadialWaveSolution q a b U₂)
    (h₀ : ∀ r, U₁ r 0 = U₂ r 0)
    (h₀' : ∀ r, fwdDiff 1 (U₁ r) 0 = fwdDiff 1 (U₂ r) 0) : U₁ = U₂ := by
  ext r t; induction t using Nat.strong_induction_on generalizing r with
  | ind t ih => match t with
    | 0 => exact h₀ r
    | 1 => have hd := h₀' r; simp only [fwdDiff_one_apply, zero_add, h₀ r] at hd; linarith
    | m + 2 =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · have e1 := ((isRadialWaveSolution_iff q a b U₁).mp hU₁).1 m
        rw [ih m (by omega) 0, ih m (by omega) 1, ih (m + 1) (by omega) 0] at e1
        linarith [((isRadialWaveSolution_iff q a b U₂).mp hU₂).1 m]
      · have e1 := ((isRadialWaveSolution_iff q a b U₁).mp hU₁).2 r m hr
        rw [ih m (by omega) r, ih m (by omega) (r + 1), ih m (by omega) (r - 1),
          ih (m + 1) (by omega) r] at e1
        linarith [((isRadialWaveSolution_iff q a b U₂).mp hU₂).2 r m hr]
/-- Action of `G.genCombLaplacian a b` on a radial profile at the root `x₀`. -/
theorem genCombLaplacian_comp_dist_root {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) (φ : ℕ → ℝ) :
    G.genCombLaplacian a b (fun y ↦ φ (G.dist x₀ y)) x₀ =
      (b * ((q : ℝ) + 1) - a) * φ 0 - b * ((q : ℝ) + 1) * φ 1 := by
  rw [G.genCombLaplacian_of_isRegularOfDegree hreg, G.dist_self, G.adjOp_def,
    show G.neighborFinset x₀ = hG.childrenFinset x₀ x₀ by
      ext y; simp only [mem_neighborFinset, hG.mem_childrenFinset_iff, hG.isChild_def]
      exact ⟨fun h ↦ ⟨h, hG.isAncestor_root x₀ y⟩, fun h ↦ h.1⟩,
    sum_congr rfl fun y hy ↦ by
      have hlen := ((hG.mem_childrenFinset_iff).mp hy).vertexLength_eq
      simp only [vertexLength_def, G.dist_self, zero_add] at hlen; rw [hlen],
    sum_const, nsmul_eq_mul, hG.card_childrenFinset_root hreg x₀]; push_cast; ring
/-- Action of `G.genCombLaplacian a b` on a radial profile away from the root `x₀`. -/
theorem genCombLaplacian_comp_dist_ne_root {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {x : V} (hx : x ≠ x₀)
    (a b : ℝ) (φ : ℕ → ℝ) :
    G.genCombLaplacian a b (fun y ↦ φ (G.dist x₀ y)) x =
      (b * ((q : ℝ) + 1) - a) * φ (G.dist x₀ x) -
        b * (q : ℝ) * φ (G.dist x₀ x + 1) - b * φ (G.dist x₀ x - 1) := by
  classical
  rw [G.genCombLaplacian_of_isRegularOfDegree hreg, G.adjOp_def,
    show G.neighborFinset x = insert (hG.treeParent x₀ x) (hG.childrenFinset x₀ x) by
      ext y; simp only [mem_neighborFinset, mem_insert, hG.mem_childrenFinset_iff,
        hG.adj_iff_isChild_or_isChild (o := x₀), ← hG.treeParent_eq_iff hx]; tauto,
    sum_insert (by
      rw [hG.mem_childrenFinset_iff]; intro hc
      have h1 := hc.vertexLength_eq; have h2 := hG.vertexLength_treeParent_add_one hx; omega),
    show G.dist x₀ (hG.treeParent x₀ x) = G.dist x₀ x - 1 by
      have h := hG.vertexLength_treeParent_add_one hx; simp only [vertexLength_def] at h; omega,
    sum_congr rfl fun y hy ↦ by
      have hlen := ((hG.mem_childrenFinset_iff).mp hy).vertexLength_eq
      simp only [vertexLength_def] at hlen; rw [hlen],
    sum_const, nsmul_eq_mul, hG.card_childrenFinset_ne_root hreg x₀ hx]; push_cast; ring
/-- Radial wave equivalence on any $(q + 1)$-regular tree ($q \ge 1$). -/
theorem isDiscreteWaveSolution_comp_dist_iff_isRadialWaveSolution {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) (U : ℕ → ℕ → ℝ) :
    IsDiscreteWaveSolution G a b (fun x t ↦ U (G.dist x₀ x) t) ↔
      IsRadialWaveSolution q a b U := by
  rw [isDiscreteWaveSolution_def, isRadialWaveSolution_def]
  refine ⟨fun h ↦ ⟨fun t ↦ ?_, fun r t hr ↦ ?_⟩, fun ⟨h0, hr⟩ x t ↦ ?_⟩
  · have h0 := h x₀ t; rw [genCombLaplacian_comp_dist_root G hG hreg x₀ a b (fun r ↦ U r t),
      G.dist_self] at h0; linarith
  · obtain ⟨x, hx⟩ := card_pos.mp (by
      rw [hG.card_sphereFinset hreg x₀ r]; split_ifs
      · exact Nat.zero_lt_one
      · exact Nat.mul_pos (Nat.succ_pos q) (pow_pos hq _) : 0 < (hG.sphereFinset x₀ r).card)
    have hxd : G.dist x₀ x = r := by
      simpa only [vertexLength_def] using (hG.mem_sphereFinset_iff).mp hx
    have hx_ne : x ≠ x₀ := by rintro rfl; rw [G.dist_self] at hxd; omega
    have hx_sol := h x t
    rw [genCombLaplacian_comp_dist_ne_root G hG hreg x₀ hx_ne a b (fun k ↦ U k t), hxd] at hx_sol
    linarith
  · rcases eq_or_ne x x₀ with rfl | hx_ne
    · rw [genCombLaplacian_comp_dist_root G hG hreg x a b (fun r ↦ U r t), G.dist_self]
      linarith [h0 t]
    · rw [genCombLaplacian_comp_dist_ne_root G hG hreg x₀ hx_ne a b (fun k ↦ U k t)]
      linarith [hr (G.dist x₀ x) t (hG.connected.pos_dist_of_ne hx_ne.symm)]

/-! ### 4. Bounded $\ell^2(V, \mathbb{R})$ Wave Operators and Norm Bounds -/
section WaveOperators
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
private lemma inner_pow_genCombLaplacianCLM_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ)
    (k : ℕ) (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪((G.genCombLaplacianCLM hreg a b) ^ k) f, g⟫_ℝ =
      ⟪f, ((G.genCombLaplacianCLM hreg a b) ^ k) g⟫_ℝ := by
  induction k generalizing f g with | zero => simp | succ k ih =>
    nth_rw 1 [pow_succ]; nth_rw 1 [pow_succ']
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [ih, G.inner_genCombLaplacianCLM_eq]
/-- Even fundamental wave operator $\mathcal{W}_t^{a,b}$ on $\ell^2(V, \mathbb{R})$. -/
noncomputable def waveOpW {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  ∑ k ∈ Finset.range (t / 2 + 1),
    ((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k
/-- Definitional formula for `waveOpW`. -/
theorem waveOpW_def {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    waveOpW G hreg a b t = ∑ k ∈ Finset.range (t / 2 + 1),
      ((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k := by rfl
/-- Odd fundamental wave operator $\mathcal{V}_t^{a,b}$ on $\ell^2(V, \mathbb{R})$. -/
noncomputable def waveOpV {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  ∑ k ∈ Finset.range ((t + 1) / 2),
    ((-1 : ℝ) ^ k * (t.choose (2 * k + 1) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k
/-- Definitional formula for `waveOpV`. -/
theorem waveOpV_def {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    waveOpV G hreg a b t = ∑ k ∈ Finset.range ((t + 1) / 2),
      ((-1 : ℝ) ^ k * (t.choose (2 * k + 1) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k := by rfl
/-- At `t = 0`, `waveOpW G hreg a b 0` is the identity operator on $\ell^2(V, \mathbb{R})$. -/
@[simp] theorem waveOpW_zero {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    waveOpW G hreg a b 0 = ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) := by
  simp [waveOpW_def, ContinuousLinearMap.one_def]
/-- At `t = 1`, `waveOpW G hreg a b 1` is the identity operator on $\ell^2(V, \mathbb{R})$. -/
@[simp] theorem waveOpW_one {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    waveOpW G hreg a b 1 = ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) := by
  simp [waveOpW_def, ContinuousLinearMap.one_def]
/-- At `t = 0`, `waveOpV G hreg a b 0` is the zero operator on $\ell^2(V, \mathbb{R})$. -/
@[simp] theorem waveOpV_zero {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    waveOpV G hreg a b 0 = 0 := by simp [waveOpV_def]
/-- At `t = 1`, `waveOpV G hreg a b 1` is the identity operator on $\ell^2(V, \mathbb{R})$. -/
@[simp] theorem waveOpV_one {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    waveOpV G hreg a b 1 = ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) := by
  simp [waveOpV_def, ContinuousLinearMap.one_def]
/-- Self-adjointness of `waveOpW` on $\ell^2(V, \mathbb{R})$. -/
theorem inner_waveOpW_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪waveOpW G hreg a b t f, g⟫_ℝ = ⟪f, waveOpW G hreg a b t g⟫_ℝ := by
  simp only [waveOpW_def, sum_apply, smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  exact sum_congr rfl fun k _ ↦ by rw [inner_pow_genCombLaplacianCLM_eq]
/-- Self-adjointness of `waveOpV` on $\ell^2(V, \mathbb{R})$. -/
theorem inner_waveOpV_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪waveOpV G hreg a b t f, g⟫_ℝ = ⟪f, waveOpV G hreg a b t g⟫_ℝ := by
  simp only [waveOpV_def, sum_apply, smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  exact sum_congr rfl fun k _ ↦ by rw [inner_pow_genCombLaplacianCLM_eq]
/-- Time-summation relation $\mathcal{V}_t^{a,b} = \sum_{m=0}^{t-1} \mathcal{W}_m^{a,b}$. -/
theorem waveOpV_eq_sum_range_waveOpW {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    waveOpV G hreg a b t = ∑ m ∈ Finset.range t, waveOpW G hreg a b m := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp
  have hexp (m : ℕ) (hm : m ∈ range t) : waveOpW G hreg a b m = ∑ k ∈ range ((t + 1) / 2),
      ((-1 : ℝ) ^ k * (m.choose (2 * k) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k := by
    rw [waveOpW_def]; have hm' := mem_range.mp hm
    refine sum_subset (range_mono (by omega)) fun k _ hk ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega : m < 2 * k)]
  rw [sum_congr rfl hexp, sum_comm, waveOpV_def]
  exact sum_congr rfl fun k _ ↦ by rw [← sum_smul, ← mul_sum, sum_range_choose_eq_real]
private lemma isDiscreteWaveSolution_waveOpW {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ)
    (w : lp (fun _ : V ↦ ℝ) 2) :
    IsDiscreteWaveSolution G a b (fun x t ↦ (waveOpW G hreg a b t w : V → ℝ) x) := by
  rw [isDiscreteWaveSolution_iff]; intro x t; let M := t / 2 + 1
  let T := G.genCombLaplacianCLM hreg a b; let f (k : ℕ) : ℝ := ((T ^ k) w : V → ℝ) x
  have hexp (m : ℕ) (hm : m ≤ t + 2) : (waveOpW G hreg a b m w : V → ℝ) x =
      ∑ k ∈ range (M + 1), (-1 : ℝ) ^ k * (m.choose (2 * k) : ℝ) * f k := by
    rw [waveOpW_def, sum_apply, lp.coeFn_sum, Finset.sum_apply]; simp only [smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; refine sum_subset (range_mono (by omega)) ?_
    intro k _ hk; simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega : m < 2 * k)]
  have hL : G.genCombLaplacian a b (fun y ↦ (waveOpW G hreg a b t w : V → ℝ) y) x =
      ∑ k ∈ range M, (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * f (k + 1) := by
    rw [show G.genCombLaplacian a b (fun y ↦ (waveOpW G hreg a b t w : V → ℝ) y) x =
      (T (waveOpW G hreg a b t w) : V → ℝ) x by rw [G.genCombLaplacianCLM_apply],
      waveOpW_def, sum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine sum_congr rfl fun k _ ↦ by simp only [smul_apply, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, T, f, pow_succ', mul_apply_eq_comp]
  rw [hL, hexp (t + 2) (by omega), hexp (t + 1) (by omega), hexp t (by omega), mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]; nth_rw 2 [sum_range_succ']
  rw [show (-1 : ℝ) ^ 0 * ((t + 2).choose (2 * 0) : ℝ) * f 0 -
    2 * ((-1 : ℝ) ^ 0 * ((t + 1).choose (2 * 0) : ℝ) * f 0) +
    (-1 : ℝ) ^ 0 * (t.choose (2 * 0) : ℝ) * f 0 = 0 by simp; ring, add_zero, ← sum_add_distrib]
  refine sum_eq_zero fun k _ ↦ ?_; rw [pow_succ]
  linear_combination (-1 : ℝ) ^ k * -f (k + 1) * (by
    simpa only [fwdDiff_one_sq_apply, Nat.mul_succ] using fwdDiff_one_sq_choose_add_two (2 * k) t :
    ((t + 2).choose (2 * (k + 1)) : ℝ) - 2 * ((t + 1).choose (2 * (k + 1)) : ℝ) +
      (t.choose (2 * (k + 1)) : ℝ) = (t.choose (2 * k) : ℝ))
/-- Unique solution of the $\ell^2$ discrete wave Cauchy problem via `waveOpW` and `waveOpV`. -/
theorem isDiscreteWaveSolution_waveOp_add {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ)
    (w v : lp (fun _ : V ↦ ℝ) 2) :
    let u : V → ℕ → ℝ := fun x t ↦ ((waveOpW G hreg a b t w + waveOpV G hreg a b t v) : V → ℝ) x
    IsDiscreteWaveSolution G a b u ∧ (∀ x, u x 0 = w x) ∧ (∀ x, fwdDiff 1 (u x) 0 = v x) ∧
      ∀ u' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b u' →
        (∀ x, u' x 0 = w x) → (∀ x, fwdDiff 1 (u' x) 0 = v x) → u' = u := by
  intro u
  have hsol : IsDiscreteWaveSolution G a b u := by
    rw [show u = (fun x t ↦ (waveOpW G hreg a b t w : V → ℝ) x) +
      fun x t ↦ ∑ m ∈ range t, (waveOpW G hreg a b m v : V → ℝ) x by
      ext x t; simp only [u, Pi.add_apply]
      rw [waveOpV_eq_sum_range_waveOpW, sum_apply, lp.coeFn_sum, Finset.sum_apply]]
    exact isDiscreteWaveSolution_add (isDiscreteWaveSolution_waveOpW G hreg a b w)
      (isDiscreteWaveSolution_sum_range (isDiscreteWaveSolution_waveOpW G hreg a b v)
        fun x ↦ by simp [fwdDiff_one_apply]).1
  refine ⟨hsol, fun x ↦ by simp [u], fun x ↦ by simp [u, fwdDiff_one_apply],
    fun u' hu' h'0 h'0' ↦ eq_of_isDiscreteWaveSolution hu' hsol
      (fun x ↦ (h'0 x).trans (by simp [u]))
      fun x ↦ (h'0' x).trans (by simp [u, fwdDiff_one_apply])⟩
private lemma one_pm_pow_eq (z : ℝ) (t : ℕ) :
    (1 + z) ^ t = ∑ j ∈ range (t + 1), (t.choose j : ℝ) * z ^ j ∧
      (1 - z) ^ t = ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * z ^ j :=
  ⟨by rw [add_comm 1 z, add_pow]; exact sum_congr rfl fun j _ ↦ by simp [mul_comm], by
    rw [sub_eq_add_neg, add_comm 1 (-z), add_pow]; exact sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring⟩
private lemma two_mul_sum_range_choose_even (z : ℝ) (t : ℕ) :
    2 * ∑ k ∈ range (t / 2 + 1), (t.choose (2 * k) : ℝ) * z ^ (2 * k) =
      (1 + z) ^ t + (1 - z) ^ t := by
  rw [(one_pm_pow_eq z t).1, (one_pm_pow_eq z t).2, ← sum_add_distrib, show ∑ j ∈ range (t + 1),
    ((t.choose j : ℝ) * z ^ j + (-1 : ℝ) ^ j * (t.choose j : ℝ) * z ^ j) =
    ∑ j ∈ (range (t + 1)).filter Even, 2 * ((t.choose j : ℝ) * z ^ j) by
      rw [sum_filter]; refine sum_congr rfl fun j _ ↦ ?_; split_ifs with hev
      · rw [hev.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring, ← mul_sum]
  congr 1; refine sum_nbij (2 * ·)
    (fun k hk ↦ mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hk; omega), even_two_mul k⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hjt, k, rfl⟩ := mem_filter.mp hj
  exact ⟨k, mem_coe.mpr (mem_range.mpr (by rw [mem_range] at hjt; omega)), by ring⟩
private lemma two_mul_mul_sum_range_choose_odd (z : ℝ) (t : ℕ) :
    2 * z * ∑ k ∈ range ((t + 1) / 2), (t.choose (2 * k + 1) : ℝ) * z ^ (2 * k) =
      (1 + z) ^ t - (1 - z) ^ t := by
  rw [(one_pm_pow_eq z t).1, (one_pm_pow_eq z t).2, ← sum_sub_distrib, show ∑ j ∈ range (t + 1),
    ((t.choose j : ℝ) * z ^ j - (-1 : ℝ) ^ j * (t.choose j : ℝ) * z ^ j) =
    ∑ j ∈ (range (t + 1)).filter Odd, 2 * ((t.choose j : ℝ) * z ^ j) by
      rw [sum_filter]; refine sum_congr rfl fun j _ ↦ ?_; split_ifs with hodd
      · rw [hodd.neg_one_pow]; ring
      · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring, mul_sum]
  refine sum_nbij (2 * · + 1)
    (fun k hk ↦ mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hk; omega), ⟨k, rfl⟩⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun j hj ↦ ?_) (fun k _ ↦ by rw [pow_succ]; ring)
  obtain ⟨hjt, k, rfl⟩ := mem_filter.mp hj
  exact ⟨k, mem_coe.mpr (mem_range.mpr (by rw [mem_range] at hjt; omega)), rfl⟩
private lemma norm_waveOp_sum_le (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) (N t p : ℕ) :
    let z : ℝ := Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)
    ‖∑ k ∈ range N,
      ((-1 : ℝ) ^ k * (t.choose (2 * k + p) : ℝ)) • (G.genCombLaplacianCLM hreg a b) ^ k‖ ≤
      ∑ k ∈ range N, (t.choose (2 * k + p) : ℝ) * z ^ (2 * k) := by
  intro z; let T := G.genCombLaplacianCLM hreg a b
  have hz : ‖T‖ = z ^ 2 :=
    (G.norm_genCombLaplacianCLM hG hq hreg a b).trans (Real.sq_sqrt (by positivity)).symm
  have hpow (k : ℕ) : ‖T ^ k‖ ≤ ‖T‖ ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      exact pow_succ T k ▸ pow_succ ‖T‖ k ▸ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg T))
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((hpow k).trans_eq (by rw [hz, ← pow_mul, mul_comm 2 k])) (Nat.cast_nonneg _)
private lemma one_sub_pow_le_add_pow (z : ℝ) (hz : 0 ≤ z) (n : ℕ) : (1 - z) ^ n ≤ (1 + z) ^ n :=
  (le_abs_self _).trans <| abs_pow (1 - z) n ▸
    pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) n
/-- Symmetric binomial operator norm bound for `waveOpW` on $(q + 1)$-regular trees. -/
theorem norm_waveOpW_le_half (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) (t : ℕ) :
    let z : ℝ := Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)
    ‖waveOpW G hreg a b t‖ ≤ ((1 + z) ^ t + (1 - z) ^ t) / 2 := by
  intro z; have htri := norm_waveOp_sum_le G hG hq hreg a b (t / 2 + 1) t 0
  simp only [add_zero, ← waveOpW_def] at htri; linarith [two_mul_sum_range_choose_even z t]
/-- Exponential operator norm bound for `waveOpW` on any $(q + 1)$-regular tree ($q \ge 1$). -/
theorem norm_waveOpW_le (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) (t : ℕ) :
    ‖waveOpW G hreg a b t‖ ≤
      (1 + Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)) ^ t := by
  set z : ℝ := Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)
  exact (norm_waveOpW_le_half G hG hq hreg a b t).trans
    (by linarith [one_sub_pow_le_add_pow z (Real.sqrt_nonneg _) t])
/-- Odd-binomial quotient operator norm bound for `waveOpV` on $(q + 1)$-regular trees. -/
theorem norm_waveOpV_le_div (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ)
    (hz : 0 < Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)) (t : ℕ) :
    let z : ℝ := Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)
    ‖waveOpV G hreg a b t‖ ≤ ((1 + z) ^ t - (1 - z) ^ t) / (2 * z) := by
  intro z; have htri := norm_waveOp_sum_le G hG hq hreg a b ((t + 1) / 2) t 1
  rw [← waveOpV_def] at htri; rw [le_div_iff₀ (mul_pos zero_lt_two hz)]
  nlinarith [two_mul_mul_sum_range_choose_odd z t]
/-- Operator norm bound for `waveOpV` on any $(q + 1)$-regular tree ($q \ge 1$, $1 \le t$). -/
theorem norm_waveOpV_le (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ‖waveOpV G hreg a b t‖ ≤
      (t : ℝ) * (1 + Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)) ^ (t - 1) := by
  set z : ℝ := Real.sqrt (|b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q)
  have htri := waveOpV_def G hreg a b t ▸ norm_waveOp_sum_le G hG hq hreg a b ((t + 1) / 2) t 1
  have hbin : ∑ k ∈ range ((t + 1) / 2), (t.choose (2 * k + 1) : ℝ) * z ^ (2 * k) ≤
      (t : ℝ) * ∑ k ∈ range ((t - 1) / 2 + 1), ((t - 1).choose (2 * k) : ℝ) * z ^ (2 * k) := by
    rw [show (t + 1) / 2 = (t - 1) / 2 + 1 by omega, mul_sum]; refine sum_le_sum fun k _ ↦ ?_
    have hch : t.choose (2 * k + 1) ≤ t * (t - 1).choose (2 * k) := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [Nat.add_sub_cancel]; linarith [Nat.add_one_mul_choose_eq m (2 * k),
        Nat.le_mul_of_pos_left ((m + 1).choose (2 * k + 1)) (by omega : 0 < 2 * k + 1)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg (Real.sqrt_nonneg _) _)
  exact htri.trans <| hbin.trans <| mul_le_mul_of_nonneg_left (by
    linarith [two_mul_sum_range_choose_even z (t - 1),
      one_sub_pow_le_add_pow z (Real.sqrt_nonneg _) (t - 1)]) (Nat.cast_nonneg t)
end WaveOperators
/-! ### 5. Closed-Form Discrete $I$-Bessel Wave Kernels -/
/-- Closed-form radial discrete wave kernel $W_{q+1}^{a,b}(r; t)$ via $I$-Bessel terms. -/
noncomputable def treeWaveKernelW (q : ℕ) (a b : ℝ) (r t : ℕ) : ℝ :=
  let c := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a); let d := b * ((q : ℝ) + 1) - a
  ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ (k + r) * (t.choose (2 * k) : ℝ) * d ^ k *
    ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k -
      ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k)
/-- Definitional formula for `treeWaveKernelW`. -/
theorem treeWaveKernelW_def (q : ℕ) (a b : ℝ) (r t : ℕ) : treeWaveKernelW q a b r t =
    let c := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a); let d := b * ((q : ℝ) + 1) - a
    ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ (k + r) * (t.choose (2 * k) : ℝ) * d ^ k *
      ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k -
        ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
            Real.discreteBesselI c (r + 2 * ℓ) k) := by rfl
/-- Closed-form radial discrete wave kernel $V_{q+1}^{a,b}(r; t)$ via $I$-Bessel terms. -/
noncomputable def treeWaveKernelV (q : ℕ) (a b : ℝ) (r t : ℕ) : ℝ :=
  let c := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a); let d := b * ((q : ℝ) + 1) - a
  ∑ k ∈ Finset.range ((t + 1) / 2), (-1 : ℝ) ^ (k + r) * (t.choose (2 * k + 1) : ℝ) * d ^ k *
    ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k -
      ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k)
/-- Definitional formula for `treeWaveKernelV`. -/
theorem treeWaveKernelV_def (q : ℕ) (a b : ℝ) (r t : ℕ) : treeWaveKernelV q a b r t =
    let c := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a); let d := b * ((q : ℝ) + 1) - a
    ∑ k ∈ Finset.range ((t + 1) / 2), (-1 : ℝ) ^ (k + r) * (t.choose (2 * k + 1) : ℝ) * d ^ k *
      ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k -
        ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
            Real.discreteBesselI c (r + 2 * ℓ) k) := by rfl
/-- Finite propagation speed of `treeWaveKernelW`: vanishes whenever `t / 2 < r`. -/
theorem treeWaveKernelW_eq_zero_of_lt (q : ℕ) (a b : ℝ) {r t : ℕ} (h : t / 2 < r) :
    treeWaveKernelW q a b r t = 0 := by
  rw [treeWaveKernelW_def]; refine sum_eq_zero fun k hk ↦ ?_; have hkr := mem_range.mp hk
  rw [Real.discreteBesselI_of_lt _ (by omega), Nat.sub_eq_zero_of_le (by omega), Nat.zero_div,
    Icc_eq_empty (by omega)]; simp
/-- Finite propagation speed of `treeWaveKernelV`: vanishes whenever `t < 2 * r + 1`. -/
theorem treeWaveKernelV_eq_zero_of_lt (q : ℕ) (a b : ℝ) {r t : ℕ} (h : t < 2 * r + 1) :
    treeWaveKernelV q a b r t = 0 := by
  rw [treeWaveKernelV_def]; refine sum_eq_zero fun k hk ↦ ?_; have hkr := mem_range.mp hk
  rw [Real.discreteBesselI_of_lt _ (by omega), Nat.sub_eq_zero_of_le (by omega), Nat.zero_div,
    Icc_eq_empty (by omega)]; simp
/-- One-dimensional ($q = 1$, i.e. $T_2 = \mathbb{Z}$) specialization of `treeWaveKernelW`. -/
theorem treeWaveKernelW_one (a b : ℝ) (r t : ℕ) :
    treeWaveKernelW 1 a b r t = ∑ k ∈ Finset.range (t / 2 + 1),
      (-1 : ℝ) ^ (k + r) * (t.choose (2 * k) : ℝ) * (2 * b - a) ^ k *
        Real.discreteBesselI (2 * b / (2 * b - a)) r k := by
  rw [treeWaveKernelW_def]; refine sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, Real.one_rpow, sub_self, zero_mul, sub_zero,
    one_mul, show b * (1 + 1) - a = 2 * b - a by ring]
/-- One-dimensional ($q = 1$, i.e. $T_2 = \mathbb{Z}$) specialization of `treeWaveKernelV`. -/
theorem treeWaveKernelV_one (a b : ℝ) (r t : ℕ) :
    treeWaveKernelV 1 a b r t = ∑ k ∈ Finset.range ((t + 1) / 2),
      (-1 : ℝ) ^ (k + r) * (t.choose (2 * k + 1) : ℝ) * (2 * b - a) ^ k *
        Real.discreteBesselI (2 * b / (2 * b - a)) r k := by
  rw [treeWaveKernelV_def]; refine sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, Real.one_rpow, sub_self, zero_mul, sub_zero,
    one_mul, show b * (1 + 1) - a = 2 * b - a by ring]
/-- Initial value of `treeWaveKernelW` at `t = 0`. -/
@[simp] theorem treeWaveKernelW_zero_right (q : ℕ) (a b : ℝ) (r : ℕ) :
    treeWaveKernelW q a b r 0 = if r = 0 then 1 else 0 := by
  rcases r with _ | r <;> simp [treeWaveKernelW_def, Real.discreteBesselI_zero_right]
/-- Evaluation of `treeWaveKernelW` at `t = 1`. -/
@[simp] theorem treeWaveKernelW_one_right (q : ℕ) (a b : ℝ) (r : ℕ) :
    treeWaveKernelW q a b r 1 = if r = 0 then 1 else 0 := by
  rcases r with _ | r <;> simp [treeWaveKernelW_def, Real.discreteBesselI_zero_right]
/-- Initial value of `treeWaveKernelV` at `t = 0`. -/
@[simp] theorem treeWaveKernelV_zero_right (q : ℕ) (a b : ℝ) (r : ℕ) :
    treeWaveKernelV q a b r 0 = 0 := by simp [treeWaveKernelV_def]
/-- Evaluation of `treeWaveKernelV` at `t = 1`. -/
@[simp] theorem treeWaveKernelV_one_right (q : ℕ) (a b : ℝ) (r : ℕ) :
    treeWaveKernelV q a b r 1 = if r = 0 then 1 else 0 := by
  rcases r with _ | r <;> simp [treeWaveKernelV_def, Real.discreteBesselI_zero_right]
/-- Time-summation identity $V_{q+1}^{a,b}(r; t) = \sum_{m=0}^{t-1} W_{q+1}^{a,b}(r; m)$. -/
theorem treeWaveKernelV_eq_sum_range (q : ℕ) (a b : ℝ) (r t : ℕ) :
    treeWaveKernelV q a b r t = ∑ m ∈ Finset.range t, treeWaveKernelW q a b r m := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp
  let c := 2 * b * Real.sqrt q / (b * ((q : ℝ) + 1) - a); let d := b * ((q : ℝ) + 1) - a
  let K (k : ℕ) : ℝ := (-1 : ℝ) ^ (k + r) * d ^ k *
    ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k -
      ((q : ℝ) - 1) * ∑ ℓ ∈ Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k)
  have hexp (m : ℕ) (hm : m ∈ range t) :
      treeWaveKernelW q a b r m = ∑ k ∈ range ((t + 1) / 2), (m.choose (2 * k) : ℝ) * K k := by
    rw [treeWaveKernelW_def, sum_congr rfl fun k _ ↦ (by dsimp only [K, c, d]; ring :
      _ = (m.choose (2 * k) : ℝ) * K k)]; have hm' := mem_range.mp hm
    refine sum_subset (range_mono (by omega)) fun k _ hk ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega : m < 2 * k)]
  rw [sum_congr rfl hexp, sum_comm, treeWaveKernelV_def]; refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_mul, sum_range_choose_eq_real]; dsimp only [K, c, d]; ring
end Papers.arxiv_2606_27083
