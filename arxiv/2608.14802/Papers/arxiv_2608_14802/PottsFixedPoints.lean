module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2608_14802.BoundaryLawRecursion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-State Potts Fixed Points and Tangent Stability Classification

Normalized homogeneous boundary-law recursion, exhaustive fixed-point classification, and
tangent-space eigenvalue analysis for the three-state ferromagnetic Potts model on the binary
Cayley tree (`d = 2`) under standard Lean axioms (`arXiv:2608.14802v1`).

Spin values `{1, 2, 3}` in the source text are indexed by `Fin 3` via `0 ↔ spin 1`, `1 ↔ spin 2`,
and `2 ↔ spin 3`.

## Main declarations

- **Potts transfer operator and recursion**: `pottsTransfer`, `pottsTransfer_exp_beta`,
  `isPosSymmetricTransfer_pottsTransfer`, `homRecursion_pottsTransfer_apply`.
- **Fixed points and quadratic roots**: `pottsUMinus`, `pottsUPlus`, `pottsXMinus`, `pottsXPlus`,
  `pottsFixedMinus`, `pottsFixedPlus`, `pottsFreeFixed`, `homRecursion_pottsFixedMinus`,
  `homRecursion_pottsFixedPlus`, `homRecursion_pottsFreeFixed`, `pottsCubic_factor`,
  `mem_simplex_and_homRecursion_pottsTransfer_eq_iff`.
- **Tangent basis, eigenvalues, and stability**: `pottsTangentSwap`, `pottsTangentContrast`,
  `pottsEig1`, `pottsEig2`, `pottsFreeEig`, `fderiv_homRecursion_pottsFixedPlus_swap`,
  `fderiv_homRecursion_pottsFixedPlus_contrast`, `fderiv_homRecursion_pottsFixedMinus_swap`,
  `fderiv_homRecursion_pottsFixedMinus_contrast`, `fderiv_homRecursion_pottsFreeFixed`,
  `IsPottsFSaddle`, `IsPottsFStable`, `isPottsFSaddle_iff_eq_pottsFixedMinus`,
  `isPottsFStable_iff_of_four_lt`, `isPottsFStable_iff_of_lt_four`.

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{eq: Normalized homogeneous BL recursion Potts}`, and
`\label{Appendix: Computation BL's and stability}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset

/-! ### 1. Three-State Ferromagnetic Potts Transfer Operator and Normalized Recursion -/

/-- Three-state Potts transfer matrix `Q(i, j) = θ` on the diagonal and `1` off the diagonal,
with `0, 1, 2 : Fin 3` indexing spins `1, 2, 3`. -/
def pottsTransfer (θ : ℝ) (i j : Fin 3) : ℝ := if i = j then θ else 1
theorem pottsTransfer_def (θ : ℝ) (i j : Fin 3) :
    pottsTransfer θ i j = if i = j then θ else 1 := rfl
@[simp] theorem pottsTransfer_self (θ : ℝ) (i : Fin 3) : pottsTransfer θ i i = θ := by
  simp [pottsTransfer]
theorem pottsTransfer_of_ne (θ : ℝ) {i j : Fin 3} (hij : i ≠ j) : pottsTransfer θ i j = 1 := by
  simp [pottsTransfer, hij]
theorem pottsTransfer_symm (θ : ℝ) (i j : Fin 3) :
    pottsTransfer θ i j = pottsTransfer θ j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [pottsTransfer_of_ne θ hij, pottsTransfer_of_ne θ (Ne.symm hij)]
@[simp] theorem pottsTransfer_comp_perm (θ : ℝ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    pottsTransfer θ (σ i) (σ j) = pottsTransfer θ i j := by
  simp [pottsTransfer, σ.injective.eq_iff]

/-- Identification `Q(i, j) = exp(β δ_{i,j})` at ferromagnetic coupling `θ = exp β` (`1 < exp β`
for `0 < β`). -/
theorem pottsTransfer_exp_beta (β : ℝ) (i j : Fin 3) :
    pottsTransfer (Real.exp β) i j = Real.exp (if i = j then β else 0) := by
  by_cases hij : i = j <;> simp [pottsTransfer, hij]

/-- Strict entrywise positivity of `pottsTransfer θ` for `0 < θ`. -/
theorem pottsTransfer_pos {θ : ℝ} (hθ : 0 < θ) (i j : Fin 3) : 0 < pottsTransfer θ i j := by
  by_cases hij : i = j
  · subst hij; simpa using hθ
  · rw [pottsTransfer_of_ne θ hij]; exact zero_lt_one

/-- `pottsTransfer θ` is symmetric and entrywise strictly positive whenever `0 < θ`. -/
theorem isPosSymmetricTransfer_pottsTransfer {θ : ℝ} (hθ : 0 < θ) :
    IsPosSymmetricTransfer (pottsTransfer θ) :=
  ⟨pottsTransfer_symm θ, pottsTransfer_pos hθ⟩

/-- For `1 ≤ θ`, the minimum entry of `pottsTransfer θ` equals `1`. -/
theorem minTransfer_pottsTransfer {θ : ℝ} (hθ : 1 ≤ θ) : minTransfer (pottsTransfer θ) = 1 := by
  refine le_antisymm ?_ ?_
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    simpa [pottsTransfer_of_ne θ h01] using minTransfer_le (pottsTransfer θ) 0 1
  · rw [minTransfer_def]
    exact le_inf' univ_nonempty _ fun p _ ↦ by
      by_cases hp : p.1 = p.2 <;> simp [pottsTransfer, hp, hθ]

/-- For `1 ≤ θ`, the maximum entry of `pottsTransfer θ` equals `θ`. -/
theorem maxTransfer_pottsTransfer {θ : ℝ} (hθ : 1 ≤ θ) : maxTransfer (pottsTransfer θ) = θ := by
  refine le_antisymm ?_ ?_
  · rw [maxTransfer_def]
    exact sup'_le univ_nonempty _ fun p _ ↦ by
      by_cases hp : p.1 = p.2 <;> simp [pottsTransfer, hp, hθ]
  · simpa using le_maxTransfer (pottsTransfer θ) 0 0

/-- Linear action `(Q v)_i = (θ - 1) v_i + ∑ j, v_j` of the three-state Potts transfer matrix. -/
theorem transferLinear_pottsTransfer (θ : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    transferLinear (pottsTransfer θ) v i = (θ - 1) * v i + ∑ j : Fin 3, v j := by
  have hterm : ∀ j : Fin 3, pottsTransfer θ i j * v j =
      (if i = j then (θ - 1) * v j else 0) + v j := fun j ↦ by
    by_cases hij : i = j <;> simp [pottsTransfer, hij]; ring
  simp_rw [transferLinear_apply, hterm, sum_add_distrib, sum_ite_eq, mem_univ]
  simp

/-- On `simplex (Fin 3)`, `(Q p)_i = 1 + (θ - 1) p_i`. -/
theorem transferLinear_pottsTransfer_of_mem_simplex (θ : ℝ) {p : Fin 3 → ℝ}
    (hp : p ∈ simplex (Fin 3)) (i : Fin 3) :
    transferLinear (pottsTransfer θ) p i = 1 + (θ - 1) * p i := by
  rw [transferLinear_pottsTransfer, sum_eq_one_of_mem_simplex hp, add_comm]

/-- On `simplexTangent (Fin 3)`, `(Q v)_i = (θ - 1) v_i`. -/
theorem transferLinear_pottsTransfer_of_mem_simplexTangent (θ : ℝ) {v : Fin 3 → ℝ}
    (hv : v ∈ simplexTangent (Fin 3)) (i : Fin 3) :
    transferLinear (pottsTransfer θ) v i = (θ - 1) * v i := by
  rw [transferLinear_pottsTransfer, mem_simplexTangent_iff.mp hv, add_zero]

/-- Normalized homogeneous Potts recursion `f_i(p) = (1 + (θ - 1) p_i)^2 / ∑_k (1 + (θ - 1) p_k)^2`
on `simplex (Fin 3)` for `d = 2`. -/
theorem homRecursion_pottsTransfer_apply (θ : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ simplex (Fin 3))
    (i : Fin 3) : homRecursion (pottsTransfer θ) 2 p i =
      (1 + (θ - 1) * p i) ^ 2 / ∑ k : Fin 3, (1 + (θ - 1) * p k) ^ 2 := by
  simp_rw [homRecursion_apply, transferLinear_pottsTransfer_of_mem_simplex θ hp]

/-- Permutation equivariance of `transferLinear (pottsTransfer θ)`. -/
theorem transferLinear_pottsTransfer_comp_perm (θ : ℝ) (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) :
    transferLinear (pottsTransfer θ) (v ∘ σ) i = transferLinear (pottsTransfer θ) v (σ i) := by
  simp only [transferLinear_apply, Function.comp_apply]
  rw [← Equiv.sum_comp σ fun j ↦ pottsTransfer θ (σ i) j * v j]
  simp_rw [pottsTransfer_comp_perm]

/-- Permutation equivariance of `homRecursion (pottsTransfer θ) d`. -/
theorem homRecursion_pottsTransfer_comp_perm (θ : ℝ) (d : ℕ) (v : Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    homRecursion (pottsTransfer θ) d (v ∘ σ) = homRecursion (pottsTransfer θ) d v ∘ σ := by
  ext i
  simp only [homRecursion_apply, Function.comp_apply, transferLinear_pottsTransfer_comp_perm]
  congr 1
  exact Equiv.sum_comp σ fun k ↦ (transferLinear (pottsTransfer θ) v k) ^ d

/-! ### 2. Quadratic Roots `u_±`, Ratios `x_±`, and the Seven Fixed Points -/

/-- Smaller root `u_- = (θ - 1 - √((θ - 1)^2 - 8)) / 2` of `u^2 - (θ - 1) u + 2 = 0`. -/
noncomputable def pottsUMinus (θ : ℝ) : ℝ := (θ - 1 - Real.sqrt ((θ - 1) ^ 2 - 8)) / 2
theorem pottsUMinus_def (θ : ℝ) :
    pottsUMinus θ = (θ - 1 - Real.sqrt ((θ - 1) ^ 2 - 8)) / 2 := rfl

/-- Larger root `u_+ = (θ - 1 + √((θ - 1)^2 - 8)) / 2` of `u^2 - (θ - 1) u + 2 = 0`. -/
noncomputable def pottsUPlus (θ : ℝ) : ℝ := (θ - 1 + Real.sqrt ((θ - 1) ^ 2 - 8)) / 2
theorem pottsUPlus_def (θ : ℝ) :
    pottsUPlus θ = (θ - 1 + Real.sqrt ((θ - 1) ^ 2 - 8)) / 2 := rfl

/-- Squared ratio `x_- = u_-^2` defining the saddle fixed points `l_-^{(i)}`. -/
noncomputable def pottsXMinus (θ : ℝ) : ℝ := (pottsUMinus θ) ^ 2
theorem pottsXMinus_def (θ : ℝ) : pottsXMinus θ = (pottsUMinus θ) ^ 2 := rfl

/-- Squared ratio `x_+ = u_+^2` defining the symmetry-breaking stable fixed points `l_+^{(i)}`. -/
noncomputable def pottsXPlus (θ : ℝ) : ℝ := (pottsUPlus θ) ^ 2
theorem pottsXPlus_def (θ : ℝ) : pottsXPlus θ = (pottsUPlus θ) ^ 2 := rfl

/-- Symmetry-breaking fixed point `l_-^{(i)}(j) = (1 + (x_- - 1) δ_{i,j}) / (x_- + 2)`. -/
noncomputable def pottsFixedMinus (θ : ℝ) (i j : Fin 3) : ℝ :=
  (1 + (pottsXMinus θ - 1) * (if i = j then 1 else 0)) / (pottsXMinus θ + 2)
theorem pottsFixedMinus_def (θ : ℝ) (i j : Fin 3) :
    pottsFixedMinus θ i j =
      (1 + (pottsXMinus θ - 1) * (if i = j then 1 else 0)) / (pottsXMinus θ + 2) := rfl
@[simp] theorem pottsFixedMinus_self (θ : ℝ) (i : Fin 3) :
    pottsFixedMinus θ i i = pottsXMinus θ / (pottsXMinus θ + 2) := by simp [pottsFixedMinus]
theorem pottsFixedMinus_of_ne (θ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    pottsFixedMinus θ i j = 1 / (pottsXMinus θ + 2) := by simp [pottsFixedMinus, hij]

/-- Symmetry-breaking fixed point `l_+^{(i)}(j) = (1 + (x_+ - 1) δ_{i,j}) / (x_+ + 2)`. -/
noncomputable def pottsFixedPlus (θ : ℝ) (i j : Fin 3) : ℝ :=
  (1 + (pottsXPlus θ - 1) * (if i = j then 1 else 0)) / (pottsXPlus θ + 2)
theorem pottsFixedPlus_def (θ : ℝ) (i j : Fin 3) :
    pottsFixedPlus θ i j =
      (1 + (pottsXPlus θ - 1) * (if i = j then 1 else 0)) / (pottsXPlus θ + 2) := rfl
@[simp] theorem pottsFixedPlus_self (θ : ℝ) (i : Fin 3) :
    pottsFixedPlus θ i i = pottsXPlus θ / (pottsXPlus θ + 2) := by simp [pottsFixedPlus]
theorem pottsFixedPlus_of_ne (θ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    pottsFixedPlus θ i j = 1 / (pottsXPlus θ + 2) := by simp [pottsFixedPlus, hij]

/-- Uniform free fixed point `l_free = (1/3, 1/3, 1/3)` on `simplex (Fin 3)`. -/
noncomputable def pottsFreeFixed : Fin 3 → ℝ := fun _ ↦ 1 / 3
theorem pottsFreeFixed_def : pottsFreeFixed = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := rfl
@[simp] theorem pottsFreeFixed_apply (j : Fin 3) : pottsFreeFixed j = 1 / 3 := rfl
@[simp] theorem pottsFreeFixed_comp_perm (σ : Equiv.Perm (Fin 3)) :
    pottsFreeFixed ∘ σ = pottsFreeFixed := rfl

theorem pottsFixedMinus_comp_perm (θ : ℝ) (i : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    pottsFixedMinus θ i ∘ σ = pottsFixedMinus θ (σ.symm i) := by
  ext j; simp only [Function.comp_apply, pottsFixedMinus, σ.symm_apply_eq]

theorem pottsFixedPlus_comp_perm (θ : ℝ) (i : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    pottsFixedPlus θ i ∘ σ = pottsFixedPlus θ (σ.symm i) := by
  ext j; simp only [Function.comp_apply, pottsFixedPlus, σ.symm_apply_eq]

/-- The spinodal threshold `1 + 2 √2` lies strictly in `(3, 4)`. -/
theorem three_lt_one_add_two_mul_sqrt_two : 3 < 1 + 2 * Real.sqrt 2 ∧ 1 + 2 * Real.sqrt 2 < 4 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
    calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 8 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      _ < 3 ^ 2 := by norm_num
  exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg 2]⟩

/-- Strict positivity of the discriminant `(θ - 1)^2 - 8` for `θ > 1 + 2 √2`. -/
theorem pottsDisc_pos {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : 0 < (θ - 1) ^ 2 - 8 := by
  have h2 : 2 * Real.sqrt 2 < θ - 1 := by linarith
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 8 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Vieta sum identity `u_- + u_+ = θ - 1`. -/
theorem pottsUMinus_add_pottsUPlus (θ : ℝ) : pottsUMinus θ + pottsUPlus θ = θ - 1 := by
  rw [pottsUMinus, pottsUPlus]; ring

/-- Vieta product identity `u_- * u_+ = 2` for `θ > 1 + 2 √2`. -/
theorem pottsUMinus_mul_pottsUPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsUMinus θ * pottsUPlus θ = 2 := by
  calc pottsUMinus θ * pottsUPlus θ
      = ((θ - 1) ^ 2 - (Real.sqrt ((θ - 1) ^ 2 - 8)) ^ 2) / 4 := by
          rw [pottsUMinus, pottsUPlus]; ring
    _ = 2 := by rw [Real.sq_sqrt (pottsDisc_pos hθ).le]; ring

/-- `pottsUMinus θ` solves `u^2 - (θ - 1) u + 2 = 0` for `θ > 1 + 2 √2`. -/
theorem pottsUMinus_sq_sub {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    (pottsUMinus θ) ^ 2 - (θ - 1) * pottsUMinus θ + 2 = 0 := by
  rw [← pottsUMinus_add_pottsUPlus θ, ← pottsUMinus_mul_pottsUPlus hθ]; ring

/-- `pottsUPlus θ` solves `u^2 - (θ - 1) u + 2 = 0` for `θ > 1 + 2 √2`. -/
theorem pottsUPlus_sq_sub {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    (pottsUPlus θ) ^ 2 - (θ - 1) * pottsUPlus θ + 2 = 0 := by
  rw [← pottsUMinus_add_pottsUPlus θ, ← pottsUMinus_mul_pottsUPlus hθ]; ring

/-- Lower bound `√2 < u_+` for `θ > 1 + 2 √2`. -/
theorem sqrt_two_lt_pottsUPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    Real.sqrt 2 < pottsUPlus θ := by
  have hs : 0 < Real.sqrt ((θ - 1) ^ 2 - 8) := Real.sqrt_pos.mpr (pottsDisc_pos hθ)
  rw [pottsUPlus]; linarith

/-- Strict positivity `0 < u_-` for `θ > 1 + 2 √2`. -/
theorem pottsUMinus_pos {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : 0 < pottsUMinus θ := by
  have hmul := pottsUMinus_mul_pottsUPlus hθ
  have hup : 0 < pottsUPlus θ := (Real.sqrt_pos.mpr zero_lt_two).trans (sqrt_two_lt_pottsUPlus hθ)
  nlinarith

/-- Upper bound `u_- < √2` for `θ > 1 + 2 √2`. -/
theorem pottsUMinus_lt_sqrt_two {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsUMinus θ < Real.sqrt 2 := by
  have hlt : pottsUMinus θ * Real.sqrt 2 < Real.sqrt 2 * Real.sqrt 2 :=
    calc pottsUMinus θ * Real.sqrt 2 < pottsUMinus θ * pottsUPlus θ :=
          mul_lt_mul_of_pos_left (sqrt_two_lt_pottsUPlus hθ) (pottsUMinus_pos hθ)
      _ = 2 := pottsUMinus_mul_pottsUPlus hθ
      _ = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
  exact lt_of_mul_lt_mul_right hlt (Real.sqrt_nonneg 2)

/-- Strict inequality `u_- < u_+` for `θ > 1 + 2 √2`. -/
theorem pottsUMinus_lt_pottsUPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsUMinus θ < pottsUPlus θ :=
  (pottsUMinus_lt_sqrt_two hθ).trans (sqrt_two_lt_pottsUPlus hθ)

/-- Strict bounds `0 < x_-`, `x_- < 2`, and `2 < x_+` for `θ > 1 + 2 √2`. -/
theorem pottsXMinus_pos {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : 0 < pottsXMinus θ :=
  sq_pos_of_pos (pottsUMinus_pos hθ)

theorem pottsXMinus_lt_two {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : pottsXMinus θ < 2 := by
  rw [pottsXMinus]
  nlinarith [pottsUMinus_pos hθ, pottsUMinus_lt_sqrt_two hθ, Real.sq_sqrt zero_le_two]

theorem two_lt_pottsXPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) : 2 < pottsXPlus θ := by
  rw [pottsXPlus]
  nlinarith [sqrt_two_lt_pottsUPlus hθ, Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]

/-- For `θ > 4`, `pottsUMinus θ ∈ (0, 1)`. -/
theorem pottsUMinus_mem_Ioo_of_four_lt {θ : ℝ} (hθ : 4 < θ) : pottsUMinus θ ∈ Set.Ioo 0 1 := by
  have hθ0 : 1 + 2 * Real.sqrt 2 < θ := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  refine ⟨pottsUMinus_pos hθ0, ?_⟩
  have hsub : 0 < θ - 3 := by linarith
  have hid : ((θ - 1) ^ 2 - 8) - (θ - 3) ^ 2 = 4 * (θ - 4) := by ring
  have hlt_sq : (θ - 3) ^ 2 < (θ - 1) ^ 2 - 8 := by linarith
  have hlt : θ - 3 < Real.sqrt ((θ - 1) ^ 2 - 8) := by
    rw [← Real.sqrt_sq hsub.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  rw [pottsUMinus]; linarith

/-- For `θ > 4`, `pottsXMinus θ ∈ (0, 1)`. -/
theorem pottsXMinus_mem_Ioo_of_four_lt {θ : ℝ} (hθ : 4 < θ) : pottsXMinus θ ∈ Set.Ioo 0 1 := by
  obtain ⟨h0, h1⟩ := pottsUMinus_mem_Ioo_of_four_lt hθ
  exact ⟨sq_pos_of_pos h0, by rw [pottsXMinus]; nlinarith⟩

/-- For `1 + 2 √2 < θ < 4`, `pottsUMinus θ ∈ (1, √2)`. -/
theorem pottsUMinus_mem_Ioo_of_lt_four {θ : ℝ} (hθ₁ : 1 + 2 * Real.sqrt 2 < θ) (hθ₂ : θ < 4) :
    pottsUMinus θ ∈ Set.Ioo 1 (Real.sqrt 2) := by
  refine ⟨?_, pottsUMinus_lt_sqrt_two hθ₁⟩
  have hsub : 0 < θ - 3 := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
  have hid : ((θ - 1) ^ 2 - 8) - (θ - 3) ^ 2 = 4 * (θ - 4) := by ring
  have hlt_sq : (θ - 1) ^ 2 - 8 < (θ - 3) ^ 2 := by linarith
  have hlt : Real.sqrt ((θ - 1) ^ 2 - 8) < θ - 3 := by
    rw [← Real.sqrt_sq hsub.le]; exact Real.sqrt_lt_sqrt (pottsDisc_pos hθ₁).le hlt_sq
  rw [pottsUMinus]; linarith

/-- For `1 + 2 √2 < θ < 4`, `pottsXMinus θ ∈ (1, 2)`. -/
theorem pottsXMinus_mem_Ioo_of_lt_four {θ : ℝ} (hθ₁ : 1 + 2 * Real.sqrt 2 < θ) (hθ₂ : θ < 4) :
    pottsXMinus θ ∈ Set.Ioo 1 2 := by
  obtain ⟨h1, _⟩ := pottsUMinus_mem_Ioo_of_lt_four hθ₁ hθ₂
  exact ⟨by rw [pottsXMinus]; nlinarith, pottsXMinus_lt_two hθ₁⟩

/-- For `θ > 1 + 2 √2`, `pottsUMinus θ = 1` iff `θ = 4`. -/
theorem pottsUMinus_eq_one_iff {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsUMinus θ = 1 ↔ θ = 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy θ 4 with hlt | rfl | hgt
    · linarith [(pottsUMinus_mem_Ioo_of_lt_four hθ hlt).1]
    · rfl
    · linarith [(pottsUMinus_mem_Ioo_of_four_lt hgt).2]
  · subst h
    have h1 : (4 - 1 : ℝ) ^ 2 - 8 = 1 := by norm_num
    rw [pottsUMinus, h1, Real.sqrt_one]; norm_num

/-- For `θ > 1 + 2 √2`, `pottsXMinus θ = 1` iff `θ = 4`. -/
theorem pottsXMinus_eq_one_iff {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsXMinus θ = 1 ↔ θ = 4 := by
  rw [pottsXMinus, ← pottsUMinus_eq_one_iff hθ]
  have hum := pottsUMinus_pos hθ
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩

private theorem barycentric_mem_simplexRelInterior {x : ℝ} (hx : 0 < x) (i : Fin 3) :
    (fun j : Fin 3 ↦ (1 + (x - 1) * (if i = j then 1 else 0)) / (x + 2)) ∈
      simplexRelInterior (Fin 3) := by
  have hden : 0 < x + 2 := by linarith
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr ⟨fun j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa using div_pos hx hden
    · simpa [hij] using div_pos zero_lt_one hden
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> field_simp [hden.ne'] <;> ring

/-- `pottsFreeFixed` belongs to `simplexRelInterior (Fin 3)`. -/
theorem pottsFreeFixed_mem_simplexRelInterior : pottsFreeFixed ∈ simplexRelInterior (Fin 3) := by
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  rw [Fin.sum_univ_three, pottsFreeFixed_apply]; norm_num

theorem pottsFreeFixed_mem_simplex : pottsFreeFixed ∈ simplex (Fin 3) :=
  pottsFreeFixed_mem_simplexRelInterior.1

/-- Every `pottsFixedMinus θ i` lies in `simplexRelInterior (Fin 3)` for `θ > 1 + 2 √2`. -/
theorem pottsFixedMinus_mem_simplexRelInterior {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) : pottsFixedMinus θ i ∈ simplexRelInterior (Fin 3) :=
  barycentric_mem_simplexRelInterior (pottsXMinus_pos hθ) i

theorem pottsFixedMinus_mem_simplex {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    pottsFixedMinus θ i ∈ simplex (Fin 3) :=
  (pottsFixedMinus_mem_simplexRelInterior hθ i).1

/-- Every `pottsFixedPlus θ i` lies in `simplexRelInterior (Fin 3)` for `θ > 1 + 2 √2`. -/
theorem pottsFixedPlus_mem_simplexRelInterior {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) : pottsFixedPlus θ i ∈ simplexRelInterior (Fin 3) :=
  barycentric_mem_simplexRelInterior (by linarith [two_lt_pottsXPlus hθ]) i

theorem pottsFixedPlus_mem_simplex {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    pottsFixedPlus θ i ∈ simplex (Fin 3) :=
  (pottsFixedPlus_mem_simplexRelInterior hθ i).1

private theorem transferLinear_barycentric_of_quad {θ u : ℝ} (hu : 0 < u)
    (hquad : u ^ 2 - (θ - 1) * u + 2 = 0) (i j : Fin 3) :
    transferLinear (pottsTransfer θ)
        (fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2)) j =
      if i = j then u + 1 else (u + 1) / u := by
  have hp := (barycentric_mem_simplexRelInterior (sq_pos_of_pos hu) i).1
  have hden : u ^ 2 + 2 ≠ 0 := by positivity
  rw [transferLinear_pottsTransfer_of_mem_simplex θ hp]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp [hden]; linear_combination -u * hquad
  · simp only [hij, ↓reduceIte]; field_simp [hden, hu.ne']; linear_combination -hquad

private theorem homRecursion_barycentric_of_quad {θ u : ℝ} (hu : 0 < u)
    (hquad : u ^ 2 - (θ - 1) * u + 2 = 0) (i : Fin 3) :
    homRecursion (pottsTransfer θ) 2
      (fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2)) =
      fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2) := by
  set p : Fin 3 → ℝ :=
    fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2)
  have htr : ∀ j : Fin 3,
      transferLinear (pottsTransfer θ) p j = if i = j then u + 1 else (u + 1) / u :=
    transferLinear_barycentric_of_quad hu hquad i
  have hsum : ∑ k : Fin 3, (transferLinear (pottsTransfer θ) p k) ^ 2 =
      (u + 1) ^ 2 * (u ^ 2 + 2) / u ^ 2 := by
    simp_rw [htr]; rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> field_simp [hu.ne'] <;> ring
  have hu1 : u + 1 ≠ 0 := by linarith
  have hden : u ^ 2 + 2 ≠ 0 := by positivity
  ext j; rw [homRecursion_apply, hsum, htr]
  by_cases hij : i = j
  · subst hij; simp only [p, ↓reduceIte]; field_simp [hu.ne', hu1, hden]; ring
  · simp only [p, hij, ↓reduceIte]; field_simp [hu.ne', hu1, hden]; ring

/-- `pottsFreeFixed` is a fixed point of `homRecursion (pottsTransfer θ) 2` for `θ > -2`. -/
theorem homRecursion_pottsFreeFixed {θ : ℝ} (hθ : -2 < θ) :
    homRecursion (pottsTransfer θ) 2 pottsFreeFixed = pottsFreeFixed := by
  have hden : θ + 2 ≠ 0 := by linarith
  have h1 : 1 + (θ - 1) * (1 / 3 : ℝ) = (θ + 2) / 3 := by ring
  ext i
  rw [homRecursion_pottsTransfer_apply θ pottsFreeFixed_mem_simplex]
  simp only [pottsFreeFixed_apply, h1, Fin.sum_univ_three]
  field_simp [hden]; ring

/-- Every `pottsFixedMinus θ i` is a fixed point of `homRecursion (pottsTransfer θ) 2` for
`θ > 1 + 2 √2`. -/
theorem homRecursion_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    homRecursion (pottsTransfer θ) 2 (pottsFixedMinus θ i) = pottsFixedMinus θ i :=
  homRecursion_barycentric_of_quad (pottsUMinus_pos hθ) (pottsUMinus_sq_sub hθ) i

/-- Every `pottsFixedPlus θ i` is a fixed point of `homRecursion (pottsTransfer θ) 2` for
`θ > 1 + 2 √2`. -/
theorem homRecursion_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    homRecursion (pottsTransfer θ) 2 (pottsFixedPlus θ i) = pottsFixedPlus θ i :=
  homRecursion_barycentric_of_quad
    ((Real.sqrt_pos.mpr zero_lt_two).trans (sqrt_two_lt_pottsUPlus hθ)) (pottsUPlus_sq_sub hθ) i

/-- Pairwise distinctness of `pottsFixedPlus θ i` (`i : Fin 3`) for `θ > 1 + 2 √2`. -/
theorem pottsFixedPlus_injective {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    Function.Injective (pottsFixedPlus θ) := fun i k hik ↦ by
  by_contra hne
  have hval := congr_fun hik i
  rw [pottsFixedPlus_self, pottsFixedPlus_of_ne θ (Ne.symm hne)] at hval
  have hx := two_lt_pottsXPlus hθ
  have hden : pottsXPlus θ + 2 ≠ 0 := by linarith
  field_simp [hden] at hval; linarith

/-- Pairwise distinctness of `pottsFixedMinus θ i` (`i : Fin 3`) for `θ > 1 + 2 √2` and `θ ≠ 4`. -/
theorem pottsFixedMinus_injective {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (hθ4 : θ ≠ 4) :
    Function.Injective (pottsFixedMinus θ) := fun i k hik ↦ by
  by_contra hne
  have hval := congr_fun hik i
  rw [pottsFixedMinus_self, pottsFixedMinus_of_ne θ (Ne.symm hne)] at hval
  have hx1 : pottsXMinus θ ≠ 1 := mt (pottsXMinus_eq_one_iff hθ).mp hθ4
  have hx0 := pottsXMinus_pos hθ
  have hden : pottsXMinus θ + 2 ≠ 0 := by linarith
  apply hx1; field_simp [hden] at hval; linarith

/-- `pottsFixedPlus θ i` never equals `pottsFreeFixed` for `θ > 1 + 2 √2`. -/
theorem pottsFixedPlus_ne_pottsFreeFixed {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    pottsFixedPlus θ i ≠ pottsFreeFixed := fun h ↦ by
  have hi := congr_fun h i
  rw [pottsFixedPlus_self, pottsFreeFixed_apply] at hi
  have hx := two_lt_pottsXPlus hθ
  have hden : pottsXPlus θ + 2 ≠ 0 := by linarith
  field_simp [hden] at hi; linarith

/-- `pottsFixedMinus θ i` never equals `pottsFreeFixed` for `θ > 1 + 2 √2` and `θ ≠ 4`. -/
theorem pottsFixedMinus_ne_pottsFreeFixed {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (hθ4 : θ ≠ 4)
    (i : Fin 3) : pottsFixedMinus θ i ≠ pottsFreeFixed := fun h ↦ by
  have hi := congr_fun h i
  rw [pottsFixedMinus_self, pottsFreeFixed_apply] at hi
  have hx1 : pottsXMinus θ ≠ 1 := mt (pottsXMinus_eq_one_iff hθ).mp hθ4
  have hx0 := pottsXMinus_pos hθ
  have hden : pottsXMinus θ + 2 ≠ 0 := by linarith
  apply hx1; field_simp [hden] at hi; linarith

/-- `pottsFixedMinus θ i` and `pottsFixedPlus θ k` are always distinct for `θ > 1 + 2 √2`. -/
theorem pottsFixedMinus_ne_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i k : Fin 3) :
    pottsFixedMinus θ i ≠ pottsFixedPlus θ k := fun h ↦ by
  have ⟨m, hmi, hmk⟩ : ∃ m : Fin 3, i ≠ m ∧ k ≠ m := by
    fin_cases i <;> fin_cases k <;> decide
  have hm := congr_fun h m
  rw [pottsFixedMinus_of_ne θ hmi, pottsFixedPlus_of_ne θ hmk] at hm
  have hxm := pottsXMinus_pos hθ
  have hlt : pottsXMinus θ < pottsXPlus θ := (pottsXMinus_lt_two hθ).trans (two_lt_pottsXPlus hθ)
  have hd1 : pottsXMinus θ + 2 ≠ 0 := by linarith
  have hd2 : pottsXPlus θ + 2 ≠ 0 := by linarith
  field_simp [hd1, hd2] at hm; linarith

/-! ### 3. Exhaustive Fixed-Point Classification and Tangent Eigenvalue Analysis -/

/-- Every fixed point of `homRecursion (pottsTransfer θ) 2` on `simplex (Fin 3)` for `1 < θ` lies
in `simplexRelInterior (Fin 3)` and has at least two equal coordinates. -/
theorem exists_coord_eq_of_homRecursion_pottsTransfer_eq {θ : ℝ} (hθ : 1 < θ) {p : Fin 3 → ℝ}
    (hp : p ∈ simplex (Fin 3)) (hfp : homRecursion (pottsTransfer θ) 2 p = p) :
    p ∈ simplexRelInterior (Fin 3) ∧ (p 0 = p 1 ∨ p 0 = p 2 ∨ p 1 = p 2) := by
  have hri := mem_simplexRelInterior_of_homRecursion_eq (pottsTransfer_pos (zero_lt_one.trans hθ))
    hp hfp
  refine ⟨hri, ?_⟩
  by_contra hdist; push Not at hdist; obtain ⟨h01, h02, h12⟩ := hdist
  set Z : ℝ := ∑ k : Fin 3, (1 + (θ - 1) * p k) ^ 2
  have hZpos : 0 < Z := sum_pos (fun k _ ↦ sq_pos_of_pos (by nlinarith [hri.2 k])) univ_nonempty
  set c : ℝ := 1 / Real.sqrt Z
  have hcpos : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr hZpos)
  have hsqrt_eq : ∀ i : Fin 3, Real.sqrt (p i) = c * (1 + (θ - 1) * (Real.sqrt (p i)) ^ 2) := by
    intro i
    have hpi : p i = (1 + (θ - 1) * p i) ^ 2 / Z := by
      have hi := congr_fun hfp i
      rwa [homRecursion_pottsTransfer_apply θ hp, eq_comm] at hi
    have hlin_pos : 0 ≤ 1 + (θ - 1) * p i := by nlinarith [hri.2 i]
    calc Real.sqrt (p i) = Real.sqrt ((1 + (θ - 1) * p i) ^ 2 / Z) := congr_arg Real.sqrt hpi
      _ = Real.sqrt ((1 + (θ - 1) * p i) ^ 2) / Real.sqrt Z := Real.sqrt_div (sq_nonneg _) Z
      _ = c * (1 + (θ - 1) * (Real.sqrt (p i)) ^ 2) := by
            rw [Real.sqrt_sq hlin_pos, Real.sq_sqrt (hri.2 i).le]; ring
  have hpair : ∀ {i k : Fin 3}, p i ≠ p k →
      c * (θ - 1) * (Real.sqrt (p i) + Real.sqrt (p k)) = 1 := fun {i k} hik ↦ by
    have hsne : Real.sqrt (p i) ≠ Real.sqrt (p k) := fun hs ↦ hik <| by
      rw [← Real.sq_sqrt (hri.2 i).le, ← Real.sq_sqrt (hri.2 k).le, hs]
    have hdiff : Real.sqrt (p i) - Real.sqrt (p k) =
        (Real.sqrt (p i) - Real.sqrt (p k)) *
          (c * (θ - 1) * (Real.sqrt (p i) + Real.sqrt (p k))) := by
      calc Real.sqrt (p i) - Real.sqrt (p k)
          = c * (1 + (θ - 1) * (Real.sqrt (p i)) ^ 2) -
              c * (1 + (θ - 1) * (Real.sqrt (p k)) ^ 2) := by rw [← hsqrt_eq i, ← hsqrt_eq k]
        _ = (Real.sqrt (p i) - Real.sqrt (p k)) *
              (c * (θ - 1) * (Real.sqrt (p i) + Real.sqrt (p k))) := by ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr hsne) (by linarith)
  have hcθ : c * (θ - 1) ≠ 0 := mul_ne_zero hcpos.ne' (by linarith)
  have hsum_eq := mul_left_cancel₀ hcθ ((hpair h01).trans (hpair h02).symm)
  have hs12 : Real.sqrt (p 1) = Real.sqrt (p 2) := by linarith
  exact h12 (by rw [← Real.sq_sqrt (hri.2 1).le, ← Real.sq_sqrt (hri.2 2).le, hs12])

/-- Cubic factorization `(u - 1) (u^2 - (θ - 1) u + 2) = u^3 - θ u^2 + (θ + 1) u - 2`. -/
theorem pottsCubic_factor (θ u : ℝ) :
    (u - 1) * (u ^ 2 - (θ - 1) * u + 2) = u ^ 3 - θ * u ^ 2 + (θ + 1) * u - 2 := by ring

private theorem fin3_exhaust {i j₁ j₂ : Fin 3} (hij₁ : i ≠ j₁) (hij₂ : i ≠ j₂) (hj₁₂ : j₁ ≠ j₂) :
    (∀ m : Fin 3, m = i ∨ m = j₁ ∨ m = j₂) ∧
      ∀ f : Fin 3 → ℝ, ∑ m : Fin 3, f m = f i + f j₁ + f j₂ := by
  refine ⟨by revert i j₁ j₂ hij₁ hij₂ hj₁₂; decide, fun f ↦ ?_⟩
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> ring

/-- Complete exhaustive classification of fixed points of `homRecursion (pottsTransfer θ) 2` on
`simplex (Fin 3)` for `θ > 1 + 2 √2`: the fixed points are precisely `pottsFreeFixed`,
`pottsFixedMinus θ i`, and `pottsFixedPlus θ i` (`i : Fin 3`). -/
theorem mem_simplex_and_homRecursion_pottsTransfer_eq_iff {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    {p : Fin 3 → ℝ} :
    (p ∈ simplex (Fin 3) ∧ homRecursion (pottsTransfer θ) 2 p = p) ↔
      p = pottsFreeFixed ∨ (∃ i : Fin 3, p = pottsFixedMinus θ i) ∨
        ∃ i : Fin 3, p = pottsFixedPlus θ i := by
  have hθ1 : 1 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
  refine ⟨fun ⟨hp, hfp⟩ ↦ ?_, ?_⟩
  · obtain ⟨hri, heq⟩ := exists_coord_eq_of_homRecursion_pottsTransfer_eq hθ1 hp hfp
    have ⟨i, j₁, j₂, hij₁, hij₂, hj₁₂, hpj⟩ :
        ∃ i j₁ j₂ : Fin 3, i ≠ j₁ ∧ i ≠ j₂ ∧ j₁ ≠ j₂ ∧ p j₁ = p j₂ := by
      rcases heq with h01 | h02 | h12
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h01⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12⟩
    obtain ⟨hm_cases, hsum_fin⟩ := fin3_exhaust hij₁ hij₂ hj₁₂
    have hsum3 : p i + p j₁ + p j₂ = 1 := by
      have hs := sum_eq_one_of_mem_simplex hp; rwa [hsum_fin p] at hs
    set q : ℝ := p j₁
    have hqpos : 0 < q := hri.2 j₁
    set u : ℝ := Real.sqrt (p i / q)
    have hupos : 0 < u := Real.sqrt_pos.mpr (div_pos (hri.2 i) hqpos)
    have hpi_eq : p i = u ^ 2 * q := by
      rw [Real.sq_sqrt (div_pos (hri.2 i) hqpos).le, div_mul_cancel₀ _ hqpos.ne']
    have hq_eq : q = 1 / (u ^ 2 + 2) :=
      eq_div_of_mul_eq (by positivity) (by linarith [hpj])
    have hp_form : ∀ m : Fin 3,
        p m = (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2) := fun m ↦ by
      rcases hm_cases m with rfl | rfl | rfl
      · simp [hpi_eq, hq_eq]; ring
      · simp [hij₁, q, hq_eq]
      · simp [hij₂, ← hpj, q, hq_eq]
    set Z : ℝ := ∑ k : Fin 3, (1 + (θ - 1) * p k) ^ 2
    have hZpos : 0 < Z := sum_pos (fun k _ ↦ sq_pos_of_pos (by nlinarith [hri.2 k])) univ_nonempty
    have hfp_i : p i * Z = (1 + (θ - 1) * p i) ^ 2 := by
      have hi := congr_fun hfp i
      rw [homRecursion_pottsTransfer_apply θ hp] at hi
      exact ((div_eq_iff hZpos.ne').mp hi).symm
    have hfp_j : q * Z = (1 + (θ - 1) * q) ^ 2 := by
      have hj := congr_fun hfp j₁
      rw [homRecursion_pottsTransfer_apply θ hp] at hj
      exact ((div_eq_iff hZpos.ne').mp hj).symm
    have hsq_eq : (u * (1 + (θ - 1) * q)) ^ 2 = (1 + (θ - 1) * p i) ^ 2 := by
      calc (u * (1 + (θ - 1) * q)) ^ 2 = (u ^ 2 * q) * Z := by rw [mul_pow, ← hfp_j]; ring
        _ = (1 + (θ - 1) * p i) ^ 2 := by rw [← hpi_eq, hfp_i]
    have hlin_eq : u * (1 + (θ - 1) * q) = 1 + (θ - 1) * p i := by
      have hpos_sum : u * (1 + (θ - 1) * q) + (1 + (θ - 1) * p i) ≠ 0 :=
        (add_pos (mul_pos hupos (by nlinarith)) (by nlinarith [hri.2 i])).ne'
      have hprod : (u * (1 + (θ - 1) * q) - (1 + (θ - 1) * p i)) *
          (u * (1 + (θ - 1) * q) + (1 + (θ - 1) * p i)) = 0 := by linear_combination hsq_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos_sum)
    have hcub : u ^ 3 - θ * u ^ 2 + (θ + 1) * u - 2 = 0 := by
      rw [hpi_eq, hq_eq] at hlin_eq
      have hden : u ^ 2 + 2 ≠ 0 := by positivity
      field_simp [hden] at hlin_eq; linarith
    have hfac : (u - 1) * (u ^ 2 - (θ - 1) * u + 2) = 0 := by rw [pottsCubic_factor, hcub]
    rcases mul_eq_zero.mp hfac with hu1 | hquad
    · left
      have hu : u = 1 := sub_eq_zero.mp hu1
      ext m; rw [hp_form m, hu]; norm_num
    · have hvieta : (u - pottsUMinus θ) * (u - pottsUPlus θ) = 0 := by
        calc (u - pottsUMinus θ) * (u - pottsUPlus θ)
            = u ^ 2 - (pottsUMinus θ + pottsUPlus θ) * u + pottsUMinus θ * pottsUPlus θ := by ring
          _ = 0 := by rw [pottsUMinus_add_pottsUPlus, pottsUMinus_mul_pottsUPlus hθ, hquad]
      rcases mul_eq_zero.mp hvieta with hum | hup
      · right; left; refine ⟨i, ?_⟩
        have hu : u = pottsUMinus θ := sub_eq_zero.mp hum
        ext m; simp [hp_form m, pottsFixedMinus, pottsXMinus, hu]
      · right; right; refine ⟨i, ?_⟩
        have hu : u = pottsUPlus θ := sub_eq_zero.mp hup
        ext m; simp [hp_form m, pottsFixedPlus, pottsXPlus, hu]
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨pottsFreeFixed_mem_simplex, homRecursion_pottsFreeFixed (by linarith)⟩
    · exact ⟨pottsFixedMinus_mem_simplex hθ i, homRecursion_pottsFixedMinus hθ i⟩
    · exact ⟨pottsFixedPlus_mem_simplex hθ i, homRecursion_pottsFixedPlus hθ i⟩

/-- First tangent basis vector `v^{(1)}(i)` on `simplexTangent (Fin 3)`, swapping the two spins
distinct from `i` (at `i = 0`, `(0, 1, -1)`). -/
def pottsTangentSwap (i j : Fin 3) : ℝ :=
  if j = i + 1 then 1 else if j = i + 2 then -1 else 0
theorem pottsTangentSwap_def (i j : Fin 3) :
    pottsTangentSwap i j = if j = i + 1 then 1 else if j = i + 2 then -1 else 0 := rfl

/-- Second tangent basis vector `v^{(2)}(i)` on `simplexTangent (Fin 3)`, contrasting spin `i`
against the other two spins (at `i = 0`, `(2, -1, -1)`). -/
def pottsTangentContrast (i j : Fin 3) : ℝ := if j = i then 2 else -1
theorem pottsTangentContrast_def (i j : Fin 3) :
    pottsTangentContrast i j = if j = i then 2 else -1 := rfl

/-- First tangent eigenvalue `λ₁(u) = 2 / (u + 1)` at a symmetry-breaking fixed point. -/
noncomputable def pottsEig1 (u : ℝ) : ℝ := 2 / (u + 1)
theorem pottsEig1_def (u : ℝ) : pottsEig1 u = 2 / (u + 1) := rfl

/-- Second tangent eigenvalue `λ₂(u) = 2 u (u + 2) / ((u + 1) (u^2 + 2))` at a symmetry-breaking
fixed point. -/
noncomputable def pottsEig2 (u : ℝ) : ℝ := 2 * u * (u + 2) / ((u + 1) * (u ^ 2 + 2))
theorem pottsEig2_def (u : ℝ) : pottsEig2 u = 2 * u * (u + 2) / ((u + 1) * (u ^ 2 + 2)) := rfl

/-- Repeated tangent eigenvalue `λ_free(θ) = 2 (θ - 1) / (θ + 2)` at `pottsFreeFixed`. -/
noncomputable def pottsFreeEig (θ : ℝ) : ℝ := 2 * (θ - 1) / (θ + 2)
theorem pottsFreeEig_def (θ : ℝ) : pottsFreeEig θ = 2 * (θ - 1) / (θ + 2) := rfl

theorem pottsTangentSwap_mem_simplexTangent (i : Fin 3) :
    pottsTangentSwap i ∈ simplexTangent (Fin 3) := by
  rw [mem_simplexTangent_iff, Fin.sum_univ_three]
  fin_cases i <;> simp [pottsTangentSwap]

theorem pottsTangentContrast_mem_simplexTangent (i : Fin 3) :
    pottsTangentContrast i ∈ simplexTangent (Fin 3) := by
  rw [mem_simplexTangent_iff, Fin.sum_univ_three]
  fin_cases i <;> simp [pottsTangentContrast] <;> norm_num

theorem pottsTangentSwap_ne_zero (i : Fin 3) : pottsTangentSwap i ≠ 0 := fun h ↦ by
  have hi := congr_fun h (i + 1); simp [pottsTangentSwap] at hi

theorem pottsTangentContrast_ne_zero (i : Fin 3) : pottsTangentContrast i ≠ 0 := fun h ↦ by
  have hi := congr_fun h i; simp [pottsTangentContrast] at hi

/-- Decomposition of every `v ∈ simplexTangent (Fin 3)` in the basis
`{pottsTangentSwap i, pottsTangentContrast i}`. -/
theorem eq_smul_pottsTangentSwap_add_contrast {v : Fin 3 → ℝ} (hv : v ∈ simplexTangent (Fin 3))
    (i : Fin 3) :
    v = ((v (i + 1) - v (i + 2)) / 2) • pottsTangentSwap i +
      (v i / 2) • pottsTangentContrast i := by
  have hsum : v 0 + v 1 + v 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using mem_simplexTangent_iff.mp hv
  ext j
  fin_cases i <;> fin_cases j <;> simp [pottsTangentSwap, pottsTangentContrast] <;> linarith

/-- `{pottsTangentSwap i, pottsTangentContrast i}` spans `simplexTangent (Fin 3)`. -/
theorem span_pottsTangentSwap_contrast (i : Fin 3) :
    Submodule.span ℝ {pottsTangentSwap i, pottsTangentContrast i} = simplexTangent (Fin 3) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro w (rfl | rfl)
    · exact pottsTangentSwap_mem_simplexTangent i
    · exact pottsTangentContrast_mem_simplexTangent i
  · rw [eq_smul_pottsTangentSwap_add_contrast hv i]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Linear independence of `pottsTangentSwap i` and `pottsTangentContrast i`. -/
theorem smul_pottsTangentSwap_add_contrast_eq_zero_iff (i : Fin 3) (c₁ c₂ : ℝ) :
    c₁ • pottsTangentSwap i + c₂ • pottsTangentContrast i = 0 ↔ c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc₁, hc₂⟩ ↦ by simp [hc₁, hc₂]⟩
  have h0 := congr_fun h i
  have h1 := congr_fun h (i + 1)
  fin_cases i <;> simp [pottsTangentSwap, pottsTangentContrast] at h0 h1 <;> constructor <;>
    linarith

/-- Differentiability of `homRecursion Q 2` on `Fin 3 → ℝ` whenever the normalizing denominator
`∑ k, (transferLinear Q l k)^2` is nonzero, together with the explicit Fréchet derivative. -/
theorem hasFDerivAt_homRecursion_two (Q : Fin 3 → Fin 3 → ℝ) {l : Fin 3 → ℝ}
    (hZ : ∑ k : Fin 3, (transferLinear Q l k) ^ 2 ≠ 0) :
    DifferentiableAt ℝ (homRecursion Q 2) l ∧ ∀ (v : Fin 3 → ℝ) (i : Fin 3),
      fderiv ℝ (homRecursion Q 2) l v i =
        ((2 * transferLinear Q l i * transferLinear Q v i) *
          (∑ k : Fin 3, (transferLinear Q l k) ^ 2) -
          (transferLinear Q l i) ^ 2 *
            ∑ k : Fin 3, 2 * transferLinear Q l k * transferLinear Q v k) /
          (∑ k : Fin 3, (transferLinear Q l k) ^ 2) ^ 2 := by
  let L : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    fun k ↦ ∑ j : Fin 3, Q k j • ContinuousLinearMap.proj j
  have hL_apply : ∀ k v, L k v = transferLinear Q v k := fun k v ↦ by
    simp [L, transferLinear_apply]
  have hL_deriv : ∀ k, HasFDerivAt (fun v ↦ transferLinear Q v k) (L k) l := fun k ↦
    ((L k).hasFDerivAt (x := l)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (hL_apply k v).symm)
  have hsq_deriv : ∀ k, HasFDerivAt (fun v ↦ (transferLinear Q v k) ^ 2)
      (transferLinear Q l k • L k + transferLinear Q l k • L k) l := fun k ↦
    ((hL_deriv k).mul (hL_deriv k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ sq (transferLinear Q v k))
  let Z' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin 3, (transferLinear Q l k • L k + transferLinear Q l k • L k)
  have hZ_deriv : HasFDerivAt (fun v ↦ ∑ k : Fin 3, (transferLinear Q v k) ^ 2) Z' l :=
    (HasFDerivAt.sum (u := univ) fun k _ ↦ hsq_deriv k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦
        (Finset.sum_apply v univ fun k w ↦ (transferLinear Q w k) ^ 2).symm)
  have hZinv_deriv : HasFDerivAt (fun v ↦ (∑ k : Fin 3, (transferLinear Q v k) ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-((∑ k : Fin 3, (transferLinear Q l k) ^ 2) ^ 2)⁻¹)).comp Z') l :=
    (hasFDerivAt_inv hZ).comp l hZ_deriv
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun v ↦ homRecursion Q 2 v i)
      ((transferLinear Q l i) ^ 2 •
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (-((∑ k : Fin 3, (transferLinear Q l k) ^ 2) ^ 2)⁻¹)).comp Z') +
        (∑ k : Fin 3, (transferLinear Q l k) ^ 2)⁻¹ •
          (transferLinear Q l i • L i + transferLinear Q l i • L i)) l := fun i ↦
    ((hsq_deriv i).mul hZinv_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ div_eq_mul_inv _ _)
  have hpi := hasFDerivAt_pi.mpr hcoord
  refine ⟨hpi.differentiableAt, fun v i ↦ ?_⟩
  rw [hpi.fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Z', sum_apply, hL_apply, smul_eq_mul]
  have hsum_two : (∑ k : Fin 3, (transferLinear Q l k * transferLinear Q v k +
      transferLinear Q l k * transferLinear Q v k)) =
      ∑ k : Fin 3, 2 * transferLinear Q l k * transferLinear Q v k :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hsum_two]; field_simp [hZ]; ring

/-- Differentiability of `homRecursion (pottsTransfer θ) 2` at every point of `simplex (Fin 3)` for
`0 < θ`. -/
theorem differentiableAt_homRecursion_pottsTransfer {θ : ℝ} (hθ : 0 < θ) {l : Fin 3 → ℝ}
    (hl : l ∈ simplex (Fin 3)) : DifferentiableAt ℝ (homRecursion (pottsTransfer θ) 2) l :=
  (hasFDerivAt_homRecursion_two (pottsTransfer θ)
    (sum_transferLinear_pow_pos (pottsTransfer_pos hθ) 2 hl).ne').1

private theorem fderiv_barycentric_swap {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u)
    (hquad : u ^ 2 - (θ - 1) * u + 2 = 0) (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2)
      (fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2))
      (pottsTangentSwap i) = pottsEig1 u • pottsTangentSwap i := by
  set l : Fin 3 → ℝ :=
    fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2)
  have hl : l ∈ simplex (Fin 3) := (barycentric_mem_simplexRelInterior (sq_pos_of_pos hu) i).1
  have hdf := (hasFDerivAt_homRecursion_two (pottsTransfer θ)
    (sum_transferLinear_pow_pos (pottsTransfer_pos hθ) 2 hl).ne').2
  have htr : ∀ j : Fin 3,
      transferLinear (pottsTransfer θ) l j = if i = j then u + 1 else (u + 1) / u :=
    transferLinear_barycentric_of_quad hu hquad i
  have hZeq : ∑ k : Fin 3, (transferLinear (pottsTransfer θ) l k) ^ 2 =
      (u + 1) ^ 2 * (u ^ 2 + 2) / u ^ 2 := by
    simp_rw [htr]; rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> field_simp [hu.ne'] <;> ring
  have htr_v :=
    transferLinear_pottsTransfer_of_mem_simplexTangent θ (pottsTangentSwap_mem_simplexTangent i)
  have hθ_eq : θ - 1 = (u ^ 2 + 2) / u := by field_simp [hu.ne']; linear_combination -hquad
  have hu1 : u + 1 ≠ 0 := by linarith
  have hden : u ^ 2 + 2 ≠ 0 := by positivity
  ext j
  rw [hdf (pottsTangentSwap i) j, Pi.smul_apply, smul_eq_mul, pottsEig1, hZeq]
  simp_rw [htr_v, htr, hθ_eq]
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [pottsTangentSwap] <;>
    field_simp [hu.ne', hu1, hden]

private theorem fderiv_barycentric_contrast {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u)
    (hquad : u ^ 2 - (θ - 1) * u + 2 = 0) (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2)
      (fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2))
      (pottsTangentContrast i) = pottsEig2 u • pottsTangentContrast i := by
  set l : Fin 3 → ℝ :=
    fun m : Fin 3 ↦ (1 + (u ^ 2 - 1) * (if i = m then 1 else 0)) / (u ^ 2 + 2)
  have hl : l ∈ simplex (Fin 3) := (barycentric_mem_simplexRelInterior (sq_pos_of_pos hu) i).1
  have hdf := (hasFDerivAt_homRecursion_two (pottsTransfer θ)
    (sum_transferLinear_pow_pos (pottsTransfer_pos hθ) 2 hl).ne').2
  have htr : ∀ j : Fin 3,
      transferLinear (pottsTransfer θ) l j = if i = j then u + 1 else (u + 1) / u :=
    transferLinear_barycentric_of_quad hu hquad i
  have hZeq : ∑ k : Fin 3, (transferLinear (pottsTransfer θ) l k) ^ 2 =
      (u + 1) ^ 2 * (u ^ 2 + 2) / u ^ 2 := by
    simp_rw [htr]; rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> field_simp [hu.ne'] <;> ring
  have htr_v := transferLinear_pottsTransfer_of_mem_simplexTangent θ
    (pottsTangentContrast_mem_simplexTangent i)
  have hθ_eq : θ - 1 = (u ^ 2 + 2) / u := by field_simp [hu.ne']; linear_combination -hquad
  have hu1 : u + 1 ≠ 0 := by linarith
  have hden : u ^ 2 + 2 ≠ 0 := by positivity
  ext j
  rw [hdf (pottsTangentContrast i) j, Pi.smul_apply, smul_eq_mul, pottsEig2, hZeq]
  simp_rw [htr_v, htr, hθ_eq]
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [pottsTangentContrast] <;>
    field_simp [hu.ne', hu1, hden] <;> ring

/-- Eigenvector identity `Df(l_+^{(i)}) v^{(1)}(i) = λ₁(u_+) v^{(1)}(i)`. -/
theorem fderiv_homRecursion_pottsFixedPlus_swap {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedPlus θ i) (pottsTangentSwap i) =
      pottsEig1 (pottsUPlus θ) • pottsTangentSwap i :=
  fderiv_barycentric_swap (by linarith [three_lt_one_add_two_mul_sqrt_two.1])
    ((Real.sqrt_pos.mpr zero_lt_two).trans (sqrt_two_lt_pottsUPlus hθ)) (pottsUPlus_sq_sub hθ) i

/-- Eigenvector identity `Df(l_+^{(i)}) v^{(2)}(i) = λ₂(u_+) v^{(2)}(i)`. -/
theorem fderiv_homRecursion_pottsFixedPlus_contrast {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedPlus θ i) (pottsTangentContrast i) =
      pottsEig2 (pottsUPlus θ) • pottsTangentContrast i :=
  fderiv_barycentric_contrast (by linarith [three_lt_one_add_two_mul_sqrt_two.1])
    ((Real.sqrt_pos.mpr zero_lt_two).trans (sqrt_two_lt_pottsUPlus hθ)) (pottsUPlus_sq_sub hθ) i

/-- Eigenvector identity `Df(l_-^{(i)}) v^{(1)}(i) = λ₁(u_-) v^{(1)}(i)`. -/
theorem fderiv_homRecursion_pottsFixedMinus_swap {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedMinus θ i) (pottsTangentSwap i) =
      pottsEig1 (pottsUMinus θ) • pottsTangentSwap i :=
  fderiv_barycentric_swap (by linarith [three_lt_one_add_two_mul_sqrt_two.1])
    (pottsUMinus_pos hθ) (pottsUMinus_sq_sub hθ) i

/-- Eigenvector identity `Df(l_-^{(i)}) v^{(2)}(i) = λ₂(u_-) v^{(2)}(i)`. -/
theorem fderiv_homRecursion_pottsFixedMinus_contrast {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedMinus θ i) (pottsTangentContrast i) =
      pottsEig2 (pottsUMinus θ) • pottsTangentContrast i :=
  fderiv_barycentric_contrast (by linarith [three_lt_one_add_two_mul_sqrt_two.1])
    (pottsUMinus_pos hθ) (pottsUMinus_sq_sub hθ) i

/-- Action of `Df(l)` on any tangent vector `v ∈ simplexTangent (Fin 3)` at `l_+^{(i)}`. -/
theorem fderiv_homRecursion_pottsFixedPlus_of_mem_simplexTangent {θ : ℝ}
    (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) {v : Fin 3 → ℝ} (hv : v ∈ simplexTangent (Fin 3)) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedPlus θ i) v =
      (((v (i + 1) - v (i + 2)) / 2) * pottsEig1 (pottsUPlus θ)) • pottsTangentSwap i +
        ((v i / 2) * pottsEig2 (pottsUPlus θ)) • pottsTangentContrast i := by
  conv_lhs => rw [eq_smul_pottsTangentSwap_add_contrast hv i]
  rw [map_add, map_smul, map_smul, fderiv_homRecursion_pottsFixedPlus_swap hθ i,
    fderiv_homRecursion_pottsFixedPlus_contrast hθ i, smul_smul, smul_smul]

/-- Action of `Df(l)` on any tangent vector `v ∈ simplexTangent (Fin 3)` at `l_-^{(i)}`. -/
theorem fderiv_homRecursion_pottsFixedMinus_of_mem_simplexTangent {θ : ℝ}
    (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) {v : Fin 3 → ℝ} (hv : v ∈ simplexTangent (Fin 3)) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedMinus θ i) v =
      (((v (i + 1) - v (i + 2)) / 2) * pottsEig1 (pottsUMinus θ)) • pottsTangentSwap i +
        ((v i / 2) * pottsEig2 (pottsUMinus θ)) • pottsTangentContrast i := by
  conv_lhs => rw [eq_smul_pottsTangentSwap_add_contrast hv i]
  rw [map_add, map_smul, map_smul, fderiv_homRecursion_pottsFixedMinus_swap hθ i,
    fderiv_homRecursion_pottsFixedMinus_contrast hθ i, smul_smul, smul_smul]

/-- At `pottsFreeFixed`, `Df(l_free) v = (2 (θ - 1) / (θ + 2)) • v` for all
`v ∈ simplexTangent (Fin 3)` and `θ > 0`. -/
theorem fderiv_homRecursion_pottsFreeFixed {θ : ℝ} (hθ : 0 < θ) {v : Fin 3 → ℝ}
    (hv : v ∈ simplexTangent (Fin 3)) :
    fderiv ℝ (homRecursion (pottsTransfer θ) 2) pottsFreeFixed v = pottsFreeEig θ • v := by
  have hdf := (hasFDerivAt_homRecursion_two (pottsTransfer θ)
    (sum_transferLinear_pow_pos (pottsTransfer_pos hθ) 2 pottsFreeFixed_mem_simplex).ne').2
  have htr : ∀ k : Fin 3, transferLinear (pottsTransfer θ) pottsFreeFixed k = (θ + 2) / 3 := by
    intro k
    rw [transferLinear_pottsTransfer_of_mem_simplex θ pottsFreeFixed_mem_simplex,
      pottsFreeFixed_apply]; ring
  have htr_v := transferLinear_pottsTransfer_of_mem_simplexTangent θ hv
  have hsum_v : v 0 + v 1 + v 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using mem_simplexTangent_iff.mp hv
  have hv2 : v 2 = -v 0 - v 1 := by linarith
  have hden : θ + 2 ≠ 0 := by linarith
  ext i
  rw [hdf v i, Pi.smul_apply, smul_eq_mul, pottsFreeEig]
  simp_rw [htr, htr_v, Fin.sum_univ_three]
  fin_cases i <;> (simp only; rw [hv2]; field_simp [hden]; ring)

private theorem pottsEig2_denom_sub_numer (u : ℝ) :
    (u + 1) * (u ^ 2 + 2) - 2 * u * (u + 2) = (u - 1) * (u ^ 2 - 2) := by ring

/-- At `u = pottsUPlus θ`, both tangent eigenvalues `λ₁(u_+)` and `λ₂(u_+)` lie in `(0, 1)` for all
`θ > 1 + 2 √2`. -/
theorem pottsEig1_pottsUPlus_mem_Ioo {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsEig1 (pottsUPlus θ) ∈ Set.Ioo 0 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hu : 1 < pottsUPlus θ := h1.trans (sqrt_two_lt_pottsUPlus hθ)
  rw [Set.mem_Ioo, pottsEig1]
  exact ⟨div_pos zero_lt_two (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem pottsEig2_pottsUPlus_mem_Ioo {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    pottsEig2 (pottsUPlus θ) ∈ Set.Ioo 0 1 := by
  set u := pottsUPlus θ
  have hsqrt2 : Real.sqrt 2 < u := sqrt_two_lt_pottsUPlus hθ
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hu1 : 1 < u := h1.trans hsqrt2
  have hu_sq : 2 < u ^ 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hden : 0 < (u + 1) * (u ^ 2 + 2) := by positivity
  have hdiff : 0 < (u + 1) * (u ^ 2 + 2) - 2 * u * (u + 2) := by
    rw [pottsEig2_denom_sub_numer]; exact mul_pos (by linarith) (by linarith)
  rw [Set.mem_Ioo, pottsEig2]
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `θ > 4`, at `u = pottsUMinus θ` one has `1 < λ₁(u_-)` and `λ₂(u_-) ∈ (0, 1)`. -/
theorem pottsEig_pottsUMinus_of_four_lt {θ : ℝ} (hθ : 4 < θ) :
    1 < pottsEig1 (pottsUMinus θ) ∧ pottsEig2 (pottsUMinus θ) ∈ Set.Ioo 0 1 := by
  obtain ⟨hu0, hu1⟩ := pottsUMinus_mem_Ioo_of_four_lt hθ
  set u := pottsUMinus θ
  have hden : 0 < (u + 1) * (u ^ 2 + 2) := by positivity
  have hdiff : 0 < (u + 1) * (u ^ 2 + 2) - 2 * u * (u + 2) := by
    rw [pottsEig2_denom_sub_numer]; exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  refine ⟨by rw [pottsEig1, one_lt_div (by linarith)]; linarith, ?_⟩
  rw [Set.mem_Ioo, pottsEig2]
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `1 + 2 √2 < θ < 4`, at `u = pottsUMinus θ` one has `λ₁(u_-) ∈ (0, 1)` and `1 < λ₂(u_-)`. -/
theorem pottsEig_pottsUMinus_of_lt_four {θ : ℝ} (hθ₁ : 1 + 2 * Real.sqrt 2 < θ) (hθ₂ : θ < 4) :
    pottsEig1 (pottsUMinus θ) ∈ Set.Ioo 0 1 ∧ 1 < pottsEig2 (pottsUMinus θ) := by
  obtain ⟨hu1, hu2⟩ := pottsUMinus_mem_Ioo_of_lt_four hθ₁ hθ₂
  set u := pottsUMinus θ
  have hu_sq : u ^ 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  have hden : 0 < (u + 1) * (u ^ 2 + 2) := by positivity
  have hdiff : (u + 1) * (u ^ 2 + 2) - 2 * u * (u + 2) < 0 := by
    rw [pottsEig2_denom_sub_numer]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨?_, by rw [pottsEig2, one_lt_div hden]; linarith⟩
  rw [Set.mem_Ioo, pottsEig1]
  exact ⟨div_pos zero_lt_two (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- At `pottsFreeFixed`, `pottsFreeEig θ > 1` for `θ > 4` and `pottsFreeEig θ ∈ (0, 1)` for
`1 < θ < 4`. -/
theorem one_lt_pottsFreeEig_of_four_lt {θ : ℝ} (hθ : 4 < θ) : 1 < pottsFreeEig θ := by
  rw [pottsFreeEig, one_lt_div (by linarith)]; linarith

theorem pottsFreeEig_mem_Ioo_of_lt_four {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 4) :
    pottsFreeEig θ ∈ Set.Ioo 0 1 := by
  rw [Set.mem_Ioo, pottsFreeEig]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Predicate characterizing an `f`-saddle of `homRecursion (pottsTransfer θ) 2` on
`simplex (Fin 3)`: a fixed point whose tangent differential on `simplexTangent (Fin 3)` admits a
spanning pair of eigenvectors with one unstable (`1 < |μ₁|`) and one stable (`|μ₂| < 1`)
eigenvalue. -/
def IsPottsFSaddle (θ : ℝ) (l : Fin 3 → ℝ) : Prop :=
  l ∈ simplex (Fin 3) ∧ homRecursion (pottsTransfer θ) 2 l = l ∧
    ∃ v₁ v₂ : Fin 3 → ℝ, ∃ μ₁ μ₂ : ℝ,
      v₁ ∈ simplexTangent (Fin 3) ∧ v₂ ∈ simplexTangent (Fin 3) ∧
      Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3) ∧
      fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₁ = μ₁ • v₁ ∧
      fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₂ = μ₂ • v₂ ∧
      1 < |μ₁| ∧ |μ₂| < 1

@[simp] theorem isPottsFSaddle_iff {θ : ℝ} {l : Fin 3 → ℝ} :
    IsPottsFSaddle θ l ↔
      l ∈ simplex (Fin 3) ∧ homRecursion (pottsTransfer θ) 2 l = l ∧
        ∃ v₁ v₂ : Fin 3 → ℝ, ∃ μ₁ μ₂ : ℝ,
          v₁ ∈ simplexTangent (Fin 3) ∧ v₂ ∈ simplexTangent (Fin 3) ∧
          Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3) ∧
          fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₁ = μ₁ • v₁ ∧
          fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₂ = μ₂ • v₂ ∧
          1 < |μ₁| ∧ |μ₂| < 1 := Iff.rfl

/-- Predicate characterizing an `f`-stable fixed point of `homRecursion (pottsTransfer θ) 2` on
`simplex (Fin 3)`: a fixed point whose tangent differential on `simplexTangent (Fin 3)` admits a
spanning pair of eigenvectors with both eigenvalues strictly inside `(-1, 1)`. -/
def IsPottsFStable (θ : ℝ) (l : Fin 3 → ℝ) : Prop :=
  l ∈ simplex (Fin 3) ∧ homRecursion (pottsTransfer θ) 2 l = l ∧
    ∃ v₁ v₂ : Fin 3 → ℝ, ∃ μ₁ μ₂ : ℝ,
      v₁ ∈ simplexTangent (Fin 3) ∧ v₂ ∈ simplexTangent (Fin 3) ∧
      Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3) ∧
      fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₁ = μ₁ • v₁ ∧
      fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₂ = μ₂ • v₂ ∧
      |μ₁| < 1 ∧ |μ₂| < 1

@[simp] theorem isPottsFStable_iff {θ : ℝ} {l : Fin 3 → ℝ} :
    IsPottsFStable θ l ↔
      l ∈ simplex (Fin 3) ∧ homRecursion (pottsTransfer θ) 2 l = l ∧
        ∃ v₁ v₂ : Fin 3 → ℝ, ∃ μ₁ μ₂ : ℝ,
          v₁ ∈ simplexTangent (Fin 3) ∧ v₂ ∈ simplexTangent (Fin 3) ∧
          Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3) ∧
          fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₁ = μ₁ • v₁ ∧
          fderiv ℝ (homRecursion (pottsTransfer θ) 2) l v₂ = μ₂ • v₂ ∧
          |μ₁| < 1 ∧ |μ₂| < 1 := Iff.rfl

private theorem not_simplexTangent_le_span_singleton (w : Fin 3 → ℝ) :
    ¬ simplexTangent (Fin 3) ≤ Submodule.span ℝ {w} := fun hle ↦ by
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp
    (hle (pottsTangentSwap_mem_simplexTangent 0))
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp
    (hle (pottsTangentContrast_mem_simplexTangent 0))
  have hk₂_ne : k₂ ≠ 0 := fun h0 ↦ pottsTangentContrast_ne_zero 0
    (by rw [← hk₂, h0, zero_smul])
  have hlin : (1 : ℝ) • pottsTangentSwap 0 + (-k₁ / k₂) • pottsTangentContrast 0 = 0 := by
    rw [← hk₁, ← hk₂]; ext j; simp [Pi.smul_apply]; field_simp [hk₂_ne]; ring
  exact one_ne_zero ((smul_pottsTangentSwap_add_contrast_eq_zero_iff 0 1 (-k₁ / k₂)).mp hlin).1

private theorem ne_zero_of_span_eq_simplexTangent {v₁ v₂ : Fin 3 → ℝ}
    (hspan : Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3)) : v₁ ≠ 0 ∧ v₂ ≠ 0 := by
  refine ⟨fun h1 ↦ not_simplexTangent_le_span_singleton v₂ ?_,
    fun h2 ↦ not_simplexTangent_le_span_singleton v₁ ?_⟩
  · rw [← hspan, h1, Submodule.span_le]
    rintro x (rfl | rfl) <;> simp [Submodule.mem_span_singleton_self]
  · rw [← hspan, h2, Submodule.span_le]
    rintro x (rfl | rfl) <;> simp [Submodule.mem_span_singleton_self]

private theorem eigval_mem_pair_of_span {T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    {v₁ v₂ w : Fin 3 → ℝ} {μ₁ μ₂ μ : ℝ}
    (hspan : Submodule.span ℝ {v₁, v₂} = simplexTangent (Fin 3))
    (hT₁ : T v₁ = μ₁ • v₁) (hT₂ : T v₂ = μ₂ • v₂)
    (hw : w ∈ simplexTangent (Fin 3)) (hw0 : w ≠ 0) (hTw : T w = μ • w) : μ = μ₁ ∨ μ = μ₂ := by
  have hmem : w ∈ Submodule.span ℝ {v₁, v₂} := hspan ▸ hw
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hmem
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (by simp [h.1, h.2])
  have heq : (a * (μ₁ - μ)) • v₁ + (b * (μ₂ - μ)) • v₂ = 0 := by
    have hlhs : T (a • v₁ + b • v₂) = (a * μ₁) • v₁ + (b * μ₂) • v₂ := by
      rw [map_add, map_smul, map_smul, hT₁, hT₂, smul_smul, smul_smul]
    have hrhs : μ • (a • v₁ + b • v₂) = (a * μ) • v₁ + (b * μ) • v₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_comm μ a, mul_comm μ b]
    have hsub := sub_eq_zero.mpr hTw
    rw [hlhs, hrhs] at hsub
    ext j; have hj := congr_fun hsub j; simp at hj ⊢; linarith
  by_contra hne; push Not at hne
  rcases hab with ha | hb
  · have hμ : μ₁ - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne.1)
    refine not_simplexTangent_le_span_singleton v₂ ?_
    rw [← hspan, Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨-(b * (μ₂ - μ)) / (a * (μ₁ - μ)), ?_⟩
      ext j; have hj := congr_fun heq j; simp at hj ⊢; field_simp [ha, hμ]; linarith
    · exact Submodule.subset_span rfl
  · have hμ : μ₂ - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne.2)
    refine not_simplexTangent_le_span_singleton v₁ ?_
    rw [← hspan, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span rfl
    · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨-(a * (μ₁ - μ)) / (b * (μ₂ - μ)), ?_⟩
      ext j; have hj := congr_fun heq j; simp at hj ⊢; field_simp [hb, hμ]; linarith

/-- Exact characterization of `f`-saddles: for `θ > 1 + 2 √2` with `θ ≠ 4`, a vector
`l : Fin 3 → ℝ` is an `f`-saddle of `homRecursion (pottsTransfer θ) 2` on `simplex (Fin 3)` if and
only if `l = pottsFixedMinus θ i` for some `i : Fin 3`. -/
theorem isPottsFSaddle_iff_eq_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (hθ4 : θ ≠ 4) {l : Fin 3 → ℝ} :
    IsPottsFSaddle θ l ↔ ∃ i : Fin 3, l = pottsFixedMinus θ i := by
  have hθ0 : 0 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
  refine ⟨fun ⟨hl, hfp, v₁, v₂, μ₁, μ₂, hv₁, hv₂, hspan, he₁, he₂, hμ₁, hμ₂⟩ ↦ ?_, ?_⟩
  · obtain ⟨hv₁0, hv₂0⟩ := ne_zero_of_span_eq_simplexTangent hspan
    rcases (mem_simplex_and_homRecursion_pottsTransfer_eq_iff (p := l) hθ).mp ⟨hl, hfp⟩ with
        rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exfalso
      have h1 : pottsFreeEig θ • v₁ = μ₁ • v₁ := by
        rw [← fderiv_homRecursion_pottsFreeFixed hθ0 hv₁, he₁]
      have h2 : pottsFreeEig θ • v₂ = μ₂ • v₂ := by
        rw [← fderiv_homRecursion_pottsFreeFixed hθ0 hv₂, he₂]
      obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv₁0
      obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp hv₂0
      have heq1 : μ₁ = pottsFreeEig θ := mul_right_cancel₀ hj₁ (congr_fun h1.symm j₁)
      have heq2 : μ₂ = pottsFreeEig θ := mul_right_cancel₀ hj₂ (congr_fun h2.symm j₂)
      linarith [heq1 ▸ hμ₁, heq2 ▸ hμ₂]
    · exact ⟨i, rfl⟩
    · exfalso
      have hm := eigval_mem_pair_of_span (span_pottsTangentSwap_contrast i)
        (fderiv_homRecursion_pottsFixedPlus_swap hθ i)
        (fderiv_homRecursion_pottsFixedPlus_contrast hθ i) hv₁ hv₁0 he₁
      rcases hm with rfl | rfl
      · obtain ⟨ha, hb⟩ := pottsEig1_pottsUPlus_mem_Ioo hθ; rw [abs_of_pos ha] at hμ₁; linarith
      · obtain ⟨ha, hb⟩ := pottsEig2_pottsUPlus_mem_Ioo hθ; rw [abs_of_pos ha] at hμ₁; linarith
  · rintro ⟨i, rfl⟩
    refine ⟨pottsFixedMinus_mem_simplex hθ i, homRecursion_pottsFixedMinus hθ i, ?_⟩
    rcases lt_or_gt_of_ne hθ4 with hlt | hgt
    · obtain ⟨⟨he1a, he1b⟩, he2⟩ := pottsEig_pottsUMinus_of_lt_four hθ hlt
      exact ⟨pottsTangentContrast i, pottsTangentSwap i, pottsEig2 (pottsUMinus θ),
        pottsEig1 (pottsUMinus θ), pottsTangentContrast_mem_simplexTangent i,
        pottsTangentSwap_mem_simplexTangent i,
        Set.pair_comm _ _ ▸ span_pottsTangentSwap_contrast i,
        fderiv_homRecursion_pottsFixedMinus_contrast hθ i,
        fderiv_homRecursion_pottsFixedMinus_swap hθ i,
        he2.trans_le (le_abs_self _), by rwa [abs_of_pos he1a]⟩
    · obtain ⟨he1, he2a, he2b⟩ := pottsEig_pottsUMinus_of_four_lt hgt
      exact ⟨pottsTangentSwap i, pottsTangentContrast i, pottsEig1 (pottsUMinus θ),
        pottsEig2 (pottsUMinus θ), pottsTangentSwap_mem_simplexTangent i,
        pottsTangentContrast_mem_simplexTangent i, span_pottsTangentSwap_contrast i,
        fderiv_homRecursion_pottsFixedMinus_swap hθ i,
        fderiv_homRecursion_pottsFixedMinus_contrast hθ i,
        he1.trans_le (le_abs_self _), by rwa [abs_of_pos he2a]⟩

/-- Every `pottsFixedPlus θ i` is `f`-stable for all `θ > 1 + 2 √2`. -/
theorem isPottsFStable_pottsFixedPlus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    IsPottsFStable θ (pottsFixedPlus θ i) := by
  obtain ⟨h1a, h1b⟩ := pottsEig1_pottsUPlus_mem_Ioo hθ
  obtain ⟨h2a, h2b⟩ := pottsEig2_pottsUPlus_mem_Ioo hθ
  exact ⟨pottsFixedPlus_mem_simplex hθ i, homRecursion_pottsFixedPlus hθ i,
    pottsTangentSwap i, pottsTangentContrast i, pottsEig1 (pottsUPlus θ), pottsEig2 (pottsUPlus θ),
    pottsTangentSwap_mem_simplexTangent i, pottsTangentContrast_mem_simplexTangent i,
    span_pottsTangentSwap_contrast i, fderiv_homRecursion_pottsFixedPlus_swap hθ i,
    fderiv_homRecursion_pottsFixedPlus_contrast hθ i,
    by rwa [abs_of_pos h1a], by rwa [abs_of_pos h2a]⟩

private theorem not_isPottsFStable_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (hθ4 : θ ≠ 4) (i : Fin 3) : ¬ IsPottsFStable θ (pottsFixedMinus θ i) := by
  rintro ⟨_, _, v₁, v₂, μ₁, μ₂, _, _, hspan, he₁, he₂, hμ₁, hμ₂⟩
  rcases lt_or_gt_of_ne hθ4 with hlt | hgt
  · have hm := eigval_mem_pair_of_span hspan he₁ he₂ (pottsTangentContrast_mem_simplexTangent i)
      (pottsTangentContrast_ne_zero i) (fderiv_homRecursion_pottsFixedMinus_contrast hθ i)
    have hgt1 := (pottsEig_pottsUMinus_of_lt_four hθ hlt).2.trans_le (le_abs_self _)
    rcases hm with h | h <;> linarith [h ▸ hgt1]
  · have hm := eigval_mem_pair_of_span hspan he₁ he₂ (pottsTangentSwap_mem_simplexTangent i)
      (pottsTangentSwap_ne_zero i) (fderiv_homRecursion_pottsFixedMinus_swap hθ i)
    have hgt1 := (pottsEig_pottsUMinus_of_four_lt hgt).1.trans_le (le_abs_self _)
    rcases hm with h | h <;> linarith [h ▸ hgt1]

/-- For `θ > 4`, the `f`-stable fixed points on `simplex (Fin 3)` are precisely `pottsFixedPlus θ i`
(`i : Fin 3`). -/
theorem isPottsFStable_iff_of_four_lt {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ} :
    IsPottsFStable θ l ↔ ∃ i : Fin 3, l = pottsFixedPlus θ i := by
  have hθ0 : 1 + 2 * Real.sqrt 2 < θ := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  refine ⟨fun hst ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isPottsFStable_pottsFixedPlus hθ0 i⟩
  rcases (mem_simplex_and_homRecursion_pottsTransfer_eq_iff (p := l) hθ0).mp ⟨hst.1, hst.2.1⟩ with
      rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exfalso
    obtain ⟨_, _, v₁, _, μ₁, _, hv₁, _, hspan, he₁, _, hμ₁, _⟩ := hst
    obtain ⟨hv₁0, _⟩ := ne_zero_of_span_eq_simplexTangent hspan
    have h1 : pottsFreeEig θ • v₁ = μ₁ • v₁ := by
      rw [← fderiv_homRecursion_pottsFreeFixed (by linarith) hv₁, he₁]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₁0
    have heq : μ₁ = pottsFreeEig θ := mul_right_cancel₀ hj (congr_fun h1.symm j)
    linarith [(one_lt_pottsFreeEig_of_four_lt hθ).trans_le (le_abs_self _), heq ▸ hμ₁]
  · exact (not_isPottsFStable_pottsFixedMinus hθ0 (by linarith) i hst).elim
  · exact ⟨i, rfl⟩

/-- For `1 + 2 √2 < θ < 4`, the `f`-stable fixed points on `simplex (Fin 3)` are precisely
`pottsFreeFixed` and `pottsFixedPlus θ i` (`i : Fin 3`). -/
theorem isPottsFStable_iff_of_lt_four {θ : ℝ} (hθ₁ : 1 + 2 * Real.sqrt 2 < θ) (hθ₂ : θ < 4)
    {l : Fin 3 → ℝ} :
    IsPottsFStable θ l ↔ l = pottsFreeFixed ∨ ∃ i : Fin 3, l = pottsFixedPlus θ i := by
  have h1θ : 1 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
  refine ⟨fun hst ↦ ?_, ?_⟩
  · rcases (mem_simplex_and_homRecursion_pottsTransfer_eq_iff (p := l) hθ₁).mp
        ⟨hst.1, hst.2.1⟩ with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact (not_isPottsFStable_pottsFixedMinus hθ₁ (by linarith) i hst).elim
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · obtain ⟨hf0, hf1⟩ := pottsFreeEig_mem_Ioo_of_lt_four h1θ hθ₂
      have habs : |pottsFreeEig θ| < 1 := by rwa [abs_of_pos hf0]
      exact ⟨pottsFreeFixed_mem_simplex, homRecursion_pottsFreeFixed (by linarith),
        pottsTangentSwap 0, pottsTangentContrast 0, pottsFreeEig θ, pottsFreeEig θ,
        pottsTangentSwap_mem_simplexTangent 0, pottsTangentContrast_mem_simplexTangent 0,
        span_pottsTangentSwap_contrast 0,
        fderiv_homRecursion_pottsFreeFixed (by linarith) (pottsTangentSwap_mem_simplexTangent 0),
        fderiv_homRecursion_pottsFreeFixed (by linarith)
          (pottsTangentContrast_mem_simplexTangent 0), habs, habs⟩
    · exact isPottsFStable_pottsFixedPlus hθ₁ i

end Papers.arxiv_2608_14802
