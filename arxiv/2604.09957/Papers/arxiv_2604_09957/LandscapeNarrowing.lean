module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasad Nimantha Madusanka Ukwatta Hewage,
   Midhun Chakkravarthy, Ruvan Kumara Abeysekara, "Mitigating Barren Plateaus in Variational
   Quantum Circuits through PDE-Constrained Loss Functions", arXiv:2604.09957,
   https://arxiv.org/abs/2604.09957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2604_09957.GradientVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2604_09957.AnsatzEvaluation

/-!
# Landscape Narrowing: Refutation of Theorem 2 (`thm:narrowing`) and Output-Space Companions

This module analyzes Theorem 2 (`thm:narrowing`, `main.tex:189–201`) of arXiv:2604.09957,
which claims that the ε-sublevel set `P_ε = {φ ∈ P | L_PDE(φ) ≤ ε}` in parameter space
`P = [0, 2π)^{2nL}` satisfies the volume-ratio bound `Vol(P_ε) / Vol(P) ≤ (ε / c_F)^{N_c / 2}`
and the effective-dimension bound `dim(P_ε) ≤ dim(P) - rank(J_F)`.

We prove that both claims are **false** on the paper's own physics-structured ansatz `U_phys`
(Eq. `eq:phys_ansatz`, depth `L = 1`) and discrete physics loss (Eq. `eq:discrete_physics`)
for every `n ≥ 4`, even though the `N_c = n - 2` linear constraints have full row rank
`rank(J_F) = n - 2`. We also prove the valid output-space companions on `[-1, 1]^n` showing
that codimension-`N_c` narrowing holds in *output* space `f ∈ [-1, 1]^n` rather than in
parameter space `φ ∈ P`.

## Main definitions

* `Papers.arxiv_2604_09957.sublevelSet`: parameter sublevel set `P_ε = {φ ∈ P | loss φ ≤ ε}`.
* `Papers.arxiv_2604_09957.discretePhysicsLinearMap`: linear map `A : ℝ^n →ₗ[ℝ] ℝ^{n-2}`
  computing the centered finite-difference residuals `(f_{j+2} - f_j) / (2 Δx)`.
* `Papers.arxiv_2604_09957.outputCube`, `outputSublevelSet`: output hypercube `[-1, 1]^n`
  and linear-constraint sublevel set `M_ε = {f ∈ [-1, 1]^n | N_c⁻¹ ∑_j (A f)_j^2 ≤ ε}`.

## Main results

* `Papers.arxiv_2604_09957.discretePhysicsLinearMap_surjective`,
  `discretePhysicsLinearMap_finrank_range`: the `N_c = n - 2` discrete physics constraints
  are linearly independent with full row rank `n - 2`.
* `Papers.arxiv_2604_09957.sublevelSet_volume_ratio_ge`,
  `theorem_2_volume_ratio_refuted`: `Vol(P_ε) / Vol(P) ≥ (Δx / π) √ε`, refuting
  `Vol(P_ε) / Vol(P) ≤ (ε / c_F)^{N_c / 2}` for every `n ≥ 4`, `Δx > 0`, and `c_F > 0`.
* `Papers.arxiv_2604_09957.theorem_2_dimH_sublevel_refuted`,
  `theorem_2_dimH_zero_level_refuted`: Hausdorff dimension refutations showing
  `dimH P_ε = 2n` for all `ε > 0` and `dimH P_0 ≥ 2n - 1 > 2n - (n - 2)` even at `ε = 0`.
* `Papers.arxiv_2604_09957.output_zero_level_finrank`,
  `output_sublevel_volume_ratio_le`: valid output-space dimension and volume-ratio bounds.
* `Papers.arxiv_2604_09957.theorem_2_standing_hyps_nonvacuous`: non-degenerate standing
  hypothesis witness on `n = 4, L = 1, Δx = 1/4`.
-/

public section

namespace Papers.arxiv_2604_09957

open MeasureTheory Finset
open scoped ENNReal Topology

/-! ### Sublevel sets and the linear discrete-physics operator -/

/-- Parameter-space ε-sublevel set `P_ε = {φ ∈ P | loss φ ≤ ε}` (`main.tex:191`). -/
def sublevelSet (n L : ℕ) (loss : (Fin (2 * n * L) → ℝ) → ℝ) (ε : ℝ) :
    Set (Fin (2 * n * L) → ℝ) :=
  {φ ∈ paramSpace n L | loss φ ≤ ε}

/-- Membership characterization for `sublevelSet`. -/
theorem mem_sublevelSet_iff {n L : ℕ} {loss : (Fin (2 * n * L) → ℝ) → ℝ} {ε : ℝ}
    {φ : Fin (2 * n * L) → ℝ} :
    φ ∈ sublevelSet n L loss ε ↔ φ ∈ paramSpace n L ∧ loss φ ≤ ε := by
  rfl

/-- Linear residual operator `A : ℝ^n →ₗ[ℝ] ℝ^{n-2}` sending a grid profile `f` to its
centered finite-difference residuals `(f_{j+2} - f_j) / (2 Δx)` (Eq. `eq:discrete_physics`). -/
noncomputable def discretePhysicsLinearMap (n : ℕ) (Δx : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 2) → ℝ) where
  toFun f j := (f ⟨j.1 + 2, by omega⟩ - f ⟨j.1, by omega⟩) / (2 * Δx)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coordinate formula for `discretePhysicsLinearMap`. -/
theorem discretePhysicsLinearMap_apply (n : ℕ) (Δx : ℝ) (f : Fin n → ℝ) (j : Fin (n - 2)) :
    discretePhysicsLinearMap n Δx f j = (f ⟨j.1 + 2, by omega⟩ - f ⟨j.1, by omega⟩) / (2 * Δx) := by
  rfl

/-- Explicit right-inverse recursion constructing a grid vector with prescribed centered
finite differences `y : Fin (n - 2) → ℝ`. -/
private def solveDiscreteDiff (n : ℕ) (Δx : ℝ) (y : Fin (n - 2) → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    if hk : k < n - 2 then
      solveDiscreteDiff n Δx y k + (2 * Δx) * y ⟨k, hk⟩
    else 0

/-- For every `Δx ≠ 0`, the discrete physics constraint operator `discretePhysicsLinearMap n Δx`
is surjective, verifying that the `N_c = n - 2` constraints are linearly independent. -/
theorem discretePhysicsLinearMap_surjective {n : ℕ} {Δx : ℝ} (hΔ : Δx ≠ 0) :
    Function.Surjective (discretePhysicsLinearMap n Δx) := by
  intro y
  refine ⟨fun i ↦ solveDiscreteDiff n Δx y i.1, ?_⟩
  funext j
  rw [discretePhysicsLinearMap_apply]
  have hj : j.1 < n - 2 := j.2
  dsimp only
  simp only [solveDiscreteDiff, hj, ↓reduceDIte]
  have h2Δ : 2 * Δx ≠ 0 := mul_ne_zero two_ne_zero hΔ
  field_simp [h2Δ]
  ring

/-- The discrete physics residual operator has full row rank `rank(J_F) = N_c = n - 2`. -/
theorem discretePhysicsLinearMap_finrank_range {n : ℕ} {Δx : ℝ} (hΔ : Δx ≠ 0) :
    Module.finrank ℝ (LinearMap.range (discretePhysicsLinearMap n Δx)) = n - 2 := by
  rw [LinearMap.range_eq_top.mpr (discretePhysicsLinearMap_surjective hΔ), finrank_top,
    Module.finrank_pi_fintype]
  simp

/-! ### Collapse of all depth-1 outputs along `θ_0 = π / 2` -/

/-- Every depth-1 Pauli-`Z` expectation is bounded in magnitude by `|cos θ_0|`. -/
private lemma abs_pauliZExpect_depthOne_le_cos_zero {n : ℕ} (hn : 0 < n)
    (φ : Fin (2 * n * 1) → ℝ) (k : Fin n) :
    |pauliZExpect k (pqcState (physAnsatzCircuit n 1 φ))| ≤
      |Real.cos (φ (ryIdx n 1 0 ⟨0, hn⟩))| := by
  rw [pauliZExpect_physAnsatz_depthOne, Finset.abs_prod]
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ≤ k)
  have hmem : (⟨0, hn⟩ : Fin n) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change (0 : ℕ) ≤ k.1
    exact Nat.zero_le _
  rw [← Finset.mul_prod_erase s _ hmem]
  have hrest : ∏ i ∈ s.erase ⟨0, hn⟩, |Real.cos (φ (ryIdx n 1 0 i))| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
  calc
    |Real.cos (φ (ryIdx n 1 0 ⟨0, hn⟩))| *
        ∏ i ∈ s.erase ⟨0, hn⟩, |Real.cos (φ (ryIdx n 1 0 i))|
        ≤ |Real.cos (φ (ryIdx n 1 0 ⟨0, hn⟩))| * 1 :=
          mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
    _ = |Real.cos (φ (ryIdx n 1 0 ⟨0, hn⟩))| := mul_one _

/-- Pointwise upper bound on the depth-1 discrete physics loss in terms of the single angle
`θ_0`: `L_phys(φ) ≤ cos(θ_0)^2 / Δx^2`. -/
theorem discretePhysicsLossParam_le_cos_sq {n : ℕ} (hn : 3 ≤ n) {Δx : ℝ} (hΔ : Δx ≠ 0)
    (φ : Fin (2 * n * 1) → ℝ) :
    discretePhysicsLossParam n Δx φ ≤
      Real.cos (φ (ryIdx n 1 0 ⟨0, by omega⟩)) ^ 2 / Δx ^ 2 := by
  rw [discretePhysicsLossParam_eq_sum]
  set c0 : ℝ := Real.cos (φ (ryIdx n 1 0 ⟨0, by omega⟩))
  have hterm : ∀ j : Fin (n - 2),
      ((pauliZExpect ⟨j.1 + 2, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ)) -
        pauliZExpect ⟨j.1, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))) / (2 * Δx)) ^ 2 ≤
      c0 ^ 2 / Δx ^ 2 := fun j ↦ by
    set a := pauliZExpect ⟨j.1 + 2, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))
    set b := pauliZExpect ⟨j.1, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))
    have ha : |a| ≤ |c0| := abs_pauliZExpect_depthOne_le_cos_zero (by omega) φ ⟨j.1 + 2, by omega⟩
    have hb : |b| ≤ |c0| := abs_pauliZExpect_depthOne_le_cos_zero (by omega) φ ⟨j.1, by omega⟩
    have hdiff : |a - b| ≤ 2 * |c0| := by
      calc
        |a - b| ≤ |a| + |b| := abs_sub a b
        _ ≤ |c0| + |c0| := add_le_add ha hb
        _ = 2 * |c0| := by ring
    have hsq : (a - b) ^ 2 ≤ 4 * c0 ^ 2 := by
      have h1 : |a - b| ^ 2 ≤ (2 * |c0|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      linarith
    have hpos : (0 : ℝ) < 4 * Δx ^ 2 := by positivity
    calc
      ((a - b) / (2 * Δx)) ^ 2 = (a - b) ^ 2 / (4 * Δx ^ 2) := by ring
      _ ≤ (4 * c0 ^ 2) / (4 * Δx ^ 2) := div_le_div_of_nonneg_right hsq hpos.le
      _ = c0 ^ 2 / Δx ^ 2 := by field_simp [hΔ]
  have hsum : (∑ j : Fin (n - 2),
      ((pauliZExpect ⟨j.1 + 2, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ)) -
        pauliZExpect ⟨j.1, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))) / (2 * Δx)) ^ 2) ≤
      ((n - 2 : ℕ) : ℝ) * (c0 ^ 2 / Δx ^ 2) := by
    calc
      _ ≤ ∑ _j : Fin (n - 2), (c0 ^ 2 / Δx ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((n - 2 : ℕ) : ℝ) * (c0 ^ 2 / Δx ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn2_pos
  calc
    ((n - 2 : ℕ) : ℝ)⁻¹ * _ ≤ ((n - 2 : ℕ) : ℝ)⁻¹ * (((n - 2 : ℕ) : ℝ) * (c0 ^ 2 / Δx ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn2_pos.le)
    _ = c0 ^ 2 / Δx ^ 2 := by field_simp [hn2_ne]

/-- Trigonometric bound `|cos θ| ≤ |θ - π / 2|`. -/
private lemma abs_cos_le_abs_sub_pi_div_two (θ : ℝ) : |Real.cos θ| ≤ |θ - Real.pi / 2| := by
  have h1 : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
  rw [h1, abs_sub_comm θ (Real.pi / 2)]
  exact Real.abs_sin_le_abs

/-! ### Refutation 1 of Theorem 2 (`thm:narrowing`): Volume ratio lower bound -/

/-- **Parameter-space sublevel volume ratio lower bound**: for `n ≥ 3`, `Δx > 0`, and
`0 < ε ≤ (π / (2 Δx))^2`, the ε-sublevel set `P_ε` of `discretePhysicsLossParam n Δx` has
fractional Lebesgue volume at least `(Δx / π) √ε` (scaling as `ε^{1/2}` independent of
`N_c = n - 2`). -/
theorem sublevelSet_volume_ratio_ge {n : ℕ} (hn : 3 ≤ n) {Δx ε : ℝ} (hΔ : 0 < Δx)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (Real.pi / (2 * Δx)) ^ 2) :
    (Δx / Real.pi) * Real.sqrt ε ≤
      (volume (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).toReal /
        (volume (paramSpace n 1)).toReal := by
  let j0 : Fin (2 * n * 1) := ryIdx n 1 0 ⟨0, by omega⟩
  set δ : ℝ := Δx * Real.sqrt ε
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ Real.pi / 2 := by
    have hsqrt : Real.sqrt ε ≤ Real.pi / (2 * Δx) := by
      have hnonneg : 0 ≤ Real.pi / (2 * Δx) := by positivity
      calc
        Real.sqrt ε ≤ Real.sqrt ((Real.pi / (2 * Δx)) ^ 2) := Real.sqrt_le_sqrt hε_le
        _ = Real.pi / (2 * Δx) := Real.sqrt_sq hnonneg
    have hmul := mul_le_mul_of_nonneg_left hsqrt hΔ.le
    have hsimp : Δx * (Real.pi / (2 * Δx)) = Real.pi / 2 := by
      field_simp [ne_of_gt hΔ]
    linarith
  let a : Fin (2 * n * 1) → ℝ := fun i ↦ if i = j0 then Real.pi / 2 - δ else 0
  let b : Fin (2 * n * 1) → ℝ := fun i ↦ if i = j0 then Real.pi / 2 + δ else 2 * Real.pi
  let box : Set (Fin (2 * n * 1) → ℝ) := Set.univ.pi fun i ↦ Set.Ico (a i) (b i)
  have hsub : box ⊆ sublevelSet n 1 (discretePhysicsLossParam n Δx) ε := by
    intro φ hφ
    rw [mem_sublevelSet_iff, mem_paramSpace_iff]
    have hmem : ∀ i : Fin (2 * n * 1), a i ≤ φ i ∧ φ i < b i := fun i ↦ hφ i (Set.mem_univ i)
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = j0
      · subst hi
        have h0 := hmem j0
        simp only [a, b, ↓reduceIte] at h0
        have hpi : 0 < Real.pi := Real.pi_pos
        constructor <;> linarith
      · have h0 := hmem i
        simp only [a, b, hi, ↓reduceIte] at h0
        exact h0
    · have h0 := hmem j0
      simp only [a, b, ↓reduceIte] at h0
      have habs : |φ j0 - Real.pi / 2| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos : |Real.cos (φ j0)| ≤ δ := (abs_cos_le_abs_sub_pi_div_two (φ j0)).trans habs
      have hcos_sq : Real.cos (φ j0) ^ 2 ≤ Δx ^ 2 * ε := by
        have hsq : |Real.cos (φ j0)| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcos 2
        rw [sq_abs] at hsq
        have hδsq : δ ^ 2 = Δx ^ 2 * ε := by
          simp only [δ, mul_pow, Real.sq_sqrt hε_pos.le]
        linarith
      calc
        discretePhysicsLossParam n Δx φ ≤ Real.cos (φ j0) ^ 2 / Δx ^ 2 :=
          discretePhysicsLossParam_le_cos_sq hn (ne_of_gt hΔ) φ
        _ ≤ (Δx ^ 2 * ε) / Δx ^ 2 := div_le_div_of_nonneg_right hcos_sq (sq_nonneg Δx)
        _ = ε := by field_simp [ne_of_gt hΔ]
  have hab : a ≤ b := fun i ↦ by
    by_cases hi : i = j0
    · simp only [a, b, hi, ↓reduceIte]; linarith
    · simp only [a, b, hi, ↓reduceIte]; positivity
  have hvol_box : (volume box).toReal = (2 * δ) * (2 * Real.pi) ^ (2 * n * 1 - 1) := by
    rw [Real.volume_pi_Ico_toReal hab]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hj0_len : b j0 - a j0 = 2 * δ := by
      simp only [a, b, ↓reduceIte]; ring
    have hrest_len : (∏ i ∈ Finset.univ.erase j0, (b i - a i)) =
        (2 * Real.pi) ^ (2 * n * 1 - 1) := by
      have hcongr : (∏ i ∈ Finset.univ.erase j0, (b i - a i)) =
          ∏ _i ∈ Finset.univ.erase j0, (2 * Real.pi) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
        simp only [a, b, hne, ↓reduceIte, sub_zero]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin]
    rw [hj0_len, hrest_len]
  have hsub_ne_top : volume (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_paramSpace_ne_top n 1)
      (measure_mono fun _ hφ ↦ (mem_sublevelSet_iff.mp hφ).1)
  have hmono : (volume box).toReal ≤
      (volume (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).toReal :=
    ENNReal.toReal_mono hsub_ne_top (measure_mono hsub)
  have hvol_P_pos : 0 < (volume (paramSpace n 1)).toReal := by
    rw [volume_paramSpace_toReal]; positivity
  have hratio : (volume box).toReal / (volume (paramSpace n 1)).toReal =
      (Δx / Real.pi) * Real.sqrt ε := by
    rw [hvol_box, volume_paramSpace_toReal]
    have hpow : (2 * Real.pi) ^ (2 * n * 1) =
        (2 * Real.pi) * (2 * Real.pi) ^ (2 * n * 1 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hpow_ne : (2 * Real.pi) ^ (2 * n * 1 - 1) ≠ 0 := by positivity
    simp only [δ]
    field_simp [hpi_ne, hpow_ne]
  calc
    (Δx / Real.pi) * Real.sqrt ε = (volume box).toReal / (volume (paramSpace n 1)).toReal :=
      hratio.symm
    _ ≤ (volume (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).toReal /
          (volume (paramSpace n 1)).toReal :=
      div_le_div_of_nonneg_right hmono hvol_P_pos.le

/-- **Refutation of Theorem 2 (`thm:narrowing`, Eq. `eq:volume_ratio`, `main.tex:193–195`)**:
for every `n ≥ 4`, every grid spacing `Δx > 0`, and every claimed constant `c_F > 0`, there
exists `ε > 0` such that the parameter-space sublevel volume ratio strictly exceeds
`(ε / c_F)^{N_c / 2}` (where `N_c = n - 2 ≥ 2` is the number of independent linear PDE
constraints). -/
theorem theorem_2_volume_ratio_refuted {n : ℕ} (hn : 4 ≤ n) {Δx c_F : ℝ}
    (hΔ : 0 < Δx) (hc : 0 < c_F) :
    ∃ ε : ℝ, 0 < ε ∧
      (ε / c_F) ^ (((n - 2 : ℕ) : ℝ) / 2) <
        (volume (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).toReal /
          (volume (paramSpace n 1)).toReal := by
  set ε : ℝ := min (min ((Real.pi / (2 * Δx)) ^ 2) c_F) ((c_F * Δx / (2 * Real.pi)) ^ 2)
  have hε_pos : 0 < ε := by
    have h1 : 0 < (Real.pi / (2 * Δx)) ^ 2 := by positivity
    have h2 : 0 < (c_F * Δx / (2 * Real.pi)) ^ 2 := by positivity
    exact lt_min (lt_min h1 hc) h2
  have hε_le_pi : ε ≤ (Real.pi / (2 * Δx)) ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_c : ε ≤ c_F := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_small : ε ≤ (c_F * Δx / (2 * Real.pi)) ^ 2 := min_le_right _ _
  refine ⟨ε, hε_pos, ?_⟩
  have hvol := sublevelSet_volume_ratio_ge (n := n) (by omega) hΔ hε_pos hε_le_pi
  have hdiv_pos : 0 < ε / c_F := div_pos hε_pos hc
  have hdiv_le_one : ε / c_F ≤ 1 := (div_le_one hc).mpr hε_le_c
  have hexp_ge_one : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) / 2 := by
    have hn2 : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 2 by omega)
    linarith
  have hrpow_le : (ε / c_F) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤ ε / c_F := by
    calc
      (ε / c_F) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤ (ε / c_F) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le_one hexp_ge_one
      _ = ε / c_F := Real.rpow_one _
  have hsqrt_le : Real.sqrt ε ≤ c_F * Δx / (2 * Real.pi) := by
    have hnonneg : 0 ≤ c_F * Δx / (2 * Real.pi) := by positivity
    calc
      Real.sqrt ε ≤ Real.sqrt ((c_F * Δx / (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt hε_le_small
      _ = c_F * Δx / (2 * Real.pi) := Real.sqrt_sq hnonneg
  have hsqrt_lt : Real.sqrt ε < c_F * Δx / Real.pi := by
    have hpos : 0 < c_F * Δx / (2 * Real.pi) := by positivity
    have hdouble : c_F * Δx / Real.pi = 2 * (c_F * Δx / (2 * Real.pi)) := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi]
    linarith
  have hstrict : ε / c_F < (Δx / Real.pi) * Real.sqrt ε := by
    have hfac_pos : 0 < Real.sqrt ε / c_F := by positivity
    have hmul := mul_lt_mul_of_pos_right hsqrt_lt hfac_pos
    have hlhs : Real.sqrt ε * (Real.sqrt ε / c_F) = ε / c_F := by
      rw [mul_div_assoc', ← sq, Real.sq_sqrt hε_pos.le]
    have hrhs : c_F * Δx / Real.pi * (Real.sqrt ε / c_F) = (Δx / Real.pi) * Real.sqrt ε := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [ne_of_gt hc, hpi]
    linarith
  exact lt_of_le_of_lt hrpow_le (lt_of_lt_of_le hstrict hvol)

/-! ### Refutation 2 of Theorem 2 (`thm:narrowing`): Effective Hausdorff dimension -/

/-- **Refutation of Theorem 2 effective-dimension bound for every `ε > 0`**:
for every `n ≥ 3`, `Δx > 0`, and `ε > 0`, the sublevel set `P_ε` has nonempty interior in
`ℝ^{2n}`, hence full Hausdorff dimension `dimH P_ε = 2n > 2n - (n - 2)`. -/
theorem theorem_2_dimH_sublevel_refuted {n : ℕ} (hn : 3 ≤ n) {Δx ε : ℝ}
    (hΔ : 0 < Δx) (hε : 0 < ε) :
    (interior (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).Nonempty ∧
      dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε) = ((2 * n * 1 : ℕ) : ℝ≥0∞) ∧
      ((2 * n * 1 - (n - 2) : ℕ) : ℝ≥0∞) <
        dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε) := by
  let j0 : Fin (2 * n * 1) := ryIdx n 1 0 ⟨0, by omega⟩
  set δ : ℝ := min (Δx * Real.sqrt ε) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_eps : δ ≤ Δx * Real.sqrt ε := min_le_left _ _
  have hδ_le_pi : δ ≤ Real.pi / 4 := min_le_right _ _
  let U : Set (Fin (2 * n * 1) → ℝ) := Set.univ.pi fun i ↦
    if i = j0 then Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) else Set.Ioo (0 : ℝ) (2 * Real.pi)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ by
    by_cases hi : i = j0
    · simp only [hi, ↓reduceIte]; exact isOpen_Ioo
    · simp only [hi, ↓reduceIte]; exact isOpen_Ioo
  have hU_sub : U ⊆ sublevelSet n 1 (discretePhysicsLossParam n Δx) ε := by
    intro φ hφ
    rw [mem_sublevelSet_iff, mem_paramSpace_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi_mem := hφ i (Set.mem_univ i)
      by_cases hi : i = j0
      · subst hi
        simp only [↓reduceIte, Set.mem_Ioo] at hi_mem
        have hpi : 0 < Real.pi := Real.pi_pos
        constructor <;> linarith
      · simp only [hi, ↓reduceIte, Set.mem_Ioo] at hi_mem
        exact ⟨hi_mem.1.le, hi_mem.2⟩
    · have hj0 := hφ j0 (Set.mem_univ j0)
      simp only [↓reduceIte, Set.mem_Ioo] at hj0
      have habs : |φ j0 - Real.pi / 2| ≤ Δx * Real.sqrt ε :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans hδ_le_eps
      have hcos : |Real.cos (φ j0)| ≤ Δx * Real.sqrt ε :=
        (abs_cos_le_abs_sub_pi_div_two (φ j0)).trans habs
      have hcos_sq : Real.cos (φ j0) ^ 2 ≤ Δx ^ 2 * ε := by
        have hsq : |Real.cos (φ j0)| ^ 2 ≤ (Δx * Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcos 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hε.le] at hsq
        exact hsq
      calc
        discretePhysicsLossParam n Δx φ ≤ Real.cos (φ j0) ^ 2 / Δx ^ 2 :=
          discretePhysicsLossParam_le_cos_sq hn (ne_of_gt hΔ) φ
        _ ≤ (Δx ^ 2 * ε) / Δx ^ 2 := div_le_div_of_nonneg_right hcos_sq (sq_nonneg Δx)
        _ = ε := by field_simp [ne_of_gt hΔ]
  let φc : Fin (2 * n * 1) → ℝ := fun i ↦ if i = j0 then Real.pi / 2 else Real.pi
  have hφc_mem : φc ∈ U := fun i _ ↦ by
    by_cases hi : i = j0
    · simp only [φc, hi, ↓reduceIte, Set.mem_Ioo]; constructor <;> linarith
    · simp only [φc, hi, ↓reduceIte, Set.mem_Ioo]
      have hpi : 0 < Real.pi := Real.pi_pos
      constructor <;> linarith
  have hint : (interior (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε)).Nonempty :=
    ⟨φc, interior_maximal hU_sub hU_open hφc_mem⟩
  have hdim : dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) ε) =
      ((2 * n * 1 : ℕ) : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior hint, Module.finrank_pi_fintype]
    simp
  refine ⟨hint, hdim, ?_⟩
  rw [hdim]
  exact_mod_cast (show 2 * n * 1 - (n - 2) < 2 * n * 1 by omega)

/-- Isometric insertion of a fixed scalar `c` at coordinate `j0 : Fin m`. -/
private def embedAtCoord {m : ℕ} (hm : 0 < m) (j0 : Fin m) (c : ℝ)
    (u : Fin (m - 1) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if _ : i = j0 then c
    else if hlt : i.1 < j0.1 then u ⟨i.1, by omega⟩
    else u ⟨i.1 - 1, by omega⟩

private lemma embedAtCoord_self {m : ℕ} (hm : 0 < m) (j0 : Fin m) (c : ℝ)
    (u : Fin (m - 1) → ℝ) : embedAtCoord hm j0 c u j0 = c := by
  simp [embedAtCoord]

private lemma isometry_embedAtCoord {m : ℕ} (hm : 0 < m) (j0 : Fin m) (c : ℝ) :
    Isometry (embedAtCoord hm j0 c) := by
  intro u v
  apply le_antisymm
  · rw [edist_pi_le_iff]
    intro i
    unfold embedAtCoord
    split_ifs with h1 h2
    · simp
    · exact edist_le_pi_edist u v ⟨i.1, by omega⟩
    · exact edist_le_pi_edist u v ⟨i.1 - 1, by omega⟩
  · rw [edist_pi_le_iff]
    intro k
    by_cases hlt : k.1 < j0.1
    · let i : Fin m := ⟨k.1, by omega⟩
      have hne : i ≠ j0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
      have heq_u : embedAtCoord hm j0 c u i = u k := by
        simp only [embedAtCoord, hne, ↓reduceDIte, i, hlt]
      have heq_v : embedAtCoord hm j0 c v i = v k := by
        simp only [embedAtCoord, hne, ↓reduceDIte, i, hlt]
      rw [← heq_u, ← heq_v]
      exact edist_le_pi_edist (embedAtCoord hm j0 c u) (embedAtCoord hm j0 c v) i
    · let i : Fin m := ⟨k.1 + 1, by omega⟩
      have hne : i ≠ j0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
      have hnotlt : ¬i.1 < j0.1 := by dsimp [i]; omega
      have hk_eq : (⟨i.1 - 1, by omega⟩ : Fin (m - 1)) = k := Fin.ext (by dsimp [i])
      have heq_u : embedAtCoord hm j0 c u i = u k := by
        simp only [embedAtCoord, hne, ↓reduceDIte, hnotlt, hk_eq]
      have heq_v : embedAtCoord hm j0 c v i = v k := by
        simp only [embedAtCoord, hne, ↓reduceDIte, hnotlt, hk_eq]
      rw [← heq_u, ← heq_v]
      exact edist_le_pi_edist (embedAtCoord hm j0 c u) (embedAtCoord hm j0 c v) i

/-- **Refutation of Theorem 2 effective-dimension bound even at exact zero residual `ε = 0`**:
for every `n ≥ 4` and `Δx > 0`, the exact zero-loss locus `P_0` contains the `(2n - 1)`-dimensional
slice `{θ_0 = π / 2} × (π/2, 3π/2)^{2n - 1}`, so `dimH P_0 ≥ 2n - 1 > 2n - (n - 2)`. -/
theorem theorem_2_dimH_zero_level_refuted {n : ℕ} (hn : 4 ≤ n) {Δx : ℝ} (hΔ : 0 < Δx) :
    ((2 * n * 1 - 1 : ℕ) : ℝ≥0∞) ≤
        dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) 0) ∧
      ((2 * n * 1 - (n - 2) : ℕ) : ℝ≥0∞) <
        dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) 0) := by
  let j0 : Fin (2 * n * 1) := ryIdx n 1 0 ⟨0, by omega⟩
  let ι : (Fin (2 * n * 1 - 1) → ℝ) → (Fin (2 * n * 1) → ℝ) :=
    embedAtCoord (by omega) j0 (Real.pi / 2)
  let B : Set (Fin (2 * n * 1 - 1) → ℝ) :=
    Metric.ball (fun _ : Fin (2 * n * 1 - 1) ↦ Real.pi) (Real.pi / 2)
  have himg : ι '' B ⊆ sublevelSet n 1 (discretePhysicsLossParam n Δx) 0 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_sublevelSet_iff, mem_paramSpace_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · unfold ι embedAtCoord
      split_ifs with h1 h2
      · have hpi := Real.pi_pos; constructor <;> linarith
      · have hk : dist (u ⟨i.1, by omega⟩) Real.pi < Real.pi / 2 :=
          lt_of_le_of_lt
            (dist_le_pi_dist u (fun _ : Fin (2 * n * 1 - 1) ↦ Real.pi) ⟨i.1, by omega⟩) hu
        rw [Real.dist_eq, abs_lt] at hk
        have hpi := Real.pi_pos
        constructor <;> linarith
      · have hk : dist (u ⟨i.1 - 1, by omega⟩) Real.pi < Real.pi / 2 :=
          lt_of_le_of_lt
            (dist_le_pi_dist u (fun _ : Fin (2 * n * 1 - 1) ↦ Real.pi) ⟨i.1 - 1, by omega⟩) hu
        rw [Real.dist_eq, abs_lt] at hk
        have hpi := Real.pi_pos
        constructor <;> linarith
    · have hle := discretePhysicsLossParam_le_cos_sq (by omega) (ne_of_gt hΔ) (ι u)
      have hj0 : ι u j0 = Real.pi / 2 := embedAtCoord_self (by omega) j0 (Real.pi / 2) u
      rw [hj0, Real.cos_pi_div_two] at hle
      simpa using hle
  have hdim_ge : ((2 * n * 1 - 1 : ℕ) : ℝ≥0∞) ≤
      dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) 0) := by
    calc
      ((2 * n * 1 - 1 : ℕ) : ℝ≥0∞) = dimH B :=
        (Real.dimH_ball_pi_fin (fun _ : Fin (2 * n * 1 - 1) ↦ Real.pi) (by positivity)).symm
      _ = dimH (ι '' B) := ((isometry_embedAtCoord (by omega) j0 (Real.pi / 2)).dimH_image B).symm
      _ ≤ dimH (sublevelSet n 1 (discretePhysicsLossParam n Δx) 0) := dimH_mono himg
  refine ⟨hdim_ge, lt_of_lt_of_le ?_ hdim_ge⟩
  exact_mod_cast (show 2 * n * 1 - (n - 2) < 2 * n * 1 - 1 by omega)

/-! ### Valid Output-Space Companions on `[-1, 1]^n` -/

/-- Output hypercube `[-1, 1]^n` containing all Pauli-`Z` expectation vectors `f(ψ)`. -/
def outputCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))

/-- Output-space sublevel set `M_ε = {f ∈ [-1, 1]^n | (1 / N_c) ∑_j (A f)_j^2 ≤ ε}`. -/
noncomputable def outputSublevelSet {n N_c : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin N_c → ℝ))
    (ε : ℝ) : Set (Fin n → ℝ) :=
  {f ∈ outputCube n | (N_c : ℝ)⁻¹ * ∑ j : Fin N_c, (A f j) ^ 2 ≤ ε}

/-- **Valid output-space dimension companion**: for any surjective linear residual map
`A : ℝ^n →ₗ[ℝ] ℝ^{N_c}`, the exact solution subspace `ker A` in output space has dimension
`n - N_c` (in particular, `n - (n - 2) = 2` for `discretePhysicsLinearMap`). -/
theorem output_zero_level_finrank {n N_c : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin N_c → ℝ))
    (hA : Function.Surjective A) :
    Module.finrank ℝ (LinearMap.ker A) = n - N_c ∧ N_c ≤ n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker A
  rw [LinearMap.range_eq_top.mpr hA, finrank_top, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype] at hrk
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrk
  omega

/-- **Valid output-space volume-ratio companion**: for any surjective linear residual map
`A : ℝ^n →ₗ[ℝ] ℝ^{N_c}` with `N_c ≥ 1`, there exists a constant `c_A > 0` such that for every
`ε ≥ 0`, the fractional Lebesgue volume of `M_ε` inside the output hypercube `[-1, 1]^n`
satisfies `Vol(M_ε) / Vol([-1, 1]^n) ≤ (ε / c_A)^{N_c / 2}`. -/
theorem output_sublevel_volume_ratio_le {n N_c : ℕ} (hNc : 1 ≤ N_c)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin N_c → ℝ)) (hA : Function.Surjective A) :
    ∃ c_A : ℝ, 0 < c_A ∧ ∀ ε : ℝ, 0 ≤ ε →
      (volume (outputSublevelSet A ε)).toReal / (volume (outputCube n)).toReal ≤
        (ε / c_A) ^ ((N_c : ℝ) / 2) := by
  obtain ⟨hker_dim, hle⟩ := output_zero_level_finrank A hA
  let bKer : Module.Basis (Fin (n - N_c)) ℝ (LinearMap.ker A) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker A) hker_dim
  have hsec : ∀ j : Fin N_c, ∃ w : Fin n → ℝ, A w = Pi.single j (1 : ℝ) :=
    fun j ↦ hA (Pi.single j 1)
  choose w hw using hsec
  let S : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u ↦
        (∑ j : Fin N_c, u ⟨j.1, by omega⟩ • w j) +
        (∑ k : Fin (n - N_c), u ⟨N_c + k.1, by omega⟩ • (bKer k : Fin n → ℝ))
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          mul_smul] }
  have hAS : ∀ (u : Fin n → ℝ) (j : Fin N_c), A (S u) j = u ⟨j.1, by omega⟩ := fun u j ↦ by
    have hker0 : ∀ k : Fin (n - N_c), A (bKer k : Fin n → ℝ) = 0 :=
      fun k ↦ (LinearMap.mem_ker.mp (bKer k).2)
    have hmap : A (S u) = ∑ j' : Fin N_c, u ⟨j'.1, by omega⟩ • Pi.single j' (1 : ℝ) := by
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, hw, hker0,
        smul_zero, Finset.sum_const_zero, add_zero]
    rw [hmap, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj'.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hfirst : ∀ j : Fin N_c, u ⟨j.1, by omega⟩ = 0 := fun j ↦ by
      have := hAS u j
      rw [hu, map_zero, Pi.zero_apply] at this
      exact this.symm
    have hker_sum : ∑ k : Fin (n - N_c), u ⟨N_c + k.1, by omega⟩ • bKer k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have hfirst0 : (∑ j : Fin N_c, u ⟨j.1, by omega⟩ • w j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hfirst j, zero_smul]
      have hS0 : (∑ j : Fin N_c, u ⟨j.1, by omega⟩ • w j) +
          (∑ k : Fin (n - N_c), u ⟨N_c + k.1, by omega⟩ • (bKer k : Fin n → ℝ)) = 0 := hu
      rw [hfirst0, zero_add] at hS0
      exact hS0
    have hsecond : ∀ k : Fin (n - N_c), u ⟨N_c + k.1, by omega⟩ = 0 := by
      have hlin := Fintype.linearIndependent_iff.mp bKer.linearIndependent
        (fun k ↦ u ⟨N_c + k.1, by omega⟩) hker_sum
      exact hlin
    funext i
    by_cases hi : i.1 < N_c
    · exact hfirst ⟨i.1, hi⟩
    · have hi' : i = ⟨N_c + (i.1 - N_c), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi']
      exact hsecond ⟨i.1 - N_c, by omega⟩
  have hS_surj : Function.Surjective S := LinearMap.injective_iff_surjective.mp hS_inj
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective S ⟨hS_inj, hS_surj⟩
  let eInvCLM : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ⟨e.symm.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩
  set M : ℝ := ‖eInvCLM‖ + 1
  have hM_pos : 0 < M := by positivity
  have hdet_ne : LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' e).ne_zero
  have hdet_pos : 0 < |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| :=
    abs_pos.mpr hdet_ne
  set K : ℝ :=
    |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
      M ^ (n - N_c) * (N_c : ℝ) ^ ((N_c : ℝ) / 2)
  have hK_pos : 0 < K := by positivity
  set c_A : ℝ := K ^ (-(2 / (N_c : ℝ)))
  have hcA_pos : 0 < c_A := Real.rpow_pos_of_pos hK_pos _
  refine ⟨c_A, hcA_pos, fun ε hε ↦ ?_⟩
  let r : ℝ := Real.sqrt ((N_c : ℝ) * ε)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  let a : Fin n → ℝ := fun i ↦ if i.1 < N_c then -r else -M
  let b : Fin n → ℝ := fun i ↦ if i.1 < N_c then r else M
  have hab : a ≤ b := fun i ↦ by
    by_cases hi : i.1 < N_c
    · simp only [a, b, hi, ↓reduceIte]; linarith
    · simp only [a, b, hi, ↓reduceIte]; linarith
  have hpre_sub : e ⁻¹' outputSublevelSet A ε ⊆ Set.Icc a b := by
    intro u hu
    rcases hu with ⟨hcube, hloss⟩
    have hnorm_cube : ‖e u‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hcube.1 i, hcube.2 i⟩
    have hnorm_u : ‖u‖ ≤ M := by
      have heu : eInvCLM (e u) = u := e.symm_apply_apply u
      calc
        ‖u‖ = ‖eInvCLM (e u)‖ := by rw [heu]
        _ ≤ ‖eInvCLM‖ * ‖e u‖ := eInvCLM.le_opNorm (e u)
        _ ≤ ‖eInvCLM‖ * 1 := mul_le_mul_of_nonneg_left hnorm_cube (norm_nonneg _)
        _ ≤ M := by linarith
    have hsum_le : ∑ j : Fin N_c, (u ⟨j.1, by omega⟩) ^ 2 ≤ (N_c : ℝ) * ε := by
      have hrew : (∑ j : Fin N_c, (u ⟨j.1, by omega⟩) ^ 2) =
          ∑ j : Fin N_c, (A (e u) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          change (u ⟨j.1, by omega⟩) ^ 2 = (A (S u) j) ^ 2
          rw [hAS u j]
      rw [hrew]
      have hNc_pos : (0 : ℝ) < (N_c : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hloss hNc_pos.le
      have hcancel : (N_c : ℝ) * ((N_c : ℝ)⁻¹ * ∑ j : Fin N_c, (A (e u) j) ^ 2) =
          ∑ j : Fin N_c, (A (e u) j) ^ 2 := by
        field_simp [ne_of_gt hNc_pos]
      linarith
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i.1 < N_c
      · simp only [a, hi, ↓reduceIte]
        have hsq : (u i) ^ 2 ≤ (N_c : ℝ) * ε := by
          have hsingle := Finset.single_le_sum (f := fun j : Fin N_c ↦ (u ⟨j.1, by omega⟩) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨i.1, hi⟩ : Fin N_c))
          exact le_trans hsingle hsum_le
        have habs : |u i| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq
        exact (abs_le.mp habs).1
      · simp only [a, hi, ↓reduceIte]
        have habs : |u i| ≤ M := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm u i).trans hnorm_u
        exact (abs_le.mp habs).1
    · by_cases hi : i.1 < N_c
      · simp only [b, hi, ↓reduceIte]
        have hsq : (u i) ^ 2 ≤ (N_c : ℝ) * ε := by
          have hsingle := Finset.single_le_sum (f := fun j : Fin N_c ↦ (u ⟨j.1, by omega⟩) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨i.1, hi⟩ : Fin N_c))
          exact le_trans hsingle hsum_le
        have habs : |u i| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq
        exact (abs_le.mp habs).2
      · simp only [b, hi, ↓reduceIte]
        have habs : |u i| ≤ M := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm u i).trans hnorm_u
        exact (abs_le.mp habs).2
  have hvol_cube : (volume (outputCube n)).toReal = (2 : ℝ) ^ n := by
    have hle_c : (fun _ : Fin n ↦ (-1 : ℝ)) ≤ fun _ ↦ (1 : ℝ) := fun _ ↦ by norm_num
    rw [outputCube, Real.volume_Icc_pi_toReal hle_c]
    norm_num
  have hvol_box : (volume (Set.Icc a b)).toReal = (2 * r) ^ N_c * (2 * M) ^ (n - N_c) := by
    rw [Real.volume_Icc_pi_toReal hab]
    have hsplit : (∏ i : Fin n, (b i - a i)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c), (b i - a i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c), (b i - a i)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < N_c) _).symm
    rw [hsplit]
    have hcard_lt : (Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c)).card = N_c := by
      let emb : Fin N_c → Fin n := fun j ↦ ⟨j.1, by omega⟩
      have hbij : Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c) =
          (Finset.univ : Finset (Fin N_c)).image emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      have hinj : Function.Injective emb := fun x y h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcard_ge : (Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c)).card = n - N_c := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c))
          (Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c) ∪
          Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c) = Finset.univ := by
        ext i; simp; omega
      have hsum_card := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_lt, Finset.card_univ, Fintype.card_fin] at hsum_card
      omega
    have hprod_lt : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c), (b i - a i)) =
        (2 * r) ^ N_c := by
      have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c), (b i - a i)) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N_c), (2 * r) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hlt : i.1 < N_c := (Finset.mem_filter.mp hi).2
        simp only [a, b, hlt, ↓reduceIte]; ring
      rw [hcongr, Finset.prod_const, hcard_lt]
    have hprod_ge : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c), (b i - a i)) =
        (2 * M) ^ (n - N_c) := by
      have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c), (b i - a i)) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.1 < N_c), (2 * M) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hge : ¬i.1 < N_c := (Finset.mem_filter.mp hi).2
        simp only [a, b, hge, ↓reduceIte]; ring
      rw [hcongr, Finset.prod_const, hcard_ge]
    rw [hprod_lt, hprod_ge]
  have hvol_box_ne_top : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hvol_le_enn : volume (outputSublevelSet A ε) ≤
      ENNReal.ofReal |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
        volume (Set.Icc a b) := by
    have himg : (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) '' (e ⁻¹' outputSublevelSet A ε) =
        outputSublevelSet A ε := Set.image_preimage_eq (outputSublevelSet A ε) e.surjective
    rw [← himg, MeasureTheory.Measure.addHaar_image_linearMap]
    gcongr
  have hvol_le : (volume (outputSublevelSet A ε)).toReal ≤
      |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * (volume (Set.Icc a b)).toReal := by
    have hne : ENNReal.ofReal |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
        volume (Set.Icc a b) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_box_ne_top
    calc
      (volume (outputSublevelSet A ε)).toReal
          ≤ (ENNReal.ofReal |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
              volume (Set.Icc a b)).toReal := ENNReal.toReal_mono hne hvol_le_enn
      _ = |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * (volume (Set.Icc a b)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hr_pow : r ^ N_c = (N_c : ℝ) ^ ((N_c : ℝ) / 2) * ε ^ ((N_c : ℝ) / 2) := by
    rw [← Real.rpow_natCast r N_c]
    simp only [r, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.mul_rpow (by positivity) hε]
  have hcA_pow : c_A ^ ((N_c : ℝ) / 2) = K⁻¹ := by
    simp only [c_A]
    rw [← Real.rpow_mul hK_pos.le]
    have hNc_ne : (N_c : ℝ) ≠ 0 := by positivity
    have hexp : -(2 / (N_c : ℝ)) * ((N_c : ℝ) / 2) = -1 := by field_simp [hNc_ne]
    rw [hexp, Real.rpow_neg_one]
  have hrhs_eq : (ε / c_A) ^ ((N_c : ℝ) / 2) = K * ε ^ ((N_c : ℝ) / 2) := by
    rw [Real.div_rpow hε hcA_pos.le, hcA_pow, div_inv_eq_mul, mul_comm]
  rw [hrhs_eq, hvol_cube]
  have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ N_c * (2 : ℝ) ^ (n - N_c) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (volume (outputSublevelSet A ε)).toReal / (2 : ℝ) ^ n
        ≤ (|LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
            ((2 * r) ^ N_c * (2 * M) ^ (n - N_c))) / (2 : ℝ) ^ n := by
          rw [← hvol_box]
          exact div_le_div_of_nonneg_right hvol_le (by positivity)
    _ = |LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * M ^ (n - N_c) * r ^ N_c := by
          rw [h2pow, mul_pow, mul_pow]
          have h2a : (2 : ℝ) ^ N_c ≠ 0 := by positivity
          have h2b : (2 : ℝ) ^ (n - N_c) ≠ 0 := by positivity
          field_simp [h2a, h2b]
    _ = K * ε ^ ((N_c : ℝ) / 2) := by
          rw [hr_pow]
          simp only [K]
          ring

/-! ### Standing-hypothesis non-vacuity witness for Theorem 2 -/

/-- Concrete non-degenerate witness verifying that all standing hypotheses of Theorem 2
hold simultaneously on `n = 4` qubits, `L = 1` layer, `Δx = 1 / 4`: `N_c = 2` linearly
independent constraints (`rank = 2`), positive finite parameter-space volume `(2π)^8`,
nonempty sublevel set, and a point outside the sublevel set (nontriviality). -/
theorem theorem_2_standing_hyps_nonvacuous :
    Function.Surjective (discretePhysicsLinearMap 4 (1 / 4)) ∧
    Module.finrank ℝ (LinearMap.range (discretePhysicsLinearMap 4 (1 / 4))) = 2 ∧
    0 < (volume (paramSpace 4 1)).toReal ∧
    (sublevelSet 4 1 (discretePhysicsLossParam 4 (1 / 4)) 0).Nonempty ∧
    (∃ φ ∈ paramSpace 4 1, φ ∉ sublevelSet 4 1 (discretePhysicsLossParam 4 (1 / 4)) 0) := by
  refine ⟨discretePhysicsLinearMap_surjective (by norm_num),
    discretePhysicsLinearMap_finrank_range (by norm_num), ?_, ?_, ?_⟩
  · rw [volume_paramSpace_toReal]; positivity
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [mem_sublevelSet_iff, mem_paramSpace_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, by positivity⟩, ?_⟩
    have h0 := theorem_1_nonvacuous.2.1
    have heq : discretePhysicsLossParam 4 (1 / 4) (fun _ ↦ 0) =
        discretePhysicsLoss 4 (1 / 4) (pqcState (physAnsatzCircuit 4 1 (fun _ ↦ 0))) :=
      (discretePhysicsLossParam_eq_sum 4 (1 / 4) _).trans
        (discretePhysicsLoss_eq_sum 4 (1 / 4) _).symm
    linarith
  · let φ₁ : Fin (2 * 4 * 1) → ℝ :=
      Function.update (fun _ ↦ 0) (ryIdx 4 1 0 ⟨2, by omega⟩) (Real.pi / 2)
    refine ⟨φ₁, ?_, ?_⟩
    · rw [mem_paramSpace_iff]
      intro i
      by_cases hi : i = ryIdx 4 1 0 ⟨2, by omega⟩
      · subst hi; simp only [φ₁, Function.update_self]
        have hpi := Real.pi_pos; constructor <;> linarith
      · simp only [φ₁, Function.update_of_ne hi]
        exact ⟨le_rfl, by positivity⟩
    · intro hmem
      have hle := (mem_sublevelSet_iff.mp hmem).2
      have hpos := theorem_1_nonvacuous.2.2
      have heq : discretePhysicsLossParam 4 (1 / 4) φ₁ =
          discretePhysicsLoss 4 (1 / 4) (pqcState (physAnsatzCircuit 4 1 φ₁)) :=
        (discretePhysicsLossParam_eq_sum 4 (1 / 4) _).trans
          (discretePhysicsLoss_eq_sum 4 (1 / 4) _).symm
      linarith

end Papers.arxiv_2604_09957
