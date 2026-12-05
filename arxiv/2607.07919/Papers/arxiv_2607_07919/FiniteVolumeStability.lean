module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2607_07919/ and README.md.
-/

public import Papers.arxiv_2607_07919.FiniteVolumeScheme
import Mathlib.Tactic.Positivity

/-!
# CFL Positivity and `ℓ¹` Stability Analysis of the Fokker--Planck Finite-Volume Scheme

This module analyzes the explicit forward-Euler time-step condition of Algorithm 2
(Appendix A.5 of `arXiv:2607.07919`, `v1`), exhibiting an explicit 2D
counterexample to nonnegativity preservation under the printed separate-minimum bound and proving
positivity preservation, probability-simplex invariance, and discrete `ℓ¹`-contractivity under the
combined advection-diffusion CFL condition.

## Main declarations

* `Papers.arxiv_2607_07919.printedCFLCondition` and
  `Papers.arxiv_2607_07919.erratum_printedCFL_not_nonneg_preserving`: printed separate-minimum
  bound `Δt ≤ min(h / M₁, h² / (d σ²))` and smooth 2D counterexample on `[0, 2]²` producing a
  strictly negative interior density value in one step.
* `Papers.arxiv_2607_07919.combinedCFLCondition`,
  `Papers.arxiv_2607_07919.combinedCFLCondition_of_euclidL1Norm_le`,
  `Papers.arxiv_2607_07919.fvmStep_nonneg_of_combinedCFL`,
  `Papers.arxiv_2607_07919.fvmStep_iterate_prob_preserved`, and
  `Papers.arxiv_2607_07919.l1_contractivity_fvmStep_iterate`: repaired combined CFL condition,
  nonnegativity preservation, probability conservation, and multi-step `ℓ¹`-contractivity.

## Source correspondence

* Explicit Euler CFL condition and positivity/stability claim (`arXiv:2607.07919`, `ws-m3as.tex`,
  Appendix A.5, line 617 and Algorithm 2, line 626): `printedCFLCondition`,
  `erratum_printedCFL_not_nonneg_preserving`, `combinedCFLCondition`,
  `fvmStep_nonneg_of_combinedCFL`, `l1_contractivity_fvmStep_iterate`.

## Formalization notes

* In `arXiv:2607.07919` (`v1`, Appendix A.5, Algorithm 2, line 626), the printed
  condition `Δt ≤ min(h / max_x ‖a(x)‖₁, h² / (d σ²))` bounds the convective and diffusive Courant
  numbers separately by `1` rather than bounding their sum by `1`. On `[0, 2]²` with `N = (2, 2)`,
  `h = 1`, `σ = √(1 / 2)`, `Δt = 1`, and smooth zero-normal-flux drift
  `a(x, y) = (sin(π x / 2), 0)` (`max ‖a‖₁ = 1`), `erratum_printedCFL_not_nonneg_preserving` shows
  that a nonnegative unit-mass initial density steps to `-sin(3π / 4) = -√2 / 2 < 0` at the
  interior node `(1, 1)`. Under `combinedCFLCondition` (implied by
  `(2 d M₁ / h + d σ² / h²) Δt ≤ 1` for general spatially varying drift via
  `combinedCFLCondition_of_euclidL1Norm_le`, and by the sharper bound
  `(Δt / h) M₁ + d σ² Δt / h² ≤ 1` for spatially constant drift via
  `combinedCFLCondition_constDrift_of_euclidL1Norm_le`), nonnegativity and `ℓ¹`-contractivity hold
  (`fvmStep_nonneg_of_combinedCFL`, `l1_contractivity_fvmStep`).
-/

public section

namespace Papers.arxiv_2607_07919

/-! ### 5. Source Erratum Counterexample and Repaired Positivity / $\ell^1$-Contractivity CFL -/

/-- The separate-minimum CFL condition
$\Delta t \le \min(h / M_1,\, h^2 / (d \sigma^2))$ printed in `arXiv:2607.07919v1`
(Algorithm 2, line 2). -/
def printedCFLCondition (d : ℕ) (M₁ σ h Δt : ℝ) : Prop :=
  Δt ≤ min (h / M₁) (h ^ 2 / ((d : ℝ) * σ ^ 2))

theorem printedCFLCondition_def (d : ℕ) (M₁ σ h Δt : ℝ) :
    printedCFLCondition d M₁ σ h Δt = (Δt ≤ min (h / M₁) (h ^ 2 / ((d : ℝ) * σ ^ 2))) := by rfl

@[simp, grind =]
theorem printedCFLCondition_iff (d : ℕ) (M₁ σ h Δt : ℝ) :
    printedCFLCondition d M₁ σ h Δt ↔ Δt ≤ h / M₁ ∧ Δt ≤ h ^ 2 / ((d : ℝ) * σ ^ 2) :=
  le_min_iff

/-- Smooth two-dimensional drift vector field $a(x, y) = (\sin(\pi x / 2), 0)$ on
`EuclideanSpace ℝ (Fin 2)` used as a counterexample to positivity preservation under
`printedCFLCondition`. -/
noncomputable def erratumDrift2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * x 0 / 2), 0]

theorem erratumDrift2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    erratumDrift2D x = WithLp.toLp 2 ![Real.sin (Real.pi * x 0 / 2), 0] := by rfl

@[simp, grind =]
theorem erratumDrift2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    erratumDrift2D x 0 = Real.sin (Real.pi * x 0 / 2) := by rfl

@[simp, grind =]
theorem erratumDrift2D_one (x : EuclideanSpace ℝ (Fin 2)) : erratumDrift2D x 1 = 0 := by rfl

/-- `erratumDrift2D` satisfies $\|a(x, y)\|_1 \le 1$ at every point of `EuclideanSpace ℝ (Fin 2)`.
-/
theorem euclidL1Norm_erratumDrift2D_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    euclidL1Norm (erratumDrift2D x) ≤ 1 := by
  rw [euclidL1Norm_def, Fin.sum_univ_two, erratumDrift2D_zero, erratumDrift2D_one, abs_zero,
    add_zero]
  exact Real.abs_sin_le_one (Real.pi * x 0 / 2)

/-- Unit-mass nonnegative initial density on the $3 \times 3$ grid `FVMGridIndex ![2, 2]`
supported at the interior node `(1, 1)`. -/
def erratumInitialDensity : FVMGridIndex ![2, 2] → ℝ :=
  fun idx ↦ if idx = fvmIdx2 1 1 then 1 else 0

theorem erratumInitialDensity_def (idx : FVMGridIndex ![2, 2]) :
    erratumInitialDensity idx = if idx = fvmIdx2 1 1 then 1 else 0 := by rfl

/-- Counterexample showing that `printedCFLCondition` does not guarantee nonnegativity of the
explicit finite-volume Fokker–Planck update: on $d = 2$, $N = (2, 2)$ ($3 \times 3$ grid on
$[0, 2]^2$ with $h = 1$), smooth drift $a(x, y) = (\sin(\pi x / 2), 0)$ satisfying
$\max_x \|a(x)\|_1 = 1 = M_1$ and $a \cdot n|_{\partial [0, 2]^2} = 0$, $\sigma = \sqrt{1/2}$,
and $\Delta t = 1$, all hypotheses and `printedCFLCondition 2 M₁ σ h Δt` hold, yet a nonnegative
unit-mass density becomes strictly negative (`-sin(3π / 4) < 0`) at the interior node `(1, 1)`
after a single step. -/
theorem erratum_printedCFL_not_nonneg_preserving :
    let N : Fin 2 → ℕ := ![2, 2]
    let idx₀ : FVMGridIndex N := fvmIdx2 1 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let h : ℝ := 1
    let M₁ : ℝ := 1
    let σ : ℝ := Real.sqrt (1 / 2)
    let Δt : ℝ := 1
    let aFace := fvmDriftFaceField x₀ h erratumDrift2D
    let ρ₀ : FVMGridIndex N → ℝ := erratumInitialDensity
    0 < h ∧ 0 < M₁ ∧ 0 < σ ∧ 0 < Δt ∧
      printedCFLCondition 2 M₁ σ h Δt ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), euclidL1Norm (erratumDrift2D x) ≤ M₁) ∧
      euclidL1Norm (erratumDrift2D (fvmGridPoint x₀ h idx₀)) = M₁ ∧
      (∀ y : ℝ, erratumDrift2D (WithLp.toLp 2 ![0, y]) 0 = 0 ∧
        erratumDrift2D (WithLp.toLp 2 ![2, y]) 0 = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), erratumDrift2D x 1 = 0) ∧
      IsStrictlyInteriorGridIndex idx₀ ∧
      (∀ idx : FVMGridIndex N, 0 ≤ ρ₀ idx) ∧
      (∑ idx : FVMGridIndex N, ρ₀ idx) = 1 ∧
      fvmStep aFace σ h Δt ρ₀ idx₀ = fvmGhostStep aFace σ h Δt ρ₀ idx₀ ∧
      fvmStep aFace σ h Δt ρ₀ idx₀ < 0 := by
  dsimp only
  have hσ_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by positivity)
  have hcfl : printedCFLCondition 2 1 (Real.sqrt (1 / 2)) 1 1 := by
    rw [printedCFLCondition_iff, hσ_sq]; constructor <;> norm_num
  have hmax :
      euclidL1Norm (erratumDrift2D (fvmGridPoint 0 1 (fvmIdx2 (N := ![2, 2]) 1 1))) = 1 := by
    rw [euclidL1Norm_def, Fin.sum_univ_two, erratumDrift2D_zero, erratumDrift2D_one,
      fvmGridPoint_apply]
    have hpt : (0 : EuclideanSpace ℝ (Fin 2)) 0 +
        (((fvmIdx2 (N := ![2, 2]) 1 1 0 : ℕ) : ℝ)) * 1 = 1 := by simp
    rw [hpt, show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hbdry_x : ∀ y : ℝ,
      erratumDrift2D (WithLp.toLp 2 ![0, y]) 0 = 0 ∧
        erratumDrift2D (WithLp.toLp 2 ![2, y]) 0 = 0 := fun y ↦ by
    refine ⟨by simp [erratumDrift2D_zero], ?_⟩
    rw [erratumDrift2D_zero, show (WithLp.toLp 2 ![2, y] : EuclideanSpace ℝ (Fin 2)) 0 = 2 from rfl,
      show Real.pi * 2 / 2 = Real.pi by ring, Real.sin_pi]
  have hint : IsStrictlyInteriorGridIndex (fvmIdx2 (N := ![2, 2]) 1 1) := by
    rw [isStrictlyInteriorGridIndex_iff]; intro k; fin_cases k <;> simp
  have hρ_nonneg : ∀ idx : FVMGridIndex ![2, 2], 0 ≤ erratumInitialDensity idx := fun idx ↦ by
    rw [erratumInitialDensity_def]; split_ifs <;> norm_num
  have hρ_sum : (∑ idx : FVMGridIndex ![2, 2], erratumInitialDensity idx) = 1 := by
    simp [erratumInitialDensity_def]
  have heq_ghost := fvmStep_eq_fvmGhostStep_of_interior
    (fvmDriftFaceField 0 1 erratumDrift2D) (Real.sqrt (1 / 2)) 1 1 erratumInitialDensity hint
  have hval_neg : fvmStep (fvmDriftFaceField 0 1 erratumDrift2D) (Real.sqrt (1 / 2)) 1 1
      erratumInitialDensity (fvmIdx2 1 1) < 0 := by
    rw [heq_ghost, fvmGhostStep_two, centralDiffLaplacian_two, hσ_sq]
    have hcenter : evenGhostExtend erratumInitialDensity ![(1 : ℤ), (1 : ℤ)] = 1 := by
      rw [show (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ) = fvmIntIndex (fvmIdx2 (N := ![2, 2]) 1 1) by simp,
        evenGhostExtend_fvmIntIndex, erratumInitialDensity_def]; simp
    have h_off : ∀ (a b : ℤ), (a ≠ 1 ∨ b ≠ 1) → 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
        evenGhostExtend erratumInitialDensity ![a, b] = 0 := by
      intro a b hne ha0 ha2 hb0 hb2
      rw [evenGhostExtend_def, erratumInitialDensity_def]; split_ifs with hEq
      · rcases hne with ha | hb
        · have h0 := congr_arg (fun f ↦ ((f 0 : ℕ) : ℤ)) hEq
          simp only [Matrix.cons_val_zero, fvmIdx2_zero, clampGridCoord_of_bounds 2 ha0 ha2] at h0
          exact False.elim (ha (by simpa using h0))
        · have h1 := congr_arg (fun f ↦ ((f 1 : ℕ) : ℤ)) hEq
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fvmIdx2_one,
            clampGridCoord_of_bounds 2 hb0 hb2] at h1
          exact False.elim (hb (by simpa using h1))
      · rfl
    have haR : fvmDriftFaceField 0 1 erratumDrift2D 0 ![(1 : ℤ), (1 : ℤ)] =
        Real.sin (3 * Real.pi / 4) := by
      rw [fvmDriftFaceField_def, erratumDrift2D_zero, fvmFaceMidpoint_apply,
        show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl,
        show (![(1 : ℤ), (1 : ℤ)] : Fin 2 → ℤ) 0 = 1 from rfl]
      simp only [↓reduceIte]; congr 1; ring
    have haL : fvmDriftFaceField 0 1 erratumDrift2D 0 ![(1 : ℤ) - 1, (1 : ℤ)] =
        Real.sin (Real.pi / 4) := by
      rw [fvmDriftFaceField_def, erratumDrift2D_zero, fvmFaceMidpoint_apply,
        show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 from rfl,
        show (![(1 : ℤ) - 1, (1 : ℤ)] : Fin 2 → ℤ) 0 = 0 by norm_num]
      simp only [↓reduceIte]; congr 1; ring
    have hsin34_pos : 0 < Real.sin (3 * Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin14_pos : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show (((1 : Fin (![2, 2] 0 + 1)) : ℕ) : ℤ) = 1 from rfl,
      show (((1 : Fin (![2, 2] 1 + 1)) : ℕ) : ℤ) = 1 from rfl,
      show erratumInitialDensity (fvmIdx2 1 1) = 1 by simp [erratumInitialDensity_def],
      hcenter, h_off _ _ (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega),
      h_off _ _ (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega),
      h_off _ _ (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega),
      h_off _ _ (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega),
      haR, haL, fvmDriftFaceField_def, erratumDrift2D_one,
      fvmDriftFaceField_def, erratumDrift2D_one,
      donorCellFlux_of_nonneg hsin34_pos.le, donorCellFlux_of_nonneg hsin14_pos.le]
    simp only [donorCellFlux_zero_left]; linarith
  exact ⟨by norm_num, by norm_num, hσ_pos, by norm_num, hcfl,
    euclidL1Norm_erratumDrift2D_le_one, hmax, hbdry_x, erratumDrift2D_one,
    hint, hρ_nonneg, hρ_sum, heq_ghost, hval_neg⟩

section CombinedCFL

variable {d : ℕ} {N : Fin d → ℕ}

private lemma div_mul_div_two_sq (Δt σ h : ℝ) :
    (Δt / h) * (σ ^ 2 / (2 * h)) = σ ^ 2 * Δt / (2 * h ^ 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (2 * h ^ 2)⁻¹ = h⁻¹ * (2 * h)⁻¹ := by rw [← mul_inv, sq]; ring_nf
  rw [hinv]; ring

/-- Nonnegative convective outflow speed from cell `idx` across its upper active face `idx k + 1/2`
in direction `k` (`0` when `idx k = N k` is an exterior boundary face). -/
def fvmOutflowPlus (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d) (idx : FVMGridIndex N) : ℝ :=
  if (idx k : ℕ) < N k then max (aFace k (fvmIntIndex idx)) 0 else 0

theorem fvmOutflowPlus_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d) (idx : FVMGridIndex N) :
    fvmOutflowPlus aFace k idx =
      if (idx k : ℕ) < N k then max (aFace k (fvmIntIndex idx)) 0 else 0 := by rfl

/-- `fvmOutflowPlus` is nonnegative at every cell and axis. -/
theorem fvmOutflowPlus_nonneg (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d)
    (idx : FVMGridIndex N) : 0 ≤ fvmOutflowPlus aFace k idx := by
  rw [fvmOutflowPlus_def]; split_ifs
  · exact le_max_right _ 0
  · exact le_rfl

/-- Nonnegative convective outflow speed from cell `idx` across its lower active face `idx k - 1/2`
in direction `k` (`0` when `idx k = 0` is an exterior boundary face). -/
def fvmOutflowMinus (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d) (idx : FVMGridIndex N) : ℝ :=
  if 0 < (idx k : ℕ) then
    -min (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1))) 0
  else 0

theorem fvmOutflowMinus_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d) (idx : FVMGridIndex N) :
    fvmOutflowMinus aFace k idx =
      if 0 < (idx k : ℕ) then
        -min (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1))) 0
      else 0 := by rfl

/-- `fvmOutflowMinus` is nonnegative at every cell and axis. -/
theorem fvmOutflowMinus_nonneg (aFace : Fin d → (Fin d → ℤ) → ℝ) (k : Fin d)
    (idx : FVMGridIndex N) : 0 ≤ fvmOutflowMinus aFace k idx := by
  rw [fvmOutflowMinus_def]; split_ifs
  · linarith [min_le_right
      (aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1))) 0]
  · exact le_rfl

/-- Combined advection-diffusion CFL condition requiring that at every grid cell `idx`, the total
outgoing convective and diffusive transition fraction per time step satisfies
$$\frac{\Delta t}{h} \sum_{k=0}^{d-1} (a_{k,+}^{\mathrm{out}} + a_{k,-}^{\mathrm{out}})
+ \frac{d\,\sigma^2\,\Delta t}{h^2} \le 1.$$ -/
def combinedCFLCondition (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ) : Prop :=
  ∀ idx : FVMGridIndex N,
    (Δt / h) * ∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
      ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2 ≤ 1

theorem combinedCFLCondition_def (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ) :
    combinedCFLCondition (N := N) aFace σ h Δt =
      ∀ idx : FVMGridIndex N,
        (Δt / h) * ∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
          ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2 ≤ 1 := by rfl

@[simp, grind =]
theorem combinedCFLCondition_iff (aFace : Fin d → (Fin d → ℤ) → ℝ) (σ h Δt : ℝ) :
    combinedCFLCondition (N := N) aFace σ h Δt ↔
      ∀ idx : FVMGridIndex N,
        (Δt / h) * ∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
          ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2 ≤ 1 := by rfl

/-- Sufficient uniform-bound condition for `combinedCFLCondition` when every interface drift
component satisfies `|aFace k z| ≤ M`:
$(2 d M / h + d \sigma^2 / h^2) \Delta t \le 1$. -/
theorem combinedCFLCondition_of_abs_le {aFace : Fin d → (Fin d → ℤ) → ℝ} {M σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h)
    (ha : ∀ (k : Fin d) (z : Fin d → ℤ), |aFace k z| ≤ M)
    (hcfl : (2 * (d : ℝ) * M / h + (d : ℝ) * σ ^ 2 / h ^ 2) * Δt ≤ 1) :
    combinedCFLCondition (N := N) aFace σ h Δt := by
  intro idx
  have hsum :
      (∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx)) ≤
        2 * (d : ℝ) * M := by
    calc
      (∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx))
        ≤ ∑ _k : Fin d, (2 * M) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hM_nonneg : 0 ≤ M := (abs_nonneg (aFace k 0)).trans (ha k 0)
          have hplus : fvmOutflowPlus aFace k idx ≤ M := by
            rw [fvmOutflowPlus_def]; split_ifs
            · exact max_le ((le_abs_self _).trans (ha k _)) hM_nonneg
            · exact hM_nonneg
          have hminus : fvmOutflowMinus aFace k idx ≤ M := by
            rw [fvmOutflowMinus_def]; split_ifs
            · have habs := abs_le.mp (ha k
                (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)))
              by_cases hneg :
                  aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1)) ≤ 0
              · rw [min_eq_left hneg]; linarith
              · rw [min_eq_right (le_of_not_ge hneg)]; linarith
            · exact hM_nonneg
          linarith
      _ = 2 * (d : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hΔt hh.le)
  have hrew : (Δt / h) * (2 * (d : ℝ) * M) + ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2 =
      (2 * (d : ℝ) * M / h + (d : ℝ) * σ ^ 2 / h ^ 2) * Δt := by ring
  linarith

/-- Sufficient uniform-bound condition for `combinedCFLCondition` when the ambient drift field
satisfies `euclidL1Norm (a x) ≤ M₁` everywhere:
$(2 d M_1 / h + d \sigma^2 / h^2) \Delta t \le 1$. -/
theorem combinedCFLCondition_of_euclidL1Norm_le (x₀ : EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M₁ σ h Δt : ℝ} (hΔt : 0 ≤ Δt) (hh : 0 < h)
    (ha : ∀ x : EuclideanSpace ℝ (Fin d), euclidL1Norm (a x) ≤ M₁)
    (hcfl : (2 * (d : ℝ) * M₁ / h + (d : ℝ) * σ ^ 2 / h ^ 2) * Δt ≤ 1) :
    combinedCFLCondition (N := N) (fvmDriftFaceField x₀ h a) σ h Δt := by
  refine combinedCFLCondition_of_abs_le hΔt hh (fun k z ↦ ?_) hcfl
  rw [fvmDriftFaceField_def]
  exact (abs_apply_le_euclidL1Norm _ k).trans (ha _)

/-- For a spatially constant drift vector `v : EuclideanSpace ℝ (Fin d)` satisfying
`euclidL1Norm v ≤ M₁`, at most one of the two opposite faces along each coordinate axis can be
outflowing simultaneously, so the sharper combined CFL bound
$(M_1 / h + d \sigma^2 / h^2) \Delta t \le 1$ suffices for `combinedCFLCondition`. -/
theorem combinedCFLCondition_constDrift_of_euclidL1Norm_le (x₀ : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} {M₁ σ h Δt : ℝ} (hΔt : 0 ≤ Δt) (hh : 0 < h)
    (hM₁ : euclidL1Norm v ≤ M₁)
    (hcfl : (M₁ / h + (d : ℝ) * σ ^ 2 / h ^ 2) * Δt ≤ 1) :
    combinedCFLCondition (N := N) (fvmDriftFaceField x₀ h (fun _ ↦ v)) σ h Δt := by
  intro idx
  have hsum :
      (∑ k : Fin d,
        (fvmOutflowPlus (fvmDriftFaceField x₀ h (fun _ ↦ v)) k idx +
          fvmOutflowMinus (fvmDriftFaceField x₀ h (fun _ ↦ v)) k idx)) ≤ M₁ := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (euclidL1Norm_def v ▸ hM₁)
    rw [fvmOutflowPlus_def, fvmOutflowMinus_def]
    simp only [fvmDriftFaceField_def]
    by_cases hv : 0 ≤ v k
    · have h1 : (if (idx k : ℕ) < N k then max (v k) 0 else 0) ≤ v k := by
        split_ifs
        · rw [max_eq_left hv]
        · exact hv
      have h2 : (if 0 < (idx k : ℕ) then -min (v k) 0 else 0) = 0 := by
        split_ifs
        · rw [min_eq_right hv, neg_zero]
        · rfl
      rw [h2, add_zero, abs_of_nonneg hv]; exact h1
    · push Not at hv
      have h1 : (if (idx k : ℕ) < N k then max (v k) 0 else 0) = 0 := by
        split_ifs
        · exact max_eq_right hv.le
        · rfl
      have h2 : (if 0 < (idx k : ℕ) then -min (v k) 0 else 0) ≤ -v k := by
        split_ifs
        · rw [min_eq_left hv.le]
        · linarith
      rw [h1, zero_add, abs_of_neg hv]; exact h2
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hΔt hh.le)
  have hrew : (Δt / h) * M₁ + ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2 =
      (M₁ / h + (d : ℝ) * σ ^ 2 / h ^ 2) * Δt := by ring
  linarith

/-- Repaired positivity-preservation theorem: under `0 ≤ Δt`, `0 < h`, and `combinedCFLCondition`,
the explicit finite-volume Fokker–Planck update `fvmStep` maps every nonnegative grid field `ρ ≥ 0`
to a nonnegative grid field. -/
theorem fvmStep_nonneg_of_combinedCFL {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    {ρ : FVMGridIndex N → ℝ} (hρ : ∀ idx : FVMGridIndex N, 0 ≤ ρ idx)
    (idx : FVMGridIndex N) :
    0 ≤ fvmStep aFace σ h Δt ρ idx := by
  rw [fvmStep_def]
  have hΔth : 0 ≤ Δt / h := div_nonneg hΔt hh.le
  have hdiff_nonneg : 0 ≤ σ ^ 2 * Δt / (2 * h ^ 2) := by positivity
  have hR_bound : ∀ k : Fin d,
      -((Δt / h) * fvmOutflowPlus aFace k idx + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx ≤
        -(Δt / h) * fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) := fun k ↦ by
    by_cases hlt : (idx k : ℕ) < N k
    · rw [fvmInterfaceFlux_right_of_lt aFace σ h ρ k idx hlt, donorCellFlux_eq_coeffs,
        donorCellLeftCoeff_def, fvmOutflowPlus_def]
      simp only [hlt, ↓reduceIte]
      set aR := aFace k (fvmIntIndex idx)
      set ρR := ρ (Function.update idx k ⟨(idx k : ℕ) + 1, by omega⟩)
      have hprod : 0 ≤ ((Δt / h) * donorCellRightOutflow aR + σ ^ 2 * Δt / (2 * h ^ 2)) * ρR :=
        mul_nonneg (add_nonneg (mul_nonneg hΔth (donorCellRightOutflow_nonneg _)) hdiff_nonneg)
          (hρ _)
      have hident : -(Δt / h) * (max aR 0 * ρ idx - donorCellRightOutflow aR * ρR -
          σ ^ 2 / (2 * h) * (ρR - ρ idx)) =
        -((Δt / h) * max aR 0 + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx +
          ((Δt / h) * donorCellRightOutflow aR + σ ^ 2 * Δt / (2 * h ^ 2)) * ρR := by
        rw [← div_mul_div_two_sq Δt σ h]; ring
      linarith
    · have heqN : (idx k : ℕ) = N k := by have := (idx k).isLt; omega
      rw [fvmOutflowPlus_def]; simp only [hlt, ↓reduceIte]
      rw [heqN, fvmInterfaceFlux_succ_last]
      linarith [mul_nonneg hdiff_nonneg (hρ idx)]
  have hL_bound : ∀ k : Fin d,
      -((Δt / h) * fvmOutflowMinus aFace k idx + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx ≤
        (Δt / h) * fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ) := fun k ↦ by
    by_cases hpos : 0 < (idx k : ℕ)
    · rw [fvmInterfaceFlux_left_of_pos aFace σ h ρ k idx hpos, donorCellFlux_eq_coeffs,
        donorCellRightOutflow_def, fvmOutflowMinus_def]
      simp only [hpos, ↓reduceIte]
      set aL := aFace k (Function.update (fvmIntIndex idx) k (fvmIntIndex idx k - 1))
      set ρL := ρ (Function.update idx k ⟨(idx k : ℕ) - 1, by omega⟩)
      have hprod : 0 ≤ ((Δt / h) * donorCellLeftCoeff aL + σ ^ 2 * Δt / (2 * h ^ 2)) * ρL :=
        mul_nonneg (add_nonneg (mul_nonneg hΔth (donorCellLeftCoeff_nonneg _)) hdiff_nonneg) (hρ _)
      have hident : (Δt / h) * (donorCellLeftCoeff aL * ρL - (-min aL 0) * ρ idx -
          σ ^ 2 / (2 * h) * (ρ idx - ρL)) =
        -((Δt / h) * (-min aL 0) + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx +
          ((Δt / h) * donorCellLeftCoeff aL + σ ^ 2 * Δt / (2 * h ^ 2)) * ρL := by
        rw [← div_mul_div_two_sq Δt σ h]; ring
      linarith
    · have heq0 : (idx k : ℕ) = 0 := by omega
      rw [fvmOutflowMinus_def]; simp only [hpos, ↓reduceIte]
      rw [heq0, fvmInterfaceFlux_zero]
      linarith [mul_nonneg hdiff_nonneg (hρ idx)]
  have hsum_bound :
      -(((Δt / h) * ∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
          ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2) * ρ idx) ≤
        -(Δt / h) * ∑ k : Fin d,
          (fvmInterfaceFlux aFace σ h ρ k idx ((idx k : ℕ) + 1) -
            fvmInterfaceFlux aFace σ h ρ k idx (idx k : ℕ)) := by
    have hsplit :
        (∑ k : Fin d,
            (-((Δt / h) * fvmOutflowPlus aFace k idx + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx +
              -((Δt / h) * fvmOutflowMinus aFace k idx + σ ^ 2 * Δt / (2 * h ^ 2)) * ρ idx)) =
          -(((Δt / h) * ∑ k : Fin d, (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
              ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2) * ρ idx) := by
      trans ∑ k : Fin d,
        (-(Δt / h) * (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) * ρ idx +
          -(σ ^ 2 * Δt / h ^ 2 * ρ idx))
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    rw [← hsplit, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ add_le_add (hR_bound k) (hL_bound k)).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcfl_idx := hcfl idx
  linarith [mul_nonneg (show 0 ≤ 1 - ((Δt / h) * ∑ k : Fin d,
      (fvmOutflowPlus aFace k idx + fvmOutflowMinus aFace k idx) +
    ((d : ℝ) * σ ^ 2 * Δt) / h ^ 2) by linarith) (hρ idx)]

/-- Multi-step positivity preservation: under `0 ≤ Δt`, `0 < h`, and `combinedCFLCondition`, every
iterate `(fvmStep aFace σ h Δt)^[n]` preserves pointwise nonnegativity. -/
theorem fvmStep_iterate_nonneg_of_combinedCFL {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    (n : ℕ) {ρ : FVMGridIndex N → ℝ} (hρ : ∀ idx : FVMGridIndex N, 0 ≤ ρ idx) :
    ∀ idx : FVMGridIndex N, 0 ≤ (fvmStep aFace σ h Δt)^[n] ρ idx := by
  induction n with
  | zero => exact hρ
  | succ m ih =>
    intro idx; rw [Function.iterate_succ_apply']
    exact fvmStep_nonneg_of_combinedCFL hΔt hh hcfl ih idx

/-- Preservation of discrete probability distributions across arbitrary time-step iterates under
`combinedCFLCondition`: both pointwise nonnegativity and unit cell-volume-weighted mass are
maintained for all `n : ℕ`. -/
theorem fvmStep_iterate_prob_preserved {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    (n : ℕ) {ρ : FVMGridIndex N → ℝ}
    (hρ_nonneg : ∀ idx : FVMGridIndex N, 0 ≤ ρ idx)
    (hρ_mass : (∑ idx : FVMGridIndex N, h ^ d * ρ idx) = 1) :
    (∀ idx : FVMGridIndex N, 0 ≤ (fvmStep aFace σ h Δt)^[n] ρ idx) ∧
      (∑ idx : FVMGridIndex N, h ^ d * (fvmStep aFace σ h Δt)^[n] ρ idx) = 1 :=
  ⟨fvmStep_iterate_nonneg_of_combinedCFL hΔt hh hcfl n hρ_nonneg,
    (sum_cellVolume_mul_fvmStep_iterate_eq aFace σ h Δt n ρ).trans hρ_mass⟩

/-- Pointwise modulus domination (`|T(ρ - μ)| ≤ T(|ρ - μ|)`) for `fvmStep` under
`combinedCFLCondition`. -/
theorem abs_fvmStep_sub_le_fvmStep_abs {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    (ρ μ : FVMGridIndex N → ℝ) (idx : FVMGridIndex N) :
    |fvmStep aFace σ h Δt ρ idx - fvmStep aFace σ h Δt μ idx| ≤
      fvmStep aFace σ h Δt (fun j ↦ |ρ j - μ j|) idx := by
  rw [← fvmStep_sub]
  let δ : FVMGridIndex N → ℝ := fun j ↦ ρ j - μ j
  let aδ : FVMGridIndex N → ℝ := fun j ↦ |δ j|
  have hupper : fvmStep aFace σ h Δt δ idx ≤ fvmStep aFace σ h Δt aδ idx := by
    have hdiff_nonneg : ∀ j : FVMGridIndex N, 0 ≤ aδ j - δ j := fun j ↦
      sub_nonneg.mpr (le_abs_self (δ j))
    have hstep := fvmStep_nonneg_of_combinedCFL hΔt hh hcfl hdiff_nonneg idx
    rw [fvmStep_sub] at hstep; linarith
  have hlower : -(fvmStep aFace σ h Δt aδ idx) ≤ fvmStep aFace σ h Δt δ idx := by
    have hsum_nonneg : ∀ j : FVMGridIndex N, 0 ≤ aδ j + δ j := fun j ↦ by
      linarith [neg_le_abs (δ j)]
    have hstep := fvmStep_nonneg_of_combinedCFL hΔt hh hcfl hsum_nonneg idx
    rw [fvmStep_add] at hstep; linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Discrete $\ell^1$-contractivity of the conservative finite-volume Fokker–Planck step under
`combinedCFLCondition`:
$\sum_{\mathbf{i}} |(T \rho)_{\mathbf{i}} - (T \mu)_{\mathbf{i}}| \le
\sum_{\mathbf{i}} |\rho_{\mathbf{i}} - \mu_{\mathbf{i}}|$. -/
theorem l1_contractivity_fvmStep {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    (ρ μ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N, |fvmStep aFace σ h Δt ρ idx - fvmStep aFace σ h Δt μ idx|) ≤
      ∑ idx : FVMGridIndex N, |ρ idx - μ idx| :=
  (Finset.sum_le_sum fun idx _ ↦ abs_fvmStep_sub_le_fvmStep_abs hΔt hh hcfl ρ μ idx).trans_eq
    (sum_fvmStep_eq_sum aFace σ h Δt (fun j ↦ |ρ j - μ j|))

/-- Multi-step discrete $\ell^1$-contractivity across arbitrary iterates `n : ℕ` under
`combinedCFLCondition`. -/
theorem l1_contractivity_fvmStep_iterate {aFace : Fin d → (Fin d → ℤ) → ℝ} {σ h Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hh : 0 < h) (hcfl : combinedCFLCondition (N := N) aFace σ h Δt)
    (n : ℕ) (ρ μ : FVMGridIndex N → ℝ) :
    (∑ idx : FVMGridIndex N,
        |(fvmStep aFace σ h Δt)^[n] ρ idx - (fvmStep aFace σ h Δt)^[n] μ idx|) ≤
      ∑ idx : FVMGridIndex N, |ρ idx - μ idx| := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact (l1_contractivity_fvmStep hΔt hh hcfl _ _).trans ih

end CombinedCFL

end Papers.arxiv_2607_07919
